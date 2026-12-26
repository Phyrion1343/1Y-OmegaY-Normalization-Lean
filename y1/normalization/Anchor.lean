import Glue

/-! # Moving from a controller prefix into a longer branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y W Z G T : Table} {a d e x K r n : Nat} {f g : Stretch}

open CopyCoordinates

/-- Embedding up to the shared anchor. Its position can differ in the two
arrays of copies. -/
def Anchor (X Y : Table) (a d e : Nat) :=
  ∃ h : Nat → Nat, h (a+d) = a+e ∧ (∀ i, i < a → h i = i) ∧
    (∀ {i j}, i < j → j ≤ a+d → h i < h j) ∧ Carries X Y h (a+d+1)

theorem Anchor.use (h : Anchor X Y a d e) (r : Same W X (a+d+1))
    (left : Slide A W a d A.n) (right : Slide B Y a e A.n)
    (same : Same A B A.n) (wx : W.n = A.n+d) (wy : A.n+e ≤ Y.n)
    (pos : a < A.n) : Into W Y := by
  obtain ⟨h,j,t,l,u⟩ := h
  exact glue_tail j t l (fun ⦃_ _ _ _⦄ b g => u b ((r b).mp g)) left right same wx wy pos

theorem lift_anchor (r : Rebase X W f (a+1)) (l : f.Linear a) (dx : a+d < X.n)
    {H : Nat → Nat} (hi : Injects (X.take (a+d+1)) Y H) (link : H (a+d) = f a+e)
    (pre : ∀ i, i < a+1 → f i = H i)
    (s : Same W Y (f (a+1))) (wide : f (a+1) ≤ Y.n) :
    Anchor W Y (f a) d e := by
  have t := r.trim (by omega : a+1 ≤ a+d+1) dx
  have z : f (a+d+1) = f a+d+1 := by rw [l (by omega : a ≤ a+d+1)]; omega
  have u : (W.take (f (a+d+1))).n = f a+d+1 := by
    rw [take_n,Nat.min_eq_left (by rw [r.width]; exact f.mono dx : f (a+d+1) ≤ W.n)]
    exact z
  have forward : ∀ i, a+1 ≤ i → i < (X.take (a+d+1)).n → f (a+1) ≤ H i := by
    intro i g b
    rw [l.succ (Nat.le_refl _),pre a (Nat.lt_succ_self _)]
    exact hi.inc g b
  have p := t.lift_embedding hi pre forward wide
    (((take_same _ _).restrict (f.mono (by omega : a+1 ≤ a+d+1))).trans s)
  refine ⟨Rebase.lifted f H (a+1),?_,?_,?_,?_⟩
  · rw [← add_on l (Nat.le_refl _) d,Rebase.lifted_image pre]; exact link
  · intro i v
    exact if_pos (Nat.lt_trans v (f.strict (Nat.lt_succ_self _)))
  · intro i j v b
    exact p.inc v (by omega)
  · intro k q i j b g
    exact p.apply (take_bit.mpr ⟨by omega,g⟩)

/-- A map of a finite anchor prefix, fixed through its base column. -/
def Route (X Z : Table) (a d j : Nat) :=
  ∃ h : Nat → Nat, h (a+d) = j ∧ (∀ i, i < a+1 → h i = i) ∧
    (∀ {i t}, i < t → t ≤ a+d → h i < h t) ∧ Carries X Z h (a+d+1)

theorem Route.ident {j : Nat} (dz : a+d = j) (s : Same X Z (a+d+1)) :
    Route X Z a d j :=
  ⟨id,dz,fun _ _ => rfl,fun e _ => e,fun ⦃_ _ _ _⦄ w e => (s w).mp e⟩

theorem tiles_map (p : Peak G x K r a) (p' : Peak T (g x) K (g r) (g a))
    (t : Tiles p.down Z a x n) (v : Tiles p'.down Y (g a) (g x) n)
    (q : Injects G T g.up) (wide : border (g x) (g a) n < Y.n)
    (r₀ : Rebase X W f (a+1)) (l : f.Linear a)
    (dx : a+d < X.n) (s : Route X Z a d (border x a n))
    (pre : ∀ i, i < a+1 → f i = g i)
    (w : Same W Y (f (a+1))) :
    Anchor W Y (f a) d ((n+1)*(g x-g a)) := by
  let C : Context := ⟨a,x,p.left⟩
  let D : Context := ⟨g a,g x,p'.left⟩
  have m : Matched C D g.up := ⟨rfl,rfl,fun h _ => g.strict h⟩
  obtain ⟨j,end',fix,inc,bits⟩ := s
  let H := Matched.image C D g.up ∘ j
  have link : H (a+d) = border (g x) (g a) n := by unfold H; rw [Function.comp_apply,end']; exact m.width n
  have hi : Injects (X.take (a+d+1)) Y H := by
    refine ⟨?_,fun e v' => m.strict (inc e (Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le v' (Nat.min_le_left _ _)))),?_⟩
    · intro i e
      rw [take_n,Nat.min_eq_left dx] at e
      apply Nat.lt_of_le_of_lt _ wide
      rw [← link]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|t'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (m.strict (inc t' (Nat.le_refl _)))
    · have b := m.all_bands (q.both_down p p' rfl).maps t v
      intro k q i j₀ _ e
      obtain ⟨j',e'⟩ := take_bit.mp e
      apply b _ (bits j' e')
      change j j₀ < border x a n+1
      rw [← end']
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j') with rfl|v'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (inc v' (Nat.le_refl _))
  have fa := pre a (Nat.lt_succ_self _)
  refine lift_anchor r₀ l dx hi (by rw [link,fa,border_succ p'.left]) ?_ w ?_
  · intro i e
    unfold H; rw [Function.comp_apply,fix i e]
    exact (pre _ e).trans (m.original (Nat.le_trans (Nat.le_of_lt_succ e)
      (Nat.le_of_lt p.left))).symm
  · rw [l.succ (Nat.le_refl a),fa]
    have := border_ge (g x) (g a) n
    have := p'.left; omega

theorem tiles_anchor (p : Peak G x K r a) (p' : Peak T (g x) K (g r) (g a))
    (t : Tiles p.down Z a x n) (v : Tiles p'.down Y (g a) (g x) n)
    (q : Injects G T g.up) (wide : border (g x) (g a) n < Y.n)
    (r₀ : Rebase X W f (a+1)) (l : f.Linear a)
    (dx : a+d < X.n) (dz : a+d = border x a n) (s : Same X Z (a+d+1))
    (pre : ∀ i, i < a+1 → f i = g i)
    (w : Same W Y (f (a+1))) :
    Anchor W Y (f a) d ((n+1)*(g x-g a)) :=
  tiles_map p p' t v q wide r₀ l dx (Route.ident dz s) pre w

end OneY.Normalization.Table
