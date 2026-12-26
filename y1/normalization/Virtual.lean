import PeakMap

/-! # A complete virtual copy in arbitrary finite tables -/
namespace OneY.Normalization
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem Stretch.ext_up {f g : Stretch} (e : ∀ i, f i = g i) : f = g := by
  have u : f.up = g.up := funext e
  have d : f.dn = g.dn := by
    funext i
    apply Nat.le_antisymm
    · exact f.adj.mpr (by rw [e]; exact g.infl _)
    · exact g.adj.mpr (by rw [← e]; exact f.infl _)
  cases f; cases g; congr

theorem Stretch.shift_add (y a b : Nat) :
    (Stretch.shift (y+a) b).comp (Stretch.shift y a) = Stretch.shift y (a+b) := by
  apply ext_up
  intro i
  change push (y+a) b (push y a i) = push y (a+b) i
  unfold push; split <;> split <;> omega

namespace Table
variable {A B C V : Table} {x y g K q i k n : Nat}

theorem Peak.right_low (h : Peak A x K g y) (l : y ≤ i) (e : h.down k q i x) :
    k < K ∨ k = K ∧ q < g := by
  obtain ⟨a,b⟩ := (h.right_iff l).mp e
  obtain ⟨c,d,f⟩ := h.high a
  rcases Nat.eq_or_lt_of_le c with rfl|t
  · rcases Nat.eq_or_lt_of_le (d rfl) with rfl|u
    · exact False.elim (b ⟨Nat.le_antisymm (f rfl rfl) l,rfl,rfl⟩)
    · exact .inr ⟨rfl,u⟩
  · exact .inl t

structure Virtual {A : Table} {x K g y : Nat} (p : Peak A x K g y) (V : Table) : Prop where
  width : V.n = x+(x-y)+1
  start : Same V p.down (x+1)
  packed : Slide A V y (x-y) (x+1)

theorem Peak.virtual_exists (p : Peak A x K g y) : ∃ V, Virtual p V := by
  have e : y+(x-y) = x := Nat.add_sub_of_le (Nat.le_of_lt p.left)
  have pre : Same p.down A y := p.down_same.restrict (Nat.le_of_lt p.left)
  have r : ∀ {k q i}, i < y → (p.down k q i (y+(x-y)) ↔ A k q i y) := by
    intro k q i l
    rw [e]; exact p.left_iff l
  obtain ⟨C,a,b,c⟩ := extend_slide pre p.left r
  rw [e] at a
  exact ⟨C,c,a,b⟩

namespace Virtual
variable {p : Peak A x K g y}
local notation "F" => Stretch.shift y (x-y)

theorem gap (h : Virtual p V) (l : (F).dn i = y) (u : i < (F).up y)
    (a : V k q i ((F).up y)) : p.down k ((F).dn q) y x := by
  have e : (F).up y = x := (push_base y _).trans (Nat.add_sub_of_le (Nat.le_of_lt p.left))
  rw [e] at a u
  have t : y ≤ i := by
    change pull y (x-y) i = y at l
    unfold pull at l; split at l <;> omega
  have b := (h.start (Nat.lt_succ_self x)).mp a
  obtain ⟨v,_⟩ := (p.right_iff t).mp b
  rw [p.right_iff (Nat.le_refl _)]
  change A k (pull y (x-y) q) y x ∧ ¬ (y = y ∧ k = K ∧ pull y (x-y) q = g)
  rcases Nat.le_total q y with z | z
  · rw [pull_left _ z]
    exact ⟨p.lower_path v z,fun eq => by have := p.right_low t b; omega⟩
  · have k' : k < K := by
      have := p.root_le
      have := p.right_low t b
      omega
    rw [pull_gap z (by have := le b; omega)]
    exact ⟨layer p.bit k',by omega⟩

theorem row (h : Virtual p V) (l : (F).dn q = g) (a : Stop V (F) K q q) :
    q = (F).up g := by
  rcases a with e | b
  · rwa [l] at e
  · rw [l] at b
    have e := p.root_le
    change V K q q (push y (x-y) g) at b
    change pull y (x-y) q = g at l
    rcases Nat.eq_or_lt_of_le e with rfl|lt'
    · rw [push_base,Nat.add_sub_of_le (Nat.le_of_lt p.left)] at b
      have v := (h.start (Nat.lt_succ_self x)).mp b
      have t : g ≤ q := by unfold pull at l; split at l <;> omega
      have := p.right_low t v
      omega
    · rw [push_left _ lt'] at b
      have w := lt b
      rw [pull_left _ (by omega : q ≤ y)] at l
      omega

theorem peak (h : Virtual p V) :
    Peak V ((F).up x) K ((F).up g) ((F).up y) :=
  Packed.peak h.packed (Stretch.shift_thin p.left _) p

theorem last (h : Virtual p V) : V.n = (F).up x+1 := by
  change V.n = push y (x-y) x+1
  rw [push_right _ (Nat.le_of_lt p.left),h.width]

theorem lowered (h : Virtual p V) :
    Slide p.down h.peak.down y (x-y) (x+1) :=
  Packed.down h.packed p h.peak (fun e t a => h.gap e t a) (fun l t => h.row l t)

theorem old_end (_h : Virtual p V) : x < (F).up x := by
  change x < push y (x-y) x
  rw [push_right _ (Nat.le_of_lt p.left)]
  have := p.left; omega

theorem first (_h : Virtual p V) : (F).up y = x :=
  (push_base y _).trans (Nat.add_sub_of_le (Nat.le_of_lt p.left))

theorem length (h : Virtual p V) : (F).up x-(F).up y = x-y := by
  rw [h.first]
  change push y (x-y) x-x = _
  rw [push_right _ (Nat.le_of_lt p.left)]; omega

theorem border_eq (h : Virtual p V) (n : Nat) :
    border ((F).up x) ((F).up y) n = border x y (n+1) := by
  unfold border
  rw [h.length,Nat.succ_mul]
  change push y (x-y) x + _ = _
  rw [push_right _ (Nat.le_of_lt p.left)]; omega

theorem shift (h : Virtual p V) (t : Tiles h.peak.down B ((F).up y) ((F).up x) n) :
    Tiles p.down B y x (n+1) := by
  have hx := h.old_end
  have r := (t.start.restrict (Nat.succ_le_succ (Nat.le_of_lt hx))).trans
    ((h.peak.down_same.restrict hx).trans h.start)
  refine ⟨r,?_⟩
  intro b l
  cases b with
  | zero =>
    exact Packed.same ((Tiles.initial p.down y x).block 0 (Nat.le_refl _)) r.symm
      (by intro j t'; change push y (0*(x-y)) j < _; simpa using t')
  | succ b =>
    have e := t.block b (Nat.le_of_succ_le_succ l)
    have v := Packed.comp h.lowered e (by
      intro j t'
      exact Nat.lt_succ_of_le ((F).mono (Nat.le_of_lt_succ t')))
    have u : (Stretch.shift ((F).up y) (b*((F).up x-(F).up y))).comp (F) =
        Stretch.shift y ((b+1)*(x-y)) := by
      rw [h.length]
      change (Stretch.shift (push y (x-y) y) (b*(x-y))).comp _ = _
      rw [push_base,Stretch.shift_add,Nat.succ_mul,Nat.add_comm (x-y)]
    rwa [u] at v

end Virtual
end Table
end OneY.Normalization
