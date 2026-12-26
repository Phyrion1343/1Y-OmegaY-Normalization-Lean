import ScaleEmbedding

/-!
Transport through a grouped map. For a new position one needs
its link to the group end and one old bound. Moving both suffices,
whether or not the target has extra intervening groups.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
theorem Carries.restrict (v : Carries A B f n) (p : m ≤ n) : Carries A B f m :=
  fun ⦃_ _ _⦄ l => v (l.trans_le p)

theorem Carries.loc (v : Carries A B f n) (d : StrictMono f) (l : i < n)
    (w : Loc A i h) : Loc B (f i) (h.map f) := by
  refine ⟨(Addr.map_valid d).mpr w.valid,?_⟩
  rcases w.atCol with e|⟨P,k,rfl,b⟩
  · rw [Addr.q_map w.pos]
    exact .inl (v l e)
  refine .inr ⟨P.map f,k,rfl,?_⟩
  rcases b with rfl|b
  · exact .inl rfl
  rw [Addr.q_map (pos b)]
  exact .inr (v l b)

theorem Carries.foot (v : Carries A B f n) (d : StrictMono f) (l : j < n)
    (w : Foot A h i j) : Foot B (h.map f) (f i) (f j) := by
  rcases w with ⟨rfl,s⟩|s
  · exact .self (v.loc d l s)
  exact .inr (v l s)

theorem Carries.change (u : Carries A B f n) (e : ∀ k, k < n → f k = s k) :
    Carries A B s n := by
  intro h i j l g
  rw [← e i ((lt g).trans l),← e j l,← addr_eq g (f:=f) (s:=s) (fun k r => e k (r.trans l))]
  exact u l g

theorem Carries.comp (u : Carries A B f n) (v : Carries B C s m)
    (e : ∀ i, i < n → f i < m) : Carries A C (s ∘ f) n := by
  intro h i j l g
  rw [← Addr.map_map]
  exact v (e _ l) (u l g)

theorem Carries.through (t : Same X A n) (p : Carries A B f n) (q : Same Y B m)
    (b : ∀ i, i < n → f i < m) : Carries X Y f n :=
  fun ⦃_ _ _⦄ l v => (q (b _ l)).mpr (p l ((t l).mp v))

theorem Span.carries (p : Span A B f n) : Carries A B f n :=
  fun ⦃_ _ _⦄ l => p.carry l

theorem Span.square (p : A.Span X f n) (m : StrictMono s)
    (l : j < n) (y : i < j) (o : Group f i t) (e : X g t (f j))
    (init : Carries X Y s (f j))
    (direct : ∀ {h k}, A h k j → Y ((h.map f).map s) (s (f k)) (s (f j))) :
    Y (g.map s) (s t) (s (f j)) := by
  obtain ⟨z,h,u,w⟩ := p.back l y o e
  exact (init.foot m (p.strict y) z).depart (direct u) ((Addr.strict m).monotone w)

theorem Slide.propagate (p : A.Slide X a d (x+1)) (m : StrictMono s)
    (init : Carries X Y s (a+d+1))
    (direct : Carries A Y (s ∘ OneY.Normalization.push a d) (x+1)) :
    Carries X Y s (x+d+1) := by
  intro g i j l e
  induction j using Nat.strongRecOn generalizing i g with
  | ind j ih =>
    rcases lt_or_ge j (a+d+1) with z|z
    · exact init z e
    let b := j-d
    have r : a < b := by unfold b; omega
    have c : b < x+1 := by unfold b; omega
    have eq : OneY.Normalization.push a d b = j := by rw [push_right r.le]; unfold b; omega
    obtain ⟨t,y,o⟩ := Span.push_range (d:=d) r ((lt e).trans_eq eq.symm)
    have pre : Carries X Y s (OneY.Normalization.push a d b) := by
      rw [eq]
      exact fun ⦃_ _ _⦄ v w => ih _ v (v.trans l) w
    rw [← eq] at e ⊢
    exact p.square m c y o e pre fun q => by rw [Addr.map_map]; exact direct c q

section
open OneY.CopyCoordinates
open OneY.Normalization (Matched push)
variable {L R : Context}

theorem bands (h : Matched L R f) (e : Carries A B f (L.x+1))
    (p : Tiles A X L.y L.x n) (q : Tiles B Y R.y R.x n) :
    Carries X Y (Matched.image L R f) (L.width n+1) := by
  have m : StrictMono (Matched.image L R f) := fun _ _ w => h.strict w
  induction n with
  | zero =>
    have s := Carries.through p.start e q.start (fun _ l => Nat.lt_succ_of_le
      (h.le_last (Nat.le_of_lt_succ l)))
    have w : L.width 0 = L.x := by simp [Context.width]
    rw [w]
    exact s.change (fun _ l => (h.original (Nat.le_of_lt_succ l)).symm)
  | succ n ih =>
    have b := ih (p.lower _ (Nat.le_succ n)) (q.lower _ (Nat.le_succ n))
    change Carries X Y _ (border L.x L.y n+1) at b
    rw [border_succ L.root_lt_last] at b
    apply (p.block _ le_rfl).propagate m b
    exact (e.comp (q.block _ le_rfl).carries
      (fun _ l => Nat.lt_succ_of_le (h.le_last (Nat.le_of_lt_succ l)))).change
        (fun _ l => (h.located (Nat.le_of_lt_succ l) (n+1)).symm)
end

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.bands
