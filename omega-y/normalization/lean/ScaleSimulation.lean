import ScaleSquare

/-!
Simulation by cutting the target and taking seams until the two
maximal addresses agree. Then the copied arrays are embedded by the
usual aligned column map.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
open OneY.CopyCoordinates
open OneY.Normalization (Matched)
variable {X Y : Table} {y u : ℕ} {f : Nat → Nat}
abbrev Desc := Relation.TransGen Goes

theorem desc_take (l : m < A.n) : Desc (A.take m) A := by
  generalize w : A.n = n at l
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    have d : Goes (A.take n) A := goes_take w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
    · exact .single d
    · have e := ih (A:=A.take n) (by rw [take_n,w,Nat.min_eq_left (by omega)]) t
      rw [take_take _ (Nat.le_of_lt t)] at e
      exact .tail e d

theorem desc_prefix (d : Desc B A) (l : m ≤ B.n) : Desc (B.take m) A := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [take_long (Nat.le_of_eq e.symm)]; exact d
  · exact Relation.TransGen.trans (desc_take e) d

theorem Peak.desc (p : Peak A x h y) (w : A.n = x+1) : Desc p.down A := by
  obtain ⟨B,t,e,C,a,h⟩ := p.move w 1
  have l : x+1 ≤ B.n := by rw [e]; unfold border; rw [Nat.one_mul]; have := p.left; omega
  have b : B.take (x+1) = p.down := take_eq
    ((h.restrict (by omega : x+1 ≤ border x y 1)).trans a.start) l rfl
  rw [← b]
  exact desc_prefix (.single t) l

theorem Injects.block_step (h0 : Injects A B f) (w : A.n = x+1) (r : B.n = u+1)
    (last : f x = u) (p : Peak A x h y) (p' : Peak B u (h.map f) (f y))
    (t : Tiles p.down X y x n) (wide : border x y n ≤ X.n) :
    ∃ Z, Goes Z B ∧ Into (X.take (border x y n)) Z := by
  let C : Context := ⟨y,x,p.left⟩
  let D : Context := ⟨f y,u,p'.left⟩
  have ma : Matched C D f := by
    refine ⟨rfl,last,?_⟩
    intro i j e a
    exact h0.inc e (Nat.lt_of_le_of_lt a (by change x < A.n; omega))
  obtain ⟨Y,b,l⟩ := p'.build n
  have sy : border u (f y) n ≤ Y.n := by omega
  have carries := bands ma (h0.both_down p p' last).maps t b
  refine ⟨Y.take (D.width n),.copy r p' b sy,Matched.image C D f,?_,?_,?_⟩
  · intro i e
    rw [take_n,Nat.min_eq_left wide] at e
    rw [take_n,Nat.min_eq_left (show D.width n ≤ Y.n from sy)]
    exact ma.bound e
  · exact fun e _ => ma.strict e
  · intro k i j _ a
    obtain ⟨lj,pj⟩ := take_bit.mp a
    exact take_bit.mpr ⟨ma.bound lj,carries (Nat.lt_succ_of_lt lj) pj⟩

theorem Injects.cut (h : Injects A B f) (l : i ≤ A.n) (r : m ≤ B.n)
    (e : ∀ j, j < i → f j < m) : Injects (A.take i) (B.take m) f := by
  apply h.relabel
  · rw [take_n,Nat.min_eq_left l]; exact take_same _ _
  · rw [take_n,Nat.min_eq_left r]; exact take_same _ _
  · rw [take_n,Nat.min_eq_left l]; exact l
  · rw [take_n,take_n,Nat.min_eq_left l,Nat.min_eq_left r]; exact fun h => e _ h

theorem step_width (h : Goes X A) : ∃ x, A.n = x+1 := by
  cases h with
  | pop w | copy w => exact ⟨_,w⟩

theorem simulate (acc : Acc Desc B) (e : Into A B) (step : Goes X A) :
    ∃ Y, Desc Y B ∧ Into X Y := by
  induction acc with
  | intro B _ ih =>
    obtain ⟨x,w⟩ := step_width step
    obtain ⟨f,h⟩ := e
    have hx : x < A.n := by omega
    have l := h.bound hx
    by_cases last : B.n = f x+1
    · cases step with
      | @pop _ x' ws b =>
        have eq : x' = x := by omega
        subst x'
        refine ⟨_,.single (goes_take last),f,h.cut (by omega) (by omega) ?_⟩
        exact fun j hj => h.inc hj hx
      | @copy _ C x' g y n ws p t wide =>
        have eq : x' = x := by omega
        subst x'
        rcases split_last B (f x) with b|⟨L,v,u⟩
        · exact False.elim (b (h.apply p.bit))
        by_cases align : g.map f = L ∧ f y = v
        · obtain ⟨rfl,rfl⟩ := align
          obtain ⟨Z,a,z⟩ := h.block_step w last rfl p u t wide
          exact ⟨Z,.single a,z⟩
        · have d := u.desc last
          obtain ⟨Z,a,z⟩ := ih _ d ⟨f,h.lower p u w rfl align⟩
          exact ⟨Z,Relation.TransGen.trans a d,z⟩
    · have d := desc_take (A:=B) (m:=f x+1) (by omega)
      have e' : Into A (B.take (f x+1)) := by
        refine ⟨f,?_⟩
        apply h.relabel (Same.refl _ _) _ (Nat.le_refl _)
        · rw [take_n,Nat.min_eq_left (by omega)]
          exact fun l => Nat.lt_succ_of_le (h.mono (by omega) hx)
        · rw [take_n,Nat.min_eq_left (by omega)]
          exact take_same _ _
      obtain ⟨Y,g,z⟩ := ih _ d e'
      exact ⟨Y,Relation.TransGen.trans g d,z⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.simulate
