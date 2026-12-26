import ScalePrevEdges

/-!
High references at later endpoints survive both kinds of terminal correction.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

namespace Division
variable (v' : Division A B a H x)
include v'
theorem sends_tall (o : Ordered A) (l : a < i) (u : t ≤ x) (h : TallAt A i K t)
    (vK : K.Valid) : TallAt B (i+1) (K.map (μ)) (t+1) := by
  obtain ⟨b,k,v,z,g',f⟩ := h.direct o
  have t' := (v'.route' o (l.trans v.path.lt).le u).mpr z
  rcases v'.preserve_bit l (z.le.trans u) g' with e|⟨e,s,w,_⟩
  · exact ⟨_,_,e,shiftMono _ _ f,t'⟩
  exact ⟨_,_,w,(round_start (Table.valid g') (pos g') e s (Nat.zero_lt_succ 0)).least vK f,t'⟩

theorem sees_tall (o : Ordered A) (l : a ≤ i) (u : t ≤ x)
    (h : TallAt B (i+1) (K.map (μ)) (t+1)) : TallAt A i K t := by
  obtain ⟨b,k,c,z,b',f⟩ := h.direct v'.valid
  have v := c.path.lt
  have w := z.le
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨_,m,d⟩ := v'.old_cover l (by omega) b'
  exact ⟨_,_,m,(shiftMono a 1).lt_iff_lt.mp (f.trans_le d),
    (v'.route' o (by omega) u).mp z⟩

theorem prev_end (o : Ordered A) (l : a < i) (u : i ≤ x) (vK : k.Valid) (e : EndAt B (i+1) (k.map (μ)) (t+1)) :
    EndAt A i k t := by
  have w := v'.closed (Nat.lt_succ_of_lt l) (Nat.succ_le_succ u) e.1.path
  have m := e.1.path.lt
  refine ⟨v'.sees_tall o (Nat.le_of_lt l) (by omega) e.1,?_⟩
  rintro ⟨j,v,t'⟩
  have x' : j ≤ x := by
    by_contra g'
    exact v'.high.skip o l u (o.interval t'.path (by omega) (by omega))
  exact e.2 ⟨_,Nat.succ_le_succ v,v'.sends_tall o l x' t' vK⟩

theorem between_bit (l : a ≤ d) (y : d < i) (u : t ≤ x) (b : B k (d+1) (t+1))
    (c : A K i t) (z : k ≤ K.map (μ)) : B k (i+1) (t+1) := by
  suffices ∃ g, B g (i+1) (t+1) ∧ k ≤ g by
    obtain ⟨g,v,h⟩ := this
    have t' := (Table.branch v (Nat.succ_lt_succ y) h).mp b
    exact Table.lower v (dest t') h
  rcases v'.preserve_bit (l.trans_lt y) u c with g|⟨_,_,g,_,p⟩
  · exact ⟨_,g,z⟩
  exact ⟨_,g,(p.high b).1⟩

theorem faces (o : Ordered A) (l : a ≤ d) (j : d < i) (u : i ≤ x)
    (v : Faces A d i) : Faces B (d+1) (i+1) := by
  intro k t w b e
  have y := w.lt
  have g' := v'.closed (by omega) (Nat.succ_le_succ u) w
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨_,c,q⟩ := v'.old_cover l (by omega) b
  have t' := (v'.route o (by omega) (by omega)).mp w
  obtain ⟨z,m⟩ := v t' c (fun b' => e (v'.between_bit l j (by omega) b b' q))
  refine ⟨v'.ends o (by omega) (by omega) (by omega) z,?_⟩
  intro L p h
  obtain ⟨_,_,f⟩ := t'.peak
  obtain ⟨_,_,p',w⟩ := v'.give_top (by omega) (by omega) f
  have z' := (h.unique p').2
  have := m f
  rcases w with ⟨w,_⟩|⟨_,_,_⟩
  · unfold push at w;split at w <;> omega
  omega

end Division

end Table

end OmegaY.Normalization.Scale
