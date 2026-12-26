import ScaleParallel

/-!
A comparison may weaken the maximum at an isolated column provided all lower demands on its right stay below the chosen address.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B V U T X F D S Y W : Table} {x y z u r i j k q c d e a m t n b : ℕ}
  {f g : ℕ → ℕ} {K L J D₀ M N H h : Addr}
local notation "α" => push y (x-y)
local notation "β" => push (f y) (f x-f y)
structure Proxy (p : Peak A z K u) (B : Table) (f : ℕ → ℕ) (s : Addr) : Prop where
  hit : B s (f u) (f z)
  right : ∀ {k i}, u ≤ i → p.down k i z → B (k.map f) (f i) (f z) ∧ k.map f < s

namespace Proxy
variable {p : Peak A z K u}

theorem direct (p : Peak A z K u) (a : MapsAt A B f z) (h : StrictMono f) :
    Proxy p B f (K.map f) := by
  refine ⟨a p.bit,?_⟩
  intro k i l b
  obtain ⟨b,r⟩ := (p.right_iff l).mp b
  exact ⟨a b,Addr.strict h r⟩

theorem lower (t : Proxy p B f J) (p' : Peak B (f z) J (f u))
    (l : StrictMono f) (a : MapsAt A B f u) : MapsAt p.down p'.down f z := by
  intro k i b
  rcases lt_or_ge i u with e|e
  · exact (p'.left_iff (l e)).mpr (a ((p.left_iff e).mp b))
  exact (p'.right_iff (l.monotone e)).mpr (t.right e b)

theorem same (t : Proxy p B f J) (a : Same V A (z+1)) (b : Same U B (f z+1)) :
    Proxy (p.transport (a (Nat.lt_succ_self _)).symm) U f J := by
  let p' : Peak V z K u := p.transport (a (Nat.lt_succ_self _)).symm
  refine ⟨(b (Nat.lt_succ_self _)).mpr t.hit,?_⟩
  intro k i l v
  obtain ⟨e,n⟩ := (p'.right_iff l).mp v
  obtain ⟨w,h⟩ := t.right l ((p.right_iff l).mpr ⟨(a (Nat.lt_succ_self _)).mp e,n⟩)
  exact ⟨(b (Nat.lt_succ_self _)).mpr w,h⟩

theorem change (t : Proxy p B f J) (a : ∀ i, i ≤ z → g i = f i) :
    Proxy p B g J := by
  refine ⟨by rw [a _ le_rfl,a _ p.left.le];exact t.hit,?_⟩
  intro k i l v
  rw [a _ le_rfl,a _ (lt v).le,addr_eq v (f:=g) (s:=f) (fun i y => a i y.le)]
  exact t.right l v

theorem copy (t : Proxy p B f J) (b : Parallel f g x y)
    {P : Peak A x L y} (v : Virtual P V)
    (m : Slide B U (f y) (f x-f y) (f x+1))
    (dep : ∀ i, Touch A i z → MapsAt V U g (α i))
    (l : z ≤ x) (yz : y < z) (iso : Isolated A z u K) :
    Proxy ((v.packed.restrict (Nat.succ_le_succ l)).peak (Single.push yz _) p)
      U g (J.map (β)) := by
  have zv := Nat.lt_succ_of_le l
  have zu := Nat.lt_succ_of_le (b.src.monotone l)
  let p' := (v.packed.restrict (Nat.succ_le_succ l)).peak (Single.push yz _) p
  refine ⟨by rw [b.up,b.up];exact m.carry zu t.hit,?_⟩
  intro k i u' e
  obtain ⟨a,n⟩ := (p'.right_iff u').mp e
  obtain ⟨r,rz,o⟩ := Span.push_range yz (lt a)
  obtain ⟨ad,k',w,l'⟩ := v.packed.back zv rz o a
  have ru := (pushMono y (x-y)).le_iff_le.mp (u'.trans o.cap)
  obtain ⟨h,c,rnd,lo⟩ := (v.packed.round (Nat.lt_succ_of_lt (rz.trans_le l))).iff_le
    v.packed.strict ad.arrive (valid w) l'
  have wh := Table.lower w c lo
  have q : h < K := by
    refine (p.high wh).1.lt_of_ne ?_
    rintro rfl
    exact n.ne ((iso.clear l v p).at_col v.packed (Nat.lt_succ_of_lt (rz.trans_le l))
      c.root ad.arrive rnd)
  obtain ⟨image,hi⟩ := t.right ru ((p.right_iff ru).mpr ⟨wh,q⟩)
  refine ⟨b.bit m l (dep r (touch wh)) ad rnd.cap image,?_⟩
  have mh := (Addr.strict b.dst).monotone rnd.cap
  rw [b.row] at mh
  exact mh.trans_lt (shiftMono _ _ hi)

end Proxy

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Proxy.copy
