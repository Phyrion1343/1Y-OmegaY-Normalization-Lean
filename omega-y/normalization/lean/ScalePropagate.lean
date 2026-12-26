import ScaleWeakening

/-!
Transport the exact or earliest proxy of a projected peak, even if the prior background inserts rows before its last root.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
variable {p : Peak A x K y}
local notation "ν" => push (f a) d

theorem Proxy.after (t : Proxy p X (μ) L)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1))
    (lin : Linear f a) (ax : a < x) (h : Slide B Y (f a) d (f x))
    (pair : PairRows B Y f a d K y L (μ y)) :
    Proxy (b.peak ax p) Y (ν) (L.map f) := by
  have w := c.injects.apply t.hit
  rw [commute_up lin b.mono d x,commute_up lin b.mono d y] at w
  refine ⟨w,?_⟩
  intro k i l v
  have u := b.packed.restrict (p.bound : x+1 ≤ A.n)
  have vb := ((b.peak ax p).right_iff l).mp v
  rcases u.after_peak p (b.peak ax p) (lin.thin ax) l v with ⟨j,q,g,s,z⟩|e
  · have r : j < x := lt s
    have yj := b.mono.le_iff_le.mp (l.trans q)
    have v' := Foot.stem vb.1 (b.injects.apply ((p.right_iff yj).mp s).1) q z
    have bit := h.carries.foot h.strict (b.mono r) v'
    obtain ⟨cc,mm⟩ := t.right yj s
    have j' := c.injects.apply cc
    rw [commute_up lin b.mono d j,commute_up lin b.mono d x,commute_map lin b.mono] at j'
    have col := (Addr.strict h.strict).monotone z
    refine ⟨bit.depart j' col,col.trans_lt ?_⟩
    have k' := Addr.strict b.mono mm
    rwa [commute_map lin b.mono] at k'
  have a' := loc vb.1
  have r := (pair.left u p a' e lin).2
  have k' := h.loc_map (lt vb.1) a'
  rw [e.1] at k' ⊢
  exact ⟨Table.lower w k' r.le,r⟩

def Direct (p : Peak A x K y) (X : Table) (a d : ℕ) :=
  ∃ L, Proxy p X (push a d) L ∧ (L = K.map (push a d) ∨ L = K)

theorem Slice.direct (v : Slice p X D Y a d) (t : Slice.Hit X a d x K y) :
    Direct p X a d := by
  rcases t with t|⟨q,b,_,r⟩
  · exact ⟨_,⟨by rw [v.fx];exact t,fun i h =>
      ⟨by rw [v.fx];exact v.image i h,shiftMono a d ((p.right_iff i).mp h).2⟩⟩,.inl rfl⟩
  refine ⟨K,⟨by rw [v.fx];exact r,?_⟩,.inr rfl⟩
  intro g i l z
  have w := Addr.old_below (d:=d) (valid p.bit) (valid z) q.le (Table.pos p.bit)
    ((p.right_iff l).mp z).2
  rcases Addr.lip_cases (h:=K) (a:=a) with c|⟨_,_,c,_⟩
  · rw [c] at w
    exact ⟨by rw [v.fx];exact v.image l z,w⟩
  rw [c,Addr.deg_tip] at b
  omega

theorem Direct.after (t : Direct p X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (lin : Linear f a)
    (pre : Same Y B (f a+1)) (ax : a < x) (dp : 0 < d)
    (width : A.n = x+1) (orig : Same X A (a+1)) (s : Slide A X a d x)
    (gap : Within X B f a d) (hit : Touch X a (a+d)) :
    B.rho ≤ Y.rho := by
  obtain ⟨k,r,u⟩ := t
  have pair : PairRows B Y f a d K y k (μ y) := by
    rcases u with e|e
    · subst k;exact PairRows.image (valid p.bit) (Table.pos p.bit) dp
    exact .inr ⟨rfl,.inl e⟩
  have l := bound r.hit
  rw [push_right ax.le] at l
  have h := Rebase.transport_slide s b c lin pre gap hit ax (by omega) l.le orig
  exact (r.after b c lin ax h pair).le _ (b.end_eq ax width) h.strict h.carries

theorem Slice.direct_after (v : Slice p X D W a d)
    (t : Slice.Hit X a d x K y)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (lin : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d) (hit : Touch X a (a+d)) :
    B.rho ≤ Y.rho :=
  (v.direct t).after b c lin pre v.cut v.pos v.left v.pre v.slide gap hit

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.direct_after
