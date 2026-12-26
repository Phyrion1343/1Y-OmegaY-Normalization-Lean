import ScalePropagate

/-!
The full lower bound in a changed background. If a proxy is present we use it immediately. Otherwise the cut passes through the whole remaining interval.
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
variable {p : Peak A x K y} {u₀ : Peak X (x+d) L z}
local notation "ν" => push (f a) d

theorem moved_lower (p : Peak B x K y) (u : Peak Y m L z) (e : m = x+d)
    (left : B.n = x+1) (right : Y.n = m+1) (cut : a < x) (pre : Same Y B (a+1))
    (lowered : Slide p.down u.down a d (x+1))
    (pos : z = μ y ∨ (y = a ∧ z = a)) (join : y = a → z = a → u.down L a (a+d))
    : B.rho ≤ Y.rho := by
  subst m
  exact Pattern.lower (p:=p) (u:=u) ⟨left,right,cut,pre,lowered,pos,join⟩

theorem Pattern.lower_after (h : Pattern p u₀ a)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (pair : PairRows B Y f a d K y L z) (hit : Touch X a (a+d)) : B.rho ≤ Y.rho := by
  have v := h.face b c l pre gap pair hit
  have ax := h.cut
  have ap : a+1 ≤ x+d := by omega
  apply moved_lower v.first v.last (l.add ax.le d) (b.end_eq ax h.left)
    (c.end_eq ap h.right) (b.mono ax) pre v.result _ _
  · rcases h.pos with t|⟨t,w⟩
    · exact .inl ((congrArg f t).trans (commute_up l b.mono _ _))
    · exact .inr ⟨congrArg f t,congrArg f w⟩
  intro y' z'
  have z₀ := h.join (b.mono.injective y') (b.mono.injective z')
  rw [← l.add le_rfl]
  exact (c.injects.both_down u₀ v.last rfl).apply z₀

theorem Slice.keep_shield (t : Slice p X D W a d)
    (y' : ¬ Slice.Hit X a d x K y) (s : Shield p X a d B f)
    (q : Same T X (x+d)) : Shield p T a d B f := by
  intro e k u _
  have z := (q t.anchor).mp u
  apply s e k z
  intro v
  apply y'
  rcases (p.root_le.trans_eq e).eq_or_lt with eq|l
  · exact .inr ⟨eq,k,z,by rw [e,push_at];exact v⟩
  exact .inl (by rw [e,push_at,map_left (valid p.bit) ((Addr.size_eq (Table.pos p.bit)).trans_le l)]
                 exact v)

theorem Within.same (g : Within X B f a d) (s : Same T X (a+d+1)) :
    Within T B f a d := by
  intro k i h z
  obtain ⟨l,w,m⟩ := g h z
  exact ⟨l,(s (Nat.lt_succ_self _)).mpr w,m⟩

theorem Slice.lower_after (t : Slice p X D W a d) (o : Ordered A) (w : D.n = x+d+1)
    (b : Rebase A B f (a+1)) (c : Rebase X Y f (a+1)) (l : Linear f a)
    (pre : Same Y B (f a+1)) (gap : Within X B f a d)
    (safe : Shield p X a d B f) (hit : Touch X a (a+d)) : B.rho ≤ Y.rho := by
  revert t c pre gap safe hit
  generalize Y = Y'
  revert Y'
  apply X.last_induction (x+d)
  · intro Z z Y t
    obtain ⟨_,_,_,e,_⟩ := t.above.witness
    exact (z e).elim
  intro Z L i u ih Y t c pre gap safe hit
  by_cases v : Hit Z a d x K y
  · exact t.direct_after v b c l pre gap hit
  rcases t.step_or_equal u o w with e|e
  · exact (t.immediate u e).1.lower_after b c l pre gap
      (t.pair u e b.mono pre safe) hit
  have g := t.anchor
  have r := u.down_same.restrict (show a+1 ≤ x+d by omega)
  obtain ⟨T,tt,h⟩ := Rebase.build c.before ((c.packed.restrict c.size).source r) c.linear
    (by rw [u.down_n];omega)
  have j := c.strict (u.desc t.width) tt h
  rw [l.succ le_rfl] at h
  exact (ih T e tt (h.trans pre) (gap.same (u.down_same.restrict g))
    (t.keep_shield v safe u.down_same) (hit.change u.down_same g)).trans j.le

theorem Scene.retained {P : Scene n j} {p : Peak F x K y}
    (h : Slice p T D Y a d) (o : Proper P) (ord : Ordered F) (width : D.n = x+d+1)
    (f : F = P.lhs) (s : T = P.rhs) (v : a = P.a)
    (t : Secured P.S T (a+1) a d) (safe : Protected P.S T (a+1) x a d K y)
    (hit : Touch T a (a+d)) : P.A.rho ≤ P.B.rho := by
  subst F;subst T;subst a
  apply P.compare
  intro Q f w
  have u := w.window
  exact h.lower_after ord width u.left u.right u.lin u.same
    (u.refs (o.secure t)) (u.shield (fun e k l r =>
      o.safe (valid p.bit) (pos p.bit) (safe e k l r))) hit

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.lower_after
#print axioms OmegaY.Normalization.Scale.Table.Scene.retained
