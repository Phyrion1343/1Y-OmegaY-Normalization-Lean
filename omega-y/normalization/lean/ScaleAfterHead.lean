import ScaleRedirect

/-!
A threshold selecting a child after the projection detects the original mismatch. Positive self-degrees are excluded.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
theorem Admissible.reaches_lip (s : Admissible a K) (v : Loc A a K) (g : Loc A a H)
    (t : H ≤ K) : H.lip a ≤ K := by
  rcases Addr.lip_cases (h:=H) (a:=a) with e|⟨P,b,rfl,e⟩
  · rwa [e]
  rw [e]
  have w := g.valid
  have y : (P.tip a 0).Valid :=
    ⟨w.1,w.2.1,Addr.permits_down w.2.2 (Nat.zero_le _)⟩
  have f : P.tip a 0 < K := by
    refine lt_of_lt_of_le ?_ t
    exact lt_of_le_of_ne (Addr.tip_mono _ _ (Nat.zero_le _)) (by simp)
  exact le_of_not_gt fun u =>
    (s.after_zero v.valid v.pos v.root y (Nat.le_succ _) f).not_ge
      (Addr.lt_tip v.valid v.size u 0).le

theorem Gate.test_if_lower (w : Gate A) (b : h.allowed A w.a)
    (z : h.cut A w.a k) (m : k ≤ w.H.lip w.a)
    (e : k = w.H → Static A w.a w.H) :
    h.test A w.a w.m := by
  cases h with
  | base => trivial
  | row K =>
    apply (w.back (Nat.le_refl _)).mp
    apply w.predecessor b.1
    by_contra! l
    have t := Admissible.reaches_lip b.2 b.1 w.row l
    rcases z with z|⟨rfl,z⟩
    · exact z.not_ge (m.trans t)
    have f := m.antisymm t
    have y : K.deg = 0 := by
      by_contra g
      exact z (fun u => (g u).elim)
    have q : K = w.H := f.trans (lip_zero w.row (f ▸ (show Loc A w.a K from b.1).pos)
      (by rw [← f];exact y))
    exact z (q.symm ▸ e q)

theorem Plan.test_on_plain (p : Plan w) (v : p.Plain p.cutAt) (l : p.cutAt ≤ t)
    (b : h.allowed A w.a) (f : Strong A w.a h t) : h.test A w.a w.m := by
  obtain ⟨k,e,c⟩ := f
  apply w.test_if_lower b c
  · exact le_of_not_gt (fun m => v.1 ⟨t,l,TallAt.here e m⟩)
  rintro rfl d r
  exact v.2.1 ⟨d,r.above,_,l,r.trans (.inr (touch e)),e⟩

theorem Plan.Pick.cap_here (u : plan.Pick w.a K) :
    K ≤ w.H.lip w.a := by
  generalize e : w.a = c at u
  cases u with
  | low h _ => exact (Plan.Extra.low _ h).smaller.le.trans (Addr.lip_le _ _)
  | inherited _ _ => exact Addr.lip_le _ _
  | direct => exact le_rfl

theorem Gate.strong_anchor (w : Gate A) (p : Plan w) (v : Strong A w.a h w.anchor)
    (b : h.allowed A w.a) :
    SelectedAt A w.a h w.last ∧ h.test A w.a w.m := by
  refine ⟨v.under.along (.inr (w.final p.active)),?_⟩
  obtain ⟨_,e,z⟩ := v
  have := w.anchor_bound e
  exact w.test_if_lower b z (this.le.trans (Addr.lip_le _ _)) (fun l => (this.ne l).elim)

theorem Plan.strong_at_cut (p : Plan w) (l : p.cutAt ≤ t) (v : Strong A w.a h t) :
    SelectedAt A w.a h w.last := by
  have m := v.under.at_child w.valid p.next (p.b_le.trans l)
  exact m.under.along (.inr p.hit)

theorem Ins.head_strong (z : Ins A B (i+1) x) (u : h.allowed B i)
    (b : Strong B i h (i+1+x)) : Strong A i h (i+1) := by
  have y := z.strong_bar (i:=i) (t:=i+1) (h:=h)
  rw [push_at,push_left (Nat.lt_succ_self _),Bar.left_map u (Nat.lt_succ_self _)] at y
  exact y.mp b


theorem Assembly.head_after (a' : Assembly plan S F B c) (f : Zone B p₀ n w.a h t)
    (l : w.x < t) : SelectedAt A w.a h w.last ∧ h.test A w.a w.m := by
  have g := w.cut
  have b := Bar.allowed_of_valid f.valid
  have y := Bar.change_allowed b a'.pre.symm g
  have m := f.under.earlier a'.valid (Nat.lt_succ_of_lt g) l
  have u : Child B w.a (w.x+1) :=
    ⟨m.path,fun z r => a'.stops z (Nat.le_of_lt_succ r.lt) r⟩
  have z := m.at_child a'.valid u (Nat.le_refl _)
  rcases Nat.lt_or_ge (w.x+1) F.n with v|v
  · obtain ⟨_,e,p⟩ := z
    exact w.strong_anchor plan ⟨_,((a'.spacer v).mp e).2.1,
      (h.change_cut a'.pre.symm g).mp p⟩ y
  have len : w.x+1 = F.n := Nat.le_antisymm a'.width.1 v
  have c' : c = w.a := Nat.le_antisymm a'.before
    (Nat.le_of_not_lt (fun g' => a'.free g' (by omega) v u.path))
  subst c
  rw [len,← a'.paste.len] at z
  have p := a'.paste.ins.head_strong b z
  rcases a'.shape with ⟨_,_,d',u'⟩|⟨K,j,sel,l',d',_⟩
  · have p' := (u'.strong_bar (i:=w.a) (h:=h) (t:=w.a+1)).mpr p
    rw [push_at,push_left (Nat.lt_succ_self _),Bar.left_map y (Nat.lt_succ_self _),
      Nat.add_sub_of_le plan.first] at p'
    exact ⟨plan.strong_at_cut (Nat.le_refl _) p',
      plan.test_on_plain d' (Nat.le_refl _) y p'⟩
  have s := (h.change_cut d'.same.symm (Nat.lt_succ_self _)).mp (d'.self_edge.strong p)
  have e := w.test_if_lower y s sel.cap_here (fun e => by rw [← e];exact sel.static)
  obtain ⟨b,k,v',u',m',t'⟩ := d'.high.1.direct w.valid
  have y' : SelectedAt A w.a h j :=
    ⟨_,⟨_,m',Bar.cut_mono s t'.le⟩,u'⟩
  exact ⟨y'.earlier w.valid (Nat.lt_trans w.cut w.current) (sel.within l' d'),e⟩

end Table

end OmegaY.Normalization.Scale
