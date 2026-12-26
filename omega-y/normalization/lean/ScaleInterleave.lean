import ScaleName

/-!
Comparison across two columns. If one path is missing at the
intermediate column, the reverse lexicographic condition produces
a strictly later witness. Repeating this step decreases the column
index, without an induction on physical heights.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row}
  {u v w : F.Node} {h g P : Addr} {d k : ℕ}
def Ranked (F : Frame) (j : Fin F.width) : Prop :=
  ∀ {a b h g}, Event F j a h → Event F j b g → a < b → h < g

def Aligned (F : Frame) (x j : Fin F.width) (a : Row) : Prop :=
  ∀ {i b}, i < x → b ≤ a → (Path F b i j ↔ Path F b i x)

theorem Disciplined.alternative (s : Disciplined F)
    (l : x < j) (t : r < x) (e : Path F a r j) (m : ¬ Path F a r x) :
    ∃ i b, r < i ∧ i < x ∧ Path F b i x ∧ ¬ Path F b i j := by
  obtain ⟨i,b,r',x',v,y⟩ := s l t (walk_iff.mpr e) (mt walk_iff.mp m)
  let w : Fin F.width := ⟨i,x'.trans x.isLt⟩
  exact ⟨w,b,r',x',walk_iff.mp v,mt walk_iff.mpr y⟩

theorem middle (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < x → Ranked F i) (l : x < j) (t : r < x)
    (tag : Tag F r b g) (p : Path F b r j) (a0 : a < b)
    (al : Aligned F x j a) : ∃ c h, a < c ∧ Solid F x c h ∧ h ≤ g := by
  induction x using WellFounded.induction (wellFounded_lt (α := Fin F.width)) with
  | h x rec =>
    by_cases q : Path F b r x
    · exact ⟨b,g,a0,⟨r,tag,q⟩,le_rfl⟩
    obtain ⟨i,d,ri,ix,v,y⟩ := s.alternative l t p q
    have ad : a < d := lt_of_not_ge (fun e => y ((al ix e).mpr v))
    have eq : Aligned F i j a := by
      intro u z m k
      exact (al (m.trans ix) k).trans (inherit_path n v m (k.trans ad.le))
    obtain ⟨c,h,ac,⟨w,v',p'⟩,hg⟩ :=
      rec i ix (fun u e => ih u (e.trans ix)) (ix.trans l) ri eq
    rcases le_or_gt c d with cd|dc
    · have h' := (inherit_path n v (p'.lt n.toOrdered) cd).mpr p'
      exact ⟨c,h,ac,⟨w,v',h'⟩,hg⟩
    obtain ⟨u,f⟩ := event_exists n (v.ready n).1
    have lt := ih i ix f (.inr ⟨w,v',p'⟩) dc
    exact ⟨d,u,ad,f.travel v,lt.le.trans hg⟩

theorem solids (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < j → Ranked F i)
    (v : Solid F j a h) (y : Solid F j b g) (l : a < b) : h < g := by
  obtain ⟨x,t,p⟩ := v
  obtain ⟨r,u,f⟩ := y
  have xj := p.lt n.toOrdered
  have rj := f.lt n.toOrdered
  rcases lt_trichotomy x r with z|rfl|z
  · exact ih r rj (.inr ⟨x,t,(inherit_path n f z l.le).mp p⟩) (.inl u) l
  · exact ih x xj (.inl t) (.inl u) l
  obtain ⟨c,w,k,b',e⟩ := middle n s (fun i m => ih i (m.trans xj))
    xj z u f l (fun {_ _} h => inherit_path n p h)
  exact (ih x xj (.inl t) (.inr b') k).trans_le e

theorem solids_le (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < j → Ranked F i)
    (v : Solid F j a h) (y : Solid F j b g) (l : a ≤ b) : h ≤ g := by
  rcases l.eq_or_lt with rfl|lt
  · exact (Event.unique (.inr v) n (.inr y)).le
  exact (solids n s ih v y lt).le


theorem Roof.unique (p : Roof F u h) (n : F.Normal) (q : Roof F u g) : h = g := by
  rcases p with ⟨no,rfl⟩|⟨v,o,h⟩ <;> rcases q with ⟨no',rfl⟩|⟨w,o',g⟩
  · rfl
  · simp [no] at o'
  · simp [no'] at o
  have vw := Option.some.inj (o.symm.trans o')
  subst w
  exact Event.unique (.inr h) n (.inr g)

theorem solid_tag (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < j → Ranked F i)
    (v : Solid F j a h) (t : Tag F j b g) (l : a < b) : h < g := by
  obtain ⟨u,P,d,rfl,rfl,_,_,p,e⟩ := t.opened
  refine Addr.lt_tip (Event.valid (.inr v) n) (v.size n) ?_ d
  rcases p with ⟨_,rfl⟩|⟨w,q,m⟩
  · exact Addr.lt_sky (Event.pos (.inr v))
  exact solids n s ih v m (l.trans (e w q))

theorem tag_solid (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < j → Ranked F i)
    (v : Tag F j a h) (t : Solid F j b g) (l : a < b) : h < g := by
  obtain ⟨u,P,d,rfl,rfl,e,_,p,_⟩ := v.opened
  have m : F.height u < b := (Row.lt_bump _ _).trans (e.symm.trans_lt l)
  have k : ∃ w, F.upper u = some w ∧ F.height w ≤ b := by
    by_contra! f
    obtain ⟨w,c,_,z⟩ := t.occurs n
    exact m.not_ge (z.symm.trans_le (column_le n c (fun v q => z.trans_lt (f v q))))
  obtain ⟨w,r,y⟩ := k
  rcases p with ⟨f,_⟩|⟨z,o,m⟩
  · simp [f] at r
  have eq := Option.some.inj (r.symm.trans o)
  subst z
  exact (Addr.tip_lt _ _ _).trans_le (solids_le n s ih m t y)

theorem tag_tag (n : F.Normal) (s : Disciplined F)
    (ih : ∀ i, i < j → Ranked F i)
    (v : Tag F j a h) (t : Tag F j b g) (l : a < b) : h < g := by
  obtain ⟨u,P,d,rfl,eq,e,r,p,f⟩ := v.opened
  obtain ⟨w,Q,m,c,g',e',r',p',f'⟩ := t.opened
  by_cases z : ∀ y, F.upper u = some y → b ≤ F.height y
  · have eq' := (Below.mk r (((Row.lt_bump _ _).trans_eq e.symm).trans l) z).unique
      (slot_below r' e' f') n.toOrdered c
    subst w
    rw [eq,g',p.unique n p']
    exact Addr.tip_right _ _ ((Row.bump_strictMono_exponent _).lt_iff_lt.mp
      ((e.symm.trans_lt l).trans_eq e'))
  push Not at z
  obtain ⟨y,b',a'⟩ := z
  rcases p with ⟨no,_⟩|⟨z,o,m'⟩
  · simp [no] at b'
  have k := Option.some.inj (b'.symm.trans o)
  subst z
  rw [eq]
  exact (Addr.tip_lt _ _ _).trans (solid_tag n s ih m' t a')

theorem ranked (n : F.Normal) (s : Disciplined F) (j : Fin F.width) : Ranked F j := by
  induction j using WellFounded.induction (wellFounded_lt (α := Fin F.width)) with
  | h j ih =>
    rintro a b h g (v|v) (t|t) l
    · exact tag_tag n s ih v t l
    · exact tag_solid n s ih v t l
    · exact solid_tag n s ih v t l
    exact solids n s ih v t l

theorem Event.lt (s : Event F j a h) (n : F.Normal) (o : Disciplined F)
    (t : Event F j b g) : a < b ↔ h < g := by
  refine ⟨ranked n o j s t,fun l => lt_of_not_ge (fun e => ?_)⟩
  rcases e.eq_or_lt with rfl|k
  · exact l.ne (s.unique n t)
  exact l.asymm (ranked n o j t s k)

theorem Event.le (s : Event F j a h) (n : F.Normal) (o : Disciplined F)
    (t : Event F j b g) : a ≤ b ↔ h ≤ g := le_iff_le_iff_lt_iff_lt.mpr (t.lt n o s)

theorem Event.eq (s : Event F j a h) (n : F.Normal) (o : Disciplined F)
    (t : Event F j b h) : a = b :=
  le_antisymm ((s.le n o t).mpr le_rfl) ((t.le n o s).mpr le_rfl)

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.ranked
#print axioms OmegaY.Normalization.Scale.Event.le
