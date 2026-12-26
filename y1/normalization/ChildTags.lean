import Assembly

/-! # The optional final child preserves fixed marks -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

variable {w : Gate A} {plan : Plan w}

namespace Assembly
variable (h : Assembly plan S F B c)
include h

theorem base : c < w.x := Nat.lt_of_le_of_lt h.before w.cut

theorem split_edge (v : Division A S c H g t) :
    Child B c F.n ∧ Edge B c F.n H g := by
  have y := h.paste.ins.child.mpr v.clone
  have z := h.paste.ins.edge.mpr v.self_edge
  have l := le v.link
  rw [push_left _ (Nat.lt_succ_self _),push_base,h.paste.len] at y
  rw [push_left _ (Nat.lt_succ_self _),push_base,h.paste.len,
    push_left _ (Nat.lt_succ_of_le l)] at z
  exact ⟨y,z⟩

theorem spaced_at (l : w.x+1 < F.n) : c = w.g ∧ Child B c F.n := by
  have e := (h.extra l).1
  rcases h.shape with ⟨g,_⟩|⟨_,_,_,p,_,v,_⟩
  · have := e.1;have := e.2.1;omega
  refine ⟨?_,(h.split_edge v).1⟩
  cases p with
  | low => exact False.elim (Nat.lt_irrefl _ e.1)
  | inherited => rfl
  | direct => have := e.1;have := e.2.1;omega

theorem spacer_off (l : w.x+1 < F.n) (u : i ≤ w.a) : OffPeak B d i (w.x+1) := by
  intro k _ z t
  obtain ⟨b,p⟩ := t
  have c' := h.spacer_child l
  obtain ⟨_,a,g⟩ := (h.spacer l).mp p.bit
  have e : Edge A w.a w.anchor k i := by
    refine ⟨g,?_⟩
    intro K q v
    have f := p.high ((h.spacer l).mpr ⟨Nat.le_refl _,v,v⟩)
    omega
  rcases Nat.eq_or_lt_of_le u with u|u
  · subst i
    obtain ⟨_,_,f,w⟩ := z.1.of_child h.valid c' (.inl rfl)
    have := p.high f;omega
  have lt' : i < w.g := by
    rcases w.anchor_bound g with t'|t'
    · have f := e.high (w.predecessor (.inl rfl) (.inl t'))
      omega
    exact t'.2
  obtain ⟨g',m⟩ := h.spaced_at l
  have i' : i < c := by omega
  have y := z.1.earlier h.valid i' (Nat.le_succ_of_le (Nat.le_of_lt h.base))
  exact z.2 ⟨_,l,y.trans (.inr m.path)⟩

theorem spacer_below (l : w.x+1 < F.n) (u : Edge A w.a w.anchor k d) :
    Top B (w.x+1) k d := by
  refine ⟨w.a,(h.spacer l).mpr ⟨Nat.le_refl _,u.bit,u.bit⟩,?_⟩
  intro K q i v
  have z := (h.spacer l).mp v
  have := u.high z.2.2;omega

theorem spacer_mark (l : w.x+1 < F.n) (u : i ≤ w.a) (v : Touch B i (w.x+1))
    (f : Mark A d i J r) : TailSafe B d i J r (w.x+1) := by
  have a := w.start_anchor
  have w' := w.cut
  have e : Touch A i w.anchor := by
    rcases Nat.eq_or_lt_of_le u with t|t
    · subst i;exact w.pressing plan.active
    exact ((h.valid.interval v t (by omega)).change h.pre.symm w.cut).trans (w.pressing plan.active)
  have y := (w.final plan.active).live w.valid
  refine ⟨⟨fun _ b => False.elim (h.spacer_leaf l b),?_,?_⟩,h.spacer_off l u⟩
  · intro k q b n
    obtain ⟨_,z,m⟩ := (h.spacer l).mp b
    exact False.elim (n ((h.spacer l).mpr ⟨u,f.face.direct e y z,m⟩))
  intro k j b g t
  have b' := (h.pre (by omega : i < w.x)).mp b
  obtain ⟨j',q,m⟩ := (h.spacer l).mp t.bit
  by_cases v' : A k i w.a w.anchor
  · have u' := f.stuck w.valid g q e (fun z => by
      have := t.high ((h.spacer l).mpr ⟨j',z,v'⟩)
      have := f.parent.path.lt;omega)
    have s := f.old b' g e u'
    constructor
    · intro z
      exact False.elim ((s.1 (fun u => z (u.change h.pre (by omega)))).1.leaf (.inr e) y)
    intro z
    rcases Nat.eq_or_lt_of_le j' with j'|j'
    · subst j
      obtain ⟨_,_,b,v⟩ := z.of_child h.valid (h.spacer_child l) (.inl rfl)
      have := t.high b;omega
    have w' := (z.earlier h.valid j' (by omega)).change_prefix h.pre.symm w.cut
    exact False.elim ((s.2 (w'.trans (.inr (w.pressing plan.active)))).1 y)
  have u' := f.stuck w.valid u m e v'
  have s := f.old b' u e u'
  exact ⟨fun z => False.elim ((s.1 (fun b => z (b.change h.pre (by omega)))).1.leaf (.inr e) y),
    fun _ => ⟨h.spacer_leaf l,h.spacer_below l u'⟩⟩
end Assembly

end OneY.Normalization.Table
