import ScaleNeighbor

/-!
The optional last child, including the endpoint of the marked interval.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {w : Gate A} {plan : Plan w}

namespace Assembly
variable (h : Assembly plan S F B c)
include h

theorem base : c < w.x := Nat.lt_of_le_of_lt h.before w.cut

theorem split_edge (v : Division A S c H t) :
    Child B c F.n ∧ Edge B c F.n H := by
  have y := h.paste.ins.child.mpr v.clone
  have z := h.paste.ins.edge.mpr v.self_edge
  have l := size v.link
  rw [push_left (Nat.lt_succ_self _),push_at,h.paste.len] at y
  rw [push_left (Nat.lt_succ_self _),push_at,h.paste.len,
    map_left (Table.valid v.link) l] at z
  exact ⟨y,z⟩

theorem spaced_at (l : w.x+1 < F.n) : c = w.H.q ∧ Child B c F.n ∧ w.H.deg = 0 := by
  have e := (h.extra l).1
  rcases h.shape with ⟨g,_⟩|⟨_,_,p,_,v,_⟩
  · exact (e.earlier.ne g).elim
  have z := e.inherited p
  exact ⟨z.1,(h.split_edge v).1,z.2.2.1.1⟩

theorem spacer_off (l : w.x+1 < F.n) (_u : i ≤ w.a) : OffPeak B d i (w.x+1) := by
  intro P _ z t
  obtain ⟨b,p⟩ := t
  obtain ⟨_,a,g⟩ := (h.spacer l).mp p.bit
  have e : Edge A w.a w.anchor (P.tip i 0) :=
    ⟨g,fun ⦃_⦄ v => (p.high ((h.spacer l).mpr ⟨Nat.le_refl _,v,v⟩)).1⟩
  obtain ⟨g',m,q⟩ := h.spaced_at l
  have i' : i < c := by rw [g'];exact Gate.adjacent q e
  have y := z.1.earlier h.valid i' (Nat.le_succ_of_le (Nat.le_of_lt h.base))
  exact z.2 ⟨_,l,y.trans (.inr m.path)⟩

theorem spacer_below (l : w.x+1 < F.n) (u : Edge A w.a w.anchor k) :
    Top B (w.x+1) k := by
  refine ⟨w.a,(h.spacer l).mpr ⟨Nat.le_refl _,u.bit,u.bit⟩,?_⟩
  intro K i v
  have z := (h.spacer l).mp v
  exact ⟨u.high z.2.2,fun _ => z.1⟩

theorem spacer_mark (l : w.x+1 < F.n) (u : i ≤ w.a) (v : Touch B i (w.x+1))
    (f : Mark A d i J) : TailSafe B d i J (w.x+1) := by
  have a := w.start_anchor
  have w' := w.cut
  have e : Touch A i w.anchor := by
    rcases Nat.eq_or_lt_of_le u with t|t
    · subst i;exact w.pressing plan.active
    exact ((h.valid.interval v t (by omega)).change h.pre.symm w.cut).trans (w.pressing plan.active)
  have y := (w.final plan.active).live w.valid
  refine ⟨⟨fun _ b => False.elim (h.spacer_leaf l b),?_,?_⟩,h.spacer_off l u⟩
  · intro k b n
    obtain ⟨_,z,m⟩ := (h.spacer l).mp b
    exact False.elim (n ((h.spacer l).mpr ⟨u,f.face.direct e y z,m⟩))
  intro P j k b g t r s
  have b' := (h.pre (by omega : i < w.x)).mp b
  obtain ⟨j',q,m⟩ := (h.spacer l).mp t.bit
  have qq := Addr.tip_left P f.parent.path.lt 0 0
  by_cases v' : A (P.tip i 0) w.a w.anchor
  · have m' := lower q (f.parent.interval_loc w.valid b' g (loc q) r s) r
    have u' := f.stuck w.valid g m' e (fun z =>
      s.not_ge (t.high ((h.spacer l).mpr ⟨j',z,v'⟩)))
    have p := f.old b' g e u' le_rfl qq
    have eq := le_antisymm (u'.high q) r
    refine ⟨eq,?_,?_⟩
    · intro z
      exact False.elim ((p.2.1 (fun a => z (a.change h.pre (by omega)))).1.leaf (.inr e) y)
    intro z
    rcases j'.eq_or_lt with j'|j'
    · subst j
      obtain ⟨_,b,v⟩ := z.of_child h.valid (h.spacer_child l) (.inl rfl)
      exact (v.not_ge ((t.high b).trans_eq eq)).elim
    have w' := (z.earlier h.valid j' (by omega)).same h.pre.symm w.cut
    exact False.elim ((p.2.2 (w'.trans (.inr (w.pressing plan.active)))).1 y)
  have m' := lower m (f.parent.interval_loc w.valid b' u (loc m) r s) r
  have u' := f.stuck w.valid u m' e v'
  have p := f.old b' u e u' le_rfl qq
  exact ⟨le_antisymm (u'.high m) r,
    fun z => False.elim ((p.2.1 (fun b => z (b.change h.pre (by omega)))).1.leaf (.inr e) y),
    fun _ => ⟨h.spacer_leaf l,h.spacer_below l u'⟩⟩
end Assembly

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.spacer_mark
