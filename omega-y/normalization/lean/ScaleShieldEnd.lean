import ScaleEarlyRoot

/-!
If the high branch ends exactly at the projected column, all required comparisons have already passed.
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
theorem no_split_at_end (m : Mark A d i J) (v : A (P.tip d 0) d i)
    (l : i ≤ w.a) (ki : plan.K = P.tip i 0)
    (s : i = w.a → ∃ K, A K w.a w.anchor ∧ P.tip i 0 < K)
    (b : TallAt A i (P.tip i 0) w.last) (z : EndAt B i (P.tip i 0) w.x) :
    c = w.a ∧ Ins S A (w.a+1) (plan.cutAt-(w.a+1)) := by
  rcases h.shape with ⟨g,_,_,y⟩|⟨H,x,p',_,u,f⟩
  · exact ⟨g,y⟩
  apply False.elim
  rcases Nat.lt_trichotomy i c with e|e|e
  · have y := z.1.earlier h.valid e (Nat.le_of_lt h.base)
    exact z.2 ⟨_,h.width.1,y.trans (.inr (h.split_edge u).1.path)⟩
  · subst c
    have y := p'.higher m
    exact z.2 ⟨_,h.width.1,_,_,(h.split_edge u).2.bit,(m.at_renew v).trans_lt y,.inl rfl⟩
  have g' : plan.Space c := by
    unfold Plan.Space
    rw [ki]
    exact ⟨e,l,_,Nat.le_refl _,b⟩
  have extra := (f.resolve_left (fun p => p.1 g')).2
  have u' : w.x+1 < F.n := by rw [extra.len',plan.slice.left];omega
  apply z.2
  refine ⟨_,Nat.le_refl _,?_⟩
  rcases Nat.eq_or_lt_of_le l with e'|e'
  · obtain ⟨_,w0,g⟩ := s e'
    rw [e'] at g ⊢
    exact ⟨_,_,(h.spacer u').mpr ⟨Nat.le_refl _,w0,w0⟩,g,.inl rfl⟩
  exact (z.1.earlier h.valid e' (Nat.le_of_lt w.cut)).trans (.inr (h.spacer_child u').path)

theorem cleared (u : Ins S A (w.a+1) (plan.cutAt-(w.a+1))) (e : c = w.a)
    (l : i ≤ w.a) (z : EndAt B i k w.x) (v : k.Valid) (q : k.size ≤ w.a+1) :
    ¬Tall A plan.cutAt i k := by
  rintro ⟨t,s,g'⟩
  subst c
  have p := plan.first
  let L := plan.cutAt-(w.a+1)
  have y' : w.a+1 ≤ t-L := by unfold L;omega
  have y := u.tall_at (i:=i) (K:=k) (t:=t-L)
  rw [push_left (Nat.lt_succ_of_le l),push_right y',map_left v q,show t-L+L = t by unfold L;omega] at y
  have f := h.paste.ins.tall_at.mpr (y.mp g')
  rw [push_left (Nat.lt_succ_of_le l),push_right y',map_left v q] at f
  exact z.2 ⟨_,by have := h.width.1;have := h.paste.len;omega,f⟩

theorem shield_end (v : Shortest A w.a w.m w.last)
    (m : Mark A d i J) (l : i ≤ w.a) (b : A (P.tip d 0) d i)
    (z : EndAt B i (P.tip i 0) w.x) (t : Top B w.x (P.tip i 0)) : Passed B i (P.tip i 0) w.x := by
  obtain ⟨_,q⟩ := t
  have r := ((h.segment v).peak.unique q).1
  by_cases u : i = w.a ∧ Edge A w.a w.anchor (P.tip i 0)
  · obtain ⟨rfl,h'⟩ := u
    exact (plan.pass_at v h').change h.block
  have h' : i = w.a → ∃ K, A K w.a w.anchor ∧ P.tip i 0 < K := by
    intro e
    by_contra g
    apply u
    subst i
    exact ⟨rfl,m.controller_bit plan.active b,fun ⦃k⦄ s => le_of_not_gt fun t => g ⟨k,s,t⟩⟩
  have high : TallAt A i (P.tip i 0) w.last := by
    rcases l.eq_or_lt with e|e
    · obtain ⟨_,g,y⟩ := h' e
      rw [e] at y ⊢
      exact ⟨_,_,g,y,.inr (w.final plan.active)⟩
    have a := (h.valid.interval z.1.path e (Nat.le_of_lt w.cut)).change h.pre.symm w.cut
    have f := m.grows.tall w.valid a ((w.pressing plan.active).live w.valid)
    exact (f.lower_key (m.at_renew b)).trans (.inr plan.throughX)
  obtain ⟨ce,p⟩ := h.no_split_at_end m b l r h' high z
  have clear := h.cleared p ce l z (m.zero b).valid (Nat.succ_le_succ l)
  have keep : ¬plan.Keep := by
    intro g
    have y : plan.cutAt = plan.b := if_pos g
    exact clear ⟨_,by rw [y];exact Nat.le_of_lt plan.hit.lt,high⟩
  have cut : plan.cutAt = w.last+1 := if_neg keep
  rw [cut] at clear
  have seam : ¬plan.Seam := fun t => keep (.inr ⟨t,fun s => clear (by have y := s.2;rw [r] at y;exact y)⟩)
  exact False.elim (m.off w l (Nat.le_refl _) plan.active b ⟨high,clear⟩
    (plan.top_at_mark m l b r seam))
end Assembly

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.shield_end
