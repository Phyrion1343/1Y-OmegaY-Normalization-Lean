import ScaleShieldEnd

/-!
A projected end with an earlier last root cannot acquire later children.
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

theorem LastIn.no_more (p : Plan w) (l : i ≤ w.a) (v : LastIn A i w.last)
    (m : Touch A i w.last) : ¬p.More := by
  intro n
  exact v ((m.earlier p.hit (Nat.lt_of_le_of_lt l p.base)).trans n)

theorem LastIn.no_split (plan : Plan w) (l : i ≤ w.a) (v : LastIn A i w.last)
    (m : Touch A i w.last) (g : w.last < t) : ¬Touch A w.a t := by
  intro t'
  have c := (show Contains A i w.last from .inr m).earlier (.inr plan.throughX) l
  exact v (w.valid.interval ((c.trans (.inr t')).to_touch (Nat.lt_of_le_of_lt l t'.lt))
    (Nat.lt_succ_of_le (Nat.le_of_lt m.lt)) g)

namespace Assembly
variable (h : Assembly plan S F B c)
include h

theorem old_path (l : i ≤ w.a) (v : Touch B i w.x) : Touch A i w.last := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [e];exact plan.throughX
  exact ((h.valid.interval v e (Nat.le_of_lt w.cut)).change h.pre.symm w.cut).trans plan.throughX

theorem low_stop (l : plan.K.q < i) (e : c = plan.K.q) (n : ¬plan.Space c)
    (u : i ≤ w.a) : LastIn B i w.x := by
  have y := w.cut
  have s : F.n = w.x+1 := by
    rcases h.form with g|⟨f,_⟩
    · rw [g];exact plan.slice.left
    exact False.elim (n f)
  exact h.free (by omega) (by omega) (by omega)

theorem force_low (l : plan.K.q < i) (q : plan.Extra)
    (u : i ≤ w.a) (v : Risk A plan.cutAt plan.K) : LastIn B i w.x := by
  rcases h.shape with ⟨_,_,p,_⟩|⟨_,_,f,_⟩
  · exact False.elim (p.2.2 q v)
  cases f with
  | low => exact h.low_stop l rfl (fun e => Nat.lt_irrefl _ e.1) u
  | inherited y | direct y => exact False.elim (y q v)

theorem dropped (l : i ≤ w.a) (t : plan.K.q < i) (n : ¬plan.Keep)
    (m : Touch A i w.last) (v : LastIn A i w.last) : LastIn B i w.x := by
  have e : plan.cutAt = w.last+1 := if_neg n
  have f := w.cut
  have q := Nat.lt_succ_of_le l
  rcases h.shape with ⟨g,y,_,p⟩|⟨_,_,pick,_⟩
  · subst c;subst F
    intro z
    have g := h.paste.ins.paths (i:=i) (t:=w.a+1)
    rw [push_left q,push_at,h.paste.len,plan.slice.left] at g
    have b := p.paths.mpr (g.mp z)
    rw [push_left q,push_at,Nat.add_sub_of_le plan.first,e] at b
    exact v b
  cases pick with
  | low => exact h.low_stop t rfl (fun u => Nat.lt_irrefl _ u.1) l
  | inherited _ q =>
    obtain ⟨_,_,_,u,_,a⟩ := q
    exact False.elim (v.no_split plan l m (by omega) (touch a))
  | direct _ _ q =>
    obtain ⟨_,u,b⟩ := q
    exact False.elim (v.no_split plan l m (by omega) b.path)

theorem keep_cut (f : Mark A d i J) (u : i ≤ w.a) (m : Touch A i w.last)
    (b : A plan.K d i) (n : ¬Edge A d i plan.K)
    (s : plan.K.q = d) (t : plan.Cut) : LastIn B i w.x := by
  have y := f.parent.path.lt
  have e : TallAt A d plan.K i := by
    have j : plan.K < J := lt_of_not_ge fun y =>
      n ⟨b,fun ⦃_⦄ q => (f.label.high q).trans y⟩
    exact ⟨_,_,f.label.bit,j,.inl rfl⟩
  by_cases k' : plan.Keep
  · apply h.force_low (by omega) (.inl t) u
    unfold Risk;rw [s,show plan.cutAt = plan.b from if_pos k']
    exact ⟨_,Nat.le_of_lt plan.hit.lt,e.trans (.inr m)⟩
  by_cases v : LastIn A i w.last
  · exact h.dropped u (by omega) k' m v
  apply h.force_low (by omega) (.inl t) u
  unfold Risk;rw [s,show plan.cutAt = w.last+1 from if_neg k']
  exact ⟨_,Nat.le_refl _,e.trans (.inr (Classical.byContradiction v))⟩

theorem keep_early (u : i ≤ w.a) (m : Touch A i w.last) (z : LastIn A i w.last)
    (l : plan.K.q < i) (v : ¬plan.Cut) (g : TallAt A plan.K.q plan.K i) (d : plan.K.deg = 0) :
    LastIn B i w.x := by
  by_cases e : plan.Keep
  · have y := z.no_more plan u m
    have cap := plan.seam_early (Nat.lt_of_lt_of_le l u) v (e.resolve_left y).1 (fun _ => d)
    have t : ¬Tall A (w.last+1) w.a (w.H.lip w.a) := by
      rintro ⟨_,b,q⟩
      exact z.no_split plan u m b q.path
    refine h.force_low l (.inr ⟨cap,e,y,t⟩) u ?_
    rw [show plan.cutAt = plan.b from if_pos e]
    exact ⟨_,Nat.le_of_lt plan.hit.lt,g.trans (.inr m)⟩
  exact h.dropped u l e m z

theorem left_stop (u : i ≤ w.a) (m : Touch A i w.last) (v : LastIn A i w.last)
    (l : plan.y < i) : LastIn B i w.x := by
  have q := Nat.lt_of_le_of_lt plan.top.root_le l
  apply h.dropped u q _ m v
  intro p
  have z := (p.resolve_left (v.no_more plan u m)).1
  have b : ¬plan.Cut := fun g => by have := g.1.1;omega
  have := (plan.seam_early (Nat.lt_of_lt_of_le q u) b z (fun e => by omega)).1.1
  omega
end Assembly

end Table

end OmegaY.Normalization.Scale
