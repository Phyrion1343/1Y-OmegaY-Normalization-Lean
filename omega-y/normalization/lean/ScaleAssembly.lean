import ScaleSafeTail

/-!
Factoring an active rewrite into a projected prefix, optional spacer and tail.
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

/-- Factor a non-deletion into the projected prefix, a possible
last child, and a retained suffix with or without a split. -/
def Prepared (p' : Plan w) (S F : Table) (c : Nat) :=
  (c = w.a ∧ F = p'.F ∧ p'.Plain p'.cutAt ∧
    Ins S A (w.a+1) (p'.cutAt-(w.a+1))) ∨
  (∃ H x, p'.Pick c H ∧ p'.cutAt ≤ x ∧ Division A S c H x ∧
    ((¬p'.Space c ∧ F = p'.F) ∨ (p'.Space c ∧ Extended w p'.F F)))

structure Assembly (p' : Plan w) (S F B : Table) (c : Nat) : Prop where
  shape : Prepared p' S F c
  paste : Paste S F B (c+1)

namespace Assembly
variable (h : Assembly plan S F B c)
include h

theorem rewrite : Rewrite w true B := by
  rcases h.shape with ⟨e,g,a,b⟩|⟨_,_,u,l,v,⟨s,f⟩|⟨s,f⟩⟩
  · subst c;subst F;exact .plain plan a b h.paste
  · subst F;exact .split plan u l v.shape (fun y => s y.2) h.paste
  exact .spaced plan u l v.shape rfl s f h.paste

theorem before : c ≤ w.a := by
  rcases h.shape with ⟨e,_⟩|⟨_,_,v,_⟩
  · exact Nat.le_of_eq e
  exact v.left

theorem valid : Ordered B := h.rewrite.correct.valid
theorem pre : Same B A w.x := h.rewrite.correct.old
theorem form : F = plan.F ∨ (plan.Space c ∧ Extended w plan.F F) := by
  rcases h.shape with ⟨_,g,_⟩|⟨_,_,_,_,_,⟨_,g⟩|e⟩
  · exact .inl g
  · exact .inl g
  exact .inr e

theorem width : w.x < F.n ∧ F.n ≤ w.x+1+1 := by
  rcases h.form with e|⟨_,e⟩
  · rw [e,plan.slice.left];omega
  rw [e.len',plan.slice.left];omega

theorem block : Same B plan.F (w.x+1) := by
  rcases h.form with e|⟨_,e⟩
  · rw [← plan.slice.left,← e];exact h.paste.start
  rw [← plan.slice.left];exact (h.paste.start.restrict (by rw [e.len'];omega)).trans e.start

theorem extra (l : w.x+1 < F.n) : plan.Space c ∧ Extended w plan.F F := by
  apply h.form.resolve_left
  rintro rfl
  have := plan.slice.left;omega

theorem spacer (l : w.x+1 < F.n) :
    B k i (w.x+1) ↔ i ≤ w.a ∧ A k i w.anchor ∧ A k w.a w.anchor := by
  have e := ((h.extra l).2.last (M:=k) (i:=i)).trans twig.last
  rw [plan.slice.left] at e
  rw [h.paste.start l,e]
  exact and_congr_right fun _ => and_congr
    (w.start (Nat.lt_succ_of_lt w.axis)).symm (w.start (Nat.lt_succ_of_lt w.axis)).symm

theorem free (l : c < i) (u : i < F.n) (z : F.n ≤ j) : ¬ Touch B i j := by
  rintro ⟨_,b⟩
  exact h.paste.ins.free l (by rw [h.paste.len];exact u)
    (by rw [h.paste.len];exact z) b

theorem stops (l : w.a < i) (u : i ≤ w.x) : LastIn B i w.x := by
  have z := h.width.1
  rcases Nat.lt_or_ge (w.x+1) F.n with e|e
  · rintro ⟨_,v⟩
    exact Nat.not_le_of_lt l ((h.spacer e).mp v).1
  exact h.free (Nat.lt_of_le_of_lt h.before l) (by omega) e

theorem segment (v : Shortest A w.a w.m w.last) :
    Segment A B w.a w.d w.x plan.K plan.y :=
  plan.segment v h.valid h.block fun ⦃_⦄ => h.stops

theorem safe_suffix (f : Mark A d i J) (l : i ≤ w.a) :
    SafeFrom B d i J F.n := by
  intro t u e
  have y := w.cut
  have z := h.width.1
  have j : i ≤ c := Nat.le_of_not_lt (fun b => h.free b (by omega) u e)
  have q : SafeFrom S d i J (c+1) := by
    rcases h.shape with ⟨eq,_,_,v⟩|⟨_,_,v,b,m,_⟩
    · subst c;exact f.safe_cut plan l v
    exact f.safe_division v b m j
  have u' := (h.paste.ins.safe (Nat.lt_succ_of_le j) f.parent.path.lt
    (h.paste.ins.same (Nat.lt_succ_of_le j) |>.mp
      ((h.pre (Nat.lt_of_le_of_lt l y)).mpr f.label.bit))).mpr q
  rw [h.paste.len] at u'
  exact u' u e

theorem spacer_leaf (z : w.x+1 < F.n) : ¬Live B (w.x+1) :=
  h.free (Nat.lt_succ_of_le (Nat.le_trans h.before (Nat.le_of_lt w.cut))) z h.width.2

theorem spacer_child (z : w.x+1 < F.n) : Child B w.a (w.x+1) := by
  obtain ⟨_,b⟩ := w.pressing plan.active
  exact ⟨touch ((h.spacer z).mpr ⟨Nat.le_refl _,b,b⟩),by
    rintro j l ⟨_,v⟩
    exact Nat.not_le_of_lt l ((h.spacer z).mp v).1⟩
end Assembly

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Assembly.safe_suffix
