import ScaleFixedLast

/-!
Every shortest-period rewrite carries a map from its columns to earlier columns. All live edges with the same origin retain the full mark.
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
variable {w : Gate A} {plan : Plan w} {o o' b' : Nat → Nat}

namespace Assembly

def back (w : Gate A) (m n : Nat) (b' : Nat → Nat) (i : Nat) : Nat :=
  if i ≤ w.a then i else if i < n then push w.a w.d i else b' (pull (m+1) (n-(m+1)) i)

variable (h : Assembly plan S F B c)
include h

theorem tagged (v : Shortest A w.a w.m w.last) (tags : Tagged A o n)
    (tail : TailTags S (o ∘ b') n (c+1)) (early : ∀ j, j ≤ c → b' j = j) :
    Tagged B (o ∘ back w c F.n b') n := by
  have a := h.before
  have u := w.cut
  have t := h.width
  have p : ∀ j, j ≤ w.a → (o ∘ back w c F.n b') j = o j := by
    intro j l
    simp only [Function.comp_apply,back,if_pos l]
  intro i l
  by_cases z : i ≤ w.a
  · have g := tags ((h.segment v).live_pre z l)
    refine ⟨by rw [p i z];exact g.bound,?_⟩
    intro d y
    have m := y.path.lt
    have e := g.above (y.change h.pre.symm (Nat.lt_of_le_of_lt z w.cut))
    rw [p _ (by omega),p _ z]
    refine ⟨e.1,?_⟩
    intro b
    obtain ⟨_,f⟩ := e.2 b
    exact ⟨_,h.fixed v f z⟩
  by_cases f : i ≤ w.x
  · exact (h.segment v).inner_tag tags (by omega) f
      (fun j g b => by simp only [Function.comp_apply,back,if_neg (by omega : ¬j ≤ w.a),
          if_pos (by omega : j < F.n)]) (p _ (Nat.le_refl _)) l
  by_cases e : i < F.n
  · have r : i = w.x+1 := by omega
    subst i;exact False.elim (h.spacer_leaf e l)
  apply h.paste.give_tags tail _ (Nat.le_of_not_lt e) l
  intro j
  rcases Nat.lt_or_ge j (c+1) with y|y
  · rw [push_left y,p _ (by omega),Function.comp_apply,early _ (by omega)]
  have y' : F.n ≤ push (c+1) (F.n-(c+1)) j := by rw [push_right y];omega
  simp only [Function.comp_apply,back,if_neg (show ¬push (c+1) (F.n-(c+1)) j ≤ w.a by omega),
    if_neg (Nat.not_lt.mpr y'),pull_push]
end Assembly


/-- Keep the choice of the previous column in the statement of the step. -/
inductive Provenance (w : Gate A) (B : Table) : (Nat → Nat) → Prop
  | independent (z : ¬w.Active) (v : Ins B A w.a w.d) :
      Provenance w B (push w.a w.d)
  | plain {S : Table} (p : Plan w) (q : p.Plain p.cutAt)
      (i : Ins S A (w.a+1) (p.cutAt-(w.a+1))) (v : Paste S p.F B (w.a+1)) :
      Provenance w B (Assembly.back w w.a p.F.n (push (w.a+1) (p.cutAt-(w.a+1))))
  | split {S F : Table} {c j : Nat} {L : Addr} (p : Plan w) (h : p.Pick c L) (l : p.cutAt ≤ j)
      (e : Division A S c L j)
      (extra : (¬ p.Space c ∧ F = p.F) ∨ (p.Space c ∧ Extended w p.F F))
      (v : Paste S F B (c+1)) :
      Provenance w B (Assembly.back w c F.n (pull c 1))

theorem Rewrite.provenance (r : Rewrite w true B) : ∃ b, Provenance w B b := by
  cases r with
  | independent z v => exact ⟨_,.independent z v⟩
  | plain p q i v => exact ⟨_,.plain p q i v⟩
  | split p h l e g v => exact ⟨_,.split p h l (e.checked w.valid) (.inl ⟨fun y => g ⟨rfl,y⟩,rfl⟩) v⟩
  | spaced p h l e _ y f v => exact ⟨_,.split p h l (e.checked w.valid) (.inr ⟨y,f⟩) v⟩

theorem Provenance.transport (r : Provenance w B b') (v : Shortest A w.a w.m w.last)
    (tags : Tagged A o n) : Tagged B (o ∘ b') n := by
  cases r with
  | independent z h => exact w.independent_tag v z h tags
  | plain p q i u =>
    have t : Assembly p _ _ B w.a := ⟨.inl ⟨rfl,rfl,q,i⟩,u⟩
    exact t.tagged v tags (i.drop_tags w.valid (fun ⦃_⦄ _ g => tags g)) (fun j l => push_left (by omega))
  | @split S F c j L p h l e a u =>
    have t : Assembly p S F B c := ⟨.inr ⟨_,_,h,l,e,a⟩,u⟩
    exact t.tagged v tags (e.tail_tags w.valid h.static h.proper tags) (fun j l => pull_before l)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rewrite.provenance
#print axioms OmegaY.Normalization.Scale.Table.Provenance.transport
