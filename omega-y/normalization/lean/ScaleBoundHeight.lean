import ScaleLevels

/-!
The bound on leading degrees applies to every actual step, independently of the copy history.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Division.limited (v : Division A B a H x) (h : Limited A n) : Limited B n := by
  obtain ⟨S,i,j⟩ := v.skipped
  have l := v.left
  apply (h.back i).inserted j
  rw [show a+1+(x+1-a) = x+1+1 by omega]
  have limit : H.height ≤ n := by
    obtain ⟨_,_,g,t,_⟩ := v.high.1
    exact h (Table.lower g ((v.same.loc (Nat.lt_succ_self _)).mp (loc v.link)) t.le)
  have early : Limited (B.take (a+1+1)) n := by
    intro k i j v'
    obtain ⟨w,g⟩ := v'
    have z := lt_min_iff.mp w
    rcases Nat.lt_or_ge j (a+1) with w'|w'
    · exact h ((v.same w').mp g)
    have e : j = a+1 := by omega
    subst j
    rcases (Nat.le_of_lt_succ (lt g)).eq_or_lt with l'|l'
    · subst i
      exact limited_loc (loc g) (fun ⦃_ _⦄ b => h ((v.same (Nat.lt_succ_self _)).mp b))
        (Table.valid v.link) (pos v.link) (le v.link) (v.cap g) limit
    exact h ((v.same (Nat.lt_succ_self _)).mp ((v.earlier l').mp g))
  obtain ⟨K,y,L,z,b⟩ := v.ending
  have pre : Same (B.take (x+1+1)) (B.take (x+1)) (x+1) :=
    ((take_same _ _).restrict (Nat.le_succ _)).trans (take_same _ _).symm
  apply (h.prefix_slide v.slide early).with_peak
    (b.top.change (take_same _ _) (Nat.lt_succ_self _)) _ pre
  · have g := h b.old.bit
    rcases b.shape with ⟨_,rfl|⟨rfl,_⟩⟩|⟨_,_,rfl,_⟩
    · rwa [Addr.height_map]
    · exact g
    rwa [Addr.height_lip (Table.valid b.old.bit) (pos b.top.bit)]
  rw [take_n,Nat.min_eq_left (bound b.top.bit)]

theorem Rewrite.limited {protect : Bool} {u : Gate A} (v : Rewrite u protect B)
    (h : Limited A n) : Limited B n := by
  have x' : Limited u.X n := by rw [← u.source];exact h.trim _
  have f : ∀ p : Plan u, Limited p.F n := fun p => p.slice.limit x' p.same
  cases v with
  | independent _ i => exact h.back i
  | plain p _ i v => exact (h.back i).paste (f p) v
  | split p _ _ e _ v => exact ((e.checked u.valid).limited h).paste (f p) v
  | spaced p _ _ e _ _ a' v =>
    refine ((e.checked u.valid).limited h).paste (Limited.paste ?_ (f p) a') v
    intro k i j b
    have w := bound b
    change j < u.a+1+1 at w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with eq|eq
    · subst j;exact x' (twig.last.mp b).2.1
    exact x' ((twig.same eq).mp b)

theorem CoreStep.limited (v : CoreStep A B) (h : Limited A n) : Limited B n := by
  obtain ⟨_,_,w⟩ := v;exact w.limited h

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Rewrite.limited
