import Probe

/-!
# A comparison principle for one or several changing positions

The kept-copy relation may be a finite chain: change one occurrence at
a time. At the front seam arbitrary already-proved rank comparisons may
also be interleaved. The two inductions are on the right rank and the
number of kept copies. No assumption about an infinite limit of rewrites
is required.
-/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Chain (R : Table → Table → Prop) := Relation.ReflTransGen R
def Easy (R : Table → Table → Prop) (A B : Table) := R A B ∨ A.rho ≤ B.rho

variable {R : Table → Table → Prop} {A B C : Table}

theorem chain_le {w : Table → Ordinal.{0}} {o : Ordinal.{0}}
    (h : ∀ {A B}, R A B → w B < o → w A ≤ w B)
    (g : Chain R A B) (t : w B < o) : w A ≤ w B := by
  induction g with
  | refl => exact le_rfl
  | tail _ e ih =>
    have l := h e t
    exact le_trans (ih (lt_of_le_of_lt l t)) l

structure Preserved (R : Table → Table → Prop) : Prop where
  positive : ∀ {A B}, R A B → 0 < B.n
  front : ∀ {A B}, R A B → Chain (Easy R) A.front B.front
  keep : ∀ {A B}, R A B → Chain R A.keep B.keep

theorem Preserved.compare (p : Preserved R) (e : R A B) : A.rho ≤ B.rho := by
  induction B using (InvImage.wf Table.rho Ordinal.lt_wf).induction generalizing A with
  | h B ih =>
    have small : ∀ {X Y}, Easy R X Y → Y.rho < B.rho → X.rho ≤ Y.rho := by
      intro X Y s l
      rcases s with r|r
      · exact ih Y l r
      · exact r
    have aux : ∀ n, ∀ {X Y}, R X Y →
        (probe Y n).rho < B.rho → (probe X n).rho ≤ (probe Y n).rho := by
      intro n
      induction n with
      | zero =>
        intro X Y r t
        exact chain_le (w:=Table.rho) small (p.front r) t
      | succ n hn =>
        intro X Y r t
        exact chain_le (w:=fun W => (probe W n).rho) hn (p.keep r) t
    apply le_of_probes
    intro n
    have t := probe_lt (p.positive e) n
    exact lt_of_le_of_lt (aux n e t) t

theorem compare_chain (p : Preserved R) (c : Chain (Easy R) A B) : A.rho ≤ B.rho := by
  induction c with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (e.elim p.compare id)

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Preserved.compare
