import OmegaBridge

/-!
# The algorithmic interface to the low-mountain lemma

The statements about the actual executable validator state *where* the
local expansion compatibility lemma is needed. The order isomorphism and
the bound on all inputs of dimension one were proved independently.
-/
namespace OmegaY.Normalization.Bridge
open Expansion Expansion.Dynamics
open OneY.Normalization.Machine (normalizeLarge normalizeLarge_equal normalizeLarge_lt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def read (x : Expr) : ZeroY.Expr :=
  ⟨x.val,by
    rcases x.property with h|⟨l,h,g⟩
    · rw [h];simp [ZeroY.Legal]
    rw [h];simp [ZeroY.Legal]; exact g⟩

def SameStep (x : Expr) : Prop :=
  ∀ n, (Dynamics.next x n).val = (OneY.Numeric.expand (read x) n).values

def Shared (x : Expr) : Prop :=
  ∀ v : Expr, Dynamics.Path x v → SameStep v

theorem shared_of_low (law : ∀ v : Expr, KeyDimension v 1 → SameStep v)
    {x : Expr} (small : KeyDimension x 1) : Shared x :=
  fun _ e => law _ (e.key_dimension small)

theorem shared_rank (x : Expr) (h : Shared x) : ry (read x) = rank x := by
  induction x using omegaY_step_wellFounded.induction with
  | h s ih =>
    have step (n : Nat) : read (Dynamics.next s n) = OneY.Numeric.expand (read s) n :=
      ZeroY.Expr.ext (h s (.refl _) n)
    have child (ne : s.val ≠ []) (n : Nat) :
        ry (OneY.Numeric.expand (read s) n) = rank (Dynamics.next s n) := by
      rw [← step]
      exact ih _ ⟨ne,n,rfl⟩ (fun v p => h v ((Dynamics.Path.single s n).trans p))
    refine le_antisymm (OneY.Normalization.rank_le_of_children ?_) (le_of_steps ?_)
    · intro t d
      obtain ⟨ne,n,rfl⟩ := OneY.Numeric.step_iff_nonempty.mp d
      exact (child ne n).trans_lt (step_lt ⟨ne,n,rfl⟩)
    rintro t ⟨ne,n,rfl⟩
    exact (child ne n).symm.trans_lt (OneY.Normalization.step_lt
      (OneY.Numeric.step_iff_nonempty.mpr ⟨ne,n,rfl⟩))

def back (x : Expr) := normalizeLarge (read x)

theorem shared_back (x : Initial) (h : Shared x.val) :
    back x.val = (toOne x).val :=
  ((OneY.Normalization.normalization (read x.val)).2.2 _ (toOne x).property
    ((toOne_spec x).trans (shared_rank _ h).symm)).symm

theorem shared_normal (x : Expr) (h : Shared x) :
    normal x = (toOmega (read x)).val :=
  (normal_iff x _).mpr ⟨((in_interval _).mp (toOmega _).property).1,
    (toOmega_spec _).trans (shared_rank _ h)⟩

theorem low_map (x : Initial) {s : ZeroY.Expr} (h : Shared x.val) :
    back x.val = normalizeLarge s ↔ x = toOmega s := by
  unfold back
  rw [normalizeLarge_equal,← eq_comm (a:=toOmega s) (b:=x),toOmega_iff]
  rw [← shared_rank _ h]

def check (s : ZeroY.Expr) (x : Expr) : Bool :=
  standard x.val && decide (List.Lex (· < ·) x.val [1,4]) &&
    ((back x).values == (normalizeLarge s).values)

theorem check_iff (s : ZeroY.Expr) (x : Expr) :
    check s x = true ↔ Desc x (seed 2) ∧ back x = normalizeLarge s := by
  have h : (back x).values = (normalizeLarge s).values ↔ back x = normalizeLarge s :=
    ⟨ZeroY.Expr.ext,fun e => by rw [e]⟩
  have lt : List.Lex (· < ·) x.val [1,4] ↔ Dynamics.Lex x (seed 2) := Iff.rfl
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,standard_iff,
    h,lt,in_interval]

theorem exact_check (law : ∀ x : Initial, Shared x.val) (s : ZeroY.Expr) (x : Expr) :
    check s x = true ↔ x = (toOmega s).val := by
  rw [check_iff]
  constructor
  · rintro ⟨d,r⟩
    exact congrArg Subtype.val ((low_map ⟨x,d⟩ (law _)).mp r)
  rintro rfl
  exact ⟨(toOmega s).property,(low_map (toOmega s) (law _)).mpr rfl⟩

theorem recovers (s : ZeroY.Expr) (x : Expr) (ok : check s x = true) (h : Shared x) :
    OneY.Numeric.Generated (normalizeLarge s) ∧ Generated x ∧
    Dynamics.Lex x (seed 2) ∧
    Nonempty (OneY.Normalization.properLt s ≃r properLt x) := by
  obtain ⟨d,r⟩ := (check_iff s x).mp ok
  have a := (in_interval _).mp d
  have e := (normalizeLarge_equal (read x) s).mp r
  exact ⟨(OneY.Normalization.normalization s).1,a.1,a.2,
    (proper_iso _ _).mp (e.symm.trans (shared_rank _ h))⟩

end OmegaY.Normalization.Bridge

#print axioms OmegaY.Normalization.Bridge.shared_rank
#print axioms OmegaY.Normalization.Bridge.shared_normal
#print axioms OmegaY.Normalization.Bridge.exact_check
#print axioms OmegaY.Normalization.Bridge.recovers
