import OmegaCut

/-! # An executable inverse, using doubling and integer bisection

The mathematical digit d is only mentioned in proofs. The code tests
successive powers of two until the first failure. It then locates the
last success in a half-open interval. The short bounded runner at the
end can also be evaluated before instantiating a compatibility proof.
-/
namespace OmegaY.Normalization.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1900000

def Threshold (g : Nat → Bool) (d : Nat) : Prop :=
  ∀ k, 0 < k → (g k = true ↔ k ≤ d)

def binary (g : Nat → Bool) (l r : Nat) : Nat :=
  if r ≤ l+1 then l
  else
    let m := (l+r)/2
    if g m then binary g m r else binary g l m
termination_by r-l
decreasing_by all_goals omega

theorem binary_spec {g : Nat → Bool} {d : Nat} (h : Threshold g d) (l r : Nat)
    (a : l ≤ d) (b : d < r) : binary g l r = d := by
  rw [binary]
  split
  · omega
  next gap =>
    dsimp only
    split
    next m =>
      exact binary_spec h _ _ ((h _ (by omega)).mp m) b
    next m =>
      have lt := lt_of_not_ge (mt (h ((l+r)/2) (by omega)).mpr m)
      exact binary_spec h _ _ a lt
termination_by r-l
decreasing_by all_goals omega

def findDigit (g : Nat → Bool) (proof : ∃ d, Threshold g d) (l r : Nat)
    (pos : 0 < r) (prior : l = 0 ∨ g l = true) :
    {k : Nat // ∀ d, Threshold g d → k = d} :=
  if h : g r then
    findDigit g proof r (2*r) (by omega) (.inr h)
  else ⟨binary g l r,by
    intro d law
    apply binary_spec law
    · rcases prior with e|v
      · omega
      rcases Nat.eq_zero_or_pos l with e|u
      · omega
      exact (law l u).mp v
    exact lt_of_not_ge (mt (law r pos).mpr h)⟩
termination_by proof.choose+1-r
decreasing_by
  have hr := (proof.choose_spec r pos).mp h
  omega

def oracle (f : List Nat → Bool) (p : List Nat) := fun d => f (p ++ [d])

theorem HasDigit {f : List Nat → Bool} {p t : List Nat}
    (h : PrefixCut f t) (a : p <+: t) : ∃ d, Threshold (oracle f p) d := by
  obtain ⟨l,e⟩ := a
  cases l with
  | nil =>
    rw [List.append_nil] at e
    subst p
    exact ⟨0,fun d b => by simp [oracle,h.2 d b,b.ne']⟩
  | cons a l => exact ⟨a,(h.1 p a l e.symm).2⟩

theorem stop_or_extend {f : List Nat → Bool} {p t : List Nat} (h : PrefixCut f t)
    (a : p <+: t) (k : Nat) (d : ∀ i, Threshold (oracle f p) i → k = i) :
    (k = 0 ∧ p = t) ∨ (0 < k ∧ p ++ [k] <+: t ∧ p.length < t.length) := by
  obtain ⟨l,e⟩ := a
  cases l with
  | nil =>
    rw [List.append_nil] at e
    subst p
    exact .inl ⟨d 0 (fun i b => by simp [oracle,h.2 i b,b.ne']),rfl⟩
  | cons u us =>
    obtain ⟨pos,uok⟩ := h.1 p u us e.symm
    have eq := d _ uok
    subst k
    rw [← e]
    exact .inr ⟨pos,⟨us,by simp⟩,by simp⟩

def lookupAux (f : List Nat → Bool) (proof : ∃ t, PrefixCut f t)
    (p : List Nat) (valid : ∀ t, PrefixCut f t → p <+: t) :
    {z : List Nat // ∀ t, PrefixCut f t → z = t} :=
  let r := findDigit (oracle f p)
    (HasDigit proof.choose_spec (valid _ proof.choose_spec)) 0 1 (by decide) (.inl rfl)
  if h : r.val = 0 then
    ⟨p,by
      intro t e
      rcases stop_or_extend e (valid _ e) _ r.property with u|u
      · exact u.2
      exact (u.1.ne' h).elim⟩
  else
    lookupAux f proof (p ++ [r.val]) (by
      intro t e
      exact ((stop_or_extend e (valid _ e) _ r.property).resolve_left (fun z => h z.1)).2.1)
termination_by proof.choose.length - p.length
decreasing_by
  have b := ((stop_or_extend proof.choose_spec (valid _ proof.choose_spec) _
    r.property).resolve_left (fun z => h z.1)).2.2
  simp only [List.length_append,List.length_singleton]
  omega

def lookup (f : List Nat → Bool) (proof : ∃ t, PrefixCut f t) :=
  lookupAux f proof [] (fun _ _ => List.nil_prefix)

def inverse (law : ∀ x : Initial, Shared x.val) (s : ZeroY.Expr) : List Nat :=
  (lookup (test s) ⟨_,prefixes (test_exact law s)⟩).val

theorem inverse_spec (law : ∀ x : Initial, Shared x.val) (s : ZeroY.Expr) :
    inverse law s = (toOmega s).val.val :=
  (lookup (test s) ⟨_,prefixes (test_exact law s)⟩).property _ (prefixes (test_exact law s))

/-- A public bounded evaluator. No proof argument, no placeholder.
A timeout at either bound returns none. -/
def trial (g : Nat → Bool) (l r : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if g r then trial g r (2*r) n else some (binary g l r)

def evaluate (f : List Nat → Bool) (bits : Nat) (p : List Nat) : Nat → Option (List Nat)
  | 0 => none
  | n+1 => do
    let k ← trial (oracle f p) 0 1 bits
    if k = 0 then return p
    evaluate f bits (p ++ [k]) n

theorem trial_spec {g : Nat → Bool} {d : Nat} (h : Threshold g d) (l r n k : Nat)
    (a : l ≤ d) (b : 0 < r) (ok : trial g l r n = some k) : k = d := by
  induction n generalizing l r with
  | zero => simp [trial] at ok
  | succ n ih =>
    rw [trial] at ok
    split at ok
    next y => exact ih _ _ ((h _ b).mp y) (by omega) ok
    next y =>
      exact (Option.some.inj ok).symm.trans (binary_spec h _ _ a (lt_of_not_ge (mt (h _ b).mpr y)))

theorem evaluation {f : List Nat → Bool} {t p : List Nat} (h : PrefixCut f t)
    (init : p <+: t) {n b : Nat} {z : List Nat}
    (ok : evaluate f b p n = some z) : z = t := by
  induction n generalizing p with
  | zero => simp [evaluate] at ok
  | succ n ih =>
    cases eq : trial (oracle f p) 0 1 b with
    | none => simp [evaluate,eq] at ok
    | some k =>
      have u := stop_or_extend h init k (fun d l =>
        trial_spec l _ _ b _ (Nat.zero_le _) (by decide) eq)
      rcases u with ⟨rfl,rfl⟩|⟨a,s,_⟩
      · simpa [evaluate,eq] using ok.symm
      exact ih s (by simpa [evaluate,eq,a.ne'] using ok)

def convert (s : ZeroY.Expr) (bits columns : Nat) := evaluate (test s) bits [] (columns+1)

theorem convert_sound (law : ∀ x : Initial, Shared x.val) (s : ZeroY.Expr)
    (bits columns : Nat) {t : List Nat} (h : convert s bits columns = some t) :
    t = (toOmega s).val.val :=
  evaluation (prefixes (test_exact law s)) List.nil_prefix h

end OmegaY.Normalization.Bridge

#print axioms OmegaY.Normalization.Bridge.inverse_spec
#print axioms OmegaY.Normalization.Bridge.convert_sound
#print axioms OmegaY.Normalization.Bridge.binary_spec
