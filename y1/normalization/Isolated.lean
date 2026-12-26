import Cap

/-! # Stability of an isolated column under a virtual copy -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B V : Table} {x y z u r K L g i j k q c : Nat}

/-- A marked column z can be weakened at its rightmost endpoint u.
No later column may use the interval [u,z], and a cut protects the
row (K,r) against new rows from the suffix. -/
structure Isolated (A : Table) (z u K r : Nat) : Prop where
  early : r < u ∨ (A.n ≤ z+1 ∧ r = u)
  endpt : u < z
  closed : ∃ L, Cap A (u-1) L (z+1)
  guard : ∃ c, c ≤ z+1 ∧ Cap A r K c

theorem Cap.vacuous (w : A.n ≤ c) (a : r < c) (K : Nat) : Cap A r K c :=
  ⟨a,fun h _ _ b => False.elim (Nat.not_le.mpr (bound b) (Nat.le_trans w h))⟩

theorem Cap.prefix (h : Cap A r K c) (s : Same B A B.n) : Cap B r K c :=
  ⟨h.valid,fun j u l b => h.check j u l ((s (bound b)).mp b)⟩

theorem Isolated.make (l : r < u) (w : u < z)
    (no : ∀ {k q i j}, u ≤ i → i ≤ z → z < j → ¬ A k q i j)
    (cap : ∃ c, c ≤ z+1 ∧ Cap A r K c) : Isolated A z u K r := by
  obtain ⟨L,t⟩ := A.finite
  refine ⟨.inl l,w,⟨L,by omega,?_⟩,cap⟩
  intro k q i j h b g a
  have nl : ¬ u ≤ i := fun p => no p (Nat.le_of_lt_succ g) h a
  exact ⟨by omega,Nat.le_of_lt (t a)⟩

namespace Isolated

theorem last (w : A.n = z+1) (l : r ≤ u) (a : u < z) (K : Nat) :
    Isolated A z u K r :=
  ⟨by omega,a,⟨0,Cap.vacuous (Nat.le_of_eq w) (by omega) _⟩,
    ⟨_,Nat.le_refl _,Cap.vacuous (Nat.le_of_eq w) (by omega) _⟩⟩

theorem avoid (h : Isolated A z u K r) (w : z < j) (b : A k q i j) :
    i < u ∨ z < i := by
  obtain ⟨_,c⟩ := h.closed
  by_cases a : u ≤ i ∧ i ≤ z
  · have := (c.check w (by omega) (by omega) b).1
    have := h.early;have := bound b; omega
  · omega

theorem trim (h : Isolated A z u K r) (s : Same B A B.n) (w : B.n ≤ A.n) : Isolated B z u K r := by
  obtain ⟨L,t⟩ := h.closed
  obtain ⟨c,l,a⟩ := h.guard
  exact ⟨by have := h.early; omega,h.endpt,⟨L,t.prefix s⟩,⟨c,l,a.prefix s⟩⟩

theorem down (h : Isolated A z u K r) (l : z < x) (p : Peak A x L g y) :
    Isolated p.down z u K r := by
  obtain ⟨D,t⟩ := h.closed
  obtain ⟨c,b,a⟩ := h.guard
  exact ⟨.inl (by have := h.early;have := bound p.bit;omega),h.endpt,⟨D,t.down l p⟩,⟨c,b,a.down (by omega) p⟩⟩

variable {p : Peak A x L g y}
local notation "S" => Stretch.shift y (x-y)

theorem virt (h : Isolated A z u K r) (l : z < x) (v : Virtual p V) :
    Isolated V z u K r := by
  obtain ⟨D,t⟩ := h.closed
  obtain ⟨c,b,a⟩ := h.guard
  exact ⟨.inl (by have := h.early;have := bound p.bit;omega),h.endpt,⟨D,t.virt l v⟩,⟨c,b,a.virt (by omega) v⟩⟩

theorem moved (h : Isolated A z u K r) (w : A.n = x+1) (l : z ≤ x)
    (s : y < z) (v : Virtual p V) :
    Isolated V ((S).up z) ((S).up u) K ((S).up r) := by
  have b := (S).strict h.endpt
  rcases Nat.eq_or_lt_of_le l with eq|lt'
  · subst z
    exact last v.last ((S).mono (by have := h.early;omega)) b _
  have a := (S).strict (by have := h.early;omega : r < u)
  have yu := (h.avoid lt' p.bit).resolve_right (by omega)
  have v' := v.rebase w (Nat.lt_succ_self _) p.left
  have lin := Stretch.linear_shift y (x-y)
  have z' := lin.succ (Nat.le_of_lt s)
  have eu : (S).up (u-1) = (S).up u-1 := by
    have c := lin.succ (by omega : y ≤ u-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at c
    omega
  obtain ⟨D,t⟩ := h.closed
  have t' := t.mapped v' (lin.sub (by omega : y ≤ u-1))
  rw [z',eu] at t'
  refine ⟨.inl a,b,⟨D,t'⟩,?_⟩
  obtain ⟨c,cl,c'⟩ := h.guard
  rcases Nat.lt_or_ge r y with pr|pr
  · have e : (S).up r = r := push_left _ pr
    rw [e]
    exact ⟨c,Nat.le_trans cl (Nat.succ_le_succ (by
      change z ≤ push y (x-y) z; unfold push;split <;> omega)),c'.virt (by omega) v⟩
  · exact ⟨_,by rw [← z'];exact (S).mono cl,c'.mapped v' (lin.sub pr)⟩

theorem clear (h : Isolated A z u K r)
    (w : y = r → z < x) (v : Virtual p V)
    (e : (S).dn i = r) (b : Stop V (S) K i i) : i = (S).up r := by
  rcases b with a|a
  · rwa [e] at a
  rw [e] at a
  have z' := lt a
  have h' : r = y := by
    change pull y (x-y) i = r at e
    change i < push y (x-y) r at z'
    unfold pull at e;unfold push at z';split at e <;> split at z' <;> omega
  rw [h'] at h e
  have w' := w h'.symm
  rw [h'] at a z' ⊢
  obtain ⟨c,s,t⟩ := h.guard
  have lim := (t.check (by omega) (Nat.le_refl _) t.valid p.bit).2
  have v' := v.gap e z' a
  rw [e] at v'
  have f := p.right_low (Nat.le_refl _) v'
  have := p.root_le
  omega

end Isolated

end OneY.Normalization.Table
