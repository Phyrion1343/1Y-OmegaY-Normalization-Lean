import ScaleStricter

/-!
Taking a subsequence closed under incoming ancestors. All address letters are recovered from the same closure.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e K y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
def Closed (B : Table) (f : ℕ → ℕ) : Prop :=
  ∀ ⦃g i j⦄, B g i (f j) → ∃ t, i = f t

def collect (B : Table) (f : ℕ → ℕ) : Bits := fun h i j => B (h.map f) (f i) (f j)

theorem Closed.oldLoc (c : B.Closed f) (v : Loc B (f i) g) : ∃ h : Addr, g = h.map f := by
  induction g generalizing i with
  | sky => exact ⟨.sky,rfl⟩
  | tip P j k ih =>
    have y : ∃ t, j = f t := by
      rcases v.atCol with e|⟨Q,d,y,_⟩
      · exact c e
      simp only [Addr.tip.injEq] at y
      exact ⟨i,y.2.1⟩
    obtain ⟨t,rfl⟩ := y
    rcases v.prefix with rfl|e
    · exact ⟨.tip .sky t k,rfl⟩
    obtain ⟨h,rfl⟩ := ih (dest e)
    exact ⟨.tip h t k,rfl⟩

theorem Closed.old (c : B.Closed f) (v : B g i (f j)) : ∃ h : Addr, ∃ t, g = h.map f ∧ i = f t := by
  obtain ⟨t,rfl⟩ := c v
  obtain ⟨h,e⟩ := c.oldLoc (loc v)
  exact ⟨h,t,e,rfl⟩

theorem collect_loc (y : StrictMono f) :
    Loc (collect B f) i h ↔ Loc B (f i) (h.map f) := by
  cases h with
  | sky =>
    refine iff_of_false ?_ (fun e => e.pos rfl)
    intro v
    rcases v.atCol with p|⟨P,k,e,_⟩
    · exact pos p rfl
    cases e
  | tip P t k =>
    constructor
    · intro s
      refine ⟨(Addr.map_valid y).mpr s.valid,?_⟩
      rcases s.atCol with u|⟨Q,d,e,b⟩
      · exact .inl u
      cases e
      refine .inr ⟨_,_,rfl,?_⟩
      rcases b with rfl|b
      · exact .inl rfl
      rw [Addr.q_map (show P ≠ .sky from fun h => pos b (by rw [h];rfl))]
      exact .inr b
    intro s
    refine ⟨(Addr.map_valid y).mp s.valid,?_⟩
    rcases s.atCol with u|⟨Q,d,e,b⟩
    · exact .inl u
    simp only [Addr.map_tip,Addr.tip.injEq] at e
    obtain ⟨rfl,t',rfl⟩ := e
    obtain rfl := y.injective t'
    refine .inr ⟨_,_,rfl,?_⟩
    by_cases o : P = .sky
    · exact .inl o
    rw [Addr.q_map o] at b
    exact .inr (b.resolve_left (fun e => o (Addr.map_eq_sky.mp e)))

theorem Closed.dom (c : B.Closed f) (y : StrictMono f)
    (p : Dom (col B (f j)) (col B (f i)) (f i)) :
    Dom (col (collect B f) j) (col (collect B f) i) i := by
  intro r h l a b
  obtain ⟨t,g,rt,ti,v,z⟩ := p (y l) a b
  obtain ⟨u,k,rfl,rfl⟩ := c.old v
  exact ⟨k,u,y.lt_iff_lt.mp rt,y.lt_iff_lt.mp ti,v,z⟩

theorem Closed.fits (c : B.Closed f) (y : StrictMono f) (j : ℕ) :
    Fits (collect B f) j (col (collect B f) j) := by
  refine ⟨fun ⦃_ _⦄ e => ⟨(collect_loc y).mpr (loc e),y.lt_iff_lt.mp (lt e)⟩,
    fun ⦃_ _ _ _⦄ e l u => branch e (y l) ((Addr.strict y).monotone u),
    fun ⦃_ _ _⦄ e v l => lower e ((collect_loc y).mp v) ((Addr.strict y).monotone l),
    ?_,fun ⦃_ _⦄ e => c.dom y (order e)⟩
  exact ((B.finite (f j)).preimage (Addr.strict y).injective.injOn).subset
    (by rintro g ⟨i,u⟩; exact ⟨f i,u⟩)

def Closed.pick (c : B.Closed f) (y : StrictMono f) (n : ℕ) : Table :=
  ofColumns n (collect B f) (fun j _ => c.fits y j)

theorem Closed.span (c : B.Closed f) (y : StrictMono f)
    (img : ∀ ⦃h i j⦄, j < n → (B (h.map f) (f i) (f j) ↔ A h i j)) :
    A.Span B f n := by
  refine ⟨y,fun l v => (img l).mpr v,?_,?_⟩
  · intro g i t j l u o v
    obtain ⟨h,b,rfl,rfl⟩ := c.old v
    obtain rfl := (Group.last y b).unique o
    exact ⟨.self (loc v),h,(img l).mp v,le_rfl⟩
  intro i u g v
  obtain ⟨h,rfl⟩ := c.oldLoc v
  have r : Loc A i h :=
    (Loc.transfer (column_eq (fun _ _ => img u) :
      col (collect B f) i = col A i)).mp ((collect_loc y).mpr v)
  exact ⟨h,r,Round.same y r.valid⟩

end Table

end OmegaY.Normalization.Scale
