import ScaleLowMap

/-!
Exact rank comparisons through copies, for both a linearly matched root and a return to the old anchor.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem copies_le (p : Peak A x K y) (u : Peak X x₀ L z)
    (w : A.n = x+1) (w' : X.n = x₀+1)
    (h : ∀ {B C n}, Tiles p.down B y x n → Tiles u.down C z x₀ n →
      ∃ f : ℕ → ℕ, Span B C f (border x y n+1) ∧ f (border x y n) = border x₀ z n) :
    A.rho ≤ X.rho := by
  apply le_of_children
  intro D a
  obtain ⟨n,B,t,l,b⟩ := p.at_end w a
  obtain ⟨E,e,m,C,c,j⟩ := u.move w' n
  obtain ⟨g,gv,eq⟩ := h t c
  suffices Into D E from lt_of_le_of_lt this.le (step_lt e)
  refine ⟨g,?_,fun h _ => gv.strict h,?_⟩
  · intro i r'
    rw [m,← eq]; exact gv.strict (l ▸ r')
  · intro k i a t' f
    have qa : a < border x y n := l ▸ t'
    exact (j (by rw [← eq]; exact gv.strict qa)).mpr
      (gv.carry (Nat.lt_succ_of_lt qa) ((b qa).mp f))

theorem aligned_le (p : Peak A x K y) (u : Peak X (f x) L (f y))
    (w : A.n = x+1) (w' : X.n = f x+1) (l : Linear f y)
    (h : Span p.down u.down f (x+1)) : A.rho ≤ X.rho :=
  copies_le p u w w' (fun t c => ⟨f,t.exact p u l h c,linear_border l p.left _⟩)

theorem low_le (p : Peak A x K y) (u : Peak X (x+d) L y)
    (w : A.n = x+1) (w' : X.n = x+d+1)
    (link : u.down L y (y+d)) (h : Slide p.down u.down y d (x+1))
    (pre : Same p.down u.down (y+1)) : A.rho ≤ X.rho := by
  apply copies_le p u w w'
  intro B C n t c
  obtain ⟨f,g,z,_⟩ := low_map p u link h pre t c
  exact ⟨f,g,z⟩

theorem aligned_inside (p : Peak A x K y) (u : Peak X (x+d) L (μ y))
    (w : A.n = x+1) (w' : X.n = x+d+1) (l : a ≤ y)
    (h : Slide p.down u.down a d (x+1)) : A.rho ≤ X.rho := by
  have q : μ x = x+d := push_right (l.trans p.left.le)
  revert u
  rw [← q] at w' ⊢
  exact fun v t => aligned_le p v w w' ((linear_shift _ _).sub l) t

theorem Peak.includes (v : Peak X j K y) (u : X h i j) : h < K ∨ (h = K ∧ i ≤ y) := by
  rcases (v.high u).1.eq_or_lt with e|l
  · exact .inr ⟨e,(v.high u).2 e⟩
  exact .inl l

theorem Peak.ascent (v : Peak X j L y) (u : v.down h i j) (l : h ≤ L) :
    X h i j := by
  rcases lt_or_ge i y with z|z
  · exact (branch v.bit z l).mpr ((v.left_iff z).mp u)
  exact ((v.right_iff z).mp u).1

theorem aligned_outside (p : Peak A x K y) (u : Peak X (x+d) L (μ y))
    (w : A.n = x+1) (w' : X.n = x+d+1) (l : y < a) (ax : a < x)
    (h : Slide p.down u.down a d (x+1)) : A.rho ≤ X.rho := by
  have fy := push_left (d:=d) l
  have fx := push_right (d:=d) ax.le
  have q : K.map (μ) = K := map_left (valid p.bit) ((size p.bit).trans l)
  have e : K = L := by
    have h₁ : Loc A y L := by
      have w₁ : Loc X (μ y) L := loc u.bit
      have w₂ : Loc u.down (μ y) L := (u.down_same.loc u.left).mpr w₁
      have k := (le u.bit).trans_eq fy
      have e := map_left (d:=d) (valid u.bit) ((Addr.size_eq (Table.pos u.bit)).trans_le (k.trans_lt l))
      apply (p.down_same.loc p.left).mp
      apply (h.loc_iff (Nat.lt_succ_of_lt p.left)).mp
      rwa [e]
    apply le_antisymm
    · by_contra! s
      have v := h.carry (Nat.lt_succ_self _) (p.edge_iff.mpr ⟨h₁,s⟩)
      rw [fx,map_left h₁.valid ((Addr.size_eq h₁.pos).trans_le (h₁.root.trans_lt l))] at v
      exact (lt_irrefl L) (u.edge_iff.mp v).2
    by_contra! s
    have t := (h.loc_map (Nat.lt_succ_of_lt p.left)
      ((p.down_same.loc p.left).mpr (loc p.bit)))
    have v : u.down (K.map (μ)) (μ y) (μ x) := by
      rw [fx]
      exact u.edge_iff.mpr ⟨(u.down_same.loc u.left).mp t,q.trans_lt s⟩
    exact (lt_irrefl K) (p.edge_iff.mp (h.reflect (Nat.lt_succ_self _) v)).2
  subst L
  apply Into.le
  refine ⟨μ,?_,fun r _ => h.strict r,?_⟩
  · intro i t
    rw [w']
    exact Nat.lt_succ_of_le (((pushMono a d).monotone (by omega : i ≤ x)).trans_eq fx)
  intro g i j t v
  rcases (show j ≤ x by omega).eq_or_lt with rfl|z
  · rw [fx]
    by_cases z : i = y ∧ g = K
    · rw [z.1,z.2,q];exact u.bit
    have s := h.carry (Nat.lt_succ_self _) (p.persist v z)
    rw [fx] at s
    exact u.ascent s ((shiftMono a d).monotone (p.high v).1 |>.trans_eq q)
  rw [← u.down_same ((h.strict z).trans_eq fx)]
  exact h.carry (Nat.lt_succ_of_lt z) ((p.down_same z).mpr v)

theorem Pattern.lower {p : Peak A x K y} {u : Peak X (x+d) L z} (b : Pattern p u a) :
    A.rho ≤ X.rho := by
  rcases b.pos with rfl|⟨rfl,rfl⟩
  · rcases lt_or_ge y a with l|l
    · exact aligned_outside p u b.left b.right l b.cut b.lowered
    exact aligned_inside p u b.left b.right l b.lowered
  exact low_le p u b.left b.right (b.join rfl rfl) b.lowered
    ((p.down_same.restrict b.cut).trans (b.pre.symm.trans (u.down_same.symm.restrict
      (b.cut.trans_le (Nat.le_add_right _ _)))))

theorem Slice.lower_bound {p : Peak A x K y} (t : Slice p X D Y a d)
    (o : Ordered A) (w : D.n = x+d+1) : A.rho ≤ X.rho := by
  revert t
  apply X.last_induction (x+d)
  · intro B z s
    obtain ⟨_,_,_,e,_⟩ := s.above.witness
    exact (z e).elim
  intro B g i q ih s
  rcases s.step_or_equal q o w with h|v
  · exact (s.immediate q h).1.lower
  exact (ih v).trans (desc_lt (q.desc s.width)).le

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Pattern.lower
#print axioms OmegaY.Normalization.Scale.Table.Slice.lower_bound
