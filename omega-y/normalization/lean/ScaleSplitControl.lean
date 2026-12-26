import ScaleClone

/-!
A high reference on the current branch suffices to absorb a single bounded clone.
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
variable {N M' : Addr}
theorem select_peak (w : A.n = x+1) (b : A K y x) :
    ∃ U, U.n = x+1 ∧ Same U A x ∧ Peak U x K y ∧ Comes U A := by
  revert w b
  apply A.last_induction x
  · exact fun _ z _ v => (z v).elim
  intro B L j p ih w v
  by_cases e : y = j ∧ K = L
  · obtain ⟨rfl,rfl⟩ := e
    exact ⟨B,w,.refl _ _,p,.refl _⟩
  obtain ⟨U,n,h,q,l⟩ := ih p.down_n (p.persist v e)
  exact ⟨U,n,h.trans p.down_same,q,l.trans (.inr (p.desc w))⟩

theorem split_route (p : Peak G b K a) (pre : Same X G (a+1))
    (col : ∀ {k i}, i < a → (X k i (a+1) ↔ X k i a))
    (weak : ¬ X K a (a+1)) : Route X p.down a 1 b := by
  let f : ℕ → ℕ := fun i => if i ≤ a then i else b
  have ab := p.left
  have g : ∀ {i}, i ≤ a → f i = i := fun l => if_pos l
  have fb : f (a+1) = b := if_neg (by omega)
  refine ⟨f,fb,fun _ e => g (Nat.le_of_lt_succ e),?_,?_⟩
  · intro i j l u
    unfold f; split <;> split <;> omega
  intro k i j l e
  have ij := lt e
  rw [g (by omega : i ≤ a),Addr.fixed (valid e) (f:=f)
    (fun i l => g (Nat.le_of_lt_succ (l.trans_le ((size e).trans (by omega)))))]
  rcases (Nat.le_of_lt_succ l).eq_or_lt with eq|t
  · subst j; rw [fb]
    rcases (show i ≤ a by omega).eq_or_lt with rfl|u
    · exact p.edge_iff.mpr ⟨(pre.loc (Nat.lt_succ_self _)).mp (loc e),
        lt_of_not_ge (fun q => weak (lower e ((pre.loc (Nat.lt_succ_self _)).mpr (loc p.bit)) q))⟩
    exact (p.left_iff u).mpr ((pre (Nat.lt_succ_self _)).mp ((col u).mp e))
  rw [g (Nat.le_of_lt_succ t)]
  exact (p.down_same (by omega : j < b)).mpr ((pre t).mp e)

theorem split_control (p : Peak F x L y) (w : F.n = x+1)
    (pre : Same F X (a+1)) (col : ∀ {k i}, i < a → (X k i (a+1) ↔ X k i a))
    (dx : a+1 < X.n) (high : p.down K a b) (weak : ¬ X K a (a+1))
    (cut : Touch F b x ∨ (b = x ∧ Touch p.down y x)) :
    Controlled F X a 1 := by
  have ab := lt high
  have bx := bound high
  rw [p.down_n] at bx
  have z : (p.down.take (b+1)).n = b+1 := by rw [take_n,p.down_n,Nat.min_eq_left (by omega)]
  obtain ⟨G,v,c,q,t⟩ := select_peak z (take_bit.mpr ⟨Nat.lt_succ_self _,high⟩)
  have cap : Desc G F := by
    have n := desc_prefix (p.desc w) (by rw [p.down_n]; omega : b+1 ≤ p.down.n)
    rcases t with rfl|t
    · exact n
    · exact Relation.TransGen.trans t n
  have init : Same F G b := ((p.down_same.symm.restrict (by omega)).trans
      ((take_same _ _).symm.restrict (by omega))).trans c.symm
  have u := Supply.of_desc (p:=p) cap (by omega : b ≤ G.n) init w cut
  have e := split_route q (pre.symm.trans (init.restrict ab)) col weak
  apply u.via q v ab (Nat.le_refl _) dx (Tiles.initial q.down a b)
  simpa [border] using e

theorem Route.anchor (r : Route X G a d x)
    (t : Same V G (x+1)) (l : a ≤ x) : Pin X V a d (x-a) := by
  obtain ⟨f,e,p,h,g⟩ := r
  refine ⟨f,by omega,fun _ l => p _ (Nat.lt_succ_of_lt l),h,?_⟩
  intro k i j u z
  have j' : f j ≤ x := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with b|b
    · rw [b,e]
    · have := h b (Nat.le_refl _); omega
  exact (t (Nat.lt_succ_of_le j')).mpr (g u z)

theorem split_high (p : Peak F x K a) (w : F.n = x+1)
    (pre : Same F X (a+1)) (col : ∀ {k i}, i < a → (X k i (a+1) ↔ X k i a))
    (weak : ¬ X K a (a+1)) (wide : X.n = F.n+1) (t : Slide F X a 1 F.n) :
    X.rho = F.rho := by
  obtain ⟨V,v,_⟩ := p.virtual_exists
  have q := (split_route p pre.symm col weak).anchor v.start (Nat.le_of_lt p.left)
  have l := p.left
  have v' : Slide F V a (x-a) F.n := by rw [w]; exact v.packed
  have r' := q.use (Same.refl _ _) t v' (Same.refl _ _) wide
    (by rw [v.width,w]; omega) (by omega)
  refine le_antisymm (le_trans r'.le (le_of_eq (v.equal w))) ?_
  apply Into.le
  apply Span.into t rfl
  intro i h
  unfold push; split <;> omega

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.split_control
#print axioms OmegaY.Normalization.Scale.Table.split_high
