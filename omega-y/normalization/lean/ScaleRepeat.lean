import ScalePower

/-!
Equality of the two prefix ranks in the immediate case, including equality with the controller.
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
theorem Virtual.more {p : Peak A x K a} (v : Virtual p T)
    (h : Slide T B (push a (x-a) a)
      (n*(push a (x-a) x-push a (x-a) a)) (push a (x-a) x+1)) :
    Slide A B a ((n+1)*(x-a)) (x+1) := by
  have z := v.packed.join h (fun _ t => Nat.lt_succ_of_le
    (v.packed.strict.monotone (Nat.le_of_lt_succ t)))
  rw [v.length,push_at,push_comp,Nat.add_comm (x-a),← Nat.succ_mul] at z
  exact z

theorem Peak.repeat_exists (p : Peak A x K a) (w : A.n = x+1) (n : Nat) :
    ∃ V, Tiles p.down V a x n ∧ V.n = border x a (n+1)+1 ∧
      Slide A V a ((n+1)*(x-a)) (x+1) ∧ V.rho = A.rho := by
  induction n generalizing A x K a with
  | zero =>
    obtain ⟨V,v,_⟩ := p.virtual_exists
    refine ⟨V,⟨v.start,?_⟩,?_,?_,v.equal w⟩
    · intro b l
      rw [Nat.eq_zero_of_le_zero l,zero_mul]
      exact v.start.symm.slide _
    · simpa [border] using v.width
    · simpa using v.packed
  | succ n ih =>
    obtain ⟨T,v,_⟩ := p.virtual_exists
    obtain ⟨V,t,l,h,e⟩ := ih v.peak v.last
    rw [v.border_eq] at l
    exact ⟨V,v.shift t,l,v.more h,e.trans (v.equal w)⟩

theorem Repeated.after (u : Repeated A X a d)
    (l : Rebase A B f (a+1)) (r : Rebase X Y f (a+1)) (lin : Linear f a)
    (same : Same Y B (f (a+1))) (b : Slide B Y (f a) d B.n) (wid : Y.n = B.n+d) :
    Y.rho = B.rho := by
  obtain ⟨x,K,n,Z,p,left,wide,t,s,eq,_⟩ := u
  have ax := p.left
  have h := l.inside (by rw [left];exact Nat.lt_succ_of_lt ax : a < A.n)
  apply le_antisymm
  · have end' := l.end_eq ax left
    have p' := l.peak ax p
    obtain ⟨V,v,z,j,rank⟩ := p'.repeat_exists end' n
    have sm : Same Y V (f (a+1)) := by
      rw [lin.succ le_rfl] at same ⊢
      exact same.trans ((v.start.restrict (Nat.succ_le_succ p'.left.le)).trans
        (p'.down_same.restrict p'.left)).symm
    have g := tiles_anchor p p' t v l.injects
      (by rw [z];exact Nat.lt_succ_of_lt (border_strict p'.left (Nat.lt_succ_self _)))
      r lin (by rw [wide,left];omega) eq s (fun _ _ => rfl) sm
    rw [← end'] at j
    exact le_trans (g.use (Same.refl _ _) b j (Same.refl _ _) wid
      (by rw [end',z];unfold border;omega) h).le rank.le
  apply Into.le
  refine b.into rfl ?_
  intro i li
  unfold push; split <;> omega

theorem Repeated.equal (u : Repeated A X a d) : X.rho = A.rho := by
  obtain ⟨x,K,n,Z,p,left,wide,t,s,eq,body⟩ := u
  obtain ⟨V,v,w,z,e⟩ := p.repeat_exists left n
  have ad := p.left
  have k := border_succ ad n
  have dl : d = (n+1)*(x-a) := by omega
  rw [← dl] at z
  rw [left] at body
  have r := v.agree t ad
  rw [← eq] at r
  have q := slide_same body z ad.le (s.trans r.symm)
  exact congrArg Table.rho (q.eq (by omega) (by unfold border at w;omega)) |>.trans e

theorem Plan.equal_at_floor {g : Gate A} (p : Plan g) (t : p.old.down = p.D) :
    g.X.rho = p.F.rho := by
  rcases p.powered with h|h
  · exact (p.slice.immediate p.old t).1.equal h (g.clash.root p.active)
  exact h.equal

theorem Plan.terminal {g : Gate A} (p : Plan g) (w : A.n = g.last+1)
    (t : p.old.down = p.D) : Change A p.F g.x := by
  have e := g.start.eq w g.clash.width
  have l : g.x+1 ≤ g.last+1 := Nat.succ_le_succ (Nat.le_add_right _ _)
  have s := g.start.symm.restrict l
  exact ⟨p.ordered,p.same.trans (s.restrict (Nat.le_succ _)),s.short p.higher,(p.equal_at_floor t).symm.trans
    (congrArg Table.rho e.symm)⟩

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Repeated.after
#print axioms OmegaY.Normalization.Scale.Table.Plan.equal_at_floor
#print axioms OmegaY.Normalization.Scale.Table.Plan.terminal
