import ScaleJoint

/-!
A high branch supplies either control of the adjusted clone or a virtual repetition. Its new copy still lies on the active path.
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
theorem TallAt.copy_cut (h : TallAt F a J x) (o : Ordered F) (p : Peak F x K y) :
    (∃ b M, p.down M a b ∧ (J < M) ∧
      (Touch F b x ∨ (b = x ∧ Touch p.down y x))) ∨
    (y = a ∧ (J < K)) := by
  obtain ⟨b,M,c,t,z,w⟩ := h.direct o
  rcases t with e|e
  · subst b
    by_cases u : p.down M a x
    · have l : y ≤ a := Nat.le_of_not_lt fun r' => c.last r' (touch p.bit)
      exact .inl ⟨x,_,u,w,.inr ⟨rfl,p.lower_touch l (touch u)⟩⟩
    obtain ⟨rfl,rfl⟩ := p.lost z u
    exact .inr ⟨rfl,w⟩
  exact .inl ⟨_,_,(p.down_same e.lt).mpr z,w,.inl e⟩

namespace Slice
variable {p : Peak F x K y}

theorem clone_earlier (h : Slice p T D Y a 1) (l : i < a) :
    T M i (a+1) ↔ T M i a :=
  (h.slide.late h.cut le_rfl l).trans (h.pre (Nat.lt_succ_self _)).symm

theorem clone_bound (h : Slice p T D Y a 1) (c : Clone F Y a J)
    (s : J < M) : ¬T M a (a+1) := by
  intro v
  have u := c.cap ((h.end' (Nat.succ_lt_succ h.cut)).mp v)
  exact s.not_ge u

theorem clone_power (h : Slice p T D Y a 1) (c : Clone F Y a J)
    (u : TallAt F a J x) (o : Ordered F) :
    Controlled F T a 1 ∨ (y = a ∧ ¬ T K a (a+1) ∧ Slide F T a 1 F.n) := by
  rcases u.copy_cut o p with ⟨b,M,w,g',z⟩|⟨e,e'⟩
  · exact .inl (split_control p h.left h.pre.symm (fun l => h.clone_earlier l)
      (by rw [h.width];have := h.cut;omega) w (h.clone_bound c g') z)
  have m := h.clone_bound c e'
  subst y
  have t := (h.hit (fun _ z => m (Table.lower z
    ((h.pre.loc (Nat.lt_succ_self _)).mpr (loc p.bit)) (Addr.lip_le _ _)))).resolve_right
    (fun w => m w.2.2.1)
  exact .inr ⟨rfl,m,by rw [h.left];exact h.exact_hit t⟩

theorem clone_path (h : Slice p T D Y a 1) (c : Clone F Y a J)
    (u : TallAt F a J x) (o : Ordered F) : Touch T (a+1) (x+1) := by
  by_cases z : Touch p.down a x
  · obtain ⟨k₀,w₀⟩ := z
    have t := touch (h.floor.carry (Nat.lt_succ_self _) w₀)
    rw [push_at,push_right (Nat.le_of_lt h.cut)] at t
    obtain ⟨j,l,e⟩ := h.above.promote h.start t
    rcases Nat.eq_or_lt_of_le l with f|f
    · rwa [f]
    have b := e.lt
    obtain ⟨M,w⟩ := o.interval u.path (by omega : a < j-1) (by omega)
    have v := h.slide.carry (show j-1 < x by omega) w
    rw [push_at,push_right (by omega : a ≤ j-1),Nat.sub_add_cancel (by omega)] at v
    exact (touch v).trans e
  have eq : y = a := Classical.byContradiction fun r' => z (p.survives u.path (Ne.symm r'))
  subst y
  obtain ⟨b,M,l,i',j',g'⟩ := u.direct o
  rcases i' with e|e
  · subst b
    obtain ⟨_,rfl⟩ := p.lost j' (fun v => z (touch v))
    have low := h.clone_bound c g'
    obtain t|⟨_,_,w,_⟩ := h.hit (fun _ z => low (Table.lower z
      ((h.pre.loc (Nat.lt_succ_self _)).mpr (loc p.bit)) (Addr.lip_le _ _)))
    · rw [push_at] at t; exact touch t
    exact False.elim (low w)
  exact False.elim (z (p.lower_touch (Nat.le_of_lt l.path.lt)
    (p.survives e (Nat.ne_of_gt l.path.lt))))

end Slice

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.clone_power
#print axioms OmegaY.Normalization.Scale.Table.Slice.clone_path
