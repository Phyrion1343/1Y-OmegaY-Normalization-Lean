import Raise
import Propagate

/-! # Lifting a lower bound through the low-return branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y : Table} {x a d K r i k q : Nat} {f : Stretch}

local notation "H" => Stretch.shift a d

theorem low_seam (p : Peak A x K r a) (z : Slide p.down B a d (x+1))
    (b : B k q i (x+d)) :
    p.down k (pull a d q) (pull a d i) x := by
  have e : (H).up x = x+d := push_right _ (Nat.le_of_lt p.left)
  rw [← e] at b
  exact z.under b (Nat.lt_succ_self _) (Stretch.shift_thin p.left _ (lt b))

theorem low_raise (p : Peak A x K r a) (z : Slide p.down B a d (x+1))
    (dp : 0 < d) (link : B K r a (a+d)) (s : Same B p.down (a+1)) :
    CanRaise B (x+d) K r a := by
  have ra := p.root_le
  have ax := p.left
  have e : push a d x = x+d := push_right _ (Nat.le_of_lt ax)
  have sd : Same B A (a+1) := s.trans (p.down_same.restrict ax)
  refine ⟨ra,fun t => source link t,by omega,?_,?_,?_,?_⟩
  · intro k q i l
    by_cases u : q ≤ i
    · have h := shift_image (k:=k) (q:=q) (i:=i) z (Nat.lt_succ_self x)
      rw [e,push_left _ l,push_left _ (by omega : q < a)] at h
      exact (h.trans (p.left_iff l)).trans (sd (Nat.lt_succ_self _)).symm
    exact iff_of_false (fun t => u (le t)) (fun t => u (le t))
  · intro k q i l t
    rcases p.right_low (pull_after l d) (low_seam p z t) with h|⟨v,b⟩
    · exact .inl h
    exact .inr ⟨v,by unfold pull at b;split at b <;> omega⟩
  · intro q b
    have t := lt b
    rw [← e,shift_middle z (Nat.lt_succ_self _) ax (Nat.le_refl _)
        (by omega : a < a+d),pull_left _ (by omega : q ≤ a)]
    exact ⟨refine link b,(p.right_iff (Nat.le_refl _)).mpr
      ⟨refine p.bit ((sd (by omega : r < a+1)).mp b),by omega⟩⟩
  · intro k l
    rw [← e,shift_middle z (Nat.lt_succ_self _) ax (Nat.le_refl _)
      (by omega : a < a+d),pull_left _ (Nat.le_refl _)]
    exact ⟨layer link l,(p.right_iff (Nat.le_refl _)).mpr ⟨layer p.bit l,by omega⟩⟩

/-- Propagate a demanded image through both stop conditions in the
old prefix, which the target agrees with. -/
theorem carry_admit (h : Admit A f k q i) (l : f.dn i < x) (t : q ≤ i)
    (s : Same X A (f x)) (b : X k (f (f.dn q)) (f (f.dn i)) (f x)) :
    X k q i (f x) := by
  have v : X k q (f (f.dn i)) (f x) := by
    rcases h.1 with u|u
    · exact Eq.mp (congrArg (fun q' => X k q' (f (f.dn i)) (f x)) u.symm) b
    · exact refine b ((s (f.strict (Nat.lt_of_le_of_lt (f.dn_mono t) l))).mpr u)
  rcases h.2 with u|u
  · exact Eq.mp (congrArg (fun i' => X k q i' (f x)) u.symm) v
  · exact trans ((s (f.strict l)).mpr u) v

theorem low_target (p : Peak A x K r a) (z : Slide p.down B a d (x+1))
    (t : Same X B (x+d)) (l : a ≤ i) (b : B k q i (x+d))
    (img : ∀ {k q i}, a ≤ i → p.down k q i x →
      X k (push a d q) (push a d i) (x+d)) : X k q i (x+d) := by
  have e : (H).up x = x+d := push_right _ (Nat.le_of_lt p.left)
  rw [← e] at t b ⊢
  have w := Stretch.shift_thin p.left d (lt b)
  obtain ⟨h,u⟩ := (z (Nat.lt_succ_self _) w).mp b
  apply carry_admit h w (le b) t
  rw [e]
  exact img (pull_after l d) u

/-- This version of the low-return lower bound needs only inequalities
in the last column. It covers a larger column and a surviving D column. -/
structure LowCover (p : Peak A x K r a) (X : Table) (d : Nat) : Prop where
  before : Same X A (a+1)
  slide : Slide A X a d x
  link : X K r a (a+d)
  hit : X K r a (x+d)
  image : ∀ {k q i}, a ≤ i → p.down k q i x →
    X k (push a d q) (push a d i) (x+d)

theorem LowCover.le {p : Peak A x K r a} (z : LowCover p X d) (w : A.n = x+1) :
    A.rho ≤ X.rho := by
  have l := p.left
  have dp := lt z.link
  obtain ⟨B,t,b,g⟩ := (z.slide.congr p.down_same.symm).extend (Nat.le_refl _)
  have e : (H).up x = x+d := push_right _ (Nat.le_of_lt l)
  rw [e] at t g
  have j := (t.restrict (by omega : a+1 ≤ x+d)).trans
    (z.before.trans (p.down_same.symm.restrict l))
  have v := (t (by omega : a+d < x+d)).mpr z.link
  have r' := low_raise p b (by omega) v j
  have left : A.rho ≤ r'.result.rho := by
    apply low_le p r'.peak w rfl
    · rw [r'.undo g];exact v
    · rw [r'.undo g];exact b
    · rw [r'.undo g];exact j.symm
  have pr : Proxy r'.peak X id r := by
    refine ⟨z.hit,?_⟩
    intro k q i a' h
    refine ⟨?_,r'.peak.right_low a' h⟩
    rw [r'.undo g] at h
    exact low_target p b t.symm a' h z.image
  exact le_trans left (pr.le _ rfl (fun ⦃_ _⦄ h => h) (fun _ h ⦃_ _ _⦄ o =>
    (t h).mp ((put_same r'.fits h).mp o)))

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.LowCover.le
