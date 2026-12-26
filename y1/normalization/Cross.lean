import Pivot

/-! # Crossing the reference rows in the low-return case -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A D X Y : Table} {x K r y a d k q i j : Nat}

namespace Slice
variable {p : Peak A x K r y}
local notation "H" => Stretch.shift a d

/-- A row at least as high can be read at the required lower row
whenever this row is already present at or to the left of i. -/
theorem use_height {v : Nat} (b : X K r a v) (e : X k q i v) (l : a ≤ i)
    (z : ¬ (k < K ∨ k = K ∧ q < r)) : X K r i v := by
  rcases Nat.lt_trichotomy k K with h|h|h
  · exact False.elim (z (.inl h))
  · subst k
    rcases Nat.eq_or_lt_of_le (by omega : r ≤ q) with g|g
    · rwa [g]
    exact refine e (prior (root b) (root e) g)
  have w := layer e h
  rcases Nat.eq_or_lt_of_le (Nat.le_trans (le b) l) with g|g
  · rw [g];exact w
  exact refine w (prior (root b) w g)

/-- Move a lower-row path on to v through the available higher row. -/
theorem across {b v : Nat} (l : X K r a b) (e : X k q i b)
    (h : b = v ∨ X K r b v) (z : k < K ∨ k = K ∧ q < r) : X k q i v := by
  rcases h with rfl|u
  · exact e
  apply trans e
  rcases z with z|⟨rfl,z⟩
  · exact refine (layer u z) (root e)
  exact refine u (prior (root e) (root l) z)

variable {b : Nat} {v : Peak A x K r a}

theorem through (t : Slice v X D Y a d) (h : X K r a b) (w : b = a+d ∨ X K r b (a+d))
    (l : a ≤ i) (u : X k q i b) (z : k < K ∨ k = K ∧ q < r) :
    D k q i (x+d) := by
  have g := across h u w z
  have e := t.filled l g
  have low : k < K ∨ k = K ∧ pull a d q < r := by
    rcases z with z|⟨rfl,z⟩
    · exact .inl z
    · exact .inr ⟨rfl,by rw [pull_left _ (Nat.le_trans (Nat.le_of_lt z) v.root_le)];exact z⟩
  have u' := bit_below t.pre (Nat.lt_succ_self _) e v.bit
    (low.imp_right (fun z => ⟨z.1,Nat.le_of_lt z.2⟩))
  rw [← show push a d x = x+d from t.fx]
  exact (shift_middle t.floor (Nat.lt_succ_self _) t.cut l (lt g)).mpr
    ⟨(t.start t.anchor).mpr g,(v.right_iff (Nat.le_refl _)).mpr ⟨u',by omega⟩⟩

theorem cross (t : Slice v X D Y a d) (g : Diff D X (x+d) i) (l : a ≤ i)
    (h : X K r a b) (w : b = a+d ∨ X K r b (a+d)) (ib : i < b) : X K r a (x+d) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have bv : b ≤ a+d := w.elim (fun e => Nat.le_of_eq e) (fun e => Nat.le_of_lt (lt e))
    obtain ⟨k,q,c,e⟩ := g.bit
    by_cases j : X k q i b
    · have y' := use_height h j l (fun z => e (t.through h w l j z))
      have z' := bit_below (Same.refl X b) ib y' c
        (by by_cases z : k < K ∨ k = K ∧ q < r
            · exact False.elim (e (t.through h w l j z))
            · omega)
      rcases Nat.eq_or_lt_of_le l with l'|l'
      · rw [l'];exact z'
      exact trans ((branch y' l').mp h) z'
    obtain ⟨m,k',q',im,mb,f,u⟩ := t.ordered (Nat.lt_of_le_of_lt bv t.anchor) ib c j
    have z := use_height h f (Nat.le_trans l (Nat.le_of_lt im)) (fun z =>
      u ((g.right im).mp (t.through h w (Nat.le_trans l (Nat.le_of_lt im)) f z)))
    exact ih m mb ((branch z (Nat.lt_of_le_of_lt l im)).mp h)
      (.inr (w.elim (by rintro rfl; exact z) (trans z))) im

theorem low_left (t : Slice v X D Y a d) (l : i < a) :
    D k q i (x+d) ↔ X k q i a := by
  by_cases e : q ≤ i
  · have z := shift_image (i:=i) (q:=q) (k:=k) t.floor (Nat.lt_succ_self _)
    rw [push_left d l,push_left d (by omega : q < a),
      show push a d x = x+d from t.fx,v.left_iff l] at z
    exact z.trans (t.pre (Nat.lt_succ_self _)).symm
  exact iff_of_false (fun h => e (le h)) (fun h => e (le h))

theorem low_hit (t : Slice v X D Y a d) (h : X K r a (a+d)) :
    X K r a (x+d) := by
  obtain ⟨i,g⟩ := t.above.diff
  have il : a ≤ i := by
    apply Nat.le_of_not_lt
    intro l
    obtain ⟨_,_,b,e⟩ := g.bit
    have ax := Nat.lt_trans (lt h) t.anchor
    obtain ⟨j,_,_,e',s,p',r'⟩ := t.ordered ax l b (fun a' => e ((t.low_left l).mpr a'))
    exact r' ((g.right e').mp ((t.low_left s).mpr p'))
  have z := t.changed g
  change i ≤ push a d a at z
  rw [push_base] at z
  rcases Nat.eq_or_lt_of_le z with e|e
  · subst i
    obtain ⟨k,q,b,w⟩ := g.bit
    rw [← push_base a d] at b w
    obtain ⟨rfl,v',q'⟩ := t.at_root b w
    apply trans h
    rcases t.saturated_row b v' q' with u|⟨eq,_,u⟩
    · change X k (push a d r) (push a d a) (x+d) at u
      rw [push_base] at u
      rcases Nat.eq_or_lt_of_le v.root_le with rfl|r'
      · rw [push_base] at u;exact refine u h
      · rwa [push_left _ r'] at u
    · change X k a (push a d a) (x+d) at u
      rw [push_base] at u
      rwa [eq]
  · exact t.cross g il h (.inl rfl) e

end Slice

end OneY.Normalization.Table
