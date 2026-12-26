import ScaleHeight

/-!
The leading degree bound survives arbitrary insertions, exact images, and projected columns.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
namespace Limited
variable (h : Limited A n)
include h

theorem part (s : Same B A B.n) : Limited B n :=
  fun ⦃_ _ _⦄ b => h ((s (bound b)).mp b)

theorem trim (m : Nat) : Limited (A.take m) n := fun ⦃_ _ _⦄ b => h b.2

theorem back (e : Ins B A a d) : Limited B n := by
  intro k i j b
  simpa only [Addr.height_map] using h (e.rel.mpr b)

theorem inserted (e : Ins A B a d) (b : Limited (B.take (a+d)) n) : Limited B n := by
  intro k i j v
  rcases Nat.lt_or_ge j (a+d) with y|y
  · exact b (show (B.take (a+d)) k i j from ⟨lt_min y (bound v),v⟩)
  have w : push a d (j-d) = j := by rw [push_right (by omega : a ≤ j-d)];omega
  rw [← w] at v
  obtain ⟨_,_,rfl,_,q⟩ := e.old v
  rw [Addr.height_map]
  exact h q

theorem paste (v : Limited F n) (p : Paste A F W a) : Limited W n :=
  h.inserted p.ins (by rw [p.prefix];exact v)

theorem with_peak (p : Peak B x K a) (w : B.n = x+1) (pre : Same B A x)
    (l : K.height ≤ n) : Limited B n := by
  intro k i j b
  have e := bound b
  rcases Nat.eq_or_lt_of_le (show j ≤ x by omega) with t|t
  · subst j
    rcases lt_or_ge i a with y|y
    · exact h ((pre p.left).mp ((p.before y).mp b).1)
    exact limited_loc (loc b) (fun ⦃_ _⦄ s => h ((pre (lt b)).mp s))
      (valid p.bit) (pos p.bit) (p.root_le.trans y) (p.high b).1 l
  exact h ((pre t).mp b)

theorem prefix_slide (s : Slide A B a d x) (z : Limited (B.take (a+d+1)) n) :
    Limited (B.take (x+d)) n := by
  intro k i j b
  induction j using Nat.strongRecOn generalizing i k with
  | ind j ih =>
    obtain ⟨u,v⟩ := b
    have len := lt_min_iff.mp u
    rcases Nat.lt_or_ge (a+d) j with y|y
    · have e : push a d (j-d) = j := by rw [push_right (by omega : a ≤ j-d)];omega
      have l := lt v
      obtain ⟨t,p,o⟩ := Span.push_range (show a < j-d by omega) (show i < push a d (j-d) by rw [e];exact l)
      have t' : j-d < x := by omega
      obtain ⟨c,g,w,r⟩ := s.back t' p o (show B k i (push a d (j-d)) by rw [e]; exact v)
      rcases c with ⟨rfl,_⟩|b
      · apply limited_loc (loc v)
          (fun ⦃_ _⦄ b => ih _ l ⟨l.trans u,b⟩)
          ((Addr.map_valid s.strict).mpr (valid w)) _ _ r
        · rw [Addr.height_map];exact h w
        · cases g <;> simp [Addr.map]; exact pos w rfl
        rw [Addr.q_map (pos w)]
        exact s.strict.monotone (le w)
      have h' := (s.strict p).trans_eq e
      exact ih _ h' ⟨h'.trans u,b⟩
    exact z (show (B.take (a+d+1)) k i j from ⟨lt_min (Nat.lt_succ_of_le y) (bound v),v⟩)
end Limited

theorem Slice.limit {p : Peak F x K y} (s : Slice p X Z B a d)
    (o : Limited X n) (e : Same F X x) : Limited F n := by
  apply o.with_peak p s.left e
  rcases s.classify with (q|⟨_,_,q,_⟩)|⟨_,q,_⟩
  · simpa only [Addr.height_map] using o q
  · exact o q
  rw [← Addr.height_lip (valid p.bit) (Table.pos q)]
  exact o q

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.limit
