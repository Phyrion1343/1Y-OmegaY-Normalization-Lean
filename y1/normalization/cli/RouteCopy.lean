import Y1Normalization

/-! # Compressed evaluation of a prefix of an actual lifted expansion
Only the requested columns are materialized, even when the full copy count
or the entries are very large. The proof compares with OneY.Numeric.expand. -/
namespace OneY.Normalization.Machine
open Table Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {A Z : Table} {M : Mat} {m x t a b k n K r : Nat} {s : Expr} {z : RootAddress}

/-- Starting with the first seam, fill successive columns of the copies. -/
def extendBy (M : Mat) (a m : Nat) : Nat → Stored Mat
  | 0 => ⟨M⟩
  | k+1 =>
    let U := (extendBy M a m k).get
    let t := m+1+k
    ⟨setAt U t (memo t (predict U a m t)).get⟩

theorem extendBy_ok (u : Shows Z M (m+1)) (v : Tiles A Z a m n)
    (l : a < m) (b : m+k ≤ border m a n) :
    Shows Z (extendBy M a m k).get (m+1+k) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    have w := ih (by omega)
    simp only [extendBy,memo_eq]
    exact w.set (predict_column w v l (by omega) (by omega))

def copyPart (M : Mat) (m a t : Nat) : Mat :=
  let D := setAt M m (memo m (lower M m (M m))).get
  (freeze (extendBy D a m (t-(m+1))).get t).get

theorem copyPart_ok (p : Peak A m K r a) (u : Shows A M (m+1))
    (v : Tiles p.down Z a m n) (b : t ≤ border m a n) :
    Shows Z (copyPart M m a t) t := by
  have e := u.trim (Nat.le_succ m)
  have d := (u.change p.down_same (Nat.le_succ m)).set
    (lower_column e (u (Nat.lt_succ_self m)) p)
  have w := d.change v.start le_rfl
  rw [copyPart]
  simp only [memo_eq,freeze_eq]
  have g := border_ge m a n
  exact (extendBy_ok (k:=t-(m+1)) w v p.left (by omega)).trim (by omega)

theorem part_values (h : Bad s z) (u : Shows (code s) M (length s))
    (b : t ≤ border (length s-1) z.column n) :
    decodeFast (copyPart M (length s-1) z.column t) t = (expand s n).values.take t := by
  have b' : t ≤ length (expand s n) := by rwa [Bad.size h]
  have w : length s-1+1 ≤ length s := by have := Bad.nonempty h; omega
  have v := copyPart_ok (Bad.peak h) (u.trim w) (Bad.tiles h n) b
  have c : Shows (code ((expand s (n+1)).take t)) (copyPart M (length s-1) z.column t) t := by
    rw [code_take]
    exact v.change (take_same _ _) le_rfl
  have y := expandValues_nested_take s.values s.legal (Nat.le_succ n)
  have e : (expand s (n+1)).take t = (expand s n).take t := by
    apply Expr.ext
    change ((expand s (n+1)).values).take t = ((expand s n).values).take t
    change (expand s (n+1)).values.take (length (expand s n)) = (expand s n).values at y
    conv_rhs => rw [← y]
    rw [List.take_take,min_eq_left b']
  rw [e] at c
  have p := length_take (expand s n) t b'
  have q := decode_ok (e:=(expand s n).take t) (M:=copyPart M (length s-1) z.column t)
    (by rwa [p])
  rw [p] at q
  rw [decodeFast_eq]
  exact q

end OneY.Normalization.Machine
