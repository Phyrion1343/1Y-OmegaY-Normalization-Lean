import OmegaLookup

/-!
# Components of the native ω-Y mountain below ω²

A physical height alone is not a row name. Its component starts at a
column where that height is ready, but is not itself a real node. The
component is named by the ω coefficient and that column.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Short (a : Row) : Prop := ∀ t, 1 < t → a.coeff t = 0
def Port (F : Frame) (a : Row) (q : Fin F.width) : Prop :=
  Ready F a q ∧ ¬ Occurs F q a

/-- Decompose a path at a specified ancestor, including its own root. -/
structure Trace (F : Frame) (a : Row) (q i j : Fin F.width) : Prop where
  port : Port F a q
  left : q = i ∨ Path F a q i
  right : Path F a i j

def Bit (F : Frame) (k q i j : Nat) : Prop :=
  ∃ (r x y : Fin F.width) (a : Row), r.val = q ∧ x.val = i ∧ y.val = j ∧
    Short a ∧ a.coeff 1 = k ∧ Trace F a r x y

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

theorem Short.mono (s : Short b) (l : a ≤ b) : Short a :=
  (Small.mono (show Small 1 (b.coeff 1) b from ⟨s,le_rfl⟩) l le_rfl).1

theorem Short.stem (s : Short a) (t : Short b) : Stem 1 a b :=
  fun _ h => (s _ h).trans (t _ h).symm

theorem Short.band (s : Short a) (t : Short b) (e : a.coeff 1 = b.coeff 1) :
    Stem 0 a b := by
  intro d hd
  rcases Nat.eq_or_lt_of_le hd with l|l
  · exact l ▸ e
  exact s.stem t d l

theorem Port.above (h : Port F a q) (n : F.Normal) : 1 < a := by
  obtain ⟨u,_,b,_⟩ := h.1
  exact lt_of_le_of_lt (one_le_height n.toOrdered b.real) b.lt

theorem smaller_occurs (n : F.Normal) (h : Ready F b q)
    (r : 1 ≤ a) (s : Stem 0 a b) (l : a < b) : Occurs F q a := by
  have t : a.coeff 0 < b.coeff 0 := by
    by_contra! k
    exact l.not_ge (Row.le_of_coeff_le (by
      intro j
      cases j with
      | zero => exact k
      | succ j => exact (s _ (by omega)).symm.le))
  obtain ⟨u,e,v,d,rfl⟩ := h
  have z : d = 0 := by
    by_contra! y
    rw [Row.coeff_bump_low (show 0 < d by omega)] at t
    omega
  subst d
  rw [Row.coeff_bump_at] at t
  exact Occurs.all_coefficients (b := F.height u) ⟨u,e,v.real,rfl⟩ n
    (s.trans (stem_bump _ _)) (Nat.le_of_lt_succ t) (by omega) r

theorem Port.unique (s : Port F a q) (t : Port F b q) (n : F.Normal)
    (e : Stem 0 a b) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim (s.2 (smaller_occurs n t.1 (s.above n).le e l))
  · exact l
  exact False.elim (t.2 (smaller_occurs n s.1 (t.above n).le e.symm l))

theorem father (n : F.Normal) (o : Occurs F x a) (l : 1 < a) :
    ∃ y, Leg F a y x := by
  obtain ⟨u,rfl,h,rfl⟩ := o
  obtain ⟨v,w,e,c,_⟩ := real_lower_of_height_lt (u := u) n.toOrdered
    (show Real (bottom n u.1) from Nat.zero_lt_one) (by rwa [bottom_height])
  obtain ⟨p,r,_⟩ := upper_values n w e
  exact ⟨p.1,v,p,rfl,c,r,aboveHeight_of_upper e⟩

theorem port_exists (n : F.Normal) (h : Ready F a x) :
    ∃ q, Port F a q ∧ (q = x ∨ Path F a q x) := by
  induction x using WellFounded.induction (wellFounded_lt (α := Fin F.width)) with
  | h y ih =>
    by_cases w : Occurs F y a
    · obtain ⟨u,_,b,_⟩ := h
      obtain ⟨z,s⟩ := father n w (lt_of_le_of_lt (one_le_height n.toOrdered b.real) b.lt)
      obtain ⟨q,g,e|e⟩ := ih _ (s.lt n.toOrdered) (s.ready n).1
      · exact ⟨q,g,.inr (.one (e.symm ▸ s))⟩
      exact ⟨q,g,.inr (.step e s)⟩
    exact ⟨y,⟨h,w⟩,.inl rfl⟩

theorem Trace.full (s : Trace F a q i j) : Path F a q j :=
  s.left.elim (fun e => e.symm ▸ s.right) (fun p => p.trans s.right)

theorem Trace.le (s : Trace F a q i j) (n : F.Normal) : q ≤ i :=
  s.left.elim Eq.le (fun p => (p.lt n.toOrdered).le)

theorem Trace.before (s : Trace F a q i j) (t : Trace F b r x j) (n : F.Normal)
    (d : Stem 0 a b) (l : q < r) : a < b := by
  by_contra! g
  have p : Path F b q j := by
    rcases lt_or_eq_of_le g with y|y
    · exact s.full.descend n ((smaller_occurs n s.port.1 (t.port.above n).le
        d.symm y).to_ready n (t.port.above n)) y
    · exact y.symm ▸ s.full
  exact t.port.2 ((p.suffix t.full n l).occurs n)

theorem Trace.unique (s : Trace F a q i j) (t : Trace F b r x j) (n : F.Normal)
    (e : a = b) : q = r := by
  subst b
  rcases lt_trichotomy q r with l|l|l
  · exact False.elim (lt_irrefl _ (s.before t n (fun _ _ => rfl) l))
  · exact l
  exact False.elim (lt_irrefl _ (t.before s n (fun _ _ => rfl) l))

theorem Trace.order (s : Trace F a q i j) (t : Trace F b r x j)
    (n : F.Normal) (u : Short a) (v : Short b) :
    a < b ↔ a.coeff 1 < b.coeff 1 ∨ a.coeff 1 = b.coeff 1 ∧ q < r := by
  constructor
  · intro l
    rcases lt_or_eq_of_le ((u.stem v).coeff_le l.le) with h|h
    · exact .inl h
    refine .inr ⟨h,lt_of_not_ge ?_⟩
    intro p
    rcases lt_or_eq_of_le p with d | rfl
    · exact l.asymm (t.before s n (v.band u h.symm) d)
    exact l.ne (s.port.unique t.port n (u.band v h))
  rintro (d|⟨d,e⟩)
  · exact Row.lt_iff.mpr ⟨1,u.stem v,d⟩
  exact s.before t n (u.band v d) e

theorem Trace.bit (s : Trace F a q i j) (h : Short a) :
    Bit F (a.coeff 1) q.val i.val j.val := ⟨q,i,j,a,rfl,rfl,rfl,h,rfl,s⟩

theorem bit_iff :
    Bit F k q.val i.val j.val ↔
    ∃ a, Short a ∧ a.coeff 1 = k ∧ Trace F a q i j := by
  constructor
  · rintro ⟨r,x,y,a,cr,cx,cy,g⟩
    exact ⟨a,by rwa [← Fin.ext cr,← Fin.ext cx,← Fin.ext cy]⟩
  rintro ⟨a,h,e,g⟩
  exact ⟨q,i,j,a,rfl,rfl,rfl,h,e,g⟩

theorem trace_of_path (n : F.Normal) (p : Path F a i j) :
    ∃ q, Trace F a q i j := by
  obtain ⟨q,g,u⟩ := port_exists n (p.ready n).1
  exact ⟨q,g,u,p⟩

theorem path_short (n : F.Normal) (s : Supported F 1) (p : Path F a i j) :
    Short a := by
  obtain ⟨u,_,_,rfl⟩ := p.occurs n
  exact s u

end OmegaY.Normalization.Low
