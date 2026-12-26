import ScaleDescent

/-!
There is no ordered numerical column strictly between an initial
column and its seam, even when some required addresses are free.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}

theorem Same.total (s : Same A B x) :
    Dom (col A x) (col B x) x ∨ Dom (col B x) (col A x) x :=
  (s.fits le_rfl (A.fits x)).total (B.fits x) x

theorem Same.tri (s : Same A B x) :
    Earlier (col A x) (col B x) x ∨ Agree (col A x) (col B x) x ∨
      Earlier (col B x) (col A x) x := by
  by_cases e : Agree (col A x) (col B x) x
  · exact .inr (.inl e)
  exact s.total.elim (fun p => .inl ⟨p,e⟩)
    (fun p => .inr (.inr ⟨p,fun y => e y.symm⟩))

theorem Same.column (s : Same A B x) (l : Agree (col A x) (col B x) x) :
    Same A B (x+1) := by
  intro g i j y
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with rfl|r
  · exact ⟨fun e => (l (lt e)).mp e,fun e => (l (lt e)).mpr e⟩
  exact s r

theorem Same.forced (s : Same A B x) (v : A.n = x+1) (w : B.n = x+1)
    (l : Agree (col A x) (col B x) x) : A = B := (s.column l).eq v w

namespace Peak
theorem lt_down (p : A.Peak x h a) :
    Earlier (col p.down x) (col A x) x := by
  have e : col p.down x = dec A x h a := column_eq fun _ _ => put_last _
  rw [e]
  exact p.decrease p.left

theorem no_between (p : A.Peak x h a) (s : Same B A x) (o : B.Ordered)
    (l : Earlier (col B x) (col A x) x) : Dom (col B x) (col p.down x) x := by
  obtain ⟨r,g,v,b,z,t⟩ := l.witness
  change A g r x at b
  change ¬ B g r x at z
  rcases lt_trichotomy r a with y|rfl|y
  · have e := (t a y p.left h).mpr p.bit
    exact (z ((branch (show B h a x from e) y (p.high b).1).mpr
      ((s p.left).mpr ((branch p.bit y (p.high b).1).mp b)))).elim
  · have e : ¬ B h r x := fun u => z (lower u ((s.loc v).mpr (loc b)) (p.high b).1)
    intro k u m w n
    change B u k x at w
    change ¬ p.down u k x at n
    rcases lt_trichotomy k r with f|rfl|f
    · have d : ¬ B u k r := fun c => n ((p.left_iff f).mpr ((s v).mp c))
      obtain ⟨i,h',ki,ir,w',y'⟩ := o v f w d
      exact ⟨i,h',ki,ir.trans v,(p.left_iff ir).mpr ((s v).mp w'),y'⟩
    · have q : u < h := lt_of_not_ge fun y =>
        e (lower w ((s.loc m).mpr (loc p.bit)) y)
      exact (n (p.edge_iff.mpr ⟨(s.loc m).mp (loc w),q⟩)).elim
    exact (n ((p.far_iff f).mpr ((t _ f m u).mp w))).elim
  intro k u m w n
  rcases lt_trichotomy k r with f|rfl|f
  · exact ⟨r,g,f,v,(p.far_iff y).mpr b,z⟩
  · exact (Fits.incomparable (s.fits le_rfl (B.fits x)) (A.fits x)
      w (fun a => n ((p.far_iff y).mpr a)) b z).elim
  exact (n ((p.far_iff (y.trans f)).mpr ((t k f m u).mp w))).elim

theorem no_merge (p : A.Peak x h a) (q : B.Peak x g i)
    (v : A.n = x+1) (w : B.n = x+1) (o : A.Ordered) (z : B.Ordered)
    (e : p.down = q.down) : A = B := by
  have s := p.down_same.symm.trans (e.symm ▸ q.down_same : Same p.down B x)
  rcases s.tri with l|l|l
  · have t := q.no_between s o l
    rw [← e] at t
    exact (p.lt_down.not_ge t).elim
  · exact s.forced v w l
  have t := p.no_between s.symm z l
  rw [e] at t
  exact (q.lt_down.not_ge t).elim

end Peak

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Peak.no_between
