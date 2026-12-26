import LowTrace

/-!
# Coherence of paths at distinct physical heights

A later numerical search cannot skip a lower ancestor on the right
and land to the right of it without inheriting the earlier path.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

theorem column_le (n : F.Normal) {u w : F.Node}
    (e : w.1 = u.1) (v : ∀ z, F.upper u = some z → F.height w < F.height z) :
    F.height w ≤ F.height u := by
  cases f : F.upper u with
  | some z =>
    exact height_le_lower_of_lt_upper n.toOrdered f (e.trans (upper_spec f).1.symm) (v z f)
  | none =>
    rcases w with ⟨r,t⟩
    dsimp only at e
    subst r
    have l : ¬ u.2.val + 1 < F.length u.1 := by
      intro h
      simp [Frame.upper,h] at f
    exact (n.rows_strict u.1).monotone (show t ≤ u.2 from Fin.le_def.mpr (by omega))

theorem probe_above (n : F.Normal) {u p : F.Node} {t : Nat}
    (s : Probe F u t p) (e : Path F a x u.1)
    (g : a ≤ F.height u) (l : x < p.1) : Path F a x p.1 := by
  obtain ⟨r,f,h⟩ := s
  obtain ⟨z,cz,zu,_,rz,_,_,bound⟩ := Q_spec n.toOrdered f
  have lr : x < r.1 := lt_of_lt_of_le l (Hit.column_le n.toOrdered h)
  obtain ⟨_,t'⟩ := e.ready n
  obtain ⟨w,_,b,_⟩ := t'
  have high : 1 < F.height u := (lt_of_le_of_lt
    (one_le_height n.toOrdered b.real) b.lt).trans_le g
  obtain ⟨v,rv,vw,cv,iv⟩ := real_lower_of_height_lt (u := u) n.toOrdered
    (show Real (bottom n u.1) from Nat.zero_lt_one) (by rwa [bottom_height])
  obtain ⟨y,vy,_,_,by'⟩ := n.upper_step v u rv vw
  have ey : r.1 = y.1 := rz.trans (Fin.ext
    (congrArg Canonical.Ref.column (Option.some.inj (cz.symm.trans by'))))
  have ly := lr.trans_eq ey
  have ep : Path F a x r.1 := by
    rw [ey]
    rcases lt_or_eq_of_le g with k|k
    · obtain ⟨w,cw,_,hw⟩ := e.occurs n
      have lower := height_le_lower_of_lt_upper n.toOrdered vw cw (hw.trans_lt k)
      exact probe_above n ((P_iff n.toOrdered).mp vy) (cv.symm ▸ e) (hw.symm.trans_le lower) ly
    · exact e.suffix (.one ⟨v,y,rfl,cv,vy,(aboveHeight_of_upper vw).trans k.symm⟩) n ly
  have gr : a ≤ F.height r := by
    obtain ⟨w,cw,_,hw⟩ := ep.occurs n
    exact hw.symm.trans_le (column_le n cw (fun z h => hw.trans_lt (g.trans_lt (bound z h))))
  cases h with
  | here => exact ep
  | next _ rx next => exact probe_above n ⟨_,rx,next⟩ ep gr l
termination_by (u.1.val,u.2.val)
decreasing_by
  · rw [show v.1.val = u.1.val by exact congrArg Fin.val cv]
    exact Prod.Lex.right _ iv
  · exact Prod.Lex.left _ _ (Q_column_lt n.toOrdered f)

theorem inherit_path (n : F.Normal) (h : Path F b y z)
    (l : x < y) (s : a ≤ b) : Path F a x z ↔ Path F a x y := by
  rcases lt_or_eq_of_le s with t | rfl
  · constructor
    · intro p
      obtain ⟨u,v,c,d,w⟩ := h.segment n
      obtain ⟨r,cr,_,g⟩ := p.occurs n
      have lb : a ≤ F.height v := g.symm.trans_le
        (w.child.maximal n.toOrdered (cr.trans d.symm) (g.trans_lt t))
      exact c ▸ probe_above n w.hit (d.symm ▸ p) lb (l.trans_eq c.symm)
    · exact fun p => p.trans (h.descend n (p.ready n).2 t)
  exact ⟨fun p => p.suffix h n l,fun p => p.trans h⟩

theorem inherit_trace (n : F.Normal) (h : Path F b y z)
    (l : x < y) (s : a ≤ b) : Trace F a q x z ↔ Trace F a q x y :=
  ⟨fun p => ⟨p.port,p.left,(inherit_path n h l s).mp p.right⟩,
   fun p => ⟨p.port,p.left,(inherit_path n h l s).mpr p.right⟩⟩

end OmegaY.Normalization.Low
