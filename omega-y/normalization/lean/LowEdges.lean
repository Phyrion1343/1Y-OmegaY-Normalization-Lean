import LowBoard

/-!
# Unbundled column numbers for node and prefix transport
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F G : Frame} {x y z : Fin F.width} {a b : Row} {k q i j t m : Nat}

def Edge (F : Frame) (a : Row) (i j : Nat) : Prop :=
  ∃ x y : Fin F.width, x.val = i ∧ y.val = j ∧ Leg F a x y
def Walk (F : Frame) (a : Row) (i j : Nat) : Prop :=
  ∃ x y : Fin F.width, x.val = i ∧ y.val = j ∧ Path F a x y
def Start (F : Frame) (a : Row) (q i : Nat) : Prop :=
  (q = i ∨ Walk F a q i) ∧ ∀ u, ¬ Walk F a u q

theorem walk_iff : Walk F a x.val y.val ↔ Path F a x y := by
  constructor
  · rintro ⟨u,v,e,f,h⟩
    rwa [← Fin.ext e,← Fin.ext f]
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem Edge.walk (s : Edge F a i j) : Walk F a i j := by
  obtain ⟨x,y,rfl,rfl,h⟩ := s
  exact ⟨x,y,rfl,rfl,.one h⟩

theorem Walk.lt (s : Walk F a i j) (n : F.Normal) : i < j := by
  obtain ⟨x,y,rfl,rfl,h⟩ := s
  exact h.lt n.toOrdered

theorem Walk.split (s : Walk F a i j) :
    ∃ t, Edge F a t j ∧ (i = t ∨ Walk F a i t) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := s
  cases h with
  | one h => exact ⟨_,⟨x,y,rfl,rfl,h⟩,.inl rfl⟩
  | step v e => exact ⟨_,⟨_,y,rfl,rfl,e⟩,.inr ⟨x,_,rfl,rfl,v⟩⟩

theorem Walk.join (e : Edge F a t j) (h : i = t ∨ Walk F a i t) : Walk F a i j := by
  rcases h with rfl|⟨x,y,rfl,rfl,h⟩
  · exact e.walk
  obtain ⟨u,v,c,rfl,f⟩ := e
  have k := Fin.ext c
  subst u
  exact ⟨x,v,rfl,rfl,.step h f⟩

theorem walk_copy (n : F.Normal) (h : Walk F a i j)
    (e : ∀ p, Edge F a p j → Edge G a p t)
    (pre : ∀ u v, v < j → Walk F a u v → Walk G a u v) :
    Walk G a i t := by
  obtain ⟨p,g,r⟩ := h.split
  exact Walk.join (e p g) (r.imp_right (pre i p (g.walk.lt n)))

theorem walk_inherit (n : F.Normal) (h : Walk F b t j) (l : i < t) (e : a ≤ b) :
    Walk F a i j ↔ Walk F a i t := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  let u : Fin F.width := ⟨i,l.trans x.isLt⟩
  exact (walk_iff (x:=u) (y:=y)).trans ((inherit_path n h l e).trans walk_iff.symm)

theorem Trace.start (s : Trace F a x y z) (n : F.Normal) : Start F a x.val y.val := by
  refine ⟨s.left.imp (congrArg Fin.val) walk_iff.mpr,?_⟩
  rintro i ⟨u,v,_,e,h⟩
  apply s.port.2
  rw [← Fin.ext e]
  exact h.occurs n

theorem Start.le (s : Start F a q i) (n : F.Normal) : q ≤ i :=
  s.1.elim Eq.le fun h => (h.lt n).le

theorem Start.trace (s : Start F a q i) (h : Walk F a i j) (n : F.Normal) :
    ∃ r x y, r.val = q ∧ x.val = i ∧ y.val = j ∧ Trace F a r x y := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  let r : Fin F.width := ⟨q,lt_of_le_of_lt (s.le n) x.isLt⟩
  have e : r = x ∨ Path F a r x := s.1.imp (fun y => Fin.ext y) walk_iff.mp
  have v : Ready F a r := by
    rcases e with e|p
    · rw [e]; exact (h.ready n).1
    exact (p.ready n).1
  refine ⟨r,x,y,rfl,rfl,rfl,⟨v,?_⟩,e,h⟩
  intro o
  obtain ⟨u,_,p,_⟩ := v
  obtain ⟨z,w⟩ := father n o ((one_le_height n.toOrdered p.real).trans_lt p.lt)
  exact s.2 z.val ⟨z,r,rfl,rfl,.one w⟩

theorem bit_named (n : F.Normal) :
    Bit F k q i j ↔ ∃ a, Short a ∧ a.coeff 1 = k ∧ Start F a q i ∧ Walk F a i j := by
  constructor
  · rintro ⟨r,x,y,a,rfl,rfl,rfl,h,rfl,p⟩
    exact ⟨a,h,rfl,p.start n,walk_iff.mpr p.right⟩
  rintro ⟨a,s,rfl,p,h⟩
  obtain ⟨r,x,y,rfl,rfl,rfl,t⟩ := p.trace h n
  exact t.bit s

theorem Start.copy (n : F.Normal) (s : Start F a q i) (l : i < m)
    (pre : ∀ u v, v < m → (Walk F a u v ↔ Walk G a u v)) : Start G a q i :=
  ⟨s.1.imp_right (pre _ _ l).mp,fun u h =>
    s.2 u ((pre _ _ (lt_of_le_of_lt (s.le n) l)).mpr h)⟩

end OmegaY.Normalization.Low
