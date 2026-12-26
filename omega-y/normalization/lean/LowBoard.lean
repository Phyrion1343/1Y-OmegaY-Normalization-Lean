import LowLayers

/-!
# The physical trace is a finite 1-Y table

The final column is allowed to extend further. Only actual paths whose
upper row is below ω² contribute a bit.
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

open OneY.Normalization (Table Fits)
variable {g p m u v w : Nat}

theorem Bit.shape (e : Bit F k p u v) (n : F.Normal) : p ≤ u ∧ u < v ∧ v < F.width := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,_,_,h⟩ := e
  exact ⟨h.le n,h.right.lt n.toOrdered,j.isLt⟩

theorem source (e : Bit F k p u v) (l : p < u) : Bit F k p p u := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,s,rfl,h⟩ := e
  exact Trace.bit ⟨h.port,.inl rfl,h.left.resolve_left (ne_of_lt (show q < i from l))⟩ s

theorem prior (e : Bit F k p p v) (f : Bit F k u u v) (n : F.Normal)
    (l : p < u) : Bit F k p p u := by
  obtain ⟨q,_,j,a,rfl,_,rfl,s,rfl,h⟩ := e
  have v : u < F.width := (f.shape n).2.1.trans j.isLt
  let i : Fin F.width := ⟨u,v⟩
  obtain ⟨b,t,r,g⟩ := (bit_iff (q:=i) (i:=i) (j:=j)).mp f
  have ab := h.before g n (s.band t r.symm) l
  exact Trace.bit ⟨h.port,.inl rfl,(inherit_path n g.full l ab.le).mp h.full⟩ s

theorem branch (e : Bit F k p u v) (n : F.Normal) (l : w < u) :
    Bit F k p w v ↔ Bit F k p w u := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,s,rfl,h⟩ := e
  let r : Fin F.width := ⟨w,l.trans i.isLt⟩
  rw [bit_iff (q:=q) (i:=r) (j:=j),bit_iff (q:=q) (i:=r) (j:=i)]
  have f (b : Row) (t : Short b) (c : b.coeff 1 = a.coeff 1)
      (p : Port F b q) : b = a := p.unique h.port n (t.band s c)
  constructor
  · rintro ⟨b,t,c,u⟩
    exact ⟨b,t,c,(inherit_trace n h.right l (f b t c u.port).le).mp u⟩
  rintro ⟨b,t,c,u⟩
  exact ⟨b,t,c,(inherit_trace n h.right l (f b t c u.port).le).mpr u⟩

theorem refine_bit (e : Bit F k p u v) (f : Bit F k g g p) (n : F.Normal) :
    Bit F k g u v := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,s,rfl,h⟩ := e
  let x : Fin F.width := ⟨g,(f.shape n).2.1.trans q.isLt⟩
  obtain ⟨b,t,c,d⟩ := (bit_iff (q:=x) (i:=x) (j:=q)).mp f
  exact ⟨x,i,j,b,rfl,rfl,rfl,t,c,h.refine d n (t.band s c)⟩

theorem layer (e : Bit F k p u v) (n : F.Normal) (l : m < k) :
    Bit F m u u v := by
  obtain ⟨q,i,j,a,rfl,rfl,rfl,s,rfl,h⟩ := e
  exact h.lower n s l

theorem bit_finite (n : F.Normal) :
    ∃ m, ∀ {k q i j}, Bit F k q i j → k < m := by
  classical
  let h := fun u : F.Node => (F.height u).coeff 1
  refine ⟨Finset.univ.sup h+1,?_⟩
  rintro k q i j ⟨r,x,y,a,_,_,_,_,rfl,t⟩
  obtain ⟨u,_,_,rfl⟩ := t.right.occurs n
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=h) (Finset.mem_univ u))

def board (n : F.Normal) : Table where
  n := F.width
  bit := Bit F
  width := fun e => (e.shape n).2.2
  fits := by
    intro j
    obtain ⟨m,h⟩ := bit_finite n
    exact ⟨fun e => ⟨(Bit.shape e n).1,(Bit.shape e n).2.1⟩,
      fun e => source e,fun a b => prior a b n,fun e => branch e n,
      fun a b => refine_bit a b n,fun e => layer e n,m,fun e => h e⟩

theorem board_iff (n : F.Normal) :
    board n k q.val i.val j.val ↔
      ∃ a, Short a ∧ a.coeff 1 = k ∧ Trace F a q i j := bit_iff

end OmegaY.Normalization.Low
