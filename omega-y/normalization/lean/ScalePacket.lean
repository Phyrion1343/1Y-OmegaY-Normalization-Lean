import ScaleExtend

/-!
The temporary terminal column is preserved in the next actual
expansion. Hence it too has the full native order, in all dimensions.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
theorem disciplined_of_prefix {A : Mountain} (n : (Frame.ofMountain A).Normal)
    (g : (Frame.ofMountain B).Normal) (e : Shared A B A.size)
    (o : Disciplined (Frame.ofMountain B)) : Disciplined (Frame.ofMountain A) := by
  intro i j l r a t w y
  have c : j < A.size := by obtain ⟨_,v,_,rfl,_⟩ := w; exact v.isLt
  obtain ⟨k,b,v,u,h,f⟩ := o l t ((shared_walk n g e c).mp w)
    (mt (shared_walk n g e (l.trans c)).mpr y)
  exact ⟨k,b,v,u,(shared_walk n g e (l.trans c)).mpr h,mt (shared_walk n g e c).mp f⟩

theorem block_disciplined (p : Preparation front last) (pos : 1 < last) (k : ℕ) :
    Disciplined (Frame.ofMountain (p.physicalBlock pos k)) := by
  have h := build_success_legal p.initial_build
  have d := p.expandDiagram_of_blocks pos (Nat.succ_pos k) (p.physicalBlock_run pos (k+1))
  let x : Dynamics.Expr := ⟨front ++ [last],h⟩
  have v : expand (front ++ [last]) (k+1) = .ok (Dynamics.next x (k+1)).val :=
    Dynamics.next_run x _
  unfold expand at v
  rw [d] at v
  have f := expandDiagram_reconstruct h d v
  have n := block_normal p pos k
  have g := build_normal_of_success f
  intro i j l r a t w y
  exact disciplined_of_prefix n g
    (fun t h => (p.physicalBlock_preserved_next_graph pos k t h).symm)
    (disciplined f) l t w y

noncomputable def fullBlock (p : Preparation front last) (pos : 1 < last) (k : ℕ) : Table :=
  read (block_normal p pos k) (block_disciplined p pos k)

theorem full_width (p : Preparation front last) (pos : 1 < last) (k : ℕ) :
    (fullBlock p pos k).n = Splice.blockWidth front.length p.root.column k + 1 :=
  p.physicalBlock_size pos k

namespace Motion
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}
  {j i q m k : Nat} {a b : Row} {g h : Addr}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off
local notation "X" => ofBuild p.reduced_build


theorem normal (w : Packet p B) : Disciplined G := by
  intro i j l r a t y z
  rw [w.after] at y z ⊢
  exact block_disciplined p w.pos _ l t y z

def out (w : Packet p B) : Table := read w.normal (normal w)

theorem order (w : Packet p B) : (out w).Ordered := ordered_read _ _

theorem width (w : Packet p B) : (out w).n = front.length + 1 + w.off := by
  change B.size = _
  rw [w.size,p.reduced_size_eq]

theorem shared (w : Packet p B) : Table.Same (X) (out w) p.reduced.size :=
  shared_table _ _ w.same

theorem before (w : Packet p B) : Table.Same (X) (out w) (p.root.column+1) := by
  apply (shared w).restrict
  rw [p.reduced_size_eq]
  exact Nat.succ_le_succ p.root_before_last.le

theorem same_past (pos : 1 < last) :
    Agree (col (X) p.root.column) (col (X) front.length) p.root.column := by
  obtain ⟨h,e,z⟩ := Seam.exists_peak (p:=p) pos
  rw [z]
  intro g i l
  exact (e.down_same e.left).trans (e.left_iff l).symm

end Motion

end OmegaY.Normalization.Scale
