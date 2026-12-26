import TallRoot

/-!
Each complete block contributes at least one further ω in its
terminal column as long as all those blocks remain below ω².
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}

def Tall (B : Mountain) (k : Nat) : Prop :=
  ∃ u, Real u ∧ u.1.val = B.size-1 ∧ k ≤ (((Frame.ofMountain B).height u).coeff 1)

theorem jump_tall {F : Frame} {u : F.Node} (h : Walk F (Row.bump (F.height u) 1)
    u.1.val (F.width-1)) (n : F.Normal) :
    ∃ v, Real v ∧ v.1.val = F.width-1 ∧ (F.height u).coeff 1+1 = (F.height v).coeff 1 := by
  obtain ⟨_,y,_,c,p⟩ := h
  obtain ⟨v,cv,r,g⟩ := p.occurs n
  exact ⟨v,r,(congrArg Fin.val cv).trans c,by rw [g,Row.coeff_bump_at]⟩

theorem Rise.base (h : Rise p) : Tall p.reduced 1 := by
  obtain ⟨u,_,cu,_,w⟩ := h
  have sz : (Frame.ofMountain p.reduced).width - 1 = front.length := by
    rw [show (Frame.ofMountain p.reduced).width = _ from p.reduced_size_eq]
    omega
  obtain ⟨v,rv,cv,e⟩ := jump_tall (u:=u) (by rw [cu,sz]; exact w) (Cut.l p)
  exact ⟨v,rv,cv,by rw [← e]; omega⟩

theorem Packet.tall (w : Packet p B) (spr : Rise p) {k : Nat}
    (low : Supported (Frame.ofMountain B) 1) (h : Tall w.start k) : Tall B (k+1) := by
  obtain ⟨u,ru,c,top,x,y,cx,cy,g⟩ := spr
  rw [Fin.ext (cx.trans c.symm)] at g
  obtain ⟨z,m⟩ := w.total ru
  obtain ⟨v,r,vm,cv,_,_,walk⟩ := m.relay w.paths (top_below ru top 1) g
  have last : r.1.val = (Frame.ofMountain B).width - 1 := by
    change _ = B.size - 1
    rw [vm.address,cv,cy,push,if_neg (not_lt_of_ge p.root_before_last.le),w.size,p.reduced_size_eq]
    omega
  obtain ⟨t,rt,ct,eq⟩ := jump_tall (u:=z) ⟨_,_,rfl,last,walk⟩ w.normal
  obtain ⟨s,_,cs,ks⟩ := h
  let a := w.state.start_preserved.mapNode s
  have le : (Frame.ofMountain B).height a ≤ (Frame.ofMountain B).height z := by
    apply column_le w.normal
    · exact Fin.ext (by
        change (w.state.start_preserved.mapNode s).1.val = _
        rw [w.state.start_preserved.mapNode_column,cs,w.boundary,m.address,c,w.cut_coord])
    intro v' f
    rw [m.terminal ru top] at f
    contradiction
  have e := ((show Short _ from low a).stem (low z)).coeff_le le
  change ((Frame.ofMountain B).height (w.state.start_preserved.mapNode s)).coeff 1 ≤ _ at e
  rw [w.state.start_preserved.mapNode_height] at e
  exact ⟨t,rt,ct,by rw [← eq]; omega⟩

theorem Rise.unbounded (h : Rise p) (pos : 1 < last)
    (low : ∀ n, MountainKeyDimension (p.physicalBlock pos n) 1) (k : Nat) :
    Tall (p.physicalBlock pos k) (k+1) := by
  induction k with
  | zero => rw [p.physicalBlock_zero]; exact h.base
  | succ k ih =>
    obtain ⟨w,c⟩ := Packet.exists_run p pos k
    exact w.tall h (low _) (by rw [w.before,c]; exact ih)

end OmegaY.Normalization.Low

#print axioms OmegaY.Normalization.Low.Rise.unbounded
