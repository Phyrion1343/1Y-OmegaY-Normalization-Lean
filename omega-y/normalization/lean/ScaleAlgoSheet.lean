import ScaleAlgoGuard

/-!
Executing block deletion and concatenation. Full addresses are reindexed, including all nonterminal coordinates.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
variable {U' R' R₀ R₁ : Sheet}
def Sheet.remove (R : Sheet) (m d : ℕ) : Sheet :=
  ⟨R.n-d,fun j => sample (R.cols (push m d j)) m d⟩

def rename (C : Col) (m d : ℕ) : Col :=
  C.map fun p => (p.1.map (push m d),push m d p.2)

def Sheet.paste (R : Sheet) (m : ℕ) (T : Sheet) : Sheet :=
  let d := T.n-m
  ⟨R.n+d,fun j => if j < T.n then T.cols j else rename (R.cols (pull m d j)) m d⟩

theorem Records.remove (v : Records A R') (u : Ins S A m d) :
    Records S (R'.remove m d) := by
  refine ⟨by rw [Sheet.remove];dsimp only;rw [v.len,u.width,Nat.add_sub_cancel],?_⟩
  intro j l k i
  have b : push m d j < A.n := by rw [u.width];unfold push;split <;> omega
  exact mem_sample.trans ((v.shows b).mem.trans (u.image l))

theorem rename_ok (u : Ins S A m d) (r : Reads S j C) :
    Reads A (push m d j) (rename C m d) := by
  intro k i
  constructor
  · intro e
    obtain ⟨⟨h,q⟩,l,y⟩ := List.mem_map.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
    exact u.rel.mpr (r.mp l)
  intro e
  obtain ⟨h,q,rfl,rfl,b⟩ := u.old e
  exact List.mem_map.mpr ⟨_,r.mpr b,rfl⟩

theorem Records.paste (v : Records S R') (t : Records F U') (u : Paste S F A m) :
    Records A (R'.paste m U') := by
  refine ⟨by simp only [Sheet.paste,v.len,t.len,u.ins.width],?_⟩
  intro j l
  simp only [Sheet.paste,t.len]
  split
  · next b => exact (t.shows b).change u.start b
  next b =>
    have e := push_pull (d:=F.n-m) (m:=m) (i:=j) (by rw [u.len];omega)
    have z := u.ins.width
    have g : pull m (F.n-m) j < S.n := by
      have := u.ins.size
      unfold pull;split <;>omega
    have r := rename_ok u.ins (v.shows g)
    rw [e] at r;exact r

def Panel.block (f : Panel) (M : Mat) : Sheet :=
  ⟨f.s.x+1,setAt M f.s.x (f.front M)⟩

theorem projected_block (u : Shows A M A.n) (p : Plan w) :
    Records p.F ((view p).block M) :=
  ⟨p.slice.left.symm,by
    rw [p.slice.left]
    exact (shows_front u p).add (projected_col u p)⟩

def Site.extra (s : Site) (M : Mat) : Col :=
  (M s.base).filter fun p => decide (p.2 ≤ s.a ∧ (p.1,s.a) ∈ M s.base)

def Panel.extraBlock (f : Panel) (M : Mat) : Sheet :=
  let T := f.block M
  ⟨T.n+1,setAt T.cols T.n (f.s.extra M)⟩

theorem extra_ok (u : Shows A M A.n) (t : Extended w p.F F) :
    Reads F p.F.n ((here w).extra M) := by
  intro k i
  change (k,i) ∈ ((M w.anchor).filter fun z => decide (z.2 ≤ w.a ∧ (z.1,w.a) ∈ M w.anchor)) ↔ _
  have b := shows_old u w (Nat.lt_succ_of_lt w.axis)
  rw [Extended.last t,Gate.childTable,twig.last]
  simp only [List.mem_filter,decide_eq_true_eq,b.mem]
  tauto

theorem extra_block (u : Shows A M A.n) (v : Extended w p.F F) :
    Records F ((view p).extraBlock M) := by
  have z := projected_block u p
  refine ⟨by rw [Extended.len' v];exact congrArg Nat.succ z.len,?_⟩
  rw [Extended.len' v]
  simp only [Panel.extraBlock,z.len]
  exact (z.shows.change v.start le_rfl le_rfl).add (extra_ok u v)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.Records.remove
#print axioms OmegaY.Normalization.Scale.Machine.Records.paste
#print axioms OmegaY.Normalization.Scale.Machine.extra_block
