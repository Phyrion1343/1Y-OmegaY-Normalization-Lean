import ScaleAlgoFlags

/-!
The choice between deletion, a low split, an inherited split and a direct split is decidable from the sheet.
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
instance (f : Panel) (M : Mat) : Decidable (f.low M) := by
  unfold Panel.low;infer_instance
instance (f : Panel) (M : Mat) (n : Nat) : Decidable (f.more M n) := by
  unfold Panel.more;infer_instance
instance (f : Panel) (M : Mat) : Decidable (f.seam M) := by
  unfold Panel.seam;infer_instance
instance (f : Panel) (M : Mat) : Decidable (f.cut M) := by
  unfold Panel.cut;infer_instance
instance (f : Panel) (M : Mat) : Decidable (f.cap M) := by
  unfold Panel.cap;infer_instance
instance (f : Panel) (M : Mat) (n : Nat) : Decidable (f.keep M n) := by
  unfold Panel.keep;infer_instance
instance (f : Panel) (M : Mat) (n : Nat) : Decidable (f.extra M n) := by
  unfold Panel.extra;infer_instance

def Panel.select (f : Panel) (M : Mat) (n : Nat) : Option (Nat × Addr) :=
  let t := f.start M n
  if f.extra M n ∧ reaches M n t f.k.q f.k then some (f.k.q,f.k)
  else if alert M n t f.s.a f.s.h then some (f.s.h.q,f.s.h)
  else if reaches M n t f.s.a (f.s.h.lip f.s.a) then some (f.s.a,f.s.h.lip f.s.a)
  else none

abbrev Panel.spacer (f : Panel) (M : Mat) (n c : Nat) :=
  c < f.k.q ∧ f.k.q ≤ f.s.a ∧ reaches M n f.s.tip f.k.q f.k

theorem spacer_iff (u : Shows A M A.n) (p : Plan w) :
    (view p).spacer M A.n c ↔ p.Space c :=
  and_congr_right fun _ => and_congr_right fun _ => reaches_iff u

theorem select_eq (u : Shows A M A.n) (p : Plan w) :
    (view p).select M A.n = (by
      classical
      exact if p.Extra ∧ Risk A p.cutAt p.K then some (p.K.q,p.K)
        else if RootAlert A p.cutAt w.a w.H then some (w.H.q,w.H)
        else if Table.Tall A p.cutAt w.a (w.H.lip w.a) then some (w.a,w.H.lip w.a)
        else none : Option (Nat × Addr)) := by
  unfold Panel.select
  dsimp only
  rw [start_eq u p]
  have g : (view p).extra M A.n ∧ reaches M A.n p.cutAt p.K.q p.K ↔ p.Extra ∧ Risk A p.cutAt p.K :=
    and_congr (extra_iff u p) (reaches_iff u)
  by_cases z : p.Extra ∧ Risk A p.cutAt p.K
  · erw [if_pos z,if_pos (g.mpr z)];rfl
  erw [if_neg z,if_neg (mt g.mp z)]
  by_cases t : RootAlert A p.cutAt w.a w.H
  · erw [if_pos t,if_pos ((alert_iff u).mpr t)];rfl
  erw [if_neg t,if_neg (mt (alert_iff u).mp t)]
  by_cases b : Table.Tall A p.cutAt w.a (w.H.lip w.a)
  · erw [if_pos b,if_pos ((reaches_iff u).mpr b)];rfl
  erw [if_neg b,if_neg (mt (reaches_iff u).mp b)]

theorem select_none (u : Shows A M A.n) (v : p.Plain p.cutAt) :
    (view p).select M A.n = none := by
  rw [select_eq u p,if_neg (fun h => v.2.2 h.1 h.2),if_neg v.2.1,if_neg v.1]

theorem select_some (u : Shows A M A.n) (v : p.Pick c K) :
    (view p).select M A.n = some (c,K) := by
  rw [select_eq u p]
  cases v with
  | low b t => rw [if_pos ⟨b,t⟩]
  | inherited s a => rw [if_neg (fun h => s h.1 h.2),if_pos a]
  | direct s q t => rw [if_neg (fun h => s h.1 h.2),if_neg q,if_pos t]

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.select_none
#print axioms OmegaY.Normalization.Scale.Machine.select_some
