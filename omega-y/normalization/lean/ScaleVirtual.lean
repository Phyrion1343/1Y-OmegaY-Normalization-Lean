import ScaleOpen

/-!
Retaining the last column. Dropping the first copy from the
new expansion index gives exactly the original tail of the expansion
sequence. The derivation checks both sides of the seam.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
open OneY.Normalization (push)
variable {V : Table}
theorem push_comp (a b c : ℕ) : push (a+b) c ∘ push a b = push a (b+c) := by
  funext i
  simp only [Function.comp_apply,push]
  split_ifs <;> omega

structure Virtual {A : Table} {x h a} (p : Peak A x h a) (V : Table) : Prop where
  width : V.n = x+(x-a)+1
  start : Same V p.down (x+1)
  packed : Slide A V a (x-a) (x+1)

theorem Peak.virtual_exists (p : Peak A x h a) :
    ∃ V, Virtual p V ∧ (A.Ordered → V.Ordered) := by
  obtain ⟨V,w,s,v,o⟩ := p.anchor.extend p.left.le
  rw [Nat.add_sub_of_le p.left.le] at s
  exact ⟨V,⟨w,s,v⟩,fun g => o g (g.down p)⟩

namespace Virtual
local notation "F" => push a (x-a)
variable {p : Peak A x h a}

theorem first (_v : Virtual p V) : F a = x :=
  (push_at _ _).trans (Nat.add_sub_of_le p.left.le)

theorem peak (v : Virtual p V) : Peak V (F x) (h.map (F)) (F a) :=
  v.packed.peak (Single.push p.left _) p

theorem last (v : Virtual p V) : V.n = F x + 1 := by
  rw [push_right p.left.le,v.width]

theorem gap (v : Virtual p V) : StopBelow A V (F) a h := by
  apply v.packed.below_of_early (Nat.lt_succ_of_lt p.left)
  rw [v.first]
  exact fun ⦃_ _⦄ l e => ((p.right_iff l).mp ((v.start (Nat.lt_succ_self _)).mp e)).2

theorem lowered (v : Virtual p V) : Slide p.down v.peak.down a (x-a) (x+1) :=
  v.packed.down (Single.push p.left _) p v.peak v.gap
    (v.packed.open_of_stop (Nat.lt_succ_of_lt p.left) v.gap)

theorem old_end (_v : Virtual p V) : x < F x := by
  rw [push_right p.left.le]
  have := p.left
  omega

theorem length (v : Virtual p V) : F x - F a = x-a := by
  rw [v.first,push_right p.left.le]
  omega

theorem border_eq (v : Virtual p V) (n : Nat) :
    border (F x) (F a) n = border x a (n+1) := by
  unfold border
  rw [v.length,Nat.succ_mul,push_right p.left.le]
  omega

theorem shift (v : Virtual p V) (e : Tiles v.peak.down B (F a) (F x) n) :
    Tiles p.down B a x (n+1) := by
  have hx := v.old_end
  have r := (e.start.restrict (Nat.succ_le_succ hx.le)).trans
    ((v.peak.down_same.restrict hx).trans v.start)
  refine ⟨r,?_⟩
  intro b l
  cases b with
  | zero =>
    rw [zero_mul]
    exact r.symm.slide _
  | succ b =>
    have s := v.lowered.join (e.block b (Nat.le_of_succ_le_succ l)) (by
      intro j t
      exact Nat.lt_succ_of_le (v.lowered.strict.monotone (Nat.le_of_lt_succ t)))
    have u : push (F a) (b*(F x-F a)) ∘ (F) = push a ((b+1)*(x-a)) := by
      rw [v.length,push_at,push_comp,Nat.succ_mul,Nat.add_comm (x-a)]
    rwa [u] at s
end Virtual

variable {p : Peak A x h a} {X : Table}

theorem Peak.at_end (p : Peak A x h a) (w : A.n = x+1) (e : Goes X A) :
    ∃ n B, Tiles p.down B a x n ∧ X.n = border x a n ∧ Same X B (border x a n) := by
  cases e with
  | @pop _ i r b =>
    have t : i = x := by omega
    subst i
    exact False.elim (b p.bit)
  | @copy _ C u l i n w' p' g' v =>
    have t : u = x := by omega
    subst u
    obtain ⟨rfl,rfl⟩ := p.unique p'
    exact ⟨n,C,g',Nat.min_eq_left v,take_same _ _⟩

theorem Tiles.step (p : Peak A x h a) (w : A.n = x+1) (b : Tiles p.down B a x n)
    (l : X.n = border x a n) (e : Same X B (border x a n)) : Goes X A := by
  obtain ⟨U,h,v,C,c,t⟩ := p.move w n
  have eq := (e.trans (((b.agree c p.left).restrict (Nat.le_succ _)).trans t.symm)).eq l v
  exact eq.symm ▸ h

namespace Virtual
theorem shift_step (v : Virtual p V) (w : A.n = x+1) (e : Goes X V) : Goes X A := by
  obtain ⟨n,B,t,l,a⟩ := v.peak.at_end v.last e
  rw [v.border_eq] at l a
  exact Tiles.step p w (v.shift t) l a

theorem all_steps (v : Virtual p V) (w : A.n = x+1) (e : Goes X A) :
    X = V.take x ∨ Goes X V := by
  obtain ⟨n,B,t,l,a⟩ := p.at_end w e
  cases n with
  | zero =>
    left
    simp only [border,Nat.zero_mul,Nat.add_zero] at l a
    exact (take_eq ((v.start.trans t.start.symm).restrict (Nat.le_succ _)
      |>.trans a.symm) (by rw [v.width]; omega) l).symm
  | succ n =>
    right
    obtain ⟨C,b,_⟩ := v.peak.build n
    have le := v.border_eq n
    have eq := (t.agree (v.shift b) p.left).restrict (Nat.le_succ _)
    exact Tiles.step v.peak v.last b (l.trans le.symm) (by rw [le]; exact a.trans eq)

theorem equal (v : Virtual p V) (w : A.n = x+1) : V.rho = A.rho := by
  apply le_antisymm
  · apply le_of_children
    intro T e
    exact step_lt (v.shift_step w e)
  · apply le_of_children
    intro T e
    rcases v.all_steps w e with rfl|t
    · exact desc_lt (desc_take (by rw [v.width]; omega))
    · exact step_lt t

end Virtual

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Virtual.equal
