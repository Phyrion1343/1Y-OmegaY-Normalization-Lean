import ScaleImage

/-!
Closure under grouped column extension, including the weaker
local ordering condition needed on auxiliary tables.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {f s : ℕ → ℕ} {U V W : Column} {b c : ℕ}
open OneY.Normalization (push)
namespace Span

theorem spread_dom (p : Span A B f j) (v : Fits A j U)
    (i0 : i < j) (z : Group f i t) (d : Dom U (col A i) i) :
    Dom (spread B f U) (col B (f i)) t := by
  rintro r g l ⟨k,y,b,h,s,u⟩ e
  have m : k < i := by
    have w : k ≤ i := le_of_not_gt fun q => (y.low q).not_ge (l.le.trans z.cap)
    refine w.lt_of_ne ?_
    rintro rfl
    rcases b with ⟨a,_⟩|b
    · exact (l.trans_le z.cap).ne a
    exact e b
  have no : ¬ A h k i := fun c => e (b.depart (p.carry i0 c) u)
  obtain ⟨a,x,ka,ai,w,o⟩ := d m s no
  exact ⟨f a,x.map f,y.cap.trans_lt (p.strict ka),z.low ai,p.carry i0 w,
    fun q => o ((p.spread_leader (ai.trans i0) v).mp q)⟩

theorem spread_fits (p : A.Span B f j) (v : Fits A j U) :
    Fits B (f j) (spread B f U) := by
  refine ⟨fun ⦃_ _⦄ h => p.spread_shape v h,fun ⦃_ _ _ _⦄ e => p.spread_branch v e,
    fun ⦃_ _ _⦄ e => spread_lower e,p.spread_finite v,?_⟩
  rintro h i ⟨a,y,b,g,w,r⟩
  exact (p.spread_dom v (v.shape w).2 y (v.localOrder w)).trans b.order

theorem spread_order (p : A.Span B f j) (o : B.Ordered) (v : Fits A j U)
    (u : ∀ i, i < j → Dom U (col A i) i)
    (r : ∀ {t}, t < f j → ∃ i, i < j ∧ Group f i t)
    (t : ℕ) (l : t < f j) : Dom (spread B f U) (col B t) t := by
  obtain ⟨i,y,q⟩ := r l
  refine (p.spread_dom v y q (u i y)).trans ?_
  rcases q.cap.eq_or_lt with rfl|v
  · exact Dom.refl _ _
  exact o v

theorem push_range (l : a < j) (e : t < push a d j) :
    ∃ i, i < j ∧ Group (push a d) i t := by
  refine ⟨OneY.Normalization.pull a d t,?_,Group.pushPull _ _ _⟩
  rw [push_right l.le] at e
  unfold OneY.Normalization.pull
  split <;> omega

def add (p : Span A B f j) : Table :=
  B.put (f j) _ (p.spread_fits (A.fits j))

theorem add_same (p : Span A B f j) : Same p.add B (f j) := put_same _
theorem add_n (p : Span A B f j) : p.add.n = f j+1 := rfl

theorem add_last (p : Span A B f j) :
    p.add h t (f j) ↔ spread B f (col A j) h t := put_last _

theorem add_span (p : Span A B f j)
    (r : ∀ {t}, t < f j → ∃ i, i < j ∧ Group f i t) :
    Span A p.add f (j+1) := by
  apply (p.target p.add_same.symm (fun _ t => p.strict t)).grow _ _ r
  · intro h i v
    exact p.add_last.mpr ((p.spread_leader (lt v) (A.fits j)).mpr v)
  intro g i t ij z v
  obtain ⟨y,w⟩ := (spread_iff z).mp (p.add_last.mp v)
  exact ⟨(Foot.same p.add_same (p.strict ij)).mpr y,w⟩

theorem add_order (p : Span A B f j) (o : A.Ordered) (v : B.Ordered)
    (r : ∀ {t}, t < f j → ∃ i, i < j ∧ Group f i t) :
    p.add.Ordered :=
  v.put _ (p.spread_order v (A.fits j) (fun _ l => o l) r)

end Span

theorem Anchor.extend (b : Anchor A B a d) (l : a ≤ x) :
    ∃ C : Table, C.n = x+d+1 ∧ Same C B (a+d+1) ∧
      A.Slide C a d (x+1) ∧ (A.Ordered → B.Ordered → C.Ordered) := by
  induction x, l using Nat.le_induction with
  | base =>
    let T := ofColumns (a+d+1) B (fun i _ => B.fits i)
    have m : Same T B (a+d+1) := fun ⦃_ _ _⦄ k => and_iff_right k
    exact ⟨T,rfl,m,b.start.target m.symm (fun i h =>
      Nat.lt_succ_of_le ((b.start.strict.monotone (Nat.le_of_lt_succ h)).trans_eq
        (push_at a d))),fun _ v => v.transfer m⟩
  | succ n an ih =>
    obtain ⟨C,w,s,p,t⟩ := ih
    have l : a < n+1 := Nat.lt_succ_of_le an
    have c := push_right (d:=d) l.le
    refine ⟨p.add,?_,(p.add_same.restrict (by rw [c]; omega)).trans s,
      p.add_span (Span.push_range l),fun o v => p.add_order o (t o v) (Span.push_range l)⟩
    rw [p.add_n,c]

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Anchor.extend
