import ScaleIsolated
import Parallel

/-!
Comparison of one column during parallel copies. The underlying arithmetic of the position maps is shared with 1-Y.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B V U T X F D S Y W : Table} {x y z u r i j k q c d e a m t n b : ℕ}
  {f g : ℕ → ℕ} {K L J D₀ M N H h : Addr}
local notation "α" => push y (x-y)
local notation "β" => push (f y) (f x-f y)
def MapsAt (A B : Table) (f : ℕ → ℕ) (x : ℕ) :=
  ∀ ⦃k i⦄, A k i x → B (k.map f) (f i) (f x)

theorem MapsAt.change (t : MapsAt A B f z) (a : ∀ i, i ≤ z → g i = f i) :
    MapsAt A B g z := by
  intro k i v
  rw [a _ le_rfl,a _ (lt v).le,addr_eq v (f:=g) (s:=f) (fun i l => a i l.le)]
  exact t v

theorem MapsAt.loc (v : MapsAt A B f j) (d : StrictMono f)
    (w : Loc A j h) : Loc B (f j) (h.map f) := by
  refine ⟨(Addr.map_valid d).mpr w.valid,?_⟩
  rcases w.atCol with e|⟨P,k,rfl,b⟩
  · rw [Addr.q_map w.pos]
    exact .inl (v e)
  refine .inr ⟨P.map f,k,rfl,?_⟩
  rcases b with rfl|b
  · exact .inl rfl
  rw [Addr.q_map (pos b)]
  exact .inr (v b)

theorem MapsAt.foot (v : MapsAt A B f j) (d : StrictMono f)
    (w : Foot A h i j) : Foot B (h.map f) (f i) (f j) := by
  rcases w with ⟨rfl,s⟩|s
  · exact .self (v.loc d s)
  exact .inr (v s)

structure Parallel (f g : ℕ → ℕ) (x y : ℕ) : Prop where
  valid : y < x
  src : StrictMono f
  dst : StrictMono g
  old : ∀ {i}, i ≤ x → g i = f i
  up : ∀ i, g (push y (x-y) i) = push (f y) (f x-f y) (f i)

theorem parallel_exists (h : StrictMono f) (v : y < x) :
    ∃ g, Parallel f g x y := by
  obtain ⟨g,u⟩ := OneY.Normalization.Table.parallel_exists (f:=f) (fun ⦃_ _⦄ l => h l) v
  exact ⟨g,v,h,fun _ _ l => u.dst l,u.old,u.moved⟩

namespace Parallel

theorem row (h : Parallel f g x y) (K : Addr) :
    (K.map (α)).map g = (K.map f).map (β) := by
  rw [Addr.map_map,Addr.map_map,show g ∘ (α) = (β) ∘ f from funext h.up]

theorem bit (h : Parallel f g x y)
    (c : Slide B U (f y) (f x-f y) (f x+1)) (t : j ≤ x)
    (a : MapsAt V U g (α i)) (e : V.Foot L k (α i))
    (v : L ≤ K.map (α)) (u : B (K.map f) (f i) (f j)) :
    U (L.map g) (g k) (g (α j)) := by
  have z := c.carry (Nat.lt_succ_of_le (h.src.monotone t)) u
  rw [← h.row,← h.up,← h.up] at z
  exact (a.foot h.dst e).depart z ((Addr.strict h.dst).monotone v)

theorem carry (h : Parallel f g x y) (b : Slide A V y (x-y) (x+1))
    (c : Slide B U (f y) (f x-f y) (f x+1)) (l : y < j) (t : j ≤ x)
    (a : ∀ i, Touch A i j → MapsAt V U g (α i))
    (z : MapsAt A B f j) : MapsAt V U g (α j) := by
  intro k i v
  obtain ⟨r,o,e⟩ := Span.push_range l (lt v)
  obtain ⟨q,u,s,w⟩ := b.back (Nat.lt_succ_of_le t) o e v
  exact h.bit c t (a _ (touch s)) q w (z s)

end Parallel

end Table

end OmegaY.Normalization.Scale
