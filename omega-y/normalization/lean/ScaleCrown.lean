import ScaleSibling
import ScaleLocal

/-!
Appending a single high edge and every earlier edge forced by it. At the preceding column this gives a cofinal family.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D : Table} {L e y₀ x₀ z₀ : ℕ}
open OneY.Normalization (push pull)
local notation "μ" => push m d
local notation "π₀" => pull m d
local notation "ξ" => m+d
open OneY.Normalization (pull_push)
variable {V W : Table}
variable {T U : Table}
variable {K : Addr}
def crown (A : Table) (r : ℕ) (h : Addr) : Column :=
  fun g i => A.Foot g i r ∧ g ≤ h

theorem crown_left (l : i < r) : crown A r h g i ↔ A g i r ∧ g ≤ h :=
  and_congr_left' (or_iff_right (fun e => l.ne e.1))

theorem crown_dom (l : i ≤ r) : Dom (crown A r h) (col A r) i :=
  fun ⦃_ _⦄ t e b => (b ((crown_left (t.trans_le l)).mp e).1).elim

theorem crown_fits (l : r < x) (s : Loc A r h) : Fits A x (crown A r h) := by
  refine ⟨fun ⦃_ _⦄ e => ⟨e.1.start,e.1.le.trans_lt l⟩,?_,
    fun ⦃_ _ _⦄ e v q => ⟨e.1.lower v q,q.trans e.2⟩,?_,
    fun ⦃_ _⦄ e => (crown_dom e.1.le).trans e.1.order⟩
  · intro k i g t b y z
    rw [crown_left (y.trans_le b.1.le),and_iff_left (z.trans b.2)]
    exact b.1.branch y z
  refine (local_finite s).subset ?_
  rintro g ⟨i,e⟩
  exact ⟨e.1.arrive,e.2⟩

def crowned (l : r < x) (s : Loc A r h) : Table := A.put x _ (crown_fits l s)

theorem crowned_same (l : r < x) (s : Loc A r h) : Same (crowned l s) A x := put_same _
theorem crowned_last (l : r < x) (s : Loc A r h) :
    crowned l s g i x ↔ A.Foot g i r ∧ g ≤ h := put_last _
theorem crowned_peak (l : r < x) (s : Loc A r h) : Peak (crowned l s) x h r :=
  ⟨(crowned_last l s).mpr ⟨.self s,le_rfl⟩,fun e =>
    ⟨((crowned_last l s).mp e).2,fun _ => ((crowned_last l s).mp e).1.le⟩⟩

theorem Ordered.crown (o : Ordered A) (s : Loc A r h) :
    Ordered (crowned (Nat.lt_succ_self r) s) := by
  apply o.put
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
  · exact crown_dom le_rfl
  exact (crown_dom t.le).trans (o t)

theorem degree_bound (A : Table) : ∃ k, ∀ {h i j}, A h i j → h.deg < k := by
  obtain ⟨k,e⟩ := (A.all_finite.image Addr.deg).bddAbove
  exact ⟨k+1,fun {_ i j} v => Nat.lt_succ_of_le (e ⟨_,⟨i,j,v⟩,rfl⟩)⟩

theorem Moved.unique (h : Moved A X Y a d x) (g : Moved A X D a d x) (l : a < x) :
    Y = D :=
  (slide_same h.slide g.slide l.le ((h.pre.trans g.pre.symm).restrict (by omega))).eq h.width g.width

theorem Moved.monotone (h : Moved A X D a d x) (g : Moved B X Y a d x)
    (l : a < x) (s : Short A x B x x) : Short D (x+d) Y (x+d) (x+d) :=
  Slide.strict_lt h.slide g.slide l (h.pre.trans g.pre.symm) s

theorem moved_above (s : Slide X X a d x) (l : a < x) (o : X.Ordered) :
    ∃ A Y, Ordered A ∧ A.n = x+1 ∧ Same A X x ∧ Moved A X Y a d x ∧
      Short X (x+d) Y (x+d) (x+d) := by
  cases x with
  | zero => omega
  | succ x =>
    obtain ⟨k,b⟩ := degree_bound X
    let u := Loc.head x k X
    let A := crowned (Nat.lt_succ_self x) u
    have t : Same A X (x+1) := crowned_same _ _
    obtain ⟨Y,y⟩ := move_last (s.source t) l
    have f := y.slide.carry (Nat.lt_succ_self _) (crowned_peak (Nat.lt_succ_self x) u).bit
    rw [push_right (Nat.le_of_lt_succ l),push_right (Nat.le_of_lt l)] at f
    refine ⟨A,Y,o.crown u,rfl,t,y,short_of_bit y.pre.symm (by omega) f ?_ ?_⟩
    · exact fun v => (lt_irrefl k) (b v)
    intro i r e;omega

end Table

end OmegaY.Normalization.Scale
