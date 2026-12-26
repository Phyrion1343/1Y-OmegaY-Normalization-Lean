import ScaleSupply

/-!
Extending a finite embedding by a shifted tail, and transporting its initial part into an enlarged background.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def glued (h : Nat → Nat) (a d e i : Nat) := if i ≤ a+d then h i else i-d+e

theorem glue_tail {h : Nat → Nat}
    (link : h (a+d) = a+e) (pre : ∀ i, i < a → h i = i)
    (inc : ∀ {i j}, i < j → j ≤ a+d → h i < h j)
    (bits : Carries X Y h (a+d+1))
    (left : Slide A X a d A.n) (right : Slide B Y a e A.n)
    (same : Same A B A.n) (wx : X.n = A.n+d) (wy : A.n+e ≤ Y.n)
    (pos : a < A.n) : Into X Y := by
  let F := glued h a d e
  have old : ∀ {i}, i ≤ a+d → F i = h i := fun l => if_pos l
  have last : ∀ {i}, a+d < i → F i = i-d+e := fun l => if_neg (Nat.not_le.mpr l)
  have low : ∀ {i}, i ≤ a+d → h i ≤ a+e := by
    intro i t
    rcases Nat.eq_or_lt_of_le t with rfl|l
    · exact Nat.le_of_eq link
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (inc l (Nat.le_refl _)) link)
  have strict : ∀ {i j}, i < j → F i < F j := by
    intro i j t
    rcases Nat.lt_or_ge (a+d) j with v|v
    · rw [last v]
      rcases Nat.lt_or_ge (a+d) i with u|u
      · rw [last u]; omega
      · rw [old u]; have := low u; omega
    · rw [old v,old (by omega : i ≤ a+d)]; exact inc t v
  have fixed : ∀ {i}, i < a → F i = i := fun t => (old (by omega)).trans (pre _ t)
  have move (i : Nat) : F (push a d i) = push a e i := by
    rcases Nat.lt_or_ge i a with l|l
    · rw [push_left l,push_left l,fixed l]
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · rw [push_at,push_at,old (Nat.le_refl _),link]
    · rw [push_right l,push_right l,last (by omega : a+d < i+d)]; omega
  refine ⟨F,?_,fun t _ => strict t,?_⟩
  · intro i g
    rcases lt_or_ge (a+d) i with l|l
    · rw [last l]; omega
    rw [old l]; have := low l; omega
  have pre' := bits.change (s:=F) (fun i l => (old (Nat.le_of_lt_succ l)).symm)
  have direct : Carries A Y (F ∘ push a d) A.n := by
    rw [show F ∘ push a d = push a e from funext move]
    exact fun ⦃_ _ _⦄ l g => right.carry l ((same l).mp g)
  have w : A.n = A.n-1+1 := by omega
  rw [w] at left direct
  have m := left.propagate (fun _ _ l => strict l) pre' direct
  rwa [show A.n-1+d+1 = X.n by omega] at m

def Pin (X Y : Table) (a d e : Nat) :=
  ∃ h : Nat → Nat, h (a+d) = a+e ∧ (∀ i, i < a → h i = i) ∧
    (∀ {i j}, i < j → j ≤ a+d → h i < h j) ∧ Carries X Y h (a+d+1)

theorem Pin.use (h : Pin X Y a d e) (r : Same W X (a+d+1))
    (left : Slide A W a d A.n) (right : Slide B Y a e A.n)
    (same : Same A B A.n) (wx : W.n = A.n+d) (wy : A.n+e ≤ Y.n)
    (pos : a < A.n) : Into W Y := by
  obtain ⟨h,j,t,l,u⟩ := h
  exact glue_tail j t l (fun ⦃_ _ _⦄ b g => u b ((r b).mp g)) left right same wx wy pos

theorem lift_anchor (r : Rebase X W f (a+1)) (l : Linear f a) (dx : a+d < X.n)
    {H : Nat → Nat} (hi : Injects (X.take (a+d+1)) Y H) (link : H (a+d) = f a+e)
    (pre : ∀ i, i < a+1 → f i = H i)
    (s : Same W Y (f (a+1))) (wide : f (a+1) ≤ Y.n) :
    Pin W Y (f a) d e := by
  have t := r.trim (by omega : a+1 ≤ a+d+1) dx
  have z : f (a+d+1) = f a+d+1 := by rw [l (by omega : a ≤ a+d+1)]; omega
  have u : (W.take (f (a+d+1))).n = f a+d+1 := by
    rw [take_n,Nat.min_eq_left (by rw [r.width]; exact r.mono.monotone dx : f (a+d+1) ≤ W.n)]
    exact z
  have forward : ∀ i, a+1 ≤ i → i < (X.take (a+d+1)).n → f (a+1) ≤ H i := by
    intro i g b
    rw [l.succ (Nat.le_refl _),pre a (Nat.lt_succ_self _)]
    exact hi.inc g b
  have p := t.lift_embedding hi pre forward wide
    (((take_same _ _).restrict (r.mono.monotone (by omega : a+1 ≤ a+d+1))).trans s)
  refine ⟨Rebase.lifted f H (a+1),?_,?_,?_,?_⟩
  · rw [← l.add (Nat.le_refl _) d,Rebase.lifted_image t pre]; exact link
  · intro i v
    exact if_pos (Nat.lt_trans v (r.mono (Nat.lt_succ_self _)))
  · intro i j v b
    exact p.inc v (by omega)
  · intro k i j b g
    exact p.apply (take_bit.mpr ⟨by omega,g⟩)

/-- A map of a finite anchor prefix, fixed through its base column. -/
def Route (X Z : Table) (a d j : Nat) :=
  ∃ h : Nat → Nat, h (a+d) = j ∧ (∀ i, i < a+1 → h i = i) ∧
    (∀ {i t}, i < t → t ≤ a+d → h i < h t) ∧ Carries X Z h (a+d+1)

theorem Route.ident {j : Nat} (dz : a+d = j) (s : Same X Z (a+d+1)) :
    Route X Z a d j :=
  ⟨id,dz,fun _ _ => rfl,fun e _ => e,fun ⦃_ _ _⦄ w e => by simpa using (s w).mp e⟩

end Table

end OmegaY.Normalization.Scale
