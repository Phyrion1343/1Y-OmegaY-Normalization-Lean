import ScaleOrder

/-!
Address strings. The empty prefix is above its extensions.
The absence of a relation will be expressed separately.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


inductive Addr where
  | sky
  | tip (base : Addr) (root degree : Nat)
  deriving Repr

namespace Addr
open OrderDual

abbrev Letter := Lex (ℕᵒᵈ × ℕᵒᵈ)
def letter (i d : Nat) : Letter := toLex (toDual i,toDual d)
def word : Addr → List Letter
  | sky => []
  | tip h i d => h.word ++ [letter i d]

theorem word_inj : Function.Injective word := by
  intro x
  induction x with
  | sky => rintro (_|⟨y,j,e⟩) h <;> simp_all [word]
  | tip x i d ih =>
    rintro (_|⟨y,j,e⟩) h
    · simp [word] at h
    rw [word,word,List.append_singleton_inj] at h
    obtain ⟨p,z⟩ := h
    change (i,d) = (j,e) at z
    cases z
    rw [ih p]

instance : LinearOrder Addr := LinearOrder.lift' (fun a => toDual a.word)
  (fun {_ _} h => word_inj h)

def size : Addr → ℕ
  | sky => 0
  | tip _ i _ => i+1
def q : Addr → ℕ
  | sky => 0
  | tip _ i _ => i
def deg : Addr → ℕ
  | sky => 0
  | tip _ _ d => d
def permits : Addr → ℕ → Prop
  | sky, _ => True
  | tip _ _ e, d => d < e
def Valid : Addr → Prop
  | sky => True
  | tip h i d => h.Valid ∧ h.size ≤ i ∧ h.permits d
def map (f : ℕ → ℕ) : Addr → Addr
  | sky => sky
  | tip h i d => tip (h.map f) (f i) d

variable {h g P : Addr} {i j k d e : Nat}

theorem lt_word : h < g ↔ g.word < h.word := Iff.rfl

@[simp] theorem tip_lt (P : Addr) (i d : Nat) : tip P i d < P := by
  rw [lt_word,word]
  have s := List.Lex.append_left (· < ·) (List.Lex.nil (a:=letter i d) (l:=[])) P.word
  rw [List.append_nil] at s
  exact s

theorem le_sky (h : Addr) : h ≤ sky := by
  induction h with
  | sky => exact le_rfl
  | tip h i d ih => exact (tip_lt h i d).le.trans ih

theorem lt_sky (s : h ≠ sky) : h < sky := (le_sky h).lt_of_ne s

theorem tip_left (P : Addr) (l : i < j) (d e : ℕ) : tip P i d < tip P j e := by
  rw [lt_word,word,word]
  have lt : letter j e < letter i d := Prod.Lex.lt_iff.mpr (.inl l)
  exact List.Lex.append_left (· < ·) (List.Lex.rel lt) _

theorem tip_right (P : Addr) (i : Nat) (l : d < e) : tip P i d < tip P i e := by
  rw [lt_word,word,word]
  have lt : letter i e < letter i d := Prod.Lex.lt_iff.mpr (.inr ⟨rfl,l⟩)
  exact List.Lex.append_left (· < ·) (List.Lex.rel lt) _

theorem valid_cap (v : h.Valid) {m : Nat} (l : h.size ≤ m) :
    ∀ a ∈ h.word, ofDual (ofLex a).1 < m := by
  induction h generalizing m with
  | sky => simp [word]
  | tip h i d ih =>
    rw [word]
    intro a ha
    have t : i < m := l
    rcases List.mem_append.mp ha with z|z
    · exact (ih v.1 v.2.1 a z).trans t
    rw [List.mem_singleton.mp z]
    exact t

theorem before {u w : List Letter} {c : Letter}
    (t : u < w) (s : ∀ a ∈ w, c < a) : u ++ [c] < w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact (lt_irrefl _ t).elim
    | cons a w => exact List.cons_lt_cons_iff.mpr (.inl (s _ (by simp)))
  | cons a u ih =>
    cases w with
    | nil => exact (List.not_lt_nil _ t).elim
    | cons b w =>
      rw [List.cons_append,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp t).imp_right fun ⟨a',t'⟩ =>
        ⟨a',ih t' (fun c e => s c (List.mem_cons_of_mem _ e))⟩

theorem lt_tip (v : h.Valid) (l : h.size ≤ i) (t : h < g) (d : ℕ) :
    h < tip g i d := by
  rw [lt_word,word]
  exact before (lt_word.mp t) fun a ha =>
    Prod.Lex.lt_iff.mpr (.inl (valid_cap v l a ha))

theorem valid_tip : (tip P i d).Valid ↔ P.Valid ∧ P.size ≤ i ∧ P.permits d := Iff.rfl

@[simp] theorem q_tip : (tip P i d).q = i := rfl
@[simp] theorem deg_tip : (tip P i d).deg = d := rfl
@[simp] theorem size_tip : (tip P i d).size = i + 1 := rfl
@[simp] theorem tip_permits : (tip P i d).permits e ↔ e < d := Iff.rfl
@[simp] theorem map_tip (f : ℕ → ℕ) : (tip P i d).map f = tip (P.map f) (f i) d := rfl

theorem size_eq (s : h ≠ sky) : h.size = h.q + 1 := by
  cases h <;> simp_all [q,size]
theorem permits_iff (s : h ≠ sky) : h.permits d ↔ d < h.deg := by
  cases h <;> simp_all [permits,deg]
theorem q_map {f : ℕ → ℕ} (s : h ≠ sky) : (h.map f).q = f h.q := by
  cases h <;> simp_all [map]
@[simp] theorem deg_map {f : ℕ → ℕ} : (h.map f).deg = h.deg := by cases h <;> rfl

theorem base_mono {d e : ℕ}
    (w : g.Valid) (r : g.size ≤ i) (t : tip h i d ≤ tip g i e) :
    h ≤ g := by
  by_contra! c
  exact (lt_tip w r c d).not_ge (t.trans (tip_lt g i e).le) 

end Addr

end OmegaY.Normalization.Scale
