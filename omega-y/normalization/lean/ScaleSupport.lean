import ScaleGrowing

/-!
Address support and relabeling by a function strictly increasing on the used indices.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Addr
variable {P H K k L g h : Addr} {a i j d e q n m t r : ℕ} {f : ℕ → ℕ}
open OrderDual
variable {α : ℕ → Prop}
def On (α : ℕ → Prop) : Addr → Prop
  | sky => True
  | tip P j _ => P.On α ∧ α j

theorem On.last (h : k.On α) (p : k ≠ sky) : α k.q := by
  cases k with
  | sky => contradiction
  | tip => exact h.2

theorem On.mono {β : ℕ → Prop} (v : k.On α) (z : ∀ ⦃r⦄, α r → β r) :
    k.On β := by
  induction k with
  | sky => trivial
  | tip _ _ _ ih => exact ⟨ih v.1,z v.2⟩

theorem On.word (v : k.On α) (l : Letter) (p : l ∈ k.word) :
    α (ofDual (ofLex l).1) := by
  induction k with
  | sky => simp [Addr.word] at p
  | tip _ _ _ ih =>
    rw [Addr.word,List.mem_append,List.mem_singleton] at p
    rcases p with p|rfl
    · exact ih v.1 p
    exact v.2

def Increasing (f : ℕ → ℕ) (α : ℕ → Prop) :=
  ∀ ⦃i j⦄, α i → α j → i < j → f i < f j

theorem Increasing.valid (m : Increasing f α) (s : h.On α) (v : h.Valid) :
    (h.map f).Valid := by
  induction h with
  | sky => trivial
  | tip P i d ih =>
    refine ⟨ih s.1 v.1,map_size.mpr ?_,permits_map.mpr v.2.2⟩
    by_cases z : P = sky
    · exact .inl z
    exact .inr (m (s.1.last z) s.2 ((size_eq z).symm.trans_le v.2.1))

theorem Increasing.words (m : Increasing f α) {u v : List Letter}
    (s : ∀ a ∈ u, α (ofDual (ofLex a).1))
    (t : ∀ a ∈ v, α (ofDual (ofLex a).1)) (l : u < v) :
    u.map (replace f) < v.map (replace f) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl _ l).elim
    | cons => exact List.nil_lt_cons _ _
  | cons a u ih =>
    cases v with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons b v =>
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp l with e|⟨rfl,l'⟩
      · left
        rcases Prod.Lex.lt_iff.mp e with p|⟨y,z⟩
        · exact Prod.Lex.lt_iff.mpr (.inl (m (t b (by simp)) (s a (by simp)) p))
        exact Prod.Lex.lt_iff.mpr (.inr ⟨congrArg (fun x => toDual (f (ofDual x))) y,z⟩)
      exact .inr ⟨rfl,ih (fun a e => s a (by simp [e])) (fun a e => t a (by simp [e])) l'⟩

theorem Increasing.lt (m : Increasing f α) (s : h.On α) (t : g.On α) (l : h < g) :
    h.map f < g.map f := by
  rw [lt_word,word_map,word_map]
  exact m.words t.word s.word (lt_word.mp l)

theorem Increasing.le (m : Increasing f α) (s : h.On α) (t : g.On α) (l : h ≤ g) :
    h.map f ≤ g.map f := by
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  exact (m.lt s t l).le
end Addr

end OmegaY.Normalization.Scale
