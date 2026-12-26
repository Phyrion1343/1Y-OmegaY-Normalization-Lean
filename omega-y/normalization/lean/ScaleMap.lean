import ScaleSeam

/-!
Column maps act on every pair of an address. A comparison below
a zero-degree address is witnessed on the strictly earlier columns.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Addr
variable {h g P : Addr} {i j k d e : Nat}
variable {f s : ℕ → ℕ}
open OrderDual
def replace (f : ℕ → ℕ) (l : Letter) : Letter :=
  letter (f (ofDual (ofLex l).1)) (ofDual (ofLex l).2)

theorem replace_strict (m : StrictMono f) : StrictMono (replace f) := by
  intro a b l
  rcases Prod.Lex.lt_iff.mp l with p|⟨e,y⟩
  · exact Prod.Lex.lt_iff.mpr (.inl (m (show ofDual (ofLex b).1 < ofDual (ofLex a).1 from p)))
  exact Prod.Lex.lt_iff.mpr (.inr ⟨congrArg (fun t => toDual (f (ofDual t))) e,y⟩)

theorem word_map (h : Addr) (f : ℕ → ℕ) : (h.map f).word = h.word.map (replace f) := by
  induction h with
  | sky => rfl
  | tip h i d ih =>
    rw [map_tip,word,ih,word,List.map_append]
    rfl

theorem list_strict {α : Type} [LinearOrder α] {f : α → α} (m : StrictMono f) :
    StrictMono (List.map f) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl _ h).elim
    | cons => exact List.nil_lt_cons _ _
  | cons a l ih =>
    cases v with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons b l' =>
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp h).imp (fun t => m t)
        (fun ⟨e,z⟩ => ⟨congrArg _ e,ih z⟩)

theorem strict (m : StrictMono f) : StrictMono (map f) := by
  intro h g l
  rw [lt_word,word_map,word_map]
  exact list_strict (replace_strict m) (lt_word.mp l)

@[simp] theorem map_id (h : Addr) : h.map id = h := by
  induction h <;> simp_all [map]

theorem map_map (h : Addr) (f s : ℕ → ℕ) : (h.map f).map s = h.map (s ∘ f) := by
  induction h <;> simp_all [map]

theorem map_congr (v : h.Valid) (e : ∀ i, i < h.size → f i = s i) :
    h.map f = h.map s := by
  induction h with
  | sky => rfl
  | tip h i d ih =>
    rw [map_tip,map_tip,e i (by simp),ih v.1]
    exact fun j l => e j ((l.trans_le v.2.1).trans (Nat.lt_succ_self _))

theorem fixed (v : h.Valid) (e : ∀ i, i < h.size → f i = i) : h.map f = h :=
  (map_congr v (s:=id) e).trans (map_id h)

@[simp] theorem map_eq_sky : h.map f = sky ↔ h = sky := by cases h <;> simp [map]
@[simp] theorem permits_map : (h.map f).permits d ↔ h.permits d := by cases h <;> rfl
theorem map_size : (h.map f).size ≤ j ↔ (h = sky ∨ f h.q < j) := by
  cases h <;> simp [size,map,q]
theorem size_map (m : StrictMono f) : (h.map f).size ≤ f i ↔ h.size ≤ i := by
  cases h with
  | sky => simp [map,size]
  | tip P j d => exact m.lt_iff_lt

theorem map_valid (m : StrictMono f) : (h.map f).Valid ↔ h.Valid := by
  induction h with
  | sky => rfl
  | tip h i d ih => rw [map_tip,valid_tip,valid_tip,ih,size_map m,permits_map]

theorem not_permits_of_zero (r : h.deg = 0) (p : h ≠ sky) (l : h.permits d) : False :=
  (Nat.not_lt_zero d) (((permits_iff p).mp l).trans_eq r)

theorem before_zero (v : h.Valid) (w : (tip P i 0).Valid) (t : h < tip P i 0) :
    ∃ g, g.Valid ∧ g.size ≤ i ∧ h ≤ g ∧ g < P := by
  induction h with
  | sky => exact (t.not_ge (le_sky _)).elim
  | tip h j e ih =>
    rcases lt_trichotomy j i with l|rfl|l
    · exact ⟨_,v,l,le_rfl,t.trans (tip_lt _ _ _)⟩
    · have s := base_mono w.1 w.2.1 t.le
      refine ⟨h,v.1,v.2.1,(tip_lt _ _ _).le,s.lt_of_ne ?_⟩
      rintro rfl
      rcases Nat.eq_zero_or_pos e with rfl|e
      · exact (lt_irrefl _ t)
      exact t.asymm (tip_right _ _ e)
    have k : h < tip P i 0 := by
      rcases lt_trichotomy h (tip P i 0) with s|rfl|s
      · exact s
      · exact (Nat.not_lt_zero e v.2.2).elim
      exact (t.asymm (lt_tip w l s e)).elim
    obtain ⟨g,b,c,d,z⟩ := ih v.1 k
    exact ⟨g,b,c,(tip_lt _ _ _).le.trans d,z⟩

theorem before_degree_zero (v : h.Valid) (w : g.Valid) (d : g.deg = 0) (p : g ≠ sky)
    (l : h < g) : ∃ a, a.Valid ∧ a.size ≤ g.q ∧ h ≤ a ∧ a < g := by
  cases g with
  | sky => contradiction
  | tip P i e =>
    obtain rfl : e = 0 := d
    obtain ⟨a,y,b,c,k⟩ := before_zero v w l
    exact ⟨a,y,b,c,lt_tip y b k _⟩
end Addr

end OmegaY.Normalization.Scale
