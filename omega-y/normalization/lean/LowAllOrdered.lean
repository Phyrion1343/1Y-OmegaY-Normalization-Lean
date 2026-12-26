import LowOrdered

/-!
# Prefix induction for the truncated board, with no hypothesis on its height
-/
namespace OmegaY.Normalization.Low
open Geometry Geometry.Frame PTO
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {front w : List Nat} {last : Nat}
open OneY.Normalization (Table)

open Expansion

theorem last_pos (e : Legal (front ++ [last])) : 0 < last := by
  have h : ∀ i ∈ front ++ [last], 0 < i := by
    rcases e with e|⟨t,e,p⟩
    · simp [e]
    intro i h
    rw [e,List.mem_cons] at h
    exact h.elim (fun y => by omega) (p i)
  exact h _ (by simp)

theorem lower_order (f : build (front ++ [last]) = .ok A)
    (s : (board (build_normal_of_success f)).Ordered)
    (w : build (front ++ [k]) = .ok B) (e : k ≤ last) :
    (board (build_normal_of_success w)).Ordered := by
  induction last using Nat.strongRecOn generalizing A with
  | ind last ih =>
    rcases lt_or_eq_of_le e with lt|rfl
    · have pos := last_pos (build_success_legal w)
      have high : 1 < last := by omega
      obtain ⟨p⟩ := prepare_word (build_success_legal f) high
      have eq := Except.ok.inj (f.symm.trans p.initial_build)
      subst A
      refine ih (last-1) (by omega) p.reduced_build ?_ (by omega)
      obtain ⟨g⟩ := p.root_geometry high
      by_cases sh : Short p.lastTop.row
      · obtain ⟨r,t⟩ := Cut.peak g sh
        rw [Cut.seam high g sh t]
        exact s.down t
      rw [Cut.high_unchanged high g sh]
      exact s
    have eq := Except.ok.inj (f.symm.trans w)
    subst A
    exact s

theorem short_order {T : Table} (w : T.n ≤ 1) : T.Ordered := by
  intro j t l k q i m h g
  have := Table.bound h
  omega

theorem ordered (h : build w = .ok A) :
    (board (build_normal_of_success h)).Ordered := by
  induction w using List.reverseRecOn generalizing A with
  | nil =>
    apply short_order
    change A.size ≤ 1
    simp [build_size h]
  | append_singleton s v ih =>
    by_cases hs : 0 < s.length
    · obtain ⟨B,f⟩ := (build_succeeds_iff_legal s).mpr (build_success_legal h).front
      obtain ⟨m,ge,C,g,o⟩ := large_order f (ih f) hs v
      exact lower_order g o h ge
    apply short_order
    change A.size ≤ 1
    rw [build_size h,List.length_append,List.length_singleton]
    omega

end OmegaY.Normalization.Low
