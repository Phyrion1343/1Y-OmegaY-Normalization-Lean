import ScaleTrimmed

/-!
Exact position of the rightmost peak at a clone seam, including an upward correction to the lip of a positive self degree.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P h k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

structure Finish (A X Y : Table) (a x : Nat) (K : Addr) (y : Nat) (L : Addr) (z : Nat) : Prop where
  trim : Trimmed X Y a x K y L z
  shape : (z = push a 1 y ∧ (L = K.map (push a 1) ∨
      (L = K ∧ K.q = a ∧ K.deg = 0 ∧ X K a (a+1)))) ∨
    (y = a ∧ z = a ∧ L = K.lip a ∧ X L a (a+1))
  lower : K.q = a → K.deg = 0 → X K a (a+1) → L = K
  early : y = a → z = a → K.deg = 0 → ¬Risk A (x+1) K
  special : y = a → K.deg = 0 → X K a (a+1) → L = K ∧ (z = a ∨ Risk A (x+1) K)

theorem Slice.finish {p : Peak F x K y} {b : Peak X (x+1) L z}
    (v : Slice p X Z Y a 1) (h : Joint A X Z b a K y) : Finish A X Y a x K y L z := by
  rcases h with ⟨e,u⟩|⟨ya,g,h,t,n,w,_⟩
  · have r := (v.immediate b e).2
    refine ⟨?_,r,?_,?_,?_⟩
    · rcases r with ⟨rfl,s⟩|⟨rfl,rfl,_⟩
      · exact v.cap_same b s
      exact v.cap_early b
    · intro q d g
      rcases r with ⟨w,m|m⟩|⟨_,_,f,_⟩
      · have t : X K (μ y) (x+1) := by
          have f : Loc X (μ y) K := by
            rcases (q.symm.trans_le p.root_le).eq_or_lt with s|s
            · rw [← s,push_at];exact dest g
            have k := (loc p.bit).source (q.trans_lt s)
            have c := v.slide.carry p.left k
            rw [q,push_at] at c
            exact dest (Table.trans g c (map_up v.ceil.strict _))
          have b' := b.bit
          rw [w,m] at b'
          exact Table.lower b' f (map_up v.ceil.strict _)
        exact (b.lost t (by rw [e];exact v.floor_miss (round_start (valid p.bit) (Table.pos p.bit) q d (by decide)))).2.symm
      · exact m.1
      have a' : Admissible a K := fun _ => d
      exact f.trans a'.lip
    · intro w j k
      subst y z
      rcases r with ⟨g,_⟩|⟨_,_,s,t⟩
      · rw [push_at] at g;omega
      have c : Admissible a K := fun _ => k
      rw [c.lip] at s
      subst L
      exact u rfl k t (fun m => (Nat.not_succ_le_self _ ((b.high m).2 rfl)))
    intro w k t
    subst y
    have m := v.low_bit rfl k t
    have c : Admissible a K := fun _ => k
    have n : ¬b.down K a (x+1) := by rw [e,← c.lip];exact v.floor_low
    have l := b.lost m n
    exact ⟨l.2.symm,.inl l.1.symm⟩
  subst y
  obtain ⟨eq,x'⟩ := b.lost t n
  subst z L
  have r : K = K.map (μ) ∨ (K = K ∧ K.q = a ∧ K.deg = 0 ∧ X K a (a+1)) := by
    rcases p.root_le.eq_or_lt with e|e
    · exact .inr ⟨rfl,e,g,h⟩
    exact .inl (map_left (valid p.bit) ((Addr.size_eq (Table.pos p.bit)).trans_le e)).symm
  have i : a+1 = μ a := (push_at _ _).symm
  refine ⟨?_,.inl ⟨i,r⟩,fun _ _ _ => rfl,fun _ t' => (Nat.succ_ne_self _ t').elim,
    fun _ _ _ => ⟨rfl,.inr w⟩⟩
  rw [i] at b ⊢
  exact v.cap_same b r

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.finish
