import ScaleLeftPart

/-!
Recovery of a fixed top address and transport across the independent tail.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

namespace Division
variable (v' : Division A B a H x)
include v'
theorem original_peak (o : Ordered A) (l : a < t) (w : t ≤ x)
    (y : k.q ≤ a) (q : k.deg = 0) (e : Top B (t+1) k) : Top A t k := by
  obtain ⟨K,_,p⟩ := (v'.high.1.earlier o l w).path.peak
  obtain ⟨L,_,b,f⟩ := v'.give_top l w p
  obtain ⟨_,z⟩ := e
  obtain ⟨rfl,_⟩ := b.unique z
  suffices L = K by rw [this];exact ⟨_,p⟩
  rcases f with ⟨_,h|h⟩|⟨rfl,_,h,_⟩
  · rw [h,Addr.q_map (pos p.bit)] at y
    apply h.trans
    apply map_left (Table.valid p.bit)
    rw [Addr.size_eq (pos p.bit)]
    unfold push at y;split at y <;> omega
  · exact h.1
  rw [h] at q ⊢
  exact lip_zero (loc p.bit) (h ▸ pos b.bit) q

theorem fixed_top (l : a < t) (w : t ≤ x) (u : k.q < a) (g : Top A t k) : Top B (t+1) k := by
  obtain ⟨_,p⟩ := g
  obtain ⟨L,_,z,b⟩ := v'.give_top l w p
  suffices L = k by exact ⟨_,this ▸ z⟩
  rcases b with ⟨_,h|h⟩|⟨_,_,h,_⟩
  · exact h.trans (map_left (Table.valid p.bit) (by rw [Addr.size_eq (pos p.bit)];exact u))
  · exact h.1
  exact h.trans (Admissible.lip (fun e => (u.ne e).elim))

theorem later_path (u : i ≤ a) (l : x < t) : Touch B i (t+1) ↔ Touch A i t := by
  have c := v'.left
  obtain ⟨S,z,b⟩ := v'.skipped
  have eq := (b.paths (i:=i) (t:=t-(x-a))).trans z.paths.symm
  rw [push_left (by omega : i < a+1),push_left (by omega : i < a+1),
      push_right (by omega : a+1 ≤ t-(x-a)),push_right (by omega : a+1 ≤ t-(x-a)),
      show t-(x-a)+(x-a)=t by omega,show t-(x-a)+(x+1-a)=t+1 by omega] at eq
  exact eq

theorem later_high (u : i ≤ a) (l : x < t) (m : k.Valid) (y : k.size ≤ a+1) : TallAt B i k (t+1) ↔ TallAt A i k t := by
  have c := v'.left
  obtain ⟨S,z,b⟩ := v'.skipped
  have eq := (b.tall_at (i:=i) (t:=t-(x-a)) (K:=k)).trans z.tall_at.symm
  rw [map_left m y,map_left m y,push_left (by omega : i < a+1),push_left (by omega : i < a+1),
      push_right (by omega : a+1 ≤ t-(x-a)),push_right (by omega : a+1 ≤ t-(x-a)),
      show t-(x-a)+(x-a)=t by omega,show t-(x-a)+(x+1-a)=t+1 by omega] at eq
  exact eq
end Division

end Table

end OmegaY.Normalization.Scale
