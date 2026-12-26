import ScalePrevTree

/-!
Exact images and the one exceptional old zero degree at interior endpoints.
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
theorem preserve_bit (l : a < i) (u : t ≤ x) (b : A k i t) :
    B (k.map (μ)) (i+1) (t+1) ∨
      (k.q = a ∧ k.deg = 0 ∧ B k (i+1) (t+1) ∧ Top B (t+1) k) := by
  by_cases h : B (k.map (μ)) (μ i) (t+1)
  · rw [push_right l.le] at h;exact .inl h
  obtain ⟨e,y,L,z,f,g⟩ := v'.image_miss l.le u b h
  subst t
  obtain ⟨r,d,w,rfl,_⟩ := g.resolve_right (fun v => l.ne v.1.symm)
  refine .inr ⟨r,d,?_,_,f.top⟩
  obtain ⟨Y,p,v⟩ := f.info
  have m := p.carry (Nat.lt_succ_self _) b
  rw [push_right l.le,push_right v'.left.le] at m
  have g := p.carry (Nat.lt_succ_of_lt (lt b)) (source b (r.trans_lt l))
  rw [r,push_at,push_right l.le] at g
  have c := Table.trans ((v.trim.pre (Nat.succ_lt_succ v'.left)).mp w) g (map_up p.strict _)
  have v₀ := Table.lower m (dest c) (map_up p.strict _)
  by_contra z'
  rcases (v.trim.missing (Nat.lt_succ_of_le l.le) v₀ z').2.2 with g|g
  · exact lt_irrefl _ g.2.2.2.2
  exact l.ne (Nat.succ.inj g.1).symm

theorem edge_image (l : a < i) (u : t ≤ x) (b : Edge A i t K) :
    Edge B (i+1) (t+1) (K.map (μ)) ∨
      (K.q = a ∧ K.deg = 0 ∧ Edge B (i+1) (t+1) K ∧ Top B (t+1) K) := by
  rcases v'.preserve_bit l u b.bit with e|⟨r,d,f,q⟩
  · refine .inl ⟨e,?_⟩
    intro k z
    obtain ⟨_,w,g⟩ := v'.old_cover l.le u z
    exact g.trans ((shiftMono _ _).monotone (b.high w))
  obtain ⟨_,p⟩ := q
  exact .inr ⟨r,d,⟨f,fun ⦃_⦄ q => (p.high q).1⟩,_,p⟩

theorem give_top (l : a < t) (u : t ≤ x) (b : Peak A t K y) :
    ∃ L z, Peak B (t+1) L z ∧
      ((z = μ y ∧ (L = K.map (μ) ∨
       (L = K ∧ K.q = a ∧ K.deg = 0 ∧ B K a (a+1)))) ∨
       (y = a ∧ z = a ∧ L = K.lip a ∧ B L a (a+1))) := by
  rcases u.eq_or_lt with e|e
  · subst t
    obtain ⟨_,_,_,_,f⟩ := v'.ending
    obtain ⟨e₁,e₂⟩ := b.unique f.old
    rw [e₁,e₂]
    exact ⟨_,_,f.top,f.shape⟩
  have h := (v'.slide.restrict e).peak (Single.push l _) b
  rw [push_right l.le] at h
  exact ⟨_,_,h,.inl ⟨rfl,.inl rfl⟩⟩

theorem root_above (l : a < t) (u : t ≤ x) (d : K.deg = 0) (q : Top A t K)
    (b : B (K.map (μ)) j (t+1)) : Top B (t+1) (K.map (μ)) := by
  obtain ⟨_,z⟩ := q
  obtain ⟨L,y,v,r⟩ := v'.give_top l u z
  have le' := (v.high b).1
  rcases r with ⟨_,e|⟨rfl,_,_,_⟩⟩|⟨_,_,e,b'⟩
  · exact ⟨_,e ▸ v⟩
  · exact ⟨_,(le_antisymm (map_up (pushMono a 1) L) le') ▸ v⟩
  have y' : Admissible a K := fun _ => d
  rw [y'.lip] at e
  subst L
  exact ⟨_,(le_antisymm (map_up (pushMono a 1) K) le') ▸ v⟩

theorem before_peak (o : Ordered A) (l : a < t) (u : t ≤ x) (w : a < L.q)
    (b : Top B (t+1) L) : ∃ K, Top A t K ∧ L = K.map (μ) := by
  obtain ⟨_,_,p⟩ := (v'.high.1.earlier o l u).path.peak
  obtain ⟨M,r,z,e⟩ := v'.give_top l u p
  obtain ⟨_,g⟩ := b
  obtain ⟨rfl,_⟩ := g.unique z
  refine ⟨_,⟨_,p⟩,?_⟩
  rcases e with ⟨_,e|⟨rfl,q,_⟩⟩|⟨_,_,_,e⟩
  · exact e
  · exact (q.not_gt w).elim
  exact (w.not_ge (Table.le e)).elim

theorem old_top (o : Ordered A) (l : a < t) (u : t ≤ x) (w : a ≤ K.q)
    (g : K ≠ .sky) (b : Top B (t+1) (K.map (μ))) : Top A t K := by
  obtain ⟨R,v,e⟩ := v'.before_peak o l u (by rw [Addr.q_map g,push_right w];omega) b
  rwa [(shiftMono a 1).injective e]

end Division

end Table

end OmegaY.Normalization.Scale
