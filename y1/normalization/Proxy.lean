import Parallel

/-! # Transferring a weakened row endpoint at a protected column -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B U V : Table} {f g : Nat → Nat} {x y z u K r s L w : Nat}

/-- At a possibly weakened column only the demanded top endpoint and
the strictly lower rows on its right have to be compared. -/
structure Proxy (p : Peak A z K r u) (B : Table) (f : Nat → Nat) (s : Nat) : Prop where
  hit : B K s (f u) (f z)
  right : ∀ {k q i}, u ≤ i → p.down k q i z →
    B k (f q) (f i) (f z) ∧ (k < K ∨ k = K ∧ f q < s)

namespace Proxy

variable {p : Peak A z K r u}

theorem direct (p : Peak A z K r u) (a : MapsAt A B f z) (h : Increasing f) :
    Proxy p B f (f r) := by
  refine ⟨a p.bit,?_⟩
  intro k q i l b
  exact ⟨a ((p.right_iff l).mp b).1,(p.right_low l b).imp (fun t => t)
    (fun t => ⟨t.1,h t.2⟩)⟩

theorem lower (t : Proxy p B f s) (p' : Peak B (f z) K s (f u))
    (l : Increasing f) (a : MapsAt A B f u) : MapsAt p.down p'.down f z := by
  intro k q i b
  rcases Nat.lt_or_ge i u with e|e
  · exact (p'.left_iff (l e)).mpr (a ((p.left_iff e).mp b))
  obtain ⟨w,h⟩ := t.right e b
  exact (p'.right_iff (l.le e)).mpr ⟨w,by omega⟩

theorem same (t : Proxy p B f s) (a : Same V A (z+1)) (b : Same U B (f z+1)) :
    Proxy (p.transport (a (Nat.lt_succ_self _)).symm) U f s := by
  let p' : Peak V z K r u := p.transport (a (Nat.lt_succ_self _)).symm
  refine ⟨(b (Nat.lt_succ_self _)).mpr t.hit,?_⟩
  intro k q i l v
  obtain ⟨e,n⟩ := (p'.right_iff l).mp v
  obtain ⟨w,h⟩ := t.right l ((p.right_iff l).mpr ⟨(a (Nat.lt_succ_self _)).mp e,n⟩)
  exact ⟨(b (Nat.lt_succ_self _)).mpr w,h⟩

theorem change (t : Proxy p B f s) (a : ∀ i, i ≤ z → g i = f i) :
    Proxy p B g s := by
  have w := p.left
  refine ⟨by rw [a _ (Nat.le_refl _),a _ (Nat.le_of_lt w)];exact t.hit,?_⟩
  intro k q i l v
  have := le v
  have := lt v
  rw [a _ (Nat.le_refl _),a i (by omega),a q (by omega)]
  exact t.right l v

local notation "S" => Stretch.shift y (x-y)
local notation "T" => Stretch.shift (f y) (f x-f y)

/-- Transport of the right-side demands through a copy. The only
potential collision is with a new row whose root also projects to r. -/
theorem copy (t : Proxy p B f s) (b : Parallel f g x y)
    {P : Peak A x L w y} (v : Virtual P V)
    (m : Slide B U (f y) (f x-f y) (f x+1))
    (seam : MapsAt V U g x)
    (l : z ≤ x) (yz : y < z) (iso : Isolated A z u K r) :
    Proxy ((v.packed.restrict (Nat.succ_le_succ l)).peak (Stretch.shift_thin yz _) p)
      U g ((T).up s) := by
  have zv := Nat.lt_succ_of_le l
  have zu := Nat.lt_succ_of_le (b.src.le l)
  have c : ∀ {i}, (S).dn i = r → Stop V (S) K i i → i = (S).up r := by
    rcases Nat.eq_or_lt_of_le l with i|i
    · subst z
      obtain ⟨e1,e2,e3⟩ := p.unique P
      rw [e1,e2]
      exact fun j h => v.row j h
    exact fun j h => iso.clear (fun _ => i) v j h
  let p' := (v.packed.restrict (Nat.succ_le_succ l)).peak (Stretch.shift_thin yz _) p
  constructor
  · rw [b.up,b.up]
    exact (m.image zu).mpr t.hit
  intro k q i u' e
  obtain ⟨a,n⟩ := (p'.right_iff u').mp e
  have ii := Stretch.shift_thin yz (x-y) (lt a)
  obtain ⟨ad,o⟩ := (v.packed zv ii).mp a
  have r' : u ≤ (S).dn i := (S).reflects (Nat.le_trans u' ((S).infl i))
  have ne : ¬ ((S).dn i = u ∧ k = K ∧ (S).dn q = r) := by
    rintro ⟨d,rfl,t'⟩
    have i' := Nat.le_antisymm ((S).adj.mp (Nat.le_of_eq d)) u'
    exact n ⟨i',rfl,c t' ad.1⟩
  obtain ⟨image,hi⟩ := t.right r' ((p.right_iff r').mpr ⟨o,ne⟩)
  refine ⟨b.bit seam v.packed m yz l a image,?_⟩
  rcases hi with h|⟨k',q'⟩
  · exact .inl h
  refine .inr ⟨k',?_⟩
  have w' : (T).dn (g q) < s := by rw [b.dn];exact q'
  exact (T).before w'

end Proxy

end OneY.Normalization.Table
