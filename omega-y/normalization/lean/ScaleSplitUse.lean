import ScaleStage

/-!
Pasting the new projected prefix ahead of the divided branch gives a strict lexicographic increase at unchanged rank.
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
variable {N M' : Addr}
namespace Plan
variable {u : Gate A} (p : Plan u)

theorem prepare_split (e : Division A B c J j) (ca : c ≤ u.a) (l : u.last ≤ j) :
    ∃ W, Paste B p.F W (c+1) ∧ Ordered W ∧ Same W A u.x ∧ Short A u.x W u.x u.x := by
  have v : c < u.x := Nat.lt_of_le_of_lt ca u.cut
  have b : c+1 ≤ B.n := Nat.le_of_lt (bound e.link)
  obtain ⟨W,q⟩ := Paste.build ((p.prev.restrict v).trans e.same.symm)
    (by rw [p.slice.left];omega) b
  have le : u.x ≤ j := Nat.le_trans (Nat.le_add_right _ _) l
  exact ⟨W,q,q.ordered e.valid p.ordered (e.accept u.valid p.prev p.slice.left p.advance le),
    q.advance p.prev p.advance p.slice.left⟩

theorem lower_cover (s : p.Seam) (e : Division A B c J u.last) (ca : c ≤ u.a) :
    ∃ V, ShiftCover p.old.down V c 1 ∧ Available B V (c+1) (u.last+1) := by
  have l := (p.lower s).2.path
  have z : c < p.b := Nat.lt_of_le_of_lt ca p.base
  have t := u.valid.interval e.high.1.path z (Nat.le_of_lt p.path.lt)
  have t' := (t.change u.start.symm (Nat.lt_succ_of_lt p.path.lt)).change p.old.down_same p.path.lt
  have r : A.take (u.last+1) = u.X := u.source
  have k : ∀ X, A.take (u.last+1) = X → ∀ k z, ∀ b : Peak X u.last k z,
      Touch b.down c u.last → ∃ V, ShiftCover b.down V c 1 ∧ Available B V (c+1) (u.last+1) := by
    intro X r' k z b h
    subst X
    exact e.behind b h
  exact k _ r _ _ p.old (t'.trans l)

theorem split_use (e : Division A B c J j) (ca : c ≤ u.a) (l : u.last ≤ j)
    (h : Slice p.top X p.D p.Y u.a u.d) (hit : Touch X u.a u.anchor) (v : ShiftCover X V c 1)
    (t : Available B V (c+1) (u.last+1)) (s : SupportAt B X c u.a u.d)
    (r' : SafeAt B X c u.x u.a u.d p.K p.y) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  obtain ⟨W,f,o,w,w'⟩ := p.prepare_split e ca l
  refine ⟨W,f,o,w,w',t.retain e f o ?_⟩
  intro n P ps pa pl pr po
  refine Scene.by_division h p.ordered p.width hit v ?_ ?_ ?_ ⟨_,(t.common t.path.lt).mpr e.link⟩ po pl pr pa
  · rw [ps];exact s
  · rw [ps];exact r'
  · rw [ps];exact e.provision t

theorem split_change (e : Division A B c J j) (ca : c ≤ u.a) (l : u.last ≤ j)
    (s : SupportAt B u.X c u.a u.d)
    (safe : u.last < j → SafeAt B u.X c u.x u.a u.d p.K p.y)
    (finish : u.last = j → p.Seam ∧ SafeAt B p.old.down c u.x u.a u.d p.K p.y) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  rcases Nat.eq_or_lt_of_le l with rfl|v
  · obtain ⟨z,r'⟩ := finish rfl
    obtain ⟨V,q,t⟩ := p.lower_cover z e ca
    exact p.split_use e ca l (p.lower z).1 ((u.clash.root p.active).change p.old.down_same u.axis) q t (s.same (p.old.down_same.restrict u.axis)) r'
  obtain ⟨V,q,t⟩ := e.before (Nat.lt_of_le_of_lt ca (Nat.lt_trans u.cut
    (Nat.lt_add_of_pos_right u.offset))) v
  have w : A.take (u.last+1) = u.X := u.source
  rw [w] at q
  exact p.split_use e ca l p.slice (u.clash.root p.active) q t s (safe v)
end Plan

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Plan.split_change
