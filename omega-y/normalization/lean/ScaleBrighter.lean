import ScaleAddresses

/-!
Counting depth-labeled addresses at the rightmost differing endpoint.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat} {K J H P : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem Same.order_addr (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : Touch A j t) (e : Touch B b t) (l : j < b) :
    A.addr i j < B.addr i b := by
  have h : Touch B j t ∨ i ≤ j := by
    rcases Nat.lt_or_ge j i with u|u
    · exact .inl (((g.earlier v u).change s v.lt).trans v')
    exact .inr u
  rw [← s.addr v.lt g.lt]
  rcases h with h|h
  · exact addr.lt v' h e l
  unfold Table.addr;split <;> split <;> omega

theorem Same.eq_addr (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : Touch A j t) (e : Touch B b t) (l : A.addr i j = B.addr i b) : j = b := by
  rcases Nat.lt_trichotomy j b with u|u|u
  · exact False.elim (Nat.ne_of_lt (s.order_addr v v' g e u) l)
  · exact u
  exact False.elim (Nat.ne_of_lt (s.symm.order_addr v' v e g u) l.symm)

theorem depth_strict (A : Table) (i : ℕ) : Addr.Increasing A.depth (fun q => Contains A q i) :=
  fun ⦃_ _⦄ b c y => ((b.earlier c y.le).to_touch y).deeper

theorem depth_pool (g : B K b t) (z : ∀ j, B.depth j ≤ D) (y : K.height ≤ M) :
    K.map B.depth ∈ Addr.pool (D+1) M := by
  have c := chain_support (Table.loc g) (.inl rfl)
  exact ⟨(depth_strict _ _).valid c (valid g),Addr.map_size.mpr (.inr (Nat.lt_succ_of_le (z _))),
    by rwa [Addr.height_map]⟩

theorem eq_depth_at (g : A K b t) (v : A J b t) (w : K.map A.depth = J.map A.depth) :
    K = J := by
  have h := chain_support (Table.loc g) (.inl rfl)
  have p := chain_support (loc v) (.inl rfl)
  rcases lt_trichotomy K J with s|s|s
  · exact ((depth_strict _ _).lt h p s).ne w |>.elim
  · exact s
  exact ((depth_strict _ _).lt p h s).ne w.symm |>.elim

theorem Same.above (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (w : Touch B b t)
    (h : ∀ ⦃k j⦄, b < j → j < t → (A k j t ↔ B k j t))
    (l : B.addr i b < u) : A.piece i t u P ↔ B.piece i t u P := by
  constructor
  · rintro ⟨j,k,g,e,y⟩
    have z := Table.lt g
    have a : b < j := by
      rcases Nat.lt_trichotomy b j with m|m|m
      · exact m
      · subst j;rw [s.addr v.lt w.lt] at l;omega
      have := s.order_addr v v' (touch g) w m;omega
    exact ⟨_,_,(h a z).mp g,by rw [s.addr v.lt z];exact e,
      by rw [s.depth_map (valid g) ((size g).trans z)];exact y⟩
  rintro ⟨j,k,g,e,y⟩
  have z := Table.lt g
  have a : b < j := by
    rcases Nat.lt_trichotomy b j with m|m|m
    · exact m
    · subst j;omega
    have := addr.lt v' (touch g) w m;omega
  rw [s.addr v.lt z] at e
  rw [s.depth_map (valid g) ((size g).trans z)] at y
  exact ⟨_,_,(h a z).mpr g,e,y⟩

theorem Same.brighter (s : Same B A t) (v : Touch A i t) (v' : Touch B i t)
    (g : B K b t) (m : ¬A K b t)
    (z : ∀ j, B.depth j ≤ D) (y : K.height ≤ M) :
    A.density D M i t (B.addr i b) < B.density D M i t (B.addr i b) := by
  have p : ∀ ⦃k⦄, A k b t → B k b t := by
    intro k e
    exact lower g ((s.loc (lt g)).mpr (Table.loc e))
      (le_of_not_gt fun l => m (lower e ((s.loc (lt g)).mp (Table.loc g)) l.le))
  apply Finset.card_lt_card
  constructor
  · intro R b'
    obtain ⟨u,j,J,f,e,h⟩ := mem_units.mp b'
    have l := s.eq_addr v v' (touch f) (touch g) e
    subst j
    rw [← s.depth_map (valid f) ((size f).trans (lt f))] at h
    exact mem_units.mpr ⟨u,_,_,p f,rfl,h⟩
  intro a'
  have q := a' (mem_units.mpr ⟨depth_pool g z y,_,_,g,rfl,rfl⟩)
  obtain ⟨_,j,J,f,e,w⟩ := mem_units.mp q
  have b' := s.eq_addr v v' (touch f) (touch g) e
  subst j
  rw [← s.depth_map (valid f) ((size f).trans (lt f))] at w
  exact m ((eq_depth_at (p f) g w) ▸ f)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Same.brighter
