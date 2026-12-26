import ScaleSiblingFunds

/-!
Preservation of the child count and the last-child allowance inside a division.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
theorem pull_succ (v : a ≤ i) : pull a 1 (i+1) = i := by
  rw [← push_right (d:=1) v,pull_push]

theorem pull_pre (l : i ≤ a) : pull a 1 i = i := by
  rcases l.eq_or_lt with rfl|l
  · exact pull_gap le_rfl (Nat.le_succ _)
  exact pull_left l

namespace Division
variable (v' : Division A B a H x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem depth_grows (l : a ≤ i) (s : i < x) : A.depth i < B.depth (i+1) := by
  have y : Touch B a (i+1) := by
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact touch v'.link
    exact (touch v'.link).trans (v'.path l (Nat.le_of_lt s))
  have t : A.depth i ≤ (B.fore (i+1) \ {a}).card := by
    apply Finset.card_le_card_of_injOn μ
    · intro j b
      have p := (v'.slide.path s).mpr (mem_fore.mp b)
      rw [push_right l] at p
      refine Finset.mem_sdiff.mpr ⟨mem_fore.mpr p,?_⟩
      have := no_gap a 1 j
      simp only [Finset.mem_singleton];omega
    exact fun _ _ _ _ e => (pushMono _ _).injective e
  apply Nat.lt_of_le_of_lt t
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset,fun u => ?_⟩
  exact (Finset.mem_sdiff.mp (u (mem_fore.mpr y))).2 (Finset.mem_singleton.mpr rfl)

theorem degree_move (w : Ordered A) (l : a ≤ i) (u : t ≤ x) :
    degree B (i+1) (t+1) = degree A i t := by
  apply Nat.le_antisymm
  · apply degree.map (fun j => j-1)
    · intro j e c
      have h := c.path.lt
      exact ⟨by omega,(v'.branch w l (by omega : j-1 ≤ x)).mp (by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)];exact c)⟩
    intro j b _ c _ z y
    have := c.path.lt;have := z.path.lt; omega
  exact degree.map Nat.succ (fun ⦃j⦄ e c => ⟨Nat.succ_le_succ e,
    (v'.branch w l (e.trans u)).mpr c⟩) (fun ⦃_ _⦄ _ _ _ _ e => Nat.succ.inj e)

theorem terminal_keep (w : Ordered A) (p : Peak A t K i) (l : a ≤ i)
    (u : t ≤ x) (c : Child A i t) :
    ∃ Q, Peak B (t+1) Q (i+1) ∧ π Q.q = K.q := by
  rcases Nat.eq_or_lt_of_le u with e|e
  case inr =>
    have y := (v'.slide.restrict e).peak (Single.push (l.trans_lt p.left) 1) p
    rw [push_right l,push_right (l.trans p.left.le)] at y
    exact ⟨_,y,by rw [Addr.q_map (Table.pos p.bit),pull_push]⟩
  subst t
  obtain ⟨_,_,P,z,y⟩ := v'.ending
  obtain ⟨rfl,rfl⟩ := p.unique y.old
  rcases y.shape with ⟨b,rfl|⟨rfl,b',_⟩⟩|⟨rfl,_,e,f⟩
  · rw [push_right l] at b
    exact ⟨_,b ▸ y.top,by rw [Addr.q_map (Table.pos p.bit),pull_push]⟩
  · rw [push_right l] at b
    exact ⟨_,b ▸ y.top,pull_pre b'.le⟩
  obtain ⟨_,m,h⟩ := v'.high.1.of_child w c (.inl rfl)
  exact False.elim (h.not_ge ((p.high m).1.trans (y.le_row.trans (v'.cap f))))

theorem after_end (l : j ≤ a) (m : LastIn A j x) : LastIn B j (x+1) := by
  obtain ⟨S,u,v⟩ := v'.skipped
  have e := v'.left
  have q := Nat.lt_succ_of_le l
  have r := u.paths (i:=j) (t:=a+1)
  have t := v.paths (i:=j) (t:=a+1)
  rw [push_at,push_left q,show a+1+(x-a) = x+1 by omega] at r
  rw [push_at,push_left q,show a+1+(x+1-a) = x+1+1 by omega] at t
  exact fun y => m (r.mpr (t.mp y))

theorem locked (w : Ordered A) (l : a ≤ i) (u : t ≤ x) (b : Locked A o i t) :
    Locked B (o ∘ π) (i+1) (t+1) := by
  have c := b.child
  have e := c.path.lt
  have y := v'.left
  obtain ⟨_,p,q⟩ := b.highest
  obtain ⟨r,m,z⟩ := v'.terminal_keep w p l u c
  have i' : π (i+1) = i := by rw [← push_right (d:=1) l,pull_push]
  refine ⟨(v'.branch w l u).mpr c,⟨_,m,by simp only [Function.comp_apply,i',z];exact q⟩,?_⟩
  intro j k h
  simp only [Function.comp_apply,i'] at h
  have f := k.le
  rcases Nat.lt_or_ge a j with g|g
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have l' : a ≤ j := by omega
    rw [show π j.succ = j by unfold pull;split <;> omega] at h
    have c' := (v'.route' w l' (by omega : i ≤ x)).mp k
    exact v'.ends w l' (by omega) u (b.ends c' h)
  rw [pull_pre g] at h
  have j' : Contains A j a :=
    (v'.valid.between k g (by omega)).change v'.same.symm (Nat.lt_succ_self _)
  have z' := b.ends (j'.trans (w.between (.inr v'.high.1.path) l (by omega))) h
  have eq := z'.ends (by omega) w (j'.trans (.inr v'.high.1.path))
  have : t = x := by omega
  subst t
  exact v'.after_end g z'
end Division

end Table

end OmegaY.Normalization.Scale
