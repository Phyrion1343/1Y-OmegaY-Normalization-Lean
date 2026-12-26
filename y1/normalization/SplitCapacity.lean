import SiblingFunds

/-! # Moving a terminal leaf and its allowance across a split -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

namespace Division
variable (v' : Division A B a H g x)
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
      rw [push_right _ l] at p
      refine Finset.mem_sdiff.mpr ⟨mem_fore.mpr p,?_⟩
      have := push_out a 1 j
      simp only [Finset.mem_singleton];omega
    exact fun _ _ _ _ e => (push_inj _ _).mp e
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

theorem terminal_keep (w : Ordered A) (p : Peak A t K r i) (l : a ≤ i)
    (u : t ≤ x) (c : Child A i t) :
    ∃ q, Peak B (t+1) K q (i+1) ∧ π q = r := by
  rcases Nat.eq_or_lt_of_le u with e|e
  case inr =>
    have y := (v'.slide.restrict e).peak (Stretch.shift_thin
      (Nat.lt_of_le_of_lt l p.left) 1) p
    exact ⟨μ r,by rw [← push_right 1 l,← push_right 1 (Nat.le_trans l (Nat.le_of_lt p.left))];exact y,
      pull_push _ _ _⟩
  subst t
  obtain ⟨_,_,_,s,z,y⟩ := v'.ending
  obtain ⟨rfl,rfl,rfl⟩ := p.unique y.old
  have b : z = i+1 := by
    rcases y.place with b|⟨b,_,_,f,_⟩
    · rw [b,push_right _ l]
    subst i
    obtain ⟨_,_,m,h⟩ := v'.high.1.of_child w c (.inl rfl)
    have := p.high m;have := v'.cap f;omega
  refine ⟨s,by rw [← b];exact y.top,?_⟩
  rcases y.row with b|⟨b,e,_⟩
  · rw [b,pull_push]
  rw [b,e,pull_left _ (Nat.le_refl _)]


theorem after_end (l : j ≤ a) (m : LastIn A j x) : LastIn B j (x+1) := by
  obtain ⟨S,u,v⟩ := v'.skipped
  have e := v'.left
  have q := Nat.lt_succ_of_le l
  have r := u.paths (i:=j) (t:=a+1)
  have t := v.paths (i:=j) (t:=a+1)
  rw [push_base,push_left _ q,show a+1+(x-a) = x+1 by omega] at r
  rw [push_base,push_left _ q,show a+1+(x+1-a) = x+1+1 by omega] at t
  exact fun y => m (r.mpr (t.mp y))

theorem locked (w : Ordered A) (l : a ≤ i) (u : t ≤ x) (b : Locked A o i t) :
    Locked B (o ∘ π) (i+1) (t+1) := by
  have c := b.child
  have e := c.path.lt
  have y := v'.left
  obtain ⟨_,_,p,q⟩ := b.highest
  obtain ⟨r,m,z⟩ := v'.terminal_keep w p l u c
  have i' : π (i+1) = i := by rw [← push_right 1 l,pull_push]
  refine ⟨(v'.branch w l u).mpr c,⟨_,_,m,by simp only [Function.comp_apply,i',z];exact q⟩,?_⟩
  intro j k h
  simp only [Function.comp_apply,i'] at h
  have f := k.le
  rcases Nat.lt_or_ge a j with g|g
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have l' : a ≤ j := by omega
    rw [show π j.succ = j by unfold pull;split <;> omega] at h
    have c' := (v'.route' w l' (by omega : i ≤ x)).mp k
    exact v'.ends w l' (by omega) u (b.ends c' h)
  rw [pull_left _ g] at h
  have j' : Contains A j a :=
    (v'.valid.between k g (by omega)).change v'.same.symm (Nat.lt_succ_self _)
  have z' := b.ends (j'.trans (w.between (.inr v'.high.1.path) l (by omega))) h
  have eq := z'.ends (by omega) w (j'.trans (.inr v'.high.1.path))
  have : t = x := by omega
  subst t
  exact v'.after_end g z'
end Division

end OneY.Normalization.Table
