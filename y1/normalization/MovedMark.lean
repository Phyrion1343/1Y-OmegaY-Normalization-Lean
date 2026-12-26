import PrevTall

/-! # Marks strictly inside the block assigned to the clone -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat}

namespace Division
variable (v' : Division A B a H g x)
include v'
local notation "μ" => push a 1

theorem between_bit (l : a ≤ d) (y : d < i) (u : t ≤ x) (b : B k q (d+1) (t+1))
    (c : A k (pull a 1 q) i t) : B k q (i+1) (t+1) := by
  rcases eq_or_ne q a with z|z
  · subst q
    rw [pull_left _ (Nat.le_refl _)] at c
    rcases v'.preserve_bit (Nat.lt_of_le_of_lt l y) u c with g'|⟨_,g'⟩
    · rw [push_base] at g'
      have e := v'.support (show Uses B (a+1) a k a from ⟨_,by have := lt b;omega,root b⟩)
      exact refine g' e
    exact g'
  have w : μ (pull a 1 q) = q := by
    rcases Nat.lt_or_ge q a with g|g
    · rw [pull_left _ (Nat.le_of_lt g),push_left _ g]
    exact push_pull (by omega)
  by_contra n
  have m : ¬B k (μ (pull a 1 q)) (μ i) (t+1) := by
    rw [w,push_right _ (by omega : a ≤ i)];exact n
  obtain ⟨e,_,s,_,h,v⟩ := v'.image_miss (by have := lt c;omega) u c m
  subst t
  obtain ⟨eq,eq',_⟩ := v.resolve_right fun e => by omega
  rw [eq,push_base] at w
  have := (h.top.high b).2.1 rfl
  omega

theorem faces (o : Ordered A) (l : a ≤ d) (j : d < i) (u : i ≤ x)
    (v : Faces A d i) : Faces B (d+1) (i+1) := by
  intro t k q w b e
  have y := w.lt
  have g' := v'.closed (by omega) (Nat.succ_le_succ u) w
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have c := v'.old_image (by omega : a < t) (by omega) b
  rw [← push_right 1 l,pull_push] at c
  have t' := (v'.route o (by omega) (by omega)).mp w
  obtain ⟨z,m⟩ := v t' c (fun b' => e (v'.between_bit l j (by omega) b b'))
  refine ⟨v'.ends o (by omega) (by omega) (by omega) z,?_⟩
  intro L r p h
  obtain ⟨_,_,_,f⟩ := t'.peak
  obtain ⟨_,_,v,_,w⟩ := v'.give_top (by omega) (by omega) f
  have z' := (h.unique v).2.2
  have := m f
  rcases w with w|⟨_,_⟩
  · unfold push at w;split at w <;> omega
  omega

theorem old_rows (o : Ordered A) (l : a ≤ d) (b' : d < i) (w : i < x)
    (p : OldRows A d i) : OldRows B (d+1) (i+1) := by
  intro k j t b u y e
  have l' := y.lt
  have z := lt e.bit
  have g' := v'.closed (by omega) (Nat.succ_le_succ (Nat.le_of_lt w)) y
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have path := (v'.route o (by omega) (by omega)).mp y
  have g := v'.pull_edge (by omega) (by omega) l e
  have t' := p ((shift_image v'.slide w).mp
    (by rw [push_right _ l,push_right _ (by omega : a ≤ i)];exact b :
      B k (μ d) (μ d) (μ i))) (by omega) path g
  constructor
  · intro n
    obtain ⟨last,top⟩ := t'.1 fun f => n (by
      have v := (v'.slide.edge w).mpr f
      rwa [push_right _ l,push_right _ (by omega : a ≤ i)] at v)
    exact ⟨v'.ends o (by omega) (by omega) (by omega) last,
      v'.root_above (by omega) (by omega) l top e.bit⟩
  intro v
  have u' := v'.sees_tall o (by omega : a ≤ j) (by omega : t ≤ x)
    (by rw [push_right _ l];exact v : TallAt B (j+1) k (μ d) (t+1))
  obtain ⟨last,top⟩ := t'.2 u'
  exact ⟨fun f => last ((v'.leaf o (by omega) (by omega)).mp f),
    v'.root_above (by omega) (by omega) l top e.bit⟩

theorem inner_shield (o : Ordered A) (l : a ≤ d) (b : d < i) (w : i < x)
    (h : Shields A d i) : Shields B (d+1) (i+1) := by
  intro k t v y e
  have s := y.1.path.lt
  have u := v'.closed (by omega) (Nat.succ_le_succ (Nat.le_of_lt w)) y.1.path
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have g : a ≤ i := by omega
  have j := v'.prev_end o (by omega : a < i) (Nat.le_of_lt w)
    (by rw [push_right _ g];exact y : EndAt B (i+1) k (μ i) (t+1))
  have p := h ((shift_image v'.slide w).mp
    (by rw [push_right _ l,push_right _ g];exact v : B k (μ d) (μ d) (μ i)))
    j (v'.old_top (by omega) (by omega) g e)
  have z := v'.carry_pass g (by omega) p
  rwa [push_right _ g] at z

theorem moved_mark (o : Ordered A) (l : a ≤ d) (w : i < x) (h : Mark A d i J r) :
    Mark B (d+1) (i+1) J (μ r) := by
  have b := h.parent.path.lt
  have v : a ≤ i := by omega
  have e : Contains A a d := o.between (.inr v'.high.1.path) l (by omega)
  have z := (v'.slide.static l (by omega) v'.valid v'.same e).mpr h.quiet
  have g := (v'.slide.edge w).mpr h.label
  rw [push_right _ l] at z
  rw [push_right _ v,push_right _ l] at g
  refine ⟨(v'.branch o l (Nat.le_of_lt w)).mpr h.parent,g,z,?_,
    v'.faces o l b (Nat.le_of_lt w) h.face,v'.old_rows o l b w h.old,
    v'.inner_shield o l b w h.shield⟩
  intro t c f
  have s := c.path.lt
  have u := v'.closed (by omega) (Nat.succ_le_succ (Nat.le_of_lt w)) c.path
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have p := (v'.branch o v (by omega)).mp c
  have t' := (v'.leaf o (by omega) (by omega)).mp f
  have z' := v'.sends_tall o (by omega) (by omega) (h.grows p t')
  rwa [← push_renew,push_right _ l,push_right _ v] at z'
end Division

end OneY.Normalization.Table
