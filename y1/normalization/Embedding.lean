import Tiles
import AlignMap

/-! # Embedding of finite tables and alignment of the active bits -/
namespace OneY.Normalization.Table
open CopyCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Carries (A B : Table) (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ ⦃k q i j⦄, j < n → A k q i j → B k (f q) (f i) (f j)

structure Injects (A B : Table) (f : Nat → Nat) : Prop where
  bound : ∀ {i}, i < A.n → f i < B.n
  inc : ∀ {i j}, i < j → j < A.n → f i < f j
  maps : Carries A B f A.n

def Into (A B : Table) := ∃ f, Injects A B f

variable {A B C A' B' : Table} {f g : Nat → Nat} {x y u v K p k q i j : Nat}

namespace Injects

theorem apply (h : Injects A B f) (a : A k q i j) : B k (f q) (f i) (f j) :=
  h.maps (Table.bound a) a

theorem mono (h : Injects A B f) (l : i ≤ j) (s : j < A.n) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le l with rfl | e
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.inc e s)

theorem relabel (h : Injects A B f) (a : Same A' A A'.n) (b : Same B' B B'.n)
    (w : A'.n ≤ A.n) (t : ∀ {i}, i < A'.n → f i < B'.n) : Injects A' B' f :=
  ⟨t,fun l s => h.inc l (Nat.lt_of_lt_of_le s w),
    fun ⦃_ _ _ _⦄ l e => (b (t l)).mpr (h.apply ((a l).mp e))⟩

theorem comp (h : Injects A B f) (e : Injects B C g) : Injects A C (g ∘ f) :=
  ⟨fun hi => e.bound (h.bound hi),fun t l => e.inc (h.inc t l) (h.bound l),
    fun ⦃_ _ _ _⦄ _ b => e.apply (h.apply b)⟩

theorem lower (h : Injects A B f) (px : Peak A x K p y)
    {L r} (pu : Peak B u L r v) (ws : A.n = x+1) (last : f x = u)
    (off : ¬ (K = L ∧ f p = r ∧ f y = v)) : Injects A pu.down f := by
  have hx : x < A.n := by omega
  have l : ∀ {j}, j < A.n → f j < u+1 := by
    intro j a
    rw [← last]; exact Nat.lt_succ_of_le (h.mono (by omega) hx)
  refine ⟨fun e => l e,h.inc,?_⟩
  intro k q i j hj a
  have e := h.apply a
  rcases Nat.eq_or_lt_of_le (by omega : j ≤ x) with eq|lt'
  · subst j
    rw [last] at e ⊢
    rcases Nat.lt_or_ge (f i) v with t|t
    · rw [pu.left_iff t]
      exact (branch (pu.lower_path e (Nat.le_trans (le e) (Nat.le_of_lt t))) t).mp e
    rw [pu.right_iff t]
    refine ⟨e,?_⟩
    rintro ⟨s,rfl,rfl⟩
    have g := h.apply px.bit
    rw [last] at g
    obtain ⟨a1,a2,a3⟩ := px.high a
    obtain ⟨b1,b2,b3⟩ := pu.high g
    have ek : k = K := by omega
    subst K
    have e1 := h.mono (a2 rfl) (Nat.lt_of_le_of_lt px.root_le (Nat.lt_trans px.left hx))
    have e2 := b2 rfl
    have er : f q = f p := by omega
    have pp : q = p := by
      rcases Nat.eq_or_lt_of_le (a2 rfl) with e|e
      · exact e
      · exact False.elim (Nat.ne_of_lt (h.inc e (by
          have := px.root_le; have := px.left; omega)) er)
    subst q
    have ei := h.mono (a3 rfl rfl) (Nat.lt_trans px.left hx)
    have eu := b3 rfl rfl
    exact off ⟨rfl,rfl,by omega⟩
  · exact (pu.down_same (show f j < u by rw [← last]; exact h.inc lt' hx)).mpr e

theorem both_down (h : Injects A B f) (a : Peak A x K p y)
    (b : Peak B u K (f p) (f y)) (last : f x = u) :
    Injects a.down b.down f := by
  have hx := Table.bound a.bit
  have hy := Nat.lt_trans a.left hx
  have l : ∀ {j}, j ≤ x → f j ≤ u := fun t => last ▸ h.mono t hx
  refine ⟨fun t => Nat.lt_succ_of_le (l (Nat.le_of_lt_succ t)),
    fun e g => h.inc e (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ g) hx),?_⟩
  intro k q i j hj v
  have iq := le v
  have ji := lt v
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt'
  · subst j
    rw [last]
    rcases Nat.lt_or_ge i y with s|s
    · exact (b.left_iff (h.inc s hy)).mpr (h.apply ((a.left_iff s).mp v))
    rw [a.right_iff s] at v
    rw [b.right_iff (h.mono s (Nat.lt_trans ji hx))]
    refine ⟨by rw [← last]; exact h.apply v.1,?_⟩
    rintro ⟨ei,rfl,eq⟩
    have yi : y = i := by
      rcases Nat.eq_or_lt_of_le s with e|e
      · exact e
      · exact False.elim (Nat.ne_of_lt (h.inc e (Nat.lt_trans ji hx)) ei.symm)
    have qp : q = p := by
      rcases Nat.lt_trichotomy q p with u'|u'|u'
      · exact False.elim (Nat.ne_of_lt (h.inc u' (Nat.lt_of_le_of_lt a.root_le hy)) eq)
      · exact u'
      · exact False.elim (Nat.ne_of_lt (h.inc u' (Nat.lt_of_le_of_lt iq (Nat.lt_trans ji hx))) eq.symm)
    exact v.2 ⟨yi.symm,rfl,qp⟩
  · have g : f j < u := last ▸ h.inc lt' hx
    exact (b.down_same g).mpr (h.apply ((a.down_same lt').mp v))

end Injects

theorem Into.refl (A : Table) : Into A A :=
  ⟨id,fun g => g,fun h _ => h,fun ⦃_ _ _ _⦄ _ a => a⟩

theorem Into.trans (ab : Into A B) (bc : Into B C) : Into A C := by
  obtain ⟨_,f⟩ := ab
  obtain ⟨_,g⟩ := bc
  exact ⟨_,f.comp g⟩

theorem Packed.into {f : Stretch} {n} (p : Packed A B f n) (wa : A.n ≤ n)
    (wb : ∀ i, i < A.n → f i < B.n) : Into A B :=
  ⟨f.up,fun l => wb _ l,fun l _ => f.strict l,
    fun ⦃_ _ _ _⦄ l a => (p.image (Nat.lt_of_lt_of_le l wa)).mpr a⟩

end OneY.Normalization.Table
