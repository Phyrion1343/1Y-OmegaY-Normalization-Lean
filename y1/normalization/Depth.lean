import FanSize

/-! # An absolute bound on the length of every path -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

noncomputable section
open Finset
open scoped Classical

def fore (A : Table) (i : Nat) := (range i).filter (fun j => Touch A j i)
def depth (A : Table) (i : Nat) := (fore A i).card

theorem mem_fore : j ∈ A.fore i ↔ Touch A j i := by
  simp only [fore,mem_filter,mem_range]
  exact ⟨And.right,fun f => ⟨f.lt,f⟩⟩

theorem Touch.deeper (v : Touch A i j) : depth A i < depth A j := by
  apply card_lt_card
  exact ⟨fun _ u => mem_fore.mpr ((mem_fore.mp u).trans v),
    fun b => Nat.lt_irrefl _ (mem_fore.mp (b (mem_fore.mpr v))).lt⟩

theorem Contains.deeper (v : Contains A i j) : depth A i ≤ depth A j :=
  v.elim (fun e => Nat.le_of_eq (congrArg _ e)) fun u => Nat.le_of_lt u.deeper

theorem ancestors_lt (v : Touch A i t) (u : Touch A j t) :
    depth A i < depth A j ↔ i < j := by
  constructor
  · exact fun l => Nat.lt_of_not_le (fun g =>
      Nat.not_le_of_lt l (((show Contains A j t from .inr u).earlier (.inr v) g).deeper))
  exact fun b => (v.earlier u b).deeper

theorem Chart.depth_limit (v' : Chart A o n M) (i : Nat) :
    A.depth i ≤ n * stride n M := by
  rw [← card_range (n * stride n M)]
  apply card_le_card_of_injOn (treeGrade A o n M)
  · intro j l
    exact mem_range.mpr (v'.tree_limit ((mem_fore.mp l).live v'.ord))
  intro j u k w e
  have b := mem_fore.mp u
  have c := mem_fore.mp w
  rcases Nat.lt_trichotomy j k with h|h|h
  · exact False.elim (Nat.ne_of_lt (v'.asc (b.earlier c h) (c.live v'.ord)) e)
  · exact h
  exact False.elim (Nat.ne_of_lt (v'.asc (c.earlier b h) (b.live v'.ord)) e.symm)

theorem Same.depth (h : Same B A t) (l : i < t) : B.depth i = A.depth i := by
  suffices B.fore i = A.fore i from congrArg Finset.card this
  ext j;rw [mem_fore,mem_fore]
  exact ⟨fun b => b.change h.symm l,fun b => b.change h l⟩

theorem Ins.kept (v' : Ins A B a L) (h : Touch B j (push a L i)) :
    push a L (pull a L j) = j := by
  obtain ⟨_,_,b⟩ := h
  exact v'.free.undo b

theorem Ins.preimage (v' : Ins A B a L) (h : Touch B j (push a L i)) :
    Touch A (pull a L j) i := by
  apply v'.paths.mp
  rwa [v'.kept h]

theorem Ins.depth (v' : Ins A B a L) (i : Nat) :
    B.depth (push a L i) = A.depth i := by
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (pull a L)
    · intro j h
      exact mem_fore.mpr (v'.preimage (mem_fore.mp h))
    intro j b k c e
    have := congrArg (push a L) e
    rwa [v'.kept (mem_fore.mp b),v'.kept (mem_fore.mp c)] at this
  apply card_le_card_of_injOn (push a L)
  · intro j b
    exact mem_fore.mpr (v'.paths.mpr (mem_fore.mp b))
  exact fun _ _ _ _ e => (push_inj _ _).mp e
end

end OneY.Normalization.Table
