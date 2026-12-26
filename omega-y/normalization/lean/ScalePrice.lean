import ScaleRenewed

/-!
Prices are contracted addresses with one extra bottom element. Only their order is used until a numeric bound is needed.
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
abbrev Price := WithBot Addr

noncomputable def price (A : Table) (o : ℕ → ℕ) (i : ℕ) (k : Addr) : Price :=
  (collapse A o i k : WithBot Addr)

def Charged (A : Table) (o : ℕ → ℕ) (i : ℕ) (m : Price) :=
  ∃ d J, o d = o i ∧ Mark A d i J ∧ m = price A o d J

noncomputable def fee (A : Table) (o : ℕ → ℕ) (i : ℕ) : Price := by
  classical
  exact if f : ∃ m, Charged A o i m then f.choose else ⊥

theorem fee.spec (A : Table) (o : ℕ → ℕ) (i : ℕ) :
    fee A o i = ⊥ ∨ Charged A o i (fee A o i) := by
  unfold fee;split
  · next f => exact .inr f.choose_spec
  exact .inl rfl

theorem Mark.bill (f : Mark A d i J) (h : o d = o i) :
    fee A o i = price A o d J := by
  have e : ∃ m, Charged A o i m := ⟨_,_,_,h,f,rfl⟩
  unfold fee;rw [dif_pos e]
  obtain ⟨a,K,_,v,b⟩ := e.choose_spec
  have y := f.parent.only_parent v.parent
  subst a
  obtain rfl := f.label.unique v.label
  exact b

theorem Mark.bill_at (f : Mark A d i J) (h : o d = o i) :
    fee A o i = price A o i J := by
  rw [f.bill h,price,price,(f.collapsed h).1]

theorem Mark.bill_renew (f : Mark A d i J) (h : o d = o i) :
    fee A o i = price A o i (renew d i J) := by
  rw [f.bill h,price,price,(f.collapsed h).2]

theorem Mark.row (h : Mark A d i J) : Loc A i (renew d i J) := by
  have b := h.label.bit
  rcases (le b).eq_or_lt with e|e
  · cases J with
    | sky => exact (pos b rfl).elim
    | tip P q r =>
      change q = d at e
      subst q
      obtain rfl : r = 0 := h.proper rfl
      rw [renew_self]
      exact h.zero b
  rw [renew_left e]
  exact dest b

theorem Chart.row_price (v : Chart A o n M) (l : Live A i)
    (w : Loc A i k) (y : Loc A i K) (z : k ≤ K) :
    price A o i k ≤ price A o i K :=
  WithBot.coe_le_coe.mpr (v.tags.collapse_le v.ord l w y z)

theorem Chart.above (v : Chart A o n M) (l : Live A i) (s : Barrier A i K) :
    fee A o i < price A o i K := by
  rcases fee.spec A o i with z|⟨d,J,e,f,_⟩
  · rw [z];exact WithBot.bot_lt_coe _
  rw [f.bill_renew e]
  exact WithBot.coe_lt_coe.mpr (s.strict v.tags v.ord l f.row (s.rises f))

theorem Chart.split_above (v : Chart A o n M) {w : Gate A} {p : Plan w}
    (k' : p.Pick c K) (l : Live A c) :
    fee A o c < price A o c K := v.above l k'.barrier

theorem Chart.fee_lt (v : Chart A o n M) (f : Child A i j) (l : Live A j)
    (e : o i = o j) : fee A o i < fee A o j := by
  obtain ⟨K,g⟩ := ((v.tags l).above f).2 e
  rw [g.bill e]
  exact v.above (f.path.live v.ord) (g.barrier l v.ord)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Chart.fee_lt
#print axioms OmegaY.Normalization.Scale.Table.Chart.split_above
