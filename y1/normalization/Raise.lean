import Virtual

/-! # An inverse to lowering when the seam is prescribed -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A : Table} {x K r y : Nat}

/-- A seam can receive a new maximum at y if it agrees with column y
on the left, has only lower rows to the right, and already has every
lower row forced at y by the new maximum. -/
structure CanRaise (A : Table) (x K r y : Nat) : Prop where
  root : r ≤ y
  valid : r < y → A K r r y
  left : y < x
  same : ∀ {k q i}, i < y → (A k q i x ↔ A k q i y)
  low : ∀ {k q i}, y ≤ i → A k q i x → k < K ∨ k = K ∧ q < r
  prior : ∀ {q}, A K q q r → A K q y x
  layer : ∀ {k}, k < K → A k y y x

namespace CanRaise

def liftedCol (A : Table) (x K r y : Nat) : Column :=
  fun k q i => (A k q i x ∧ (k < K ∨ k = K ∧ q ≤ r)) ∨ (k = K ∧ q = r ∧ i = y)

theorem fits (h : CanRaise A x K r y) : Fits A.bit x (liftedCol A x K r y) := by
  have t := h.root
  have a := h.left
  refine ⟨?_,?_,?_,?_,?_,?_,K+1,?_⟩
  · rintro k q i (⟨b,_⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨le b,lt b⟩
    · exact ⟨t,a⟩
  · rintro k q i (⟨b,_⟩|⟨rfl,rfl,rfl⟩)
    · exact source b
    · exact h.valid
  · intro k q j b c l
    rcases b with ⟨b,p⟩|⟨e,f,w⟩
    · rcases c with ⟨c,_⟩|⟨e,f,w⟩
      · exact Table.prior b c l
      · rw [w]; exact (h.same (by omega : q < y)).mp b
    · rcases c with ⟨_,p⟩|⟨_,_,_⟩ <;> omega
  · intro k q i j b l
    rcases b with ⟨b,p⟩|⟨e,f,w⟩
    · constructor
      · rintro (⟨c,_⟩|⟨v,u,d⟩)
        · exact (Table.branch b l).mp c
        · have := h.low (by omega : y ≤ j) b
          omega
      · exact fun c => .inl ⟨(Table.branch b l).mpr c,p⟩
    · rw [w]
      constructor
      · rintro (⟨c,_⟩|⟨_,_,_⟩)
        · exact (h.same (by omega : i < y)).mp c
        · omega
      · exact fun c => .inl ⟨(h.same (by omega : i < y)).mpr c,by omega⟩
  · rintro k q v i (⟨b,p⟩|⟨rfl,rfl,rfl⟩) c
    · have := lt c
      exact .inl ⟨Table.refine b c,by omega⟩
    · exact .inl ⟨h.prior c,.inr ⟨rfl,Nat.le_of_lt (lt c)⟩⟩
  · rintro k L q i (⟨b,p⟩|⟨rfl,rfl,rfl⟩) l
    · exact .inl ⟨Table.layer b l,.inl (by omega)⟩
    · exact .inl ⟨h.layer l,.inl l⟩
  · rintro k q i (⟨_,g⟩|⟨_,_,_⟩) <;> omega

def result (h : CanRaise A x K r y) : Table := A.put x _ h.fits

theorem peak (h : CanRaise A x K r y) : Peak h.result x K r y := by
  refine ⟨(put_last h.fits).mpr (.inr ⟨rfl,rfl,rfl⟩),?_⟩
  intro k q i b
  rcases (put_last h.fits).mp b with ⟨b,s⟩|⟨e,u,v⟩
  · refine ⟨by omega,by omega,?_⟩
    intro a u
    exact Nat.le_of_not_lt fun t => by have := h.low (Nat.le_of_lt t) b;omega
  · exact ⟨by omega,by omega,by omega⟩

theorem undo (h : CanRaise A x K r y) (w : A.n = x+1) : h.peak.down = A := by
  have s : Same h.result A x := put_same h.fits
  apply column_ext (h.peak.down_same.trans s) rfl w
  intro k q i
  rcases Nat.lt_or_ge i y with l|l
  · rw [h.peak.left_iff l,s h.left,h.same l]
  rw [h.peak.right_iff l]
  unfold result
  rw [put_last]
  constructor
  · rintro ⟨⟨b,_⟩|⟨a,g,t⟩,e⟩
    · exact b
    · exact False.elim (e ⟨t,a,g⟩)
  · intro b
    have := h.low l b
    exact ⟨.inl ⟨b,by omega⟩,by omega⟩

end CanRaise

end OneY.Normalization.Table
