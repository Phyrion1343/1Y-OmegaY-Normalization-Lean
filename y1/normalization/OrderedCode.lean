import Snoc

/-! # Characterization of exactly the numerical tables -/
namespace OneY.Normalization
open Numeric RootIndexed RootGeometry
open ZeroY (Expr)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s t : Expr} {A : Table} {m n j : Nat}

open Table

theorem snoc_ordered (w : 0 < length s) (o : Ordered (code s)) (m : Nat) :
    Ordered (code (snoc s w m)) := by
  obtain ⟨k,b⟩ := (code s).finite
  have l : length s = length s-1+1 := by omega
  obtain ⟨n,h,u⟩ := snoc_link w l k m
  have r : Ordered (code (snoc s w n)) := by
    refine ordered_high (by rw [code_n,snoc_len];omega) ?_ (high_agrees u ?_)
    · rw [← l,← code_take,snoc_take]; exact o
    · intro k' q i a
      exact b ((snoc_pre w n (by omega)).mp a)
  suffices ∀ d, ∀ m, n = m+d → Ordered (code (snoc s w m)) from this (n-m) _ (by omega)
  intro d
  induction d with
  | zero => exact fun i e => by simpa [← show n = i from e] using r
  | succ d ih =>
    intro i e
    obtain ⟨_,_,_,p,v⟩ := snoc_down w i
    rw [← v]; exact (ih (i+1) (by omega)).down p

theorem code_ordered (s : Expr) : Ordered (code s) := by
  suffices ∀ n, ∀ s : Expr, length s = n → Ordered (code s) from this _ _ rfl
  intro n
  induction n with
  | zero =>
    intro t w j x u k q i l e
    have a : x < length t := bound e
    omega
  | succ n ih =>
    intro t w
    by_cases l : 0 < n
    · obtain ⟨m,v,e⟩ := snoc_split w l
      have r : length (t.take n) = n := by
        change (t.values.take n).length = n
        rw [List.length_take]; unfold length at w;omega
      exact e.symm ▸ snoc_ordered v (ih _ r) m
    intro j x u k q i l' e
    have a : x < length t := bound e
    omega

theorem below_snoc (w : 0 < length s) (l : A.n = length s+1)
    (pre : Same A (code s) (length s)) (o : Ordered A) :
    ∃ n, code (snoc s w n) = A := by
  obtain ⟨k,b⟩ := A.finite
  have e : length s = length s-1+1 := by omega
  obtain ⟨n,npos,u⟩ := snoc_link w e k 0
  have z : Short A (length s) (code (snoc s w n)) (length s) (length s) := by
    rw [← e] at u
    exact ⟨length s-1,k,length s-1,by omega,u,fun h' => Nat.lt_irrefl _ (b h'),
      fun ⦃_ _ _⦄ r v => by omega⟩
  clear u npos
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,a,_⟩ := z
    exact False.elim (snoc_blank w a)
  | succ n ih =>
    obtain ⟨_,_,_,p,f⟩ := snoc_down w n
    have v := p.floor (pre.trans (snoc_pre w (n+1)).symm) z o
    rw [f] at v
    rcases v with v|v
    · exact ⟨n,(v.symm.eq ((snoc_pre w n).trans pre.symm) (by simp) l)⟩
    · exact ih v

theorem Table.Ordered.represent (h : A.Ordered) : ∃ s, code s = A := by
  suffices ∀ n, ∀ A : Table, A.n = n → A.Ordered → ∃ s, code s = A from this _ _ rfl h
  intro n
  induction n with
  | zero =>
    intro B w _
    refine ⟨Expr.empty,Table.ext (by rw [w];rfl) ?_⟩
    intro k q i j u
    exact False.elim (Nat.not_lt_zero j u)
  | succ n ih =>
    intro B w o
    by_cases l : 0 < n
    · obtain ⟨s,v⟩ := ih (B.take n) (by rw [take_n,w];omega) (o.trim n)
      have eq : length s = n := by rw [← code_n,v,take_n,w];omega
      have pre : Same B (code s) (length s) := by rw [eq,v];exact (take_same _ _).symm
      obtain ⟨m,b⟩ := below_snoc (by omega) (by omega) pre o
      exact ⟨_,b⟩
    let t : Expr := ⟨[1],by simp [ZeroY.Legal]⟩
    have le : (code t).n = 1 := rfl
    refine ⟨t,Table.ext (by omega) ?_⟩
    intro k q i j u
    exact iff_of_false (fun e => by have := Table.lt e;omega) (fun e => by have := Table.lt e;omega)

/-- Last-entry comparison is exactly reverse column comparison. -/
theorem snoc_iff (w : 0 < length s) :
    Short (code (snoc s w n)) (length s) (code (snoc s w m)) (length s) (length s) ↔ n < m := by
  refine ⟨fun t => Nat.lt_of_not_ge ?_,snoc_short w⟩
  intro e
  rcases Nat.eq_or_lt_of_le e with rfl|r
  · exact t.miss (fun ⦃_ _ _⦄ _ => Iff.rfl)
  exact t.asymm (snoc_same w n m) (snoc_short w r)

theorem length_one (s : Expr) (h : length s = 1) : s.values = [1] := by
  have a := s.legal.2.resolve_left (List.length_pos_iff.mp (show 0 < length s by omega))
  unfold length at h
  cases e : s.values with
  | nil => simp [e] at a
  | cons v t =>
    rw [e] at a h
    simp only [List.length_cons] at h
    rw [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)]
    exact congrArg (fun z => [z]) (Option.some.inj a)

theorem code_injective (h : code s = code t) : s = t := by
  suffices ∀ n, ∀ s t : Expr, length s = n → code s = code t → s = t from this _ _ _ rfl h
  intro n
  induction n with
  | zero =>
    intro a b w e
    have l : length b = 0 := by rw [← code_n,← e];exact w
    exact Expr.ext ((List.eq_nil_of_length_eq_zero w).trans (List.eq_nil_of_length_eq_zero l).symm)
  | succ n ih =>
    intro a b w e
    have l : length b = n+1 := by rw [← code_n,← e];exact w
    by_cases z : 0 < n
    · have u := ih (a.take n) (b.take n) (by
        change (a.values.take n).length = n
        rw [List.length_take]; unfold length at w;omega) (by rw [code_take,e,code_take])
      obtain ⟨m,v,aa⟩ := snoc_split w z
      obtain ⟨p,r,bb⟩ := snoc_split l z
      have sn : ∀ {c d : Expr} {l : 0 < length c} {g : 0 < length d},
          c = d → snoc c l p = snoc d g p := by rintro _ _ _ _ rfl; rfl
      have bb' : b = snoc (a.take n) v p := bb.trans (sn u.symm)
      rw [aa,bb'] at e ⊢
      have t : m = p := by
        rcases Nat.lt_trichotomy m p with g|g|g
        · have b' := snoc_short v g
          rw [e] at b'
          exact False.elim (b'.miss (fun ⦃_ _ _⦄ _ => Iff.rfl))
        · exact g
        · have b' := snoc_short v g
          rw [e] at b'
          exact False.elim (b'.miss (fun ⦃_ _ _⦄ _ => Iff.rfl))
      rw [t]
    exact Expr.ext ((length_one a (by omega)).trans (length_one b (by omega)).symm)

theorem table_numerical (A : Table) : Ordered A ↔ ∃ s, code s = A ∧ ∀ t, code t = A → t = s := by
  refine ⟨fun o => ?_,?_⟩
  · obtain ⟨s,h⟩ := o.represent
    exact ⟨s,h,fun _ e => code_injective (e.trans h.symm)⟩
  · rintro ⟨s,rfl,_⟩;exact code_ordered s

end OneY.Normalization

#print axioms OneY.Normalization.table_numerical
#print axioms OneY.Normalization.snoc_iff
