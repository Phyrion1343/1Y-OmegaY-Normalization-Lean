import Y1Normalization

/-! # An independent suffix decodes to exactly the same digits -/
namespace OneY.Normalization
open Numeric Table
open ZeroY (Expr ExprLt SeqLt)
open Machine (normalizeLarge)
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {s t u : Expr} {m n i j d : Nat}

/-- Concatenation is allowed for all words, including the empty word.
A nonempty suffix always starts with the minimum digit. -/
def concat (s t : Expr) : Expr :=
  ⟨s.values ++ t.values,by
    constructor
    · intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact s.legal.1 _ h
      exact t.legal.1 _ h
    rcases s.legal.2 with h|h
    · rw [h,List.nil_append]
      exact t.legal.2
    right
    simp [List.head?_append,h]⟩

@[simp] theorem concat_len (s t : Expr) : length (concat s t) = length s + length t :=
  List.length_append

@[simp] theorem concat_left (s t : Expr) : (concat s t).take (length s) = s :=
  Expr.ext List.take_append_length

theorem concat_same (s t : Expr) : Same (code (concat s t)) (code s) (length s) := by
  have a := code_take (concat s t) (length s)
  rw [concat_left] at a
  exact (a.symm ▸ take_same _ _).symm

theorem peak_down_eq {A : Table} {k l v w x y : Nat}
    (p : Peak A i k v x) (q : Peak A j l w y) (e : i = j) : p.down = q.down := by
  subst j
  obtain ⟨rfl,rfl,rfl⟩ := p.unique q
  rfl

theorem independent_last (p : 0 < length s) (q : 0 < length t)
    (a : Ins (code (snoc s p n)) (code (snoc t q m)) 0 d) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have v := a.blank (Nat.zero_le _) (snoc_blank p)
      have w := a.width
      rw [code_n,code_n,snoc_len,snoc_len] at w
      rw [show length s+d = length t by omega] at v
      obtain ⟨_,_,_,r,_⟩ := snoc_down q m
      exact (v r.bit).elim
  | succ n ih =>
    obtain ⟨_,_,_,r,b⟩ := snoc_down p n
    have e := a.peak (Nat.zero_le _) r
    have w := a.width
    rw [code_n,code_n,snoc_len,snoc_len] at w
    have wid : length s+d = length t := by omega
    cases m with
    | zero =>
      rw [wid] at e
      exact ((snoc_blank q) e.bit).elim
    | succ m =>
      obtain ⟨_,_,_,u,c⟩ := snoc_down q m
      have y := a.down (Nat.zero_le _) r
      rw [peak_down_eq e u wid,b,c] at y
      exact congrArg Nat.succ (ih y)

theorem last_blank (w : length t = d+1) (h : Blank (code t) d) :
    t.values = t.values.take d ++ [1] := by
  by_cases p : 0 < d
  · obtain ⟨n,q,e⟩ := snoc_split w p
    cases n with
    | zero => exact congrArg Expr.values e
    | succ n =>
      obtain ⟨_,_,_,u,_⟩ := snoc_down q n
      have a := length_take t d (by omega)
      rw [e] at h
      rw [a] at u
      exact (h u.bit).elim
  have e : d = 0 := by omega
  rw [e,length_one _ (by omega)]
  rfl

theorem independent_digits (h : Ins (code s) (code t) 0 d) :
    t.values = t.values.take d ++ s.values := by
  generalize e : length s = n
  induction n generalizing s t with
  | zero =>
    have a : length t = d := by rw [← code_n,h.width,code_n,e,zero_add]
    rw [List.eq_nil_of_length_eq_zero e,List.append_nil,List.take_of_length_le a.le]
  | succ n ih =>
    have w : length t = n+d+1 := by rw [← code_n,h.width,code_n,e];omega
    by_cases pos : 0 < n
    · obtain ⟨a,v,x⟩ := snoc_split e pos
      obtain ⟨b,u,y⟩ := snoc_split w (by omega)
      have r := h.trim (Nat.zero_le n) (by rw [code_n];omega)
      rw [← code_take,← code_take] at r
      have f := ih r (length_take s _ (by omega))
      have z : a = b := independent_last (d:=d) v u (by rw [←x,←y];exact h)
      have st : s.values = (s.take n).values ++ [a+1] := congrArg Expr.values x
      have tt : t.values = (t.take (n+d)).values ++ [b+1] := congrArg Expr.values y
      have b' : (t.take (n+d)).values.take d = t.values.take d := by
        change (t.values.take (n+d)).take d = _
        rw [List.take_take,min_eq_left (by omega)]
      rw [b'] at f
      rw [st,z,← List.append_assoc,← f]
      exact tt
    have l : n = 0 := by omega
    have blank : Blank (code s) 0 := fun ⦃_ _ _⦄ x => Nat.not_lt_zero _ (Table.lt x)
    have a := h.blank (Nat.zero_le 0) blank
    rw [zero_add] at a
    rw [length_one s (by omega)]
    exact last_blank (by omega) a

end OneY.Normalization
