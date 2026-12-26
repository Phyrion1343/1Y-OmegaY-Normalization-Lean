import ScaleTiles

/-!
The multi-scale code of any legal numerical expression, and its
exact behavior on initial segments, the unit case, and decrement.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open Expansion.Dynamics (Expr diagram diagram_build)
variable {s t : Expr} {i j m n x a k : Nat} {h : Addr} {front tail : List Nat} {last : Nat}
noncomputable def code (s : Expr) : Table := ofBuild (diagram_build s)
abbrev len (s : Expr) := s.val.length

@[simp] theorem code_n (s : Expr) : (code s).n = len s := build_size (diagram_build s)
theorem code_order (s : Expr) : (code s).Ordered := ordered_build _

theorem code_build {A : Mountain} (v : build s.val = .ok A) : code s = ofBuild v :=
  read_eq (build_normal_of_success (diagram_build s)) (disciplined (diagram_build s)) _ _ (Except.ok.inj ((diagram_build s).symm.trans v))

theorem code_front {tail' : List Nat} (e : s.val = front ++ tail) (f : t.val = front ++ tail') :
    (code s).Same (code t) front.length := by
  have v : build (front ++ tail) = .ok (diagram s) := by rw [← e]; exact diagram_build _
  have u : build (front ++ tail') = .ok (diagram t) := by rw [← f]; exact diagram_build _
  exact build_table v u

theorem code_take (s : Expr) (m : ℕ) :
    code (Dynamics.take s m) = (code s).take m := by
  have c : (code s).Same (code (Dynamics.take s m)) (s.val.take m).length :=
    code_front (List.take_append_drop m s.val).symm (List.append_nil _).symm
  rw [List.length_take] at c
  apply Table.ext
  · simp [len,Dynamics.take]
  intro h i j l
  rw [code_n] at l
  change j < (s.val.take m).length at l
  rw [List.length_take] at l
  rw [Table.take_bit,and_iff_right (lt_min_iff.mp l).1]
  exact (c l).symm

def snoc (s : Expr) (r : 0 < len s) (m : ℕ) : Expr :=
  ⟨s.val ++ [m+1],legal_add s.property r (Nat.succ_pos _)⟩
@[simp] theorem snoc_len (s : Expr) (r : 0 < len s) (m : ℕ) : len (snoc s r m) = len s + 1 :=
  by simp [len,snoc]

theorem snoc_pre (r : 0 < len s) (m : ℕ) : (code (snoc s r m)).Same (code s) (len s) :=
  code_front (tail:=[m+1]) rfl (List.append_nil _).symm

theorem split_word (u : len s = x+1) : ∃ m, s.val = (s.val.take x) ++ [m+1] := by
  have c : s.val ≠ [] := by intro y; simp [len,y] at u
  obtain ⟨w,v,e⟩ := (List.eq_nil_or_concat s.val).resolve_left c
  rw [List.concat_eq_append] at e
  have z : w.length = x := by simpa [len,e] using u
  have l : 0 < v := last_pos (e ▸ s.property)
  exact ⟨v-1,by rw [Nat.sub_add_cancel l,e,← z,List.take_left]⟩

theorem snoc_split (u : len s = x+1) (l : 0 < x) :
    ∃ m, ∃ r : 0 < len (Dynamics.take s x), s = snoc (Dynamics.take s x) r m := by
  have r : 0 < len (Dynamics.take s x) := by
    unfold len at *
    simp [Dynamics.take,u,l]
  obtain ⟨m,e⟩ := split_word u
  exact ⟨m,r,Subtype.ext e⟩

theorem at_one (e : s.val = front ++ [1]) : (code s).Blank front.length := by
  have b : build (front ++ [1]) = .ok (diagram s) := by rw [← e]; exact diagram_build _
  have n := build_normal_of_success b
  intro h i g
  obtain ⟨x,y,a,_,c,t,p⟩ := (show Marked (Frame.ofMountain (diagram s)) h i front.length from g)
  obtain ⟨u,v,q,rfl⟩ := p.occurs n
  obtain ⟨_,_,z,_⟩ := t.ready n
  have hi := (one_le_height n.toOrdered z.real).trans_lt z.lt
  obtain ⟨w,r,o,y',_⟩ := real_lower_of_height_lt (u:=u) n.toOrdered
    (show Real (bottom n u.1) from Nat.zero_lt_one) (by rwa [bottom_height])
  have l := (n.upper_nontrivial w u r o).trans_le (value_bottom_le n r)
  have row : w.1.val = front.length := (congrArg Fin.val (y'.trans v)).trans c
  exact l.ne (bottom_num b n row).symm

theorem snoc_blank (r : 0 < len s) : (code (snoc s r 0)).Blank (len s) :=
  at_one (front:=s.val) rfl

theorem prepare_code {p : Preparation front last}
    (e : s.val = front ++ [last]) : code s = ofBuild p.initial_build := by
  exact read_eq (build_normal_of_success (diagram_build s)) (disciplined (diagram_build s)) _ _ (Except.ok.inj ((diagram_build s).symm.trans
    (show build s.val = .ok p.initial by rw [e]; exact p.initial_build)))

theorem lower_code (e : s.val = front ++ [last]) (l : 1 < last)
    (f : t.val = front ++ [last-1]) :
    ∃ h a, ∃ p : (code s).Peak front.length h a, p.down = code t := by
  obtain ⟨p⟩ := prepare_word (show Legal (front ++ [last]) by rw [← e]; exact s.property) l
  have y : code t = ofBuild p.reduced_build := by
    exact read_eq (build_normal_of_success (diagram_build t)) (disciplined (diagram_build t)) _ _ (Except.ok.inj ((diagram_build t).symm.trans
      (show build t.val = .ok p.reduced by rw [f]; exact p.reduced_build)))
  rw [prepare_code (p:=p) e,y]
  obtain ⟨h,u,z⟩ := Seam.exists_peak (p:=p) l
  exact ⟨h,_,u,z.symm⟩

theorem snoc_down (r : 0 < len s) (m : ℕ) :
    ∃ h a, ∃ p : (code (snoc s r (m+1))).Peak (len s) h a,
        p.down = code (snoc s r m) :=
  lower_code (front:=s.val) (last:=m+1+1) rfl (by omega) rfl

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.snoc_down
