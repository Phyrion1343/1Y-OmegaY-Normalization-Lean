import ScaleRead

/-!
Common prefixes fix the physical row and the entire address.
It suffices for the source column and its predecessors to be unchanged.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {h g P : Addr} {u v : (Frame.ofMountain A).Node}
  {w : (Frame.ofMountain B).Node} {x y : Fin (Frame.ofMountain A).width}
  {z : Fin (Frame.ofMountain B).width}
theorem same_height (s : Shared A B m)
    (l : u.1.val < m) (e : ref u = ref w) : (F).height u = (G).height w := by
  have h := cellAt_eq_of_column_eq (ref:=ref u) (s _ l)
  rw [cellAt_of_frame_node,e,cellAt_of_frame_node] at h
  exact congrArg Cell.row (Except.ok.inj h)

theorem same_stop (s : Shared A B m)
    (l : u.1.val < m) (e : ref u = ref w) (t : (F).upper u = none) :
    (G).upper w = none := by
  have c := length_eq (x:=u.1) (y:=w.1) s (congrArg Ref.column e) l
  have d : u.2.val = w.2.val := congrArg Ref.index e
  have h : ¬ u.2.val + 1 < (F).length u.1 := by
    intro lt
    simp [Frame.upper,lt] at t
  rw [d,c] at h
  simp [Frame.upper,h]

theorem same_step (s : Shared A B m)
    (l : u.1.val < m) (e : ref u = ref w) (t : (F).upper u = some v) :
    ∃ w', (G).upper w = some w' ∧ (F).height v = (G).height w' := by
  have c : u.1.val = w.1.val := congrArg Ref.column e
  have g := length_eq s c l
  have d : u.2.val = w.2.val := congrArg Ref.index e
  obtain ⟨z,k⟩ := upper_spec t
  have b : w.2.val + 1 < (G).length w.1 := by
    rw [← d,← k,← g,← z]
    exact v.2.isLt
  let w' : (G).Node := ⟨w.1,⟨_,b⟩⟩
  refine ⟨w',by simp [Frame.upper,b,w'],same_height s (by rwa [z]) ?_⟩
  simp only [ref,w',z,k,c,d]

theorem Tag.shared (t : Tag F x a h) (n : (F).Normal) (g : (G).Normal)
    (s : Shared A B m) (l : x.val < m) (c : x.val = z.val) : Tag G z a h := by
  have get (u : (F).Node) (l : u.1.val < m) (z : Fin (G).width) (c : u.1.val = z.val) :
      ∃ w : (G).Node, w.1 = z ∧ ref u = ref w := by
    have t : u.2.val < (G).length z := by rw [← length_eq s c l]; exact u.2.isLt
    exact ⟨⟨z,⟨_,t⟩⟩,rfl,by simp [ref,c]⟩
  induction t generalizing z with
  | @top u r e d =>
    obtain ⟨w,rfl,b⟩ := get u l z c
    have rw' : Real w := by unfold Real; rw [← show u.2.val = w.2.val from congrArg Ref.index b]; exact r
    rw [same_height s l b,c]
    exact .top rw' (same_stop s l b e) d
  | @gap u v y P d r o before t p ih =>
    obtain ⟨w,rfl,b⟩ := get u l z c
    have rw' : Real w := by unfold Real; rw [← show u.2.val = w.2.val from congrArg Ref.index b]; exact r
    obtain ⟨w',e,f⟩ := same_step s l b o
    obtain ⟨r',j,cr,cj,p'⟩ := s.path n g p l
    have h' := ih (lt_trans (p.lt n.toOrdered) l) cr.symm
    have eq : j = w.1 := Fin.ext (cj.trans c)
    subst j
    rw [same_height s l b,c]
    rw [same_height s l b,f] at before
    rw [f] at h' p'
    exact .gap rw' e before h' p'

theorem Event.shared (t : Event F x a h) (n : (F).Normal) (g : (G).Normal)
    (s : Shared A B m) (l : x.val < m) (c : x.val = z.val) : Event G z a h := by
  rcases t with t|⟨r,t,p⟩
  · exact .inl (t.shared n g s l c)
  obtain ⟨u,j,cu,cj,p'⟩ := s.path n g p l
  have eq : j = z := Fin.ext (cj.trans c)
  subst j
  exact .inr ⟨u,t.shared n g s (lt_trans (p.lt n.toOrdered) l) cu.symm,p'⟩

theorem Marked.move (e : Marked F h i j) (n : (F).Normal) (g : (G).Normal)
    (s : Shared A B m) (l : i < m)
    (v : ∀ a, Walk F a i j → Walk G a i t) : Marked G h i t := by
  obtain ⟨x,y,a,rfl,rfl,d,p⟩ := e
  obtain ⟨r,z,c,b,p'⟩ := v a (walk_iff.mpr p)
  exact ⟨r,z,a,c,b,d.shared n g s l c.symm,p'⟩

theorem shared_table (n : (F).Normal) (g : (G).Normal)
    {o : Disciplined F} {f : Disciplined G} (s : Shared A B m) :
    Table.Same (read n o) (read g f) m := by
  intro h i j l
  exact ⟨fun v => Marked.move v n g s (((Marked.shape v n).2.1).trans l)
      (fun _ => shared_move n g s l),
    fun v => Marked.move v g n (shared_symm s) (((Marked.shape v g).2.1).trans l)
      (fun _ => shared_move g n (shared_symm s) l)⟩

theorem build_table {w u v : List Nat} (f : build (w ++ u) = .ok A)
    (g : build (w ++ v) = .ok B) :
    Table.Same (ofBuild f) (ofBuild g) w.length :=
  shared_table _ _ fun _ h => build_common_prefix f g h

end OmegaY.Normalization.Scale
