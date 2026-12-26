import ScaleTable

/-!
All available positions of a column are obtained from the finite
path relation. This includes every free position above its last node.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row}
  {u v w : F.Node} {h g P : Addr} {d k : ℕ}
variable {m t l : ℕ}
def Marked (F : Frame) (h : Addr) (i j : ℕ) : Prop :=
  ∃ (x y : Fin F.width) (a : Row), x.val = i ∧ y.val = j ∧
    Event F x a h ∧ Path F a x y

theorem marked_iff : Marked F h i.val j.val ↔ ∃ a, Event F i a h ∧ Path F a i j := by
  constructor
  · rintro ⟨x,y,a,c,e,p,s⟩
    exact ⟨a,by rw [← Fin.ext c,← Fin.ext e]; exact ⟨p,s⟩⟩
  rintro ⟨a,d,p⟩
  exact ⟨i,j,a,rfl,rfl,d,p⟩

theorem solid_iff (_n : F.Normal) :
    Marked F h h.q j.val ↔ ∃ a, Solid F j a h := by
  constructor
  · rintro ⟨x,y,a,c,e,v,p⟩
    rw [← Fin.ext e]
    exact ⟨a,v.travel p⟩
  rintro ⟨a,r,t,p⟩
  exact ⟨r,j,a,t.root.symm,rfl,.inl t,p⟩

theorem Solid.mark (s : Solid F j a h) : Marked F h h.q j.val := by
  obtain ⟨r,t,p⟩ := s
  exact ⟨r,j,a,t.root.symm,rfl,.inl t,p⟩

theorem Event.here (s : Event F j a h) (n : F.Normal) :
    Loc (Marked F) j.val h := by
  refine ⟨s.valid n,?_⟩
  rcases s with t|t
  · obtain ⟨u,P,d,rfl,rfl,_,_,e,_⟩ := t.opened
    refine .inr ⟨P,d,rfl,?_⟩
    rcases e with ⟨_,e⟩|⟨v,_,p⟩
    · exact .inl e
    exact .inr p.mark
  exact .inl t.mark

theorem last_node (n : F.Normal) (j : Fin F.width) :
    ∃ u : F.Node, u.1 = j ∧ Real u ∧ F.upper u = none := by
  have bd : 1 < F.length j := (bottom n j).2.isLt
  let u : F.Node := ⟨j,⟨F.length j - 1,by omega⟩⟩
  refine ⟨u,rfl,show 0 < F.length j - 1 by omega,?_⟩
  have k : ¬ u.2.val + 1 < F.length u.1 := by simp only [u]; omega
  simp [Frame.upper,k]

theorem Roof.of_solid (s : Solid F j a h) (n : F.Normal) :
    ∃ u : F.Node, u.1 = j ∧ Real u ∧ Roof F u h := by
  obtain ⟨v,rfl,_,rfl⟩ := s.occurs n
  obtain ⟨i,t,p⟩ := s
  have l := (t.port n).above n
  obtain ⟨u,r,e,c,_⟩ := real_lower_of_height_lt (u:=v) n.toOrdered
    (show Real (bottom n v.1) from Nat.zero_lt_one) (by rwa [bottom_height])
  exact ⟨u,c,r,.inr ⟨v,e,i,t,c.symm ▸ p⟩⟩

theorem has_event (n : F.Normal) (l : Loc (Marked F) j.val h) :
    ∃ a, Event F j a h := by
  obtain ⟨w,p|⟨P,d,rfl,q⟩⟩ := l
  · obtain ⟨a,e⟩ := (solid_iff n).mp p
    exact ⟨a,.inr e⟩
  have r : ∃ u : F.Node, u.1 = j ∧ Real u ∧ Roof F u P := by
    rcases q with rfl|p
    · obtain ⟨u,c,z,g⟩ := last_node n j
      exact ⟨u,c,z,.inl ⟨g,rfl⟩⟩
    obtain ⟨a,e⟩ := (solid_iff n).mp p
    exact Roof.of_solid e n
  obtain ⟨u,rfl,v,y⟩ := r
  exact ⟨_,.inl (y.slot n v w.2.2)⟩

theorem Marked.shape (s : Marked F h m t) (n : F.Normal) :
    Loc (Marked F) m h ∧ m < t ∧ t < F.width := by
  obtain ⟨x,y,a,rfl,rfl,d,p⟩ := s
  exact ⟨d.here n,p.lt n.toOrdered,y.isLt⟩

theorem Marked.branch (s : Marked F h m t) (n : F.Normal) (o : Disciplined F)
    (r : l < m) (e : g ≤ h) : Marked F g l t ↔ Marked F g l m := by
  obtain ⟨x,y,a,rfl,rfl,v,p⟩ := s
  let i : Fin F.width := ⟨l,r.trans x.isLt⟩
  rw [marked_iff (i:=i) (j:=y),marked_iff (i:=i) (j:=x)]
  constructor
  · rintro ⟨b,f,u⟩
    have z := (Event.le (.inr (f.travel u)) n o (.inr (v.travel p))).mpr e
    exact ⟨b,f,(inherit_path n p r z).mp u⟩
  rintro ⟨b,f,u⟩
  have z := (Event.le (.inr (f.travel u)) n o v).mpr e
  exact ⟨b,f,(inherit_path n p r z).mpr u⟩

theorem Marked.lower (s : Marked F h m t) (n : F.Normal) (o : Disciplined F)
    (u : Loc (Marked F) m g) (e : g ≤ h) : Marked F g m t := by
  obtain ⟨x,y,a,rfl,rfl,v,p⟩ := s
  obtain ⟨b,f⟩ := has_event n u
  refine ⟨x,y,b,rfl,rfl,f,?_⟩
  rcases ((f.le n o v).mpr e).eq_or_lt with rfl|k
  · exact p
  exact p.descend n (f.ready n) k


theorem marked_finite (n : F.Normal) (t : ℕ) : Finitely (col (Marked F) t) := by
  let U : F.Node → Set Addr := fun u => {h | Event F u.1 (F.height u) h}
  have z (u : F.Node) : (U u).Subsingleton := fun _ a _ b => Event.unique a n b
  refine (Set.finite_univ.biUnion (fun u _ => (z u).finite)).subset ?_
  rintro h ⟨i,x,y,a,_,_,e,p⟩
  have f := e.travel p
  obtain ⟨u,rfl,_,rfl⟩ := f.occurs n
  exact Set.mem_biUnion (Set.mem_univ u) (show h ∈ U u from .inr f)

theorem marked_order (n : F.Normal) (o : Disciplined F)
    (e : m < t) : Dom (col (Marked F) t) (col (Marked F) m) m := by
  rintro l h d ⟨r,y,a,rfl,rfl,v,p⟩ f
  let x : Fin F.width := ⟨m,e.trans y.isLt⟩
  have z : ¬ Path F a r x := fun u => f ⟨r,x,a,rfl,rfl,v,u⟩
  obtain ⟨i,b,ri,ix,w,k⟩ := o.alternative e d p z
  obtain ⟨g,s⟩ := event_exists n (w.ready n).1
  refine ⟨i.val,g,ri,ix,⟨i,x,b,rfl,rfl,s,w⟩,?_⟩
  intro p'
  obtain ⟨c,y',u⟩ := marked_iff.mp (show Marked F g i.val y.val from p')
  exact k (y'.eq n o s ▸ u)

def read (n : F.Normal) (o : Disciplined F) : Table where
  n := F.width
  bit := Marked F
  width := fun ⦃_ _ _⦄ v => (v.shape n).2.2
  fits := fun j => {
    shape := fun ⦃_ _⦄ v => ⟨(Marked.shape v n).1,(Marked.shape v n).2.1⟩
    branch := fun ⦃_ _ _ _⦄ v => Marked.branch v n o
    lower := fun ⦃_ _ _⦄ v => Marked.lower v n o
    finite := marked_finite n j
    localOrder := fun ⦃_ _⦄ v => marked_order n o (Marked.shape v n).2.1 }

theorem ordered_read (n : F.Normal) (o : Disciplined F) : (read n o).Ordered :=
  fun ⦃_ _⦄ v => marked_order n o v

open Canonical
def ofBuild {A : Mountain} {w : List ℕ} (f : build w = .ok A) : Table :=
  read (build_normal_of_success f) (disciplined f)

theorem ordered_build {A : Mountain} {w : List ℕ} (f : build w = .ok A) :
    (ofBuild f).Ordered := ordered_read _ _

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.ordered_build
