import ScalePrune

/-!
An isolated maximum can be lowered in a comparison. Both the old and the shifted isolated intervals persist under a virtual copy.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B V U T X F D S Y W : Table} {x y z u r i j k q c d e a m t n b : ℕ}
  {f g : ℕ → ℕ} {K L J D₀ M N H h : Addr}
local notation "α" => push y (x-y)
local notation "β" => push (f y) (f x-f y)
structure Isolated (A : Table) (z u : ℕ) (K : Addr) : Prop where
  early : K.q < u ∨ (A.n ≤ z+1 ∧ K.q = u)
  endpt : u < z
  closed : Cap A (u-1) .sky (z+1)
  guard : ∃ c, c ≤ z+1 ∧ Cap A K.q K c

theorem Cap.vacuous (w : A.n ≤ c) (a : r < c) (K : Addr) : Cap A r K c :=
  ⟨a,fun h _ _ b => False.elim (Nat.not_le.mpr (bound b) (Nat.le_trans w h))⟩

theorem Cap.prefix (h : Cap A r K c) (s : Same B A B.n) : Cap B r K c :=
  ⟨h.valid,fun j u l b => h.check j u l ((s (bound b)).mp b)⟩

theorem Isolated.make (l : K.q < u) (w : u < z)
    (no : ∀ {k i j}, u ≤ i → i ≤ z → z < j → ¬ A k i j)
    (cap : ∃ c, c ≤ z+1 ∧ Cap A K.q K c) : Isolated A z u K := by
  refine ⟨.inl l,w,⟨by omega,?_⟩,cap⟩
  intro k i j h b g a
  have nl : ¬ u ≤ i := fun p => no p (Nat.le_of_lt_succ g) h a
  exact ⟨by omega,Addr.le_sky _⟩

namespace Isolated

theorem last (w : A.n = z+1) (l : K.q ≤ u) (a : u < z) : Isolated A z u K :=
  ⟨by omega,a,Cap.vacuous w.le (by omega) _,⟨_,le_rfl,Cap.vacuous w.le (by omega) _⟩⟩

theorem avoid (h : Isolated A z u K) (w : z < j) (b : A L i j) :
    i < u ∨ z < i := by
  by_cases a : u ≤ i ∧ i ≤ z
  · have := (h.closed.check w (by omega) (by omega) b).1
    have := h.early;have := bound b; omega
  · omega

theorem trim (h : Isolated A z u K) (s : Same B A B.n) (w : B.n ≤ A.n) : Isolated B z u K := by
  obtain ⟨c,l,a⟩ := h.guard
  exact ⟨by have := h.early; omega,h.endpt,h.closed.prefix s,⟨c,l,a.prefix s⟩⟩

theorem down (h : Isolated A z u K) (l : z < x) (p : Peak A x L y) :
    Isolated p.down z u K := by
  obtain ⟨c,b,a⟩ := h.guard
  exact ⟨.inl (by have := h.early;have := bound p.bit;omega),h.endpt,h.closed.down l p,
    ⟨c,b,a.down (by omega) p⟩⟩

variable {p : Peak A x L y}

theorem virt (h : Isolated A z u K) (l : z < x) (v : Virtual p V) :
    Isolated V z u K := by
  obtain ⟨c,b,a⟩ := h.guard
  exact ⟨.inl (by have := h.early;have := bound p.bit;omega),h.endpt,h.closed.virt l v,
    ⟨c,b,a.virt (by omega) v⟩⟩

theorem moved (h : Isolated A z u K) (w : A.n = x+1) (l : z ≤ x)
    (s : y < z) (v : Virtual p V) (b : Peak A z K u) :
    Isolated V (α z) (α u) (K.map (α)) := by
  have n := pushMono y (x-y)
  have t := n h.endpt
  have q := Addr.q_map (f:=α) (pos b.bit)
  rcases l.eq_or_lt with eq|lt'
  · subst z
    exact last v.last (q.trans_le (n.monotone b.root_le)) t
  have a := n (by have := h.early;omega : K.q < u)
  have yu := (h.avoid lt' p.bit).resolve_right (by omega)
  have v' := v.rebase w (Nat.lt_succ_self _) p.left
  have lin := linear_shift y (x-y)
  have z' := lin.succ s.le
  have eu : α (u-1) = α u-1 := by
    have c := lin.succ (by omega : y ≤ u-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at c
    omega
  have t' := h.closed.mapped v' (lin.sub (by omega : y ≤ u-1))
  rw [z',eu] at t'
  refine ⟨.inl (q.trans_lt a),t,t',?_⟩
  obtain ⟨c,cl,c'⟩ := h.guard
  rw [q]
  rcases lt_or_ge K.q y with pr|pr
  · rw [push_left pr,map_left (valid b.bit) ((Addr.size_eq (pos b.bit)).trans_le pr)]
    exact ⟨c,cl.trans (Nat.succ_le_succ (n.id_le _)),c'.virt (by omega) v⟩
  exact ⟨_,by rw [← z'];exact n.monotone cl,c'.mapped v' (lin.sub pr)⟩

theorem clear (h : Isolated A z u K) (l : z ≤ x) (v : Virtual p V) (b : Peak A z K u) :
    Clear V (α) K := by
  apply Clear.of_group (pushMono _ _)
  intro g o e r
  have eq := (o.push_cases.resolve_left (lt e).ne).1
  rw [eq] at o e
  have w : L ≤ K := by
    rcases l.eq_or_lt with rfl|w
    · exact (p.unique b).1.le
    obtain ⟨c,s,t⟩ := h.guard
    exact (t.check (by omega) eq.le (eq.symm.trans_lt t.valid) p.bit).2
  obtain ⟨m,k,j,q⟩ := v.gap o e
  exact ((r.iff_le (pushMono _ _) k.valid).mp q).not_gt (j.trans_le w)

end Isolated

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Isolated.clear
