import ScaleInterval

/-!
Across a repeated column, a positive self degree leaves a gap up to the parent address. At degree zero the bound is the address itself.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
namespace Addr

def lip (a : ℕ) : Addr → Addr
  | .sky => .sky
  | .tip P i d => if i = a ∧ 0 < d then P else P.tip i d

theorem lip_cases : h.lip a = h ∨ ∃ (P : Addr) (k : ℕ), h = P.tip a (k+1) ∧ h.lip a = P := by
  cases h with
  | sky => exact .inl rfl
  | tip P i k =>
    rw [lip]
    split
    · rename_i l
      rcases l with ⟨rfl,l⟩
      exact .inr ⟨P,k-1,by rw [Nat.sub_add_cancel l],rfl⟩
    exact .inl rfl

theorem lip_le (a : ℕ) (h : Addr) : h ≤ h.lip a := by
  rcases lip_cases (h:=h) (a:=a) with l|⟨P,k,rfl,l⟩
  · exact l.ge
  rw [l]
  exact (tip_lt _ _ _).le

theorem lip_pos (e : h.q = a) (p : h ≠ .sky) (d : 0 < h.deg) :
    h < h.lip a := by
  cases h with
  | sky => exact (p rfl).elim
  | tip P i k =>
    have j : i = a := e
    rw [lip,if_pos ⟨j,d⟩]
    exact tip_lt _ _ _

theorem old_below (v : h.Valid) (w : g.Valid) (q : h.q ≤ a)
    (p : h ≠ .sky) (l : g < h) : g.map (μ) < h.lip a := by
  have b := shiftMono a d l
  rcases q.eq_or_lt with e|r
  · rcases Nat.eq_zero_or_pos h.deg with z|z
    · obtain ⟨u,t,k,s,y⟩ := before_degree_zero w v z p l
      rw [e] at k
      have x := (shiftMono a d).monotone s
      rw [map_left t k] at x
      exact x.trans_lt (y.trans_le (lip_le a _))
    rcases lip_cases (h:=h) (a:=a) with y|⟨P,k,rfl,y⟩
    · exact ((lip_pos e p z).ne y.symm).elim
    rw [map_tip,map_left v.1 v.2.1] at b
    rw [y]
    exact b.trans (tip_lt _ _ _)
  rw [map_left v ((size_eq p).trans_le r)] at b
  exact b.trans_le (lip_le a _)

end Addr

theorem Loc.lip (l : Loc A a h) (v : h.lip a ≠ .sky) : Loc A a (h.lip a) := by
  rcases Addr.lip_cases (h:=h) (a:=a) with e|⟨P,k,rfl,e⟩
  · rwa [e]
  rw [e] at v ⊢
  exact Loc.of_bit (l.prefix.resolve_left v)

theorem Loc.lip_root (l : Loc A a h) (v : h.lip a ≠ .sky) : (h.lip a).q ≤ a :=
  (l.lip v).root

namespace Table

theorem Slide.before_lip (s : Slide A X a d n) (l : a < n) (b : Loc A a K)
    (p : X g i (a+d)) (t : g < K.lip a) :
    ∃ u, Loc A a u ∧ u < K ∧ g ≤ u.map (μ) := by
  rcases Addr.lip_cases (h:=K) (a:=a) with e|⟨P,k,rfl,e⟩
  · rw [e] at t
    rw [← push_at] at p
    obtain ⟨u,f,v⟩ := s.round l (dest p)
    exact ⟨u,f,((v.iff_le s.strict (valid p)).mp (map_up s.strict g)).trans_lt t,v.cap⟩
  rw [e] at t
  have k' : P.permits k := by
    rcases b.prefix with rfl|q
    · exact trivial
    rw [Addr.permits_iff (pos q)]
    exact Nat.lt_of_succ_lt ((Addr.permits_iff (pos q)).mp b.valid.2.2)
  have j : Loc A a (P.tip a k) := by
    rcases b.prefix with rfl|q
    · exact Loc.head _ _ _
    exact Loc.after q k'
  refine ⟨_,j,Addr.tip_right _ _ (Nat.lt_succ_self _),?_⟩
  rw [Addr.map_tip,map_left b.valid.1 b.valid.2.1,push_at]
  exact (Addr.lt_tip (valid p) ((size p).trans (lt p)) t _).le

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Addr.old_below
#print axioms OmegaY.Normalization.Scale.Table.Slide.before_lip
