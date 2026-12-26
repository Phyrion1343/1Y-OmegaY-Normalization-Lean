import OrderCols

/-! # Preservation of reverse column order across a slide -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B C V : Table} {j y d t n x K g : Nat} {f : Stretch}

theorem Ordered.thin (h : Ordered A) (b : Packed A B f n) (u : f.Thin j)
    (l : j < t) (v : t < n) : Behind B (f j) (f t) (f j) := by
  intro k q i e w g
  have r := u e
  obtain ⟨a,z⟩ := (b v (Nat.lt_trans r l)).mp w
  have jn := Nat.lt_trans l v
  obtain ⟨p,k',q',lo,hi,d,s⟩ := h l r z (fun r' => g ((b jn r).mpr ⟨a,r'⟩))
  exact ⟨_,_,_,f.before lo,f.strict hi,(b.image jn).mpr d,
    fun c => s ((b.image v).mp c)⟩

theorem Ordered.early (h : Ordered A) (b : Slide A B y d n)
    (s : y < t) (v : t < n) (l : j < y) : Behind B j (push y d t) j := by
  intro k q i e w g
  have qi := le w
  have yn := Nat.lt_trans s v
  have il := Nat.lt_trans e l
  have u := shift_image (i:=i) (k:=k) (q:=q) b v
  rw [push_left _ il,push_left _ (by omega : q < y)] at u
  have same (k q i : Nat) : B k q i j ↔ A k q i j := shift_same b (Nat.le_of_lt yn) l
  obtain ⟨p,k',q',lo,hi,d',t'⟩ := h (Nat.lt_trans l s) e (u.mp w)
    (fun c => g ((same _ _ _).mpr c))
  have a := shift_image (i:=p) (k:=k') (q:=q') b v
  have := le d'
  rw [push_left _ (by omega : p < y),push_left _ (by omega : q' < y)] at a
  exact ⟨_,_,_,lo,hi,(same _ _ _).mpr d',fun c => t' (a.mp c)⟩

theorem Ordered.middle (h : Ordered A) (b : Slide A B y d n) (s : y < t) (v : t < n)
    (l : y ≤ j) (w : j ≤ y+d) : Behind B (y+d) (push y d t) j := by
  intro k q i e r g
  rcases Nat.lt_or_ge i y with il|il
  case inr => exact False.elim (g ((shift_middle b v s il (Nat.lt_of_lt_of_le e w)).mp r).1)
  have := le r
  have u := shift_image (i:=i) (k:=k) (q:=q) b v
  rw [push_left _ il,push_left _ (by omega : q < y)] at u
  have yn := Nat.lt_trans s v
  obtain ⟨p,k',q',lo,hi,d',t'⟩ := h s il (u.mp r)
    (fun c => g ((shift_anchor b yn il).mpr c))
  have a := shift_image (i:=p) (k:=k') (q:=q') b v
  have := le d'
  rw [push_left _ hi,push_left _ (by omega : q' < y)] at a
  exact ⟨_,_,_,lo,Nat.lt_of_lt_of_le hi l,(shift_anchor b yn hi).mpr d',fun c => t' (a.mp c)⟩

theorem Ordered.slide (h : Ordered A) (b : Slide A B y d n)
    (w : B.n = n+d) (u : Ordered C) (s : Same B C (y+d+1)) : Ordered B := by
  intro j t l k q i e r g
  rcases Nat.lt_or_ge (y+d) t with t'|t'
  case inr => exact ((u l).same s (by omega) (by omega)) e r g
  have t'' := bound r
  have z : push y d (t-d) = t := by rw [push_right _ (by omega : y ≤ t-d)];omega
  have v : t-d < n := by omega
  have yt : y < t-d := by omega
  suffices a : Behind B j (push y d (t-d)) j by rw [z] at a;exact a e r g
  rcases Nat.lt_or_ge j y with jl|jl
  · exact h.early b yt v jl
  rcases Nat.lt_or_ge (y+d) j with p|p
  · have a := h.thin b (Stretch.shift_thin (by omega : y < j-d) _) (by omega : j-d < t-d) v
    have eq : (Stretch.shift y d).up (j-d) = j := by
      change push y d (j-d) = j;rw [push_right _ (by omega : y ≤ j-d)];omega
    rw [eq] at a
    exact a
  have a := h.middle b yt v jl p
  rcases Nat.eq_or_lt_of_le p with eq|lt'
  · rw [eq] at a ⊢
    exact a
  have pre := (u lt').same s (Nat.lt_succ_of_lt lt') (Nat.lt_succ_self _)
  exact pre.trans a (Nat.le_refl _) (fun _ _ _ => by omega)

theorem Ordered.virt (h : Ordered A) {p : Peak A x K g y} (v : Virtual p V) : Ordered V := by
  have e := Nat.add_sub_of_le (Nat.le_of_lt p.left)
  exact h.slide v.packed (by rw [v.width];omega) (h.down p) (by rw [e];exact v.start)

end OneY.Normalization.Table
