import GeneralPilot.Spline

/-! Exact simultaneous compression of the observations for all dyadic candidates.
Each observation contributes three weights in a single finest-level cell. -/
open OracleCount.GeneralPilot Set
noncomputable section
namespace LinearTime

variable {n M J : ℕ} {F : ℝ → ℝ}

def bucket (M : ℕ) (x : ℝ) := min ⌊M*x⌋₊ (M-1)

theorem bucket_spec (hM : 0 < M) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    bucket M x < M ∧ (bucket M x:ℝ) ≤ M*x ∧ M*x ≤ (bucket M x:ℝ)+1 := by
  unfold bucket
  refine ⟨by omega, (Nat.cast_le.mpr (min_le_left _ _)).trans
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hx.1)), ?_⟩
  rcases min_choice ⌊M*x⌋₊ (M-1) with e|e
  · rw [e]; exact (Nat.lt_floor_add_one _).le
  · rw [e,Nat.cast_sub hM,Nat.cast_one,sub_add_cancel]
    exact mul_le_of_le_one_right (by positivity) hx.2

def point (M i : ℕ) (u : ℝ) := (i+u)/M

def weights (u : ℝ) : ℝ × ℝ × ℝ := ((1-u)*(1-2*u),4*u*(1-u),u*(2*u-1))

def apply3 (w : ℝ × ℝ × ℝ) (a b c : ℝ) := w.1*a + w.2.1*b + w.2.2*c

def Quad (M : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < M, ∀ u ∈ Icc (0:ℝ) 1, F (point M i u) =
    apply3 (weights u) (F (point M i 0)) (F (point M i (1/2))) (F (point M i 1))

def sums (M : ℕ) (X : Fin n → ℝ) (i : ℕ) : ℝ × ℝ × ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => bucket M (X k) = i), weights (M * X k - i)

def evaluate (M : ℕ) (W : ℕ → ℝ × ℝ × ℝ) (F : ℝ → ℝ) :=
  ∑ i ∈ Finset.range M, apply3 (W i)
    (F (point M i 0)) (F (point M i (1/2))) (F (point M i 1))

theorem compressed_sum (hM : 0 < M) {X : Fin n → ℝ} (hx : ∀ k, X k ∈ Icc (0:ℝ) 1)
    (hF : Quad M F) : evaluate M (sums M X) F = ∑ k, F (X k) := by
  have hmap : ∀ k ∈ (Finset.univ : Finset (Fin n)), bucket M (X k) ∈ Finset.range M :=
    fun k _ => Finset.mem_range.mpr (bucket_spec hM (hx k)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro i hi
  unfold sums apply3
  simp only [Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨_,hl,hr⟩ := bucket_spec hM (hx k)
  rw [(Finset.mem_filter.mp hk).2] at hl hr
  have he := hF i (Finset.mem_range.mp hi) (M*X k-i) ⟨by linarith,by linarith⟩
  rw [show point M i (M*X k-i) = X k from by
    unfold point; rw [add_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]] at he
  exact he.symm

theorem affine_cell (hJ : 0 < J) (hd : J ∣ M) (hM : 0 < M) (c : ℕ → ℝ)
    {i : ℕ} (hi : i < M) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    hatSum J c (point M i u) =
    (1-u)*hatSum J c (point M i 0) + u*hatSum J c (point M i 1) := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hp : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk; omega)
  obtain ⟨b,hb⟩ := hatSum_refine hJ hp c
  rw [← hk] at hb
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : hatSum J c (point M i t) =
      b i + (b (i+1)-b i)*t := by
    have he : M * point M i t = (i:ℝ)+t := mul_div_cancel₀ _ (by positivity)
    have hl : (i:ℝ) ≤ M * point M i t := by rw [he]; linarith [ht.1]
    have hr : M * point M i t ≤ (i:ℝ)+1 := by rw [he]; linarith [ht.2]
    rw [hb _ (cell_subset hi ((cell_mem hM).mpr ⟨hl,hr⟩)),hatSum_cell hi b hl hr,he]
    ring
  rw [H u hu,H 0 (by simp),H 1 (by simp)]
  ring

theorem column_quad (hJ : 0 < J) (hd : J ∣ M) (hM : 0 < M) (t : ℝ) :
    Quad M (fun x => hatKernel J x t) := by
  intro i hi u hu
  unfold hatKernel
  dsimp only
  rw [affine_cell hJ hd hM _ hi hu,affine_cell hJ hd hM _ hi
    (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)]
  unfold apply3 weights
  dsimp
  ring

theorem row_quad (hJ : 0 < J) (hd : J ∣ M) (hM : 0 < M) (t : ℝ) :
    Quad M (hatKernel J t) := by
  rw [show hatKernel J t = fun x => hatKernel J x t from funext (hatKernel_symm J t)]
  exact column_quad hJ hd hM t

theorem diagonal_quad (hJ : 0 < J) (hd : J ∣ M) (hM : 0 < M) :
    Quad M (fun x => hatKernel J x x) := by
  intro i hi u hu
  let x := point M i
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : ℝ) :
      hatKernel J (x t) v = (1-t)*hatKernel J (x 0) v + t*hatKernel J (x 1) v :=
    affine_cell hJ hd hM _ hi ht
  have diag (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      hatKernel J (x t) (x t) =
        (1-t)*((1-t)*hatKernel J (x 0) (x 0) + t*hatKernel J (x 1) (x 0)) +
        t*((1-t)*hatKernel J (x 0) (x 1) + t*hatKernel J (x 1) (x 1)) := by
    rw [H t ht,hatKernel_symm J (x 0) (x t),hatKernel_symm J (x 1) (x t),H t ht,H t ht]
  dsimp only
  rw [diag u hu,diag (1/2) (by constructor <;> norm_num)]
  unfold apply3 weights
  dsimp [x]
  ring

end LinearTime
