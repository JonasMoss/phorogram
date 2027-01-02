module
public import RegularSecond.Mesh.Round
public import RegularSecond.Noise.Transfer

/-! # The fine grid used for continuous-width spline selection

We store grids as (width, origin), so their reciprocal width and phase
are 1/h and a/h. Both are discretized in units of n⁻². -/

open MeasureTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {n : ℕ} {G H : ℝ × ℝ}

/-- The real version of the usual reciprocal-width window. -/
def allowed (n : ℕ) (h : ℝ) : Prop :=
  (n:ℝ) ^ (1/3 : ℝ) / log n ≤ 1/h ∧ 1/h ≤ (n:ℝ) ^ (1/3 : ℝ) * log n

def mesh (B : Set (ℝ × ℝ)) (n : ℕ) : Set (ℝ × ℝ) :=
  {G | G ∈ Mesh.fine B ((n:ℝ)^2) ∧ allowed n G.1}

/-- Closeness after choosing phase representatives. -/
def adjacent (n : ℕ) (G H : ℝ × ℝ) : Prop :=
  |1/G.1 - 1/H.1| ≤ 1/(n:ℝ)^2 ∧ |G.2/G.1 - H.2/H.1| ≤ 1/(n:ℝ)^2

theorem sub (B : Set (ℝ × ℝ)) (n : ℕ) : mesh B n ⊆ B := fun _ h => h.1.1

theorem allowed_bounds : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → allowed n h →
    1 ≤ 1/h ∧ 1/h ≤ n ∧ h ≤ (n:ℝ)^(-(1/3-1/100):ℝ) := by
  filter_upwards [eventually_ge_atTop 1,Noise.log_ge 1,
    Noise.log_pow_le 1 1 (by norm_num : (0:ℝ) < 1/100)] with n hn hl he h hh hi
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hl0 : 0 < log (n:ℝ) := by linarith
  rw [pow_one,one_mul] at he
  have h1 : (n:ℝ)^(1/3-1/100:ℝ) ≤ 1/h := by
    rw [rpow_sub hn0]
    exact le_trans (by gcongr) hi.1
  refine ⟨(one_le_rpow hn1 (by norm_num)).trans h1,hi.2.trans ?_,?_⟩
  · calc
      _ ≤ (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/100:ℝ) := by gcongr
      _ ≤ _ := by
        rw [← rpow_add hn0]
        conv_rhs => rw [← rpow_one (n:ℝ)]
        exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · rw [rpow_neg hn0.le]
    simpa using inv_anti₀ (by positivity) h1

theorem mesh_list (hB : Mesh.continuousFamily Ω B) : ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset (ℝ × ℝ), (↑S : Set (ℝ × ℝ)) = mesh B n ∧ S.card ≤ n^6 := by
  classical
  filter_upwards [allowed_bounds,eventually_ge_atTop 2] with n hd hn
  have hn' : 0 < n := by omega
  let A := (Finset.range (n^3+1)) ×ˢ (Finset.range (n^2))
  let grid (p : ℕ × ℕ) : ℝ × ℝ :=
    (1 / (p.1/(n:ℝ)^2), p.2/(n:ℝ)^2 * (1/(p.1/(n:ℝ)^2)))
  have hcap : ∀ G ∈ mesh B n, G ∈ A.image grid := by
    rintro ⟨h,a⟩ ⟨⟨hg,j,k,_,hk,hj,he⟩,ha⟩
    have hh : 0 < h := (fits_of_mem hB.mem hg).1
    have h₁ := (hd h hh ha).2.1
    change 1/h = (j:ℝ)/(n:ℝ)^2 at hj
    change a/h = (k:ℝ)/(n:ℝ)^2 at he
    rw [hj,div_le_iff₀ (by positivity),← pow_succ'] at h₁
    have hj' : j ≤ n^3 := by exact_mod_cast h₁
    have hk' : k < n^2 := by exact_mod_cast hk
    refine Finset.mem_image.mpr ⟨(j,k),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by simpa using hj'),Finset.mem_range.mpr hk'⟩,?_⟩
    simp only [grid,← hj,← he,one_div_one_div,div_mul_cancel₀ _ hh.ne']
  refine ⟨(A.image grid).filter (· ∈ mesh B n),?_,(Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans ?_)⟩
  · apply Set.ext; intro G
    exact Finset.mem_filter.trans (and_iff_right_of_imp (hcap G))
  · simp only [A,Finset.card_product,Finset.card_range]
    calc _ ≤ (n^3+n^3)*n^2 := by gcongr; exact Nat.one_le_pow 3 n hn'
         _ = 2 * n^5 := by ring
         _ ≤ n * n^5 := by gcongr
         _ = _ := by ring

end OracleCount.RegularSecond.Continuous
