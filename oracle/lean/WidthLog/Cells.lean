module
public import WidthLog.Excess
import Mathlib.Tactic

/-! Every tiling charges each dyadic window at most once. So a sum over the bins of any tiling is
bounded by one random variable, whose mean is a sum over dyadic lengths. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local HistogramAIC.Linear Penalised.Extreme.Fast.ScanRescale

/-- The oscillation from j 2^k over a window of length 4·2^k, scaled to the unit interval. -/
def cell (k j : ℕ) (W : Path) : ℝ := blockOsc (k+2) (shift (j*2^k) W)

theorem cell_law (k j : ℕ) {F : ℝ → ℝ} (hi : Integrable (fun W => F (osc W)) wiener) :
    Integrable (fun W => F (cell k j W)) wiener ∧
      (∫ W, F (cell k j W) ∂wiener) = ∫ W, F (osc W) ∂wiener := by
  have hs : MeasurePreserving (scale ((1/2)^(k+2)) ∘ shift (j*2^k)) wiener wiener :=
    (scale_law (by positivity)).comp (stationary_shift _)
  refine ⟨hs.integrable_comp_of_integrable hi,?_⟩
  have hm : AEStronglyMeasurable (fun W => F (osc W))
      (wiener.map (scale ((1/2)^(k+2)) ∘ shift (j*2^k))) := by
    rw [hs.map_eq]; exact hi.aestronglyMeasurable
  exact (integral_map hs.measurable.aemeasurable hm).symm.trans (by rw [hs.map_eq])

theorem cell_osc (k j : ℕ) (W : Path) {x : ℝ} (h0 : (j:ℝ)*2^k ≤ x) (h1 : x ≤ j*2^k+4*2^k) :
    |W x-W (j*2^k)| ≤ 2*√(2^k)*cell k j W := by
  have hc : cell k j W = blockOsc (k+2) (shift (j*2^k) W) := rfl
  have h := block_ge (shift (j*2^k) W) (k+2) (x := x-j*2^k) (by linarith) (by rw [pow_add]; linarith)
  have e : √((2:ℝ)^(k+2)) = 2*√(2^k) := by
    rw [pow_add,Real.sqrt_mul (by positivity),show (2:ℝ)^2 = 2^2 by rfl,
      Real.sqrt_sq zero_le_two,mul_comm]
  rw [e,← hc] at h
  have e1 : max (x-(j:ℝ)*2^k) 0 = x-j*2^k := max_eq_left (by linarith)
  simp only [shift,ContinuousMap.coe_mk,e1,max_self,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    sub_add_cancel,zero_add,sub_self,sub_zero] at h
  exact h

theorem cell_nonneg (k j : ℕ) (W : Path) : 0 ≤ cell k j W := osc_nonneg _

/-- Cells that can start a bin at or after a. -/
def starts (n : ℕ) (a : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
    fun z => (2:ℝ)^z.1 ≤ n ∧ (z.2:ℝ)*2^z.1 ≤ n ∧ a < (z.2+1)*2^z.1

theorem mem_starts {n : ℕ} {a : ℝ} {k j : ℕ} : (k,j) ∈ starts n a ↔
    (2:ℝ)^k ≤ n ∧ (j:ℝ)*2^k ≤ n ∧ a < (j+1)*2^k := by
  classical
  simp only [starts,Finset.mem_filter,Finset.mem_product,Finset.mem_range,and_iff_right_iff_imp]
  rintro ⟨h1,h2,-⟩
  have h3 : k < 2^k := Nat.lt_two_pow_self
  have h4 : (2^k:ℕ) ≤ n := by exact_mod_cast h1
  have h5 : j*2^k ≤ n := by exact_mod_cast h2
  have h6 : j ≤ j*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem dyadic_length {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, (2:ℝ)^k ≤ x ∧ x < 2^(k+1) :=
  exists_nat_pow_near hx one_lt_two

/-- A bin bound through the oscillation of the path over the bin. -/
def Charged (F : Bin → ℝ) (Φ : ℕ → ℝ → ℝ) (W : Path) : Prop :=
  ∀ (a b x : ℝ) (k : ℕ), 0 ≤ a → 0 ≤ x → (2:ℝ)^k ≤ b-a → b-a < 2^(k+1) →
    (∀ t ∈ Icc a b, |W t-W a| ≤ 4*√(2^k)*x) → F (a,b) ≤ Φ k x

theorem tiles_charge {n : ℕ} {F : Bin → ℝ} {Φ : ℕ → ℝ → ℝ} {W : Path} (hF : Charged F Φ W)
    (h0 : ∀ k x, 0 ≤ Φ k x) {a b : ℝ} {l : List Bin} (h : Tiles a b l) (ha : 0 ≤ a) (hb : b = n) :
    total F l ≤ ∑ z ∈ starts n a, Φ z.1 (cell z.1 z.2 W) := by
  classical
  induction h with
  | nil => simpa [total] using Finset.sum_nonneg fun z _ => h0 _ _
  | @cons a b c l hab ht ih =>
    have hbc := ht.ordered
    obtain ⟨k,hk1,hk2⟩ := dyadic_length (by linarith : 1 ≤ b-a)
    have h2 : (0:ℝ) < 2^k := by positivity
    let j := ⌊a/2^k⌋₊
    have hj1 : (j:ℝ)*2^k ≤ a := (le_div_iff₀ h2).mp (Nat.floor_le (by positivity))
    have hj2 : a < (j+1)*2^k := (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
    have hmem : (k,j) ∈ starts n a := mem_starts.mpr
      ⟨by linarith,by linarith,hj2⟩
    have hnot : (k,j) ∉ starts n b := fun hm => by
      have := (mem_starts.mp hm).2.2
      linarith
    have hsub : insert (k,j) (starts n b) ⊆ starts n a := by
      refine Finset.insert_subset hmem fun z hz => ?_
      obtain ⟨h3,h4,h5⟩ := mem_starts.mp (show (z.1,z.2) ∈ starts n b from hz)
      exact mem_starts.mpr ⟨h3,h4,by linarith⟩
    have h1 : F (a,b) ≤ Φ k (cell k j W) := by
      refine hF a b _ k ha (cell_nonneg _ _ _) hk1 hk2 fun t ht' => ?_
      rw [pow_succ] at hk2
      have g1 := cell_osc k j W (x := t) (by linarith [ht'.1]) (by linarith [ht'.2])
      have g2 := cell_osc k j W (x := a) hj1 (by linarith)
      rw [abs_sub_comm] at g2
      have g3 := abs_sub_le (W t) (W (j*2^k)) (W a)
      linarith
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => h0 _ _)
    rw [Finset.sum_insert hnot]
    exact add_le_add h1 (ih (by linarith) hb)

theorem starts_card (n k : ℕ) : (((starts n 0).filter fun z => z.1 = k).card:ℝ) ≤ 2*n*(1/2)^k := by
  classical
  have h2 : (0:ℝ) < 2^k := by positivity
  by_cases hk : (2:ℝ)^k ≤ n
  · have hs : (starts n 0).filter (fun z => z.1 = k) ⊆ (Finset.range (⌊(n:ℝ)/2^k⌋₊+1)).image fun j => (k,j) := by
      intro z hz
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hz
      obtain ⟨-,h5,-⟩ := mem_starts.mp (show (z.1,z.2) ∈ starts n 0 from h3)
      rw [h4] at h5
      exact Finset.mem_image.mpr ⟨z.2,Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_div_iff₀ h2).mpr h5))),by rw [← h4]⟩
    have h3 := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [Finset.card_range] at h3
    have h4 : (((starts n 0).filter fun z => z.1 = k).card:ℝ) ≤ (n:ℝ)/2^k+1 := by
      refine (Nat.cast_le.mpr h3).trans ?_
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/2^k)]
    have h5 : 1 ≤ (n:ℝ)/2^k := (one_le_div h2).mpr hk
    have e : 2*(n:ℝ)*(1/2)^k = 2*(n/2^k) := by rw [one_div,inv_pow]; ring
    linarith
  · have : (starts n 0).filter (fun z => z.1 = k) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun z hz h => hk ?_
      rw [← h]; exact (mem_starts.mp (show (z.1,z.2) ∈ starts n 0 from hz)).1
    rw [this]; simp

/-- One random variable bounds the sum over every tiling. -/
theorem envelope (n : ℕ) {Φ : ℕ → ℝ → ℝ} (h0 : ∀ k x, 0 ≤ Φ k x)
    (hi : ∀ k, Integrable (fun W => Φ k (osc W)) wiener) :
    ∃ Y : Path → ℝ, Integrable Y wiener ∧
      (∫ W, Y W ∂wiener) ≤ 2*n*∑ k ∈ Finset.range (n+1), (1/2)^k*∫ W, Φ k (osc W) ∂wiener ∧
      ∀ (W : Path) (F : Bin → ℝ) (l : List Bin), Charged F Φ W → Tiles 0 n l → total F l ≤ Y W := by
  classical
  refine ⟨fun W => ∑ z ∈ starts n 0, Φ z.1 (cell z.1 z.2 W),
    integrable_finsetSum _ fun z _ => (cell_law z.1 z.2 (hi z.1)).1,?_,
    fun W F l hF hl => tiles_charge hF h0 hl le_rfl rfl⟩
  rw [integral_finsetSum _ fun z _ => (cell_law z.1 z.2 (hi z.1)).1]
  simp_rw [fun z : ℕ × ℕ => (cell_law z.1 z.2 (hi z.1)).2]
  have hmap : ∀ z ∈ starts n 0, z.1 ∈ Finset.range (n+1) := fun z hz =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [← Finset.sum_fiberwise_of_maps_to hmap,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ∫ W, Φ k (osc W) ∂wiener)
    fun z hz => by rw [(Finset.mem_filter.mp hz).2],Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (starts_card n k) (integral_nonneg fun _ => h0 _ _)).trans_eq ?_
  ring

end OracleCount.WidthLog
