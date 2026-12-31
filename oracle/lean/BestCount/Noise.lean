module
public import BestCount.Peak
import Mathlib.Tactic

/-! The noise of every partition at once: a bin shorter than 1 has at most (1+e)Λ and a longer one at most
eΛ, up to one random variable with a small mean. Λ = 2 log(1/d). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts
open Penalised.Extreme.Fast.WienerClock (look law avg)

variable {W V : Path} {γ d L e : ℝ} {l : List Bin} {c : ℕ → ℝ}

/-- The number of cells of width g on [0,L]. -/
def cells (L g : ℝ) : ℕ := ⌊L/g⌋₊+1

/-- The charge of cell j on scale k. -/
def cellCharge (γ d : ℝ) (c : ℕ → ℝ) (k j : ℕ) (W : Path) : ℝ :=
  2/γ*Real.exp (-(γ*c k/2))*Real.exp (γ*peak (look (j*(2^k*d)) (2^k*d) W)/2)

theorem cellCharge_nonneg (hγ : 0 < γ) (k j : ℕ) (W : Path) : 0 ≤ cellCharge γ d c k j W := by
  unfold cellCharge; positivity

theorem cell_noise (hγ : 0 < γ) (hd : 0 < d) {k j : ℕ} {a b : ℝ} (h1 : j*(2^k*d) ≤ a) (h2 : a ≤ (j+1)*(2^k*d))
    (h3 : 2^k*d ≤ b-a) (h4 : b-a ≤ 2*(2^k*d)) : noise W (a,b) ≤ c k+cellCharge γ d c k j W := by
  set g := (2:ℝ)^k*d
  have hg : 0 < g := by positivity
  have hj : (0:ℝ) ≤ j*g := by positivity
  set V := look (j*g) g W
  have ev (x : ℝ) (hx : j*g ≤ x) : V ((x-j*g)/g) = (W x-W (j*g))/√g := by
    change (W (j*g+g*max ((x-j*g)/g) 0)-W (j*g))/√g = _
    rw [max_eq_left (div_nonneg (by linarith) hg.le),mul_div_cancel₀ _ hg.ne',add_sub_cancel]
  have h := le_peak V (s := (a-j*g)/g) (δ := (b-a)/g)
    ⟨div_nonneg (by linarith) hg.le,(div_le_one hg).mpr (by linarith)⟩
    ⟨(one_le_div hg).mpr h3,(div_le_iff₀ hg).mpr h4⟩
  rw [← add_div,show a-j*g+(b-a) = b-j*g by ring,ev a h1,ev b (by linarith),← sub_div,sub_sub_sub_cancel_right,div_pow,
    Real.sq_sqrt hg.le,div_div,mul_div_cancel₀ _ hg.ne'] at h
  have h5 := Real.add_one_le_exp (γ*(peak V-c k)/2)
  have h6 : cellCharge γ d c k j W = 2/γ*Real.exp (γ*(peak V-c k)/2) := by
    unfold cellCharge; rw [mul_assoc,← Real.exp_add]; congr 2; ring
  have h7 : peak V-c k = 2/γ*(γ*(peak V-c k)/2) := by field_simp
  have h8 : 2/γ*(γ*(peak V-c k)/2) ≤ 2/γ*Real.exp (γ*(peak V-c k)/2) := by gcongr; linarith
  change (W b-W a)^2/(b-a) ≤ _
  rw [h6]; linarith

/-- The scales that can occur. -/
def scales (d L : ℝ) : Finset ℕ := by
  classical exact (Finset.range (⌊L/d⌋₊+1)).filter fun k => (2:ℝ)^k*d ≤ L

theorem mem_scales (hd : 0 < d) {k : ℕ} : k ∈ scales d L ↔ (2:ℝ)^k*d ≤ L := by
  simp only [scales,Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
  intro h
  have h1 : ((2^k:ℕ):ℝ) ≤ L/d := by rw [le_div_iff₀ hd]; push_cast; exact h
  have h2 : k < 2^k := Nat.lt_two_pow_self
  have := Nat.le_floor h1
  omega

/-- The cells that can still start a bin after a. -/
def left (d L a : ℝ) : Finset (Σ _ : ℕ, ℕ) := by
  classical exact ((scales d L).sigma fun k => Finset.range (cells L (2^k*d))).filter fun z => a < (z.2+1)*(2^z.1*d)

def noiseSum (γ d : ℝ) (c : ℕ → ℝ) (L : ℝ) (W : Path) : ℝ :=
  ∑ k ∈ scales d L, ∑ j ∈ Finset.range (cells L (2^k*d)), cellCharge γ d c k j W

/-- Each cell is charged at most once. -/
theorem noise_all (hγ : 0 < γ) (hd : 0 < d) {t : Bin → ℝ} (ht : ∀ a b k, 2^k*d ≤ b-a → b-a < 2^(k+1)*d → c k ≤ t (a,b))
    {a : ℝ} (ha : 0 ≤ a) (h : BestWidth.Wide d a L l) :
    total (noise W) l ≤ total t l+∑ z ∈ left d L a, cellCharge γ d c z.1 z.2 W := by
  classical
  induction h with
  | nil => simpa [total] using Finset.sum_nonneg fun z _ => cellCharge_nonneg hγ z.1 z.2 W
  | @cons a b L l hab hl ih =>
    have hbL := hl.le hd.le
    have hx : 1 ≤ (b-a)/d := (one_le_div hd).mpr (by linarith)
    obtain ⟨k,hk1,hk2⟩ := exists_nat_pow_near hx one_lt_two
    rw [le_div_iff₀ hd] at hk1
    rw [div_lt_iff₀ hd] at hk2
    set g := (2:ℝ)^k*d with hg'
    have hg : 0 < g := by positivity
    let j := ⌊a/g⌋₊
    have hj1 : (j:ℝ)*g ≤ a := (le_div_iff₀ hg).mp (Nat.floor_le (by positivity))
    have hj2 : a < (j+1)*g := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
    have hmem : (⟨k,j⟩ : Σ _ : ℕ, ℕ) ∈ left d L a := by
      simp only [left,Finset.mem_filter,Finset.mem_sigma,Finset.mem_range,mem_scales hd]
      refine ⟨⟨by linarith,Nat.lt_succ_of_le (Nat.floor_mono ?_)⟩,hj2⟩
      gcongr; linarith
    have hnot : (⟨k,j⟩ : Σ _ : ℕ, ℕ) ∉ left d L b := fun hm => by
      have : b < (j+1)*g := (Finset.mem_filter.mp hm).2
      linarith
    have hsub : insert (⟨k,j⟩ : Σ _ : ℕ, ℕ) (left d L b) ⊆ left d L a := by
      refine Finset.insert_subset hmem fun z hz => ?_
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨h1,by linarith⟩
    have h1 := cell_noise (W := W) (c := c) hγ hd (k := k) (j := j) (a := a) (b := b) hj1 hj2.le hk1
      (by rw [pow_succ] at hk2; linarith)
    have h2 := ht a b k hk1 hk2
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : Σ _ : ℕ, ℕ => cellCharge γ d c z.1 z.2 W) hsub
      fun z _ _ => cellCharge_nonneg hγ z.1 z.2 W
    rw [Finset.sum_insert hnot] at h3
    have h4 := ih (by linarith)
    simp only [total,List.map_cons,List.sum_cons] at h4 ⊢
    linarith

theorem noise_le_sum (hγ : 0 < γ) (hd : 0 < d) {t : Bin → ℝ} (ht : ∀ a b k, 2^k*d ≤ b-a → b-a < 2^(k+1)*d → c k ≤ t (a,b))
    (h : BestWidth.Wide d 0 L l) : total (noise W) l ≤ total t l+noiseSum γ d c L W := by
  classical
  refine (noise_all hγ hd ht le_rfl h).trans (add_le_add le_rfl ?_)
  unfold noiseSum
  rw [← Finset.sum_sigma (scales d L) (fun k => Finset.range (cells L (2^k*d))) (fun z => cellCharge γ d c z.1 z.2 W)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => cellCharge_nonneg hγ z.1 z.2 W

def mass (γ : ℝ) : ℝ := ∫ V, Real.exp (γ*peak V/2) ∂wiener

theorem cellCharge_mean (h0 : 0 < γ) (h1 : γ < 1) (hd : 0 < d) (k j : ℕ) : Integrable (cellCharge γ d c k j) wiener ∧
    ∫ W, cellCharge γ d c k j W ∂wiener = 2/γ*Real.exp (-(γ*c k/2))*mass γ := by
  have hl := law (show (0:ℝ) ≤ j*(2^k*d) by positivity) (show 0 < 2^k*d by positivity)
  refine ⟨(hl.integrable_comp_of_integrable (peak_exp h0 h1)).const_mul _,?_⟩
  unfold cellCharge
  rw [integral_const_mul,avg hl (peak_exp h0 h1)]; rfl

theorem noiseSum_mean (h0 : 0 < γ) (h1 : γ < 1) (hd : 0 < d) (hL : 0 ≤ L) : Integrable (noiseSum γ d c L) wiener ∧
    ∫ W, noiseSum γ d c L W ∂wiener ≤ 4/γ*mass γ*L*∑ k ∈ scales d L, Real.exp (-(γ*c k/2))/(2^k*d) := by
  have hi (k : ℕ) : Integrable (fun W => ∑ j ∈ Finset.range (cells L (2^k*d)), cellCharge γ d c k j W) wiener :=
    integrable_finsetSum _ fun j _ => (cellCharge_mean h0 h1 hd k j).1
  have hm : 0 ≤ mass γ := integral_nonneg fun V => (Real.exp_pos _).le
  refine ⟨integrable_finsetSum _ fun k _ => hi k,?_⟩
  unfold noiseSum
  rw [integral_finsetSum _ fun k _ => hi k,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [integral_finsetSum _ fun j _ => (cellCharge_mean h0 h1 hd k j).1]
  simp only [(cellCharge_mean h0 h1 hd k _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hg : (0:ℝ) < 2^k*d := by positivity
  have h2 : 1 ≤ L/(2^k*d) := (one_le_div hg).mpr ((mem_scales hd).mp hk)
  have h3 : ((cells L (2^k*d):ℕ):ℝ) ≤ 2*(L/(2^k*d)) := by
    unfold cells; push_cast; linarith [Nat.floor_le (show 0 ≤ L/(2^k*d) by positivity)]
  calc ((cells L (2^k*d):ℕ):ℝ)*(2/γ*Real.exp (-(γ*c k/2))*mass γ)
      ≤ 2*(L/(2^k*d))*(2/γ*Real.exp (-(γ*c k/2))*mass γ) := by gcongr
    _ = _ := by field_simp; ring

end OracleCount.BestCount
