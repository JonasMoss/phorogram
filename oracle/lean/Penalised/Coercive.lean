module
public import Penalised.Envelope
import Mathlib.Tactic

/-! Each unit window can be charged at most twice. The two prefix sums
give this accounting even for real data-dependent cuts on window edges. -/
@[expose] public section
noncomputable section
namespace OracleCount.Penalised.Local

def prefixSq (W : Path) (i : ℕ) := ∑ j ∈ Finset.range i, stepOsc W j ^ 2

def account (W : Path) (x : ℝ) := prefixSq W ⌊x⌋₊ + prefixSq W (⌊x⌋₊ + 1)

theorem charge_le (W : Path) {a b : ℝ} (ha : 0 ≤ a) (hab : a+1 ≤ b) :
    charge W a b ≤ account W b - account W a := by
  have h := Nat.floor_mono hab
  rw [Nat.floor_add_one ha] at h
  have ht : prefixSq W (⌊a⌋₊ + 1) ≤ prefixSq W ⌊b⌋₊ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => sq_nonneg _)
  unfold charge cells
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  change prefixSq W _ - prefixSq W _ ≤ _
  unfold account
  linarith

theorem bin_coercive (W : Path) (θ : ℝ) {p q a b : ℝ} (ha : 0 ≤ a)
    (hab : a+1 ≤ b) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    risk W θ (a,b) / 4 - 600 * charge W a b ≤ cost W θ p q (a,b) ∧
    cost W θ p q (a,b) ≤ 2*bias θ (a,b) + p + 600 * charge W a b := by
  obtain ⟨hn,hc⟩ := local_bounds W θ ha hab
  have hb : 0 ≤ bias θ (a,b) := by
    have : 0 ≤ b-a := by linarith
    simp only [bias]
    positivity
  have hn₀ : 0 ≤ noise W (a,b) := div_nonneg (sq_nonneg _) (by dsimp; linarith)
  have hy : 0 ≤ charge W a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  obtain ⟨hcl,hcu⟩ := abs_le.mp hc
  unfold cost risk
  constructor <;> linarith only [hn,hcl,hcu,hb,hn₀,hy,hp,
    mul_le_mul_of_nonneg_right hl hb,mul_le_mul_of_nonneg_right hu hb,
    mul_le_mul_of_nonneg_right hl hn₀,mul_le_mul_of_nonneg_right hu hn₀]

theorem Tiles.ordered {a b : ℝ} {l : List Bin} (h : Tiles a b l) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons => linarith

theorem Tiles.coercive {a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (ha : 0 ≤ a) (W : Path) (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    total (risk W θ) l / 4 - 600 * (account W b - account W a) ≤ total (cost W θ p q) l ∧
    total (cost W θ p q) l ≤ θ^2 * (b-a)^3 / 6 + p*(b-a) + 600 * (account W b - account W a) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab ht ih =>
    obtain ⟨hi,hj⟩ := ih (by linarith)
    obtain ⟨hl,hu⟩ := bin_coercive W θ ha hab hp hq
    have hs := charge_le W ha hab
    have hbc := ht.ordered
    have hm : (b-a)^3 + (c-b)^3 ≤ (c-a)^3 := by
      have h1 : 0 ≤ b-a := by linarith
      have h2 : 0 ≤ c-b := by linarith
      have h3 : 0 ≤ c-a := by linarith
      linarith only [mul_nonneg (mul_nonneg h1 h2) h3]
    change (_ + total (risk W θ) l) / 4 - _ ≤ _ + total (cost W θ p q) l ∧
      _ + total (cost W θ p q) l ≤ _
    simp only [bias] at hu
    constructor
    · linarith only [hi,hl,hs]
    · linarith only [hj,hu,hs, mul_le_mul_of_nonneg_left hm (sq_nonneg θ),
        mul_le_mul_of_nonneg_left hab hp]

theorem Tiles.risk_nonneg {a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (W : Path) (θ : ℝ) : 0 ≤ total (risk W θ) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab ht ih =>
    have h : 0 < b-a := by linarith
    apply add_nonneg _ ih
    simp only [risk,bias,noise]
    positivity

end OracleCount.Penalised.Local
