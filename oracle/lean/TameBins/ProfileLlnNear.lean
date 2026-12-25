module

public import TameBins.ProfileLlnParams
public import TameBins.ProfileLlnWhole
public import TameBins.ProfileBlock
import Mathlib.Tactic

/-!
# The law of large numbers: one large sample

The conditions of the block theorem hold for large samples. With them, a sample whose stretches are
as expected has the right number of bins in all near fits.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num decay)

/-- The numerical conditions of the block theorem. -/
def Ready (M : ℝ) (n : ℕ) (h h₁ : ℝ) : Prop :=
  0 < h ∧ (n : ℝ) ^ 2 * decay M h ^ 2 + 2 * decay M h * (2 * n + 1) ≤ 1 / 16 ∧ 0 < h₁ ∧
    2 * (n : ℝ) ^ 2 * decay M h₁ ≤ h₁ ^ 2 / 16

theorem ready {M : ℝ} (hM : 0 < M) : ∀ᶠ n : ℕ in atTop,
    Ready M n (3 * M * Real.log n) (12 * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, t1.eventually_ge_atTop (M ^ 3 + 1)] with n hn h1
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set u := (n : ℝ) ^ (2 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn0 _
  have hu3 : u ^ 3 = (n : ℝ) ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]; norm_num
  refine ⟨mul_pos (by positivity) (Real.log_pos (by linarith)), ?_, by positivity, ?_⟩
  · have e : decay M (3 * M * Real.log n) = ((n : ℝ) ^ 3 - 1)⁻¹ := by
      rw [decay, show 3 * M * Real.log n / M = ((3 : ℕ) : ℝ) * Real.log n by
        push_cast; field_simp, Real.exp_natCast_mul, Real.exp_log hn0]
    have h3 : (n : ℝ) ^ 3 ≤ 2 * ((n : ℝ) ^ 3 - 1) := by nlinarith [pow_pos hn0 2]
    have h4 : 0 < (n : ℝ) ^ 3 - 1 := by linarith [pow_pos hn0 3]
    have h5 : decay M (3 * M * Real.log n) ≤ 2 / (n : ℝ) ^ 3 := by
      rw [e, inv_eq_one_div, div_le_div_iff₀ h4 (by positivity)]; linarith
    have h6 : 0 ≤ decay M (3 * M * Real.log n) := by rw [e]; positivity
    set d := decay M (3 * M * Real.log n)
    have h7 : (n : ℝ) ^ 2 * d ^ 2 + 2 * d * (2 * n + 1) ≤
        (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 3) ^ 2 + 2 * (2 / (n : ℝ) ^ 3) * (3 * n) := by
      gcongr; linarith
    refine h7.trans ?_
    have e2 : (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 3) ^ 2 + 2 * (2 / (n : ℝ) ^ 3) * (3 * n) =
        4 / (n : ℝ) ^ 4 + 12 / (n : ℝ) ^ 2 := by field_simp; ring
    rw [e2]
    have a1 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have a2 : (256 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    have b1 : 4 / (n : ℝ) ^ 4 ≤ 4 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) a2
    have b2 : 12 / (n : ℝ) ^ 2 ≤ 12 / 256 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) a1
    linarith
  · have h2 := Sparse.Prob.decay_le hM (show 0 < 12 * u by positivity)
    have h3 : 2 * (n : ℝ) ^ 2 * decay M (12 * u) ≤ M ^ 3 := by
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [← hu3]
      have : 2 * u ^ 3 * (6 * M ^ 3 / (12 * u) ^ 3) = M ^ 3 / 144 := by field_simp; norm_num
      rw [this]; linarith [pow_pos hM 3]
    have h4 : (1 : ℝ) ≤ u := by linarith [pow_pos hM 3]
    nlinarith

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {ε M z r₀ Y κ h h₁ α β : ℝ} {r₁ : EReal} {X : Fin n → ℝ}
  {G H K W q k i₀ i₁ : ℕ} {C ζ K₂ θ η b σ δ u₀ w ω : ℝ} {lam : ℕ → ℝ}

theorem exists_inverse (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) :
    ∃ S : ℝ → ℝ, ∀ y ∈ Ioo 0 Y, place f n r₀ (S y) = y := by
  classical
  have H : ∀ y : ℝ, ∃ x, y ∈ Ioo 0 Y → place f n r₀ x = y := fun y => by
    by_cases hy : y ∈ Ioo 0 Y
    · obtain ⟨x, hx⟩ := (Sparse.Det.chart hF hM).onto y hy.1 hy.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose S hS using H
  exact ⟨S, hS⟩

/-- **One sample.** All near fits have the right number of bins. -/
theorem one_sample (hc : Consts ε M C ζ G H K W q κ K₂ θ η b σ δ) (hε : 0 < ε) (hM : 0 < M)
    (hs : Sizes M 20 u₀ G) (hF : Frame f D n M z r₀ r₁ Y) (ha : AntitoneOn f (seg r₀ r₁))
    (hr : Ready M n h h₁) (h1α : 2 * h₁ ≤ α) (hY : β + h ≤ Y) (hi : i₀ ≤ i₁)
    (h0 : α ≤ ((i₀ * (q * q * W) : ℕ) : ℝ)) (h1 : ((i₁ * (q * q * W) : ℕ) : ℝ) < β)
    (hends : (((i₀ * (q * q * W) : ℕ) : ℝ) - α) + (β - ((i₁ * (q * q * W) : ℕ) : ℝ)) ≤
      ζ / 8 * ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card))
    (hlam : ∀ i, lam i ∈ Icc ε M) (hω : 0 ≤ ω)
    (hωκ : (q * q * W : ℕ) * ω / ε ^ 2 + ω / ε ≤ κ)
    (hst : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x)
    (hnear : ∀ i ∈ Finset.Ico i₀ i₁, ∀ x, place f n r₀ x ∈ stretch (q * q * W) i →
      |strength f n z x - lam i| ≤ ω ∧
      |rate G (q * W) (q * q * W) k (strength f n z x) -
        rate G (q * W) (q * q * W) k (lam i)| ≤ ζ / 8)
    (hinj : Function.Injective X)
    (herr : ∀ a b, a < b → |n * sampleMass X a b - (place f n r₀ b - place f n r₀ a)| ≤ h₁ / 3)
    (hin : Inside G H K W q k i₀ i₁ κ K₂ θ η lam
      fun i => seen (marks f r₀ r₁ X) ((i * (q * q * W) : ℕ) : ℝ) (q * q * W : ℕ))
    (hout : Outside G H K W q i₀ i₁ θ (σ * ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card)) α β
      (marks f r₀ r₁ X)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      |(tallyAt f r₀ r₁ (Ioo α β) X P k : ℝ) -
        total (rate G (q * W) (q * q * W) k) f n z r₀ r₁ α β| ≤
          3 / 4 * ζ * ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card) ∧
      3 / 4 * (Finset.Ico i₀ i₁).card ≤ (tallyAt f r₀ r₁ (Ioo α β) X P 0 : ℝ) := by
  obtain ⟨S, hS⟩ := exists_inverse hF hM
  obtain ⟨r1, r2, r3, r4⟩ := hr
  obtain ⟨hκ, hK₂, hθ, hη, hb, hσ, hδ⟩ := hc.pos
  have hεM : ε ≤ M := (hlam 0).1.trans (hlam 0).2
  have hα0 : 0 < α := by linarith
  have hL0 : (0 : ℝ) < (q * q * W : ℕ) := by exact_mod_cast hc.length
  have hi' : ((i₀ * (q * q * W) : ℕ) : ℝ) ≤ ((i₁ * (q * q * W) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hi
  obtain ⟨τ, hτ, H⟩ := block_goal f D n M z r₀ r₁ Y hF ha 20 u₀ G hs h r1 r2 (h₁ / 3) h₁
    (by linarith) (by linarith) (by linarith) r4 X hinj herr S hS
  have hbet : ∀ i ∈ Finset.Ico i₀ i₁, stretch (q * q * W) i ⊆ Ioo α β := fun i hi x hx => by
    obtain ⟨g1, g2⟩ := Finset.mem_Ico.1 hi
    have a1 : ((i₀ * (q * q * W) : ℕ) : ℝ) ≤ ((i * (q * q * W) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right _ g1
    have a2 : (((i + 1) * (q * q * W) : ℕ) : ℝ) ≤ ((i₁ * (q * q * W) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right _ g2
    rw [add_mul, one_mul, Nat.cast_add] at a2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbe := Assembly.between_eq hF hα0.le (by linarith : β ≤ Y)
  have hclose : ∀ i ∈ Finset.Ico i₀ i₁, Close κ (Ioc 0 ((q * q * W : ℕ) : ℝ)) (model (lam i))
      fun y => S (((i * (q * q * W) : ℕ) : ℝ) + y) := by
    intro i hi
    have a3 : ((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ) < β :=
      (hbet i hi ⟨by linarith, le_rfl⟩).2
    refine Steady.close_mono hωκ (Steady.model_strictMono (hε.trans_le (hlam i).1)) subset_rfl ?_
    exact scale_close hF hS (Nat.cast_nonneg _) hL0 (by linarith) hε hω (hlam i).1
      fun x _ hx => ⟨hst x (by rw [hbe]; exact hbet i hi hx), (hnear i hi x hx).1⟩
  have hint := total_near (L := q * q * W) hF hα0.le (by linarith : β ≤ Y)
    (rate_cont (G := G) (s := q * W) hε hεM hc.length k) (fun l hl => by
      obtain ⟨g1, g2⟩ := rate_mem (G := G) (s := q * W) (L := q * q * W) (hε.trans_le hl.1)
        hc.length k
      rw [abs_of_nonneg g1]; exact g2) hst hi h0 h1
    (c := fun i => rate G (q * W) (q * q * W) k (lam i)) fun i hi x hx => (hnear i hi x hx).2
  refine ⟨τ, hτ, fun P hP => ?_⟩
  obtain ⟨w1, w2⟩ := whole (S := S) (h := h) hF hM hP.1.1 hc.shape hc.length hi h0 h1 hY
    (fun b hb hb' hB => H P hP b (h1α.trans hb) hb' hB) (fun i => hε.trans_le (hlam i).1) hκ hclose
    hb hin hout
  set Λ : ℝ := (q * q * W : ℕ) * (Finset.Ico i₀ i₁).card
  have hΛ : 0 ≤ Λ := by positivity
  constructor
  · have h3 := mul_le_mul_of_nonneg_right hc.size hΛ
    rw [abs_le] at w1 hint ⊢
    constructor <;> linarith [w1.1, w1.2, hint.1, hint.2]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) w2
    linarith [hc.small]

end TameBins.Profile.Lln
