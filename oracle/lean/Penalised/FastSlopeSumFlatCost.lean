module
public import Penalised.FastSlopeSumFlat
import Mathlib.Tactic

/-! The same loss estimate for bins crossing arbitrarily many pieces. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFlatCost
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumUnion SlopeSumFlat
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

variable {d₀ d₁ : ℝ × ℝ}

def cubes (S : Bins) (e : ℝ × ℝ) := ∑ d ∈ S, (portion e d.1 d.2)^3

theorem factor (P : Conditions f D S l U) :
    ∃ a : ℝ, 1 ≤ a ∧ (S.card:ℝ)^3 ≤ a ∧ ∀ d ∈ S, 1 ≤ a*(d.2-d.1)^3 := by
  let r := fun d : ℝ × ℝ => ((d.2-d.1)^3)⁻¹
  have hn (d) (hd : d ∈ S) : 0 ≤ r d :=
    inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (P.partition.proper _ (P.subset hd)).2.1.le) _)
  have ht := Finset.sum_nonneg hn
  refine ⟨1+(S.card:ℝ)^3+∑ d ∈ S, r d,?_,?_,?_⟩
  · linarith only [ht,show 0 ≤ (S.card:ℝ)^3 by positivity]
  · linarith only [ht]
  intro d hd
  have hp := sub_pos.mpr (P.partition.proper _ (P.subset hd)).2.1
  rw [← div_le_iff₀ (by positivity),one_div]
  exact (Finset.single_le_sum hn hd).trans (le_add_of_nonneg_left (by positivity))

theorem size (e : ℝ × ℝ) (hd : d ∈ S) :
    (portion e d.1 d.2)^3 ≤ cubes S e :=
  Finset.single_le_sum (f := fun d : ℝ × ℝ => (portion e d.1 d.2)^3)
    (fun _ _ => pow_nonneg (le_max_right ..) 3) hd

theorem width (he : Bias.Inside e) (ha : 1 ≤ a)
    (hc : (S.card:ℝ)^3 ≤ a) (hd : ∀ d ∈ S, 1 ≤ a*(d.2-d.1)^3)
    (h : onSlope S e ∨ ¬ Partial S e) :
    (e.2-e.1)^3 ≤ a*cubes S e := by
  have ha' := zero_lt_one.trans_le ha
  rcases h with h|h
  · obtain ⟨d,hs,h⟩ := longest he.2.1 h
    have hu := pow_le_pow_left₀ (sub_nonneg.mpr he.2.1.le) h 3
    rw [mul_pow] at hu
    exact hu.trans (mul_le_mul hc (size e hs) (pow_nonneg (le_max_right ..) _) ha'.le)
  unfold Partial at h
  push Not at h
  obtain ⟨d,hs,hl,hr⟩ := h
  have hu := size e hs
  rw [portion,min_eq_right hr,max_eq_right hl] at hu
  have hq := hd d hs
  refine (pow_le_one₀ (sub_nonneg.mpr he.2.1.le)
    (show e.2-e.1 ≤ 1 by linarith [he.1,he.2.2]) (n := 3)).trans (hq.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (((Odd.strictMono_pow (show Odd 3 by decide)).monotone (le_max_left ..)).trans hu) ha'.le

theorem projection (H : MarkedCell.Model (ext f) g l U T)
    (P : Conditions f D S l U) (hg : 0 ≤ γ) (hm : 0 < m)
    (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ∈ Icc m b)
    (ha : 1 ≤ a) (hc : (S.card:ℝ)^3 ≤ a) (hd : ∀ d ∈ S, 1 ≤ a*(d.2-d.1)^3)
    (he : Bias.Inside e) (hA : Bias.avg (ext f) e ∈ Icc m b) :
    Bias.gap (ext f) (Bias.phi γ) e ≤ K*T^2*a*cubes S e := by
  rw [mul_assoc (K*T^2)]
  by_cases h : onSlope S e ∨ ¬ Partial S e
  · exact (SlopeSumLoss.bias H he hg hm hK hk hF hA).trans
      (mul_le_mul_of_nonneg_left (width he ha hc hd h) (by positivity))
  obtain ⟨hx,hp⟩ := not_or.mp h
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hx
  obtain ⟨d,h₀,h₁⟩ := P.partition.covers y (Ico_subset_Ico he.1 he.2.2 hy)
  have hn : d ∉ S := fun h => hy' (mem_iUnion₂.mpr ⟨d,h,h₁⟩)
  have hz : 0 ≤ cubes S e := Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_right ..) _
  exact (SlopeSumFlat.integral H P (not_not.mp hp) h₀ hn hy h₁ hg hm hK hk hF he).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz ha) (by positivity))

theorem constants (P : MarkedCell.Model (ext f) g l U T) (H : Conditions f D S l U) (hg : 0 ≤ γ) :
    ∃ M > (0:ℝ), ∀ {n : ℕ} {Y : Fin n → ℝ} {w K : ℝ}, 2 ≤ n →
      ShapeHeight.Heights (ext f) Y w l U K → ∀ e, Bias.Inside e → w ≤ e.2-e.1 →
      (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤
        M*((n:ℝ)*cubes S e + ShapePacking.square (densLaw (ext f)) Y e + 1) := by
  obtain ⟨m,b,hm,h₁,hl,hu,hF⟩ := power_range P.dens.cont P.positive P.pos U
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h₁.1.trans h₁.2) γ
  have hb := zero_lt_one.trans_le h₁.2
  obtain ⟨a,h₁',hc',hd'⟩ := factor H
  have hp' := zero_lt_one.trans_le h₁'
  let M := K*T^2*a + K*b + 2*K*b*b
  refine ⟨M,by unfold M;positivity,?_⟩
  intro n Y w K' hn h e he hw
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained P.dens.cont he
  have hA : Bias.avg (ext f) e ∈ Icc m b := by
    rw [← hx']
    exact hF x (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hx))
  have hy := (h e.1 e.2 he.1 he.2.2 hw).2.2
  have hh := SlopeSumLoss.noise P hg hm h₁ hK hk he hn hA
    (show sampleHeight Y e.1 e.2 ∈ Icc m b from ⟨hl.trans hy.1,hy.2.trans hu⟩)
  have hq := projection P H hg hm hK hk hF h₁' hc' hd' he hA
  have ha : K*T^2*a ≤ M := by unfold M; linarith only [show 0 < K*b by positivity,show 0 < 2*K*b*b by positivity]
  have hc : K*b ≤ M := by unfold M; linarith only [show 0 ≤ K*T^2*a by positivity,show 0 < 2*K*b*b by positivity]
  have hd : 2*K*b*b ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  have hp : 0 ≤ cubes S e := Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_right ..) _
  linarith only [hh,hd,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (n:ℝ)*cubes S e),
    mul_le_mul_of_nonneg_right hc
      (by unfold ShapePacking.square; positivity : 0 ≤ ShapePacking.square (densLaw (ext f)) Y e)]

end OracleCount.Penalised.Extreme.Fast.SlopeSumFlatCost
