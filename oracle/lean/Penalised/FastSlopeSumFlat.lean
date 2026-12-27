module
public import Penalised.FastSlopeSumLoss
import Mathlib.Tactic

/-! On a bin meeting a flat, either a whole slope lies inside, or all flat portions have a common height. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFlat
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumUnion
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

def Partial (S : Bins) (e : ℝ × ℝ) := ∀ d ∈ S, ¬ (e.1 ≤ d.1 ∧ d.2 ≤ e.2)

theorem between (P : Conditions f D S l U) (h : Partial S e)
    (h₀ : d₀ ∈ D) (h₁ : d₁ ∈ D) (ha : e.1 ≤ d₀.2) (hb : d₁.1 ≤ e.2)
    (hd : d₀.2 ≤ d₁.1) : ext f d₀.2 = ext f d₁.1 := by
  let F := (insert d₀.2 (D.image Prod.snd)).filter fun z =>
    z ∈ Icc d₀.2 d₁.1 ∧ ext f d₀.2 = ext f z
  have hi : d₀.2 ∈ F := by simp [F,hd]
  obtain ⟨x,hx,hmax⟩ := F.exists_max_image id ⟨_,hi⟩
  obtain ⟨_,⟨hl,hr⟩,he⟩ := Finset.mem_filter.mp hx
  rcases hr.eq_or_lt with rfl|ht
  · exact he
  obtain ⟨d,hm,hx⟩ := P.partition.covers x ⟨(P.partition.proper _ h₀).1.trans
    ((P.partition.proper _ h₀).2.1.le.trans hl),ht.trans
      ((P.partition.proper _ h₁).2.1.trans_le (P.partition.proper _ h₁).2.2)⟩
  have hleft : d₀.2 ≤ d.1 := by
    rcases P.partition.sep _ h₀ _ hm with hu|hu|hu
    · subst d; exact (hx.2.not_ge hl).elim
    · exact hu
    exact (hx.2.not_ge (hu.trans ((P.partition.proper _ h₀).2.1.le.trans hl))).elim
  have hright : d.2 ≤ d₁.1 := by
    rcases P.partition.sep _ hm _ h₁ with hu|hu|hu
    · subst d;exact (ht.not_ge hx.1).elim
    · exact hu
    exact (ht.not_ge (((P.partition.proper _ h₁).2.1.le.trans hu).trans hx.1)).elim
  have hf : d ∉ S := fun hs => h d hs ⟨ha.trans hleft,hright.trans hb⟩
  have hm' : d.2 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d,hm,rfl⟩),⟨hl.trans hx.2.le,hright⟩,
      he.trans (P.flat d hm hf x (Ico_subset_Icc_self hx) _ (right_mem_Icc.mpr (P.partition.proper _ hm).2.1.le))⟩
  exact (hx.2.not_ge (hmax d.2 hm')).elim

theorem anchored (P : Conditions f D S l U) (h : Partial S e)
    (h₀ : d₀ ∈ D) (hn : d₀ ∉ S) (hy : y ∈ Ico e.1 e.2) (hy' : y ∈ Ico d₀.1 d₀.2)
    (hd : d ∈ D) (hx : x ∈ Ico e.1 e.2) (hx' : x ∈ Ico d.1 d.2) :
    ∃ z ∈ Icc d.1 d.2, z ∈ Icc e.1 e.2 ∧ ext f z = ext f y := by
  have hf := P.flat d₀ h₀ hn
  have ht := (P.partition.proper _ h₀).2.1.le
  have ht' := (P.partition.proper _ hd).2.1.le
  rcases P.partition.sep _ h₀ _ hd with hu|hu|hu
  · subst d; exact ⟨y,Ico_subset_Icc_self hy',Ico_subset_Icc_self hy,rfl⟩
  · have he := between P h h₀ hd (hy.1.trans hy'.2.le) (hx'.1.trans hx.2.le) hu
    exact ⟨d.1,left_mem_Icc.mpr ht',⟨(hy.1.trans hy'.2.le).trans hu,hx'.1.trans hx.2.le⟩,
      he.symm.trans (hf _ (right_mem_Icc.mpr ht) y (Ico_subset_Icc_self hy'))⟩
  have he := between P h hd h₀ (hx.1.trans hx'.2.le) (hy'.1.trans hy.2.le) hu
  exact ⟨d.2,right_mem_Icc.mpr ht',⟨hx.1.trans hx'.2.le,hu.trans (hy'.1.trans hy.2.le)⟩,
    he.trans (hf _ (left_mem_Icc.mpr ht) y (Ico_subset_Icc_self hy'))⟩


def part (e d : ℝ × ℝ) := Ico (max e.1 d.1) (min e.2 d.2)
def majorant (T K : ℝ) (e d : ℝ × ℝ) :=
  (part e d).indicator (fun _ : ℝ => K*(T*portion e d.1 d.2)^2)

theorem positive (hK : 0 < K) (T : ℝ) (e d : ℝ × ℝ) (x : ℝ) :
    0 ≤ majorant T K e d x :=
  indicator_nonneg (fun _ _ => mul_nonneg hK.le (sq_nonneg _)) _

theorem point (H : MarkedCell.Model (ext f) g l U T)
    (P : Conditions f D S l U) (h : Partial S e)
    (h₀ : d₀ ∈ D) (hn : d₀ ∉ S) (hy : y ∈ Ico e.1 e.2) (hy' : y ∈ Ico d₀.1 d₀.2)
    (hg : 0 ≤ γ) (hm : 0 < m) (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ∈ Icc m b)
    (he : Bias.Inside e) (hx : x ∈ Ico e.1 e.2) :
    powerDev γ (ext f x) (ext f y) ≤ ∑ d ∈ S, majorant T K e d x := by
  have hx' := Ico_subset_Ico he.1 he.2.2 hx
  obtain ⟨d,hd,hxd⟩ := P.partition.covers _ hx'
  obtain ⟨z,hz,hz',heq⟩ := anchored P h h₀ hn hy hy' hd hx hxd
  by_cases hs : d ∈ S
  · refine le_trans ?_ (Finset.single_le_sum (f := fun d => majorant T K e d x)
      (fun d _ => positive hK T e d x) hs)
    have hi : x ∈ part e d := ⟨max_le hx.1 hxd.1,lt_min hx.2 hxd.2⟩
    rw [majorant,indicator_of_mem hi,← heq]
    have hz₀ := Icc_subset_Icc he.1 he.2.2 hz'
    refine (power_quadratic hg hm hk (hF _ (Ico_subset_Icc_self hx')) (hF _ hz₀)).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) hK.le)
    refine (H.lip _ (Ico_subset_Icc_self hx') _ hz₀).trans
      ((mul_le_mul_of_nonneg_left ?_ H.nn).trans (le_abs_self _))
    have ha := max_le hz'.1 hz.1
    have hb := le_min hz'.2 hz.2
    exact le_trans (abs_le.mpr ⟨by linarith only [hi.1,hb],by linarith only [hi.2,ha]⟩)
      (le_max_left (min e.2 d.2 - max e.1 d.1) 0)
  have hh := (P.flat d hd hs _ (Ico_subset_Icc_self hxd) _ hz).trans heq
  rw [hh]
  simp only [powerDev,Bias.residual,sub_self,mul_zero]
  exact Finset.sum_nonneg fun d _ => positive hK T e d x

theorem integral (H : MarkedCell.Model (ext f) g l U T)
    (P : Conditions f D S l U) (h : Partial S e)
    (h₀ : d₀ ∈ D) (hn : d₀ ∉ S) (hy : y ∈ Ico e.1 e.2) (hy' : y ∈ Ico d₀.1 d₀.2)
    (hg : 0 ≤ γ) (hm : 0 < m) (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ∈ Icc m b) (he : Bias.Inside e) :
    Bias.gap (ext f) (Bias.phi γ) e ≤ K*T^2*(∑ d ∈ S, (portion e d.1 d.2)^3) := by
  let F := fun x => powerDev γ (ext f x) (ext f y)
  let R := fun x => ∑ d ∈ S, majorant T K e d x
  have hi (d : ℝ × ℝ) (_ : d ∈ S) : Integrable (majorant T K e d) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by finiteness))
  have hj : Integrable R volume := integrable_finsetSum S hi
  have hp : 0 ≤ᵐ[volume] R :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun d _ => positive hK T e d x
  have hv : Continuous F := (((Bias.phi_cont hg).comp H.dens.cont).sub continuous_const).sub
    (continuous_const.mul (H.dens.cont.sub continuous_const))
  have hu : (∫ x in e.1..e.2, F x) ≤ ∫ x, R x := by
    rw [intervalIntegral.integral_of_le he.2.1.le,← integral_Ico_eq_integral_Ioc]
    exact (setIntegral_mono_on (hv.integrableOn_Icc.mono_set Ico_subset_Icc_self) hj.integrableOn measurableSet_Ico
      (fun _ hx => point H P h h₀ hn hy hy' hg hm hK hk hF he hx)).trans
      (setIntegral_le_integral hj hp)
  unfold F powerDev at hu
  rw [Bias.decomposition H.dens.cont ((Bias.phi_cont hg).comp H.dens.cont) he] at hu
  have hy₀ := H.positive y (Icc_subset_Icc he.1 he.2.2 (Ico_subset_Icc_self hy))
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained H.dens.cont he
  have ha : 0 < Bias.avg (ext f) e := hx' ▸ H.positive x
    (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hx))
  have hdev : 0 ≤ powerDev γ (Bias.avg (ext f) e) (ext f y) := by
    simpa only [zero_mul] using Bias.curvature hg ha hy₀ (k := 0)
      (fun z hz => rpow_nonneg ((lt_min ha hy₀).trans_le hz.1).le _)
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he.2.1.le) hdev))
    (hu.trans_eq ?_)
  unfold R
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [majorant,part,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ico,portion]
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeSumFlat
