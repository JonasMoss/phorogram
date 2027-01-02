module
public import ManyFits.Extra
public import ManyFits.Untied
public import SharpRisk.FewBins
import Mathlib.Tactic

/-! # Many different histograms with the oracle risk

Start with one histogram rule on a grid. In a few short windows replace its bins by equal bins and
halve any of them. This gives exponentially many functions, and even the worst of them has the same
limit of the scaled risk. -/
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {p G q s L K : ℕ → ℕ} {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} {V : ℝ}

/-- The largest loss in a finite family. -/
def worst {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (A : Finset Bins) : ℝ :=
  ⨆ C : {C : Bins // C ∈ A}, histLoss f X C.1

/-- The first fit and all its variants. -/
def choices (G q s L K : ℕ) (B : Bins) : Finset Bins :=
  insert B (if Layout G q s L K then family G q s L K B else ∅)

theorem worst_ge {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) {A : Finset Bins} {C : Bins} (h : C ∈ A) :
    histLoss f X C ≤ worst f X A :=
  le_ciSup (f := fun C : {C : Bins // C ∈ A} => histLoss f X C.1) (finite_range _).bddAbove ⟨C,h⟩

theorem choices_grid {G q s L K : ℕ} {C B : Bins} {f g : ℝ → ℝ} (hD : Dens f g)
    (hB : PartitionOn (OnGrid G) B) (hC : C ∈ choices G q s L K B) : PartitionOn (OnGrid G) C := by
  unfold choices at hC
  rcases Finset.mem_insert.mp hC with rfl|hC
  · exact hB
  split at hC
  · next h =>
    obtain ⟨U,-,rfl⟩ := Finset.mem_image.mp hC
    exact (member_spec (n := 0) (X := fun _ => 0) h hD hB one_pos U).1
  · exact absurd hC (Finset.notMem_empty _)

/-- A window in a region where f is bounded below, for all large n. -/
theorem good_window (h : H1Density f) (hl : ∀ᶠ n in atTop, Layout (G n) (q n) (s n) (L n) (K n))
    (hK : ∀ n, K n = G n/L n) (hL : Tendsto (fun n : ℕ => (L n:ℝ)/G n) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ i < K n,
      ∀ x ∈ Icc (left (G n) (L n) i) (right (G n) (q n) (s n) (L n) i), c ≤ ext f x := by
  have hc := h.dens.cont
  obtain ⟨x₀,hx₀,hpos⟩ : ∃ x ∈ Ioo (0:ℝ) 1, 0 < ext f x := by
    by_contra! hn
    have : (∫ x in (0:ℝ)..1, ext f x) ≤ ∫ x in (0:ℝ)..1, (0:ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hc.intervalIntegrable _ _)
        intervalIntegrable_const hn
    rw [h.dens.mass,intervalIntegral.integral_zero] at this
    linarith
  obtain ⟨u',v',hu',hsub'⟩ := (mem_nhds_iff_exists_Ioo_subset).mp
    (hc.continuousAt.eventually_const_lt (half_lt_self hpos))
  let u := max u' 0
  let v := min v' 1
  have huv : u < v := (max_lt hu'.1 hx₀.1).trans (lt_min hu'.2 hx₀.2)
  have hu0 : 0 ≤ u := le_max_right _ _
  have hv1 : v ≤ 1 := min_le_right _ _
  have hsub : ∀ x ∈ Ioo u v, ext f x₀/2 < ext f x := fun x hx =>
    hsub' ⟨(le_max_left _ _).trans_lt hx.1,hx.2.trans_le (min_le_left _ _)⟩
  refine ⟨ext f x₀/2,half_pos hpos,?_⟩
  filter_upwards [hl,hL.eventually_lt_const (show 0 < (v-u)/4 by linarith)] with n hn hLn
  have hG : (0:ℝ) < G n := by exact_mod_cast hn.cells
  have hL0 : 0 < L n := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos two_pos hn.half) hn.bins) hn.fits
  have hL0' : (0:ℝ) < L n := by exact_mod_cast hL0
  let i := ⌊u*G n/L n⌋₊+1
  have h1 : u*G n/L n < i := by simp only [i]; push_cast; exact Nat.lt_floor_add_one _
  have h2 : (i:ℝ) ≤ u*G n/L n+1 := by
    simp only [i]; push_cast
    linarith [Nat.floor_le (show 0 ≤ u*G n/L n by positivity)]
  have h3 : u < (i*L n : ℝ)/G n := by
    rw [div_lt_iff₀ hL0'] at h1
    rwa [lt_div_iff₀ hG]
  have h4 : ((i+1)*L n : ℝ)/G n < v := by
    have h5 : ((i+1)*L n : ℝ) ≤ u*G n+2*L n := by
      have := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ u*G n/L n+2 by linarith) hL0'.le
      rwa [add_mul (u*G n/L n),div_mul_cancel₀ _ hL0'.ne'] at this
    refine (div_le_div_of_nonneg_right h5 hG.le).trans_lt ?_
    rw [add_div,mul_div_cancel_right₀ _ hG.ne',mul_div_assoc]
    linarith
  refine ⟨i,?_,fun x hx => ?_⟩
  · rw [hK n]
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hL0).mpr ?_)
    have h5 := (div_lt_iff₀ hG).mp (h4.trans_le hv1)
    exact_mod_cast (h5.trans_eq (one_mul _)).le
  · have h5 : right (G n) (q n) (s n) (L n) i ≤ ((i+1)*L n : ℝ)/G n := by
      unfold right
      refine div_le_div_of_nonneg_right ?_ hG.le
      have := hn.fits
      exact_mod_cast (by rw [Nat.add_mul i 1,Nat.one_mul]; omega : i*L n+2*q n*s n ≤ (i+1)*L n)
    have h6 : left (G n) (L n) i = (i*L n : ℝ)/G n := by unfold left; push_cast; rfl
    exact (hsub x ⟨by rw [← h6] at h3; exact h3.trans_le hx.1,(hx.2.trans h5).trans_lt h4⟩).le

/-- The worst variant has the risk of the first fit, to first order. -/
theorem worst_risk (h : H1Density f) (hl : ∀ᶠ n in atTop, Layout (G n) (q n) (s n) (L n) (K n))
    (hG : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => K n*(√(G n+1)+s n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hw : ∀ᶠ n : ℕ in atTop, 2*((q n:ℝ)/G n) ≤ 1/(n:ℝ)^(1/3:ℝ))
    (hB : ∀ n X, PartitionOn (OnGrid (G n)) (B n X)) (hR : ∀ n, CountableRule (B n))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n))
    (hV : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop (𝓝 V)) :
    (∀ n, Measurable fun X => worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X))) ∧
    (∀ᶠ n in atTop, Integrable
      (fun X => worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X))) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*
      ∫ X, worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X)) ∂sampleLaw f n) atTop (𝓝 V) := by
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  obtain ⟨S,hS⟩ : ∃ S, ∀ x, ext f x ≤ S := by
    obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD.cont.continuousOn (s := Icc (0:ℝ) 1))
    refine ⟨S,fun x => ?_⟩
    have hm : max 0 (min x 1) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
    have := (le_abs_self _).trans (hS _ hm)
    rw [ext_eq hm] at this
    exact this
  have hS0 : 0 ≤ S := (hD.nonneg 0).trans (hS 0)
  have hc : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hm (n : ℕ) : Measurable fun X => worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X)) := by
    refine (hR n).measurable_comp (φ := fun X b => worst f X (choices (G n) (q n) (s n) (L n) (K n) b))
      fun b => ?_
    exact Measurable.iSup fun C => measurable_histLoss_fixed hc C.1
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ := extra (ext f) g X (level S n (G n)) (G n) (q n) (s n) (L n) (K n)
  have hloss {n : ℕ} {X : Fin n → ℝ} {C : Bins} (hC : PartitionOn (OnGrid (G n)) C) :
      histLoss f X C = lossOf (ext f) X C := by rw [← histLoss_ext,hC.histLoss_cont X hD.cont]
  have t1 : ∀ᶠ n : ℕ in atTop, (0:ℝ) < n ∧ G n ≤ n ∧ 1 ≤ (n:ℝ)^(1/3:ℝ) := by
    filter_upwards [eventually_gt_atTop 0,hG.eventually_le_const zero_lt_one] with n hn hGn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by linarith,?_,Real.one_le_rpow hn' (by norm_num)⟩
    rw [div_le_one (by positivity)] at hGn
    have h2 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (2/3:ℝ) ≤ 1)
    rw [Real.rpow_one] at h2
    exact_mod_cast hGn.trans h2
  have key : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n) ∧
      (∫ X, E n X ∂sampleLaw f n) ≤ K n*(8*level S n (G n)+3*s n*S/n)+
        (2*((q n:ℝ)/G n))^2*(∫ x in windows (G n) (q n) (s n) (L n) (K n), g x^2) ∧
      ∀ X, histLoss f X (B n X) ≤ worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X)) ∧
        worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X)) ≤ histLoss f X (B n X)+E n X := by
    filter_upwards [hl,t1] with n hn ⟨h1,h2,_⟩
    obtain ⟨e1,e2⟩ := extra_mean hn hD hS (by exact_mod_cast h1) h2
    rw [h.law_ext] at e1 e2
    refine ⟨e1,e2,fun X => ⟨worst_ge f X (Finset.mem_insert_self _ _),?_⟩⟩
    have hc0 : 0 < level S n (G n) := Real.sqrt_pos.mpr (by positivity)
    have hbase := fun U => (member_spec (X := X) hn hD (hB n X) hc0 U)
    have hE : 0 ≤ E n X := by
      refine Finset.sum_nonneg fun i hi => add_nonneg ?_ (Finset.sum_nonneg fun j hj => ?_)
      · have a1 : 0 ≤ ends (ext f) X (G n) (i*L n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have a2 : 0 ≤ ends (ext f) X (G n) (i*L n+2*q n*s n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
      · have hq : (0:ℝ) ≤ (q n:ℝ)/G n := by positivity
        have hj0 : (0:ℝ) ≤ (j:ℝ)*(q n/G n) := by positivity
        have b1 := nz_nonneg (f := ext f) (X := X) (l := left (G n) (L n) i+2*j*(q n/G n))
          (r := left (G n) (L n) i+(2*j+2)*(q n/G n)) (by linarith)
        have b2 := nz_nonneg (f := ext f) (X := X) (l := left (G n) (L n) i+2*j*(q n/G n))
          (r := left (G n) (L n) i+(2*j+1)*(q n/G n)) (by linarith)
        have b3 := nz_nonneg (f := ext f) (X := X) (l := left (G n) (L n) i+(2*j+1)*(q n/G n))
          (r := left (G n) (L n) i+(2*j+2)*(q n/G n)) (by linarith)
        have b4 : 0 ≤ ∫ x in (left (G n) (L n) i+2*j*(q n/G n))..
            (left (G n) (L n) i+(2*j+2)*(q n/G n)), g x^2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        unfold fee
        have := mul_nonneg (sq_nonneg (2*((q n:ℝ)/G n))) b4
        linarith
    have : Nonempty {C : Bins // C ∈ choices (G n) (q n) (s n) (L n) (K n) (B n X)} :=
      ⟨⟨_,Finset.mem_insert_self _ _⟩⟩
    refine ciSup_le fun ⟨C,hC⟩ => ?_
    unfold choices at hC
    rw [if_pos hn] at hC
    rcases Finset.mem_insert.mp hC with rfl|hC
    · exact le_add_of_nonneg_right hE
    · obtain ⟨U,-,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨m1,-,m2⟩ := hbase U
      change histLoss f X _ ≤ _
      rw [hloss m1,hloss (hB n X)]
      exact m2
  have hint : ∀ᶠ n in atTop, Integrable
      (fun X => worst f X (choices (G n) (q n) (s n) (L n) (K n) (B n X))) (sampleLaw f n) := by
    filter_upwards [key,hi] with n ⟨k1,_,k3⟩ hin
    refine (hin.add k1).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg ((histLoss_nonneg _ _ _).trans (k3 X).1)]
    exact (k3 X).2
  refine ⟨hm,hint,?_⟩
  -- the bias of the windows vanishes with their length
  have hvol : Tendsto (fun n => volume (windows (G n) (q n) (s n) (L n) (K n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (K n*(√(G n+1)+s n)/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hw] with n hwn
    unfold windows
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp_rw [Real.volume_Ioc]
    have e (i : ℕ) : right (G n) (q n) (s n) (L n) i-left (G n) (L n) i = s n*(2*((q n:ℝ)/G n)) := by
      unfold left right; push_cast; ring
    simp_rw [e]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hwn (Nat.cast_nonneg _)).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  have hbias : Tendsto (fun n => ∫ x in windows (G n) (q n) (s n) (L n) (K n), g x^2) atTop (𝓝 0) := by
    have hgi : Integrable (fun x => g x^2) := by
      have h1 : IntegrableOn (fun x => deriv f x^2) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.sq
      refine (h1.integrable_indicator measurableSet_Ioc).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [g,hx]
    exact hgi.tendsto_setIntegral_nhds_zero hvol
  let A := 8*√(288*(1+S^2))+3*S
  have hup : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*(∫ X, histLoss f X (B n X) ∂sampleLaw f n)+
      (A*(K n*(√(G n+1)+s n)/(n:ℝ)^(1/3:ℝ))+
        ∫ x in windows (G n) (q n) (s n) (L n) (K n), g x^2)) atTop (𝓝 V) := by
    simpa using hV.add ((hs.const_mul A).add hbias)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hV hup ?_ ?_
  · filter_upwards [key,hi,hint] with n ⟨_,_,k3⟩ hin hwn
    exact mul_le_mul_of_nonneg_left (integral_mono hin hwn fun X => (k3 X).1) (by positivity)
  · filter_upwards [key,hi,hint,t1,hw] with n ⟨k1,k2,k3⟩ hin hwn ⟨n0,_,n1⟩ hq
    have h1 := (integral_mono hwn (hin.add k1) fun X => (k3 X).2).trans_eq (integral_add hin k1)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right k2 _))
      (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
    refine h2.trans ?_
    rw [mul_add]
    refine add_le_add_right ?_ _
    set t := (n:ℝ)^(1/3:ℝ)
    have ht : 0 < t := by linarith
    have e1 : (n:ℝ)^(2/3:ℝ) = t^2 := by
      simp only [t]; rw [← Real.rpow_natCast,← Real.rpow_mul n0.le]; norm_num
    have e2 : (n:ℝ) = t^3 := by
      simp only [t]; rw [← Real.rpow_natCast,← Real.rpow_mul n0.le]; norm_num
    have e3 : level S n (G n) = √(288*(1+S^2))*√(G n+1)/t^3 := by
      unfold level
      rw [← e2,show ((G n:ℝ)+1)*(288*(1+S^2)/n^2) = 288*(1+S^2)*(G n+1)/n^2 by ring,
        Real.sqrt_div (by positivity),Real.sqrt_sq n0.le,Real.sqrt_mul (by positivity)]
    have h3 : 0 ≤ ∫ x in windows (G n) (q n) (s n) (L n) (K n), g x^2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h4 : t^2*(2*((q n:ℝ)/G n))^2 ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      rwa [le_div_iff₀ ht,mul_comm] at hq
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    rw [e1,e3,mul_add]
    refine add_le_add ?_ (by rw [← mul_assoc]; linarith)
    have h6 : t^2*(K n*(8*(√(288*(1+S^2))*√(G n+1)/t^3)+3*s n*S/n)) =
        (K n/t)*(8*√(288*(1+S^2))*√(G n+1)+3*S*s n) := by
      rw [e2]; field_simp
    rw [h6]
    have h7 : A*(K n*(√(G n+1)+s n)/t) = (K n/t)*(A*(√(G n+1)+s n)) := by ring
    rw [h7]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have r1 : 0 ≤ √(288*(1+S^2))*(s n:ℝ) := by positivity
    have r2 : 0 ≤ S*√((G n:ℝ)+1) := by positivity
    simp only [A]
    linarith

end OracleCount.ManyFits
