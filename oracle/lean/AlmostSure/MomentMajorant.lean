module

public import AlmostSure.MomentWeights
public import SharpCount.BorelScale

/-! # All moments of the local majorant

`thin_majorant_moments` is `thin_majorant` with bounds for all moments of the majorant V, with the
same V for all of them. The bounds are uniform in the density, in n and in the sets Z and W.
`thin_majorant_tail` is the bound on the tail of V. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open H1Counts (phi share)
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {Z W : Set ℝ} {T A : ℝ} {d J : ℕ}

open Classical in
/-- The count for one sample. The constants K bound the up-crossings in the cells where the curve
has small energy, and in the cells of the last level. -/
theorem tree_count (hD : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hA : 0 < A) (hA1 : A ≤ 1)
    (hW : MeasurableSet W) (hnear : SharpCount.Near f T Z W) (hdT : width d ≤ 1/T) (hreg : Reg f X)
    {K : ℕ → ℕ → ℝ} (k0 : ∀ j k, 0 ≤ K j k) (hB : FreePartition B)
    (hX : ∀ j k, j ≤ J → k < 2^(d+j) →
      (j = J ∨ HasEnergyOn (timeCurve f X B T) (left (d+j) k) (right (d+j) k) 1) →
      upsTime f X B (Ioc (left (d+j) k) (left (d+j) k + width (d+j))) ≤ T/√((2:ℝ)^j) * K j k) :
    (ups X B Z:ℝ) ≤ treeSum f W T A d J K +
      24*A*T*((n:ℝ)*∫ x in Ioc 0 1 ∩ W, (histogram X B x - f x)^2) := by
  let c (p : ℕ) := T/√((2:ℝ)^p)
  have hc0 (p : ℕ) : 0 < c p := by unfold c; positivity
  have hcs (p : ℕ) : c (p+1) ≤ c p := by
    unfold c
    refine div_le_div_of_nonneg_left hT.le (by positivity) (Real.sqrt_le_sqrt ?_)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
  let S (p q i : ℕ) := 1/A^3*share f d p q (K (p+1) i)
  have hS0 (p q i) : 0 ≤ S p q i := mul_nonneg (by positivity) (share_nonneg (k0 _ _))
  let s := upSet f X B Z
  have hrange (x) (hx : x ∈ s) : x ∈ Ioc (0:ℝ) 1 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Ioo_subset_Ioc_self (hreg.tmem i)
  let h (x : ℝ) := (histogram X B x - f x)^2
  have hhi : IntegrableOn h (Ioc 0 1) := (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl).1
  have hh0 (x) : 0 ≤ h x := sq_nonneg _
  let b (e k : ℕ) := (n:ℝ)*cellInt f h e k
  have hb0 (e k) : 0 ≤ b e k := mul_nonneg (Nat.cast_nonneg n) (cellInt_nonneg hD.cont hh0 e k)
  obtain ⟨pass, hdef⟩ : ∃ pass : ℕ → ℕ → Prop, ∀ e k, pass e k ↔
    0 < cellMin f e k ∧ b e k ≤ cellMin f e k := ⟨_, fun _ _ => Iff.rfl⟩
  have hpass {e k : ℕ} (hk : k < 2^e) (h : pass e k) :
      HasEnergyOn (timeCurve f X B T) (left e k) (right e k) 1 :=
    hD.cell_energy hB hT hn hk ((hdef _ _).mp h).1 ((hdef _ _).mp h).2
  have hcount := stop_count pass d J hrange
  rw [← upSet_card (B := B) (Z := Z) hreg]
  refine hcount.trans ?_
  have t1 : ∑ k ∈ Finset.range (2^d),
      (if J = 0 ∨ pass d k then ((inWindow s (left d k) (width d)).card:ℝ) else 0) ≤
      ∑ k ∈ Finset.range (2^d), if Rel f W d k then T*K 0 k else 0 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    by_cases hrel : Rel f W d k
    · rw [ite_eq_left hrel]
      split_ifs with h1
      · have := hX 0 k (Nat.zero_le _) hk (h1.imp Eq.symm (hpass hk))
        refine ((upSet_window _ _ _).trans this).trans_eq ?_
        simp
      · exact mul_nonneg hT.le (k0 0 k)
    · rw [ite_eq_right hrel, upSet_empty hnear hreg hdT le_rfl hrel (ioc_width d k).le]
      simp
  let φb (p q : ℕ) := if Rel f W (d+p) q then phi (level' f d p q)*cellInt f h (d+p) q else 0
  have child (p q i : ℕ) (hp : p < J) (hi : i < 2^(d+p+1)) (hiq : i/2 = q) :
      (if ¬ pass (d+p) q ∧ (p+1 = J ∨ pass (d+p+1) i) then
        ((inWindow s (left (d+p+1) i) (width (d+p+1))).card:ℝ) else 0) ≤
        (if Rel f W (d+p) q then c p*S p q i else 0) + A*T*(n*φb p q) := by
    have hsub : Ioc (left (d+p+1) i) (left (d+p+1) i + width (d+p+1)) ⊆
        Ioc (left (d+p) q) (right (d+p) q) := by
      rw [ioc_width, ← hiq]
      exact Ioc_subset_Ioc (parent_left (d+p) i) (parent_right _ _)
    unfold φb
    by_cases hrel : Rel f W (d+p) q
    · rw [ite_eq_left hrel, ite_eq_left hrel]
      split_ifs with h1
      · have h2 := (upSet_window Z _ _).trans (hX (p+1) i hp hi (h1.2.imp id (hpass hi)))
        have h3 := mul_le_mul_of_nonneg_right (hcs p) (k0 (p+1) i)
        refine (h2.trans h3).trans ((share_small hT hA hA1 (k0 _ _) (hb0 (d+p) q)
          (hD.cellMin_nonneg _ _) (fun h4 => h1.1 ((hdef _ _).mpr h4))).trans_eq ?_)
        unfold b S c; ring
      · have h2 : 0 ≤ level' f d p q := mul_nonneg (hD.cellMin_nonneg _ _) (Real.sqrt_nonneg _)
        have h3 := phi_nonneg h2
        have h4 := hS0 p q i
        have := hc0 p
        have := cellInt_nonneg hD.cont hh0 (d+p) q
        positivity
    · rw [ite_eq_right hrel, ite_eq_right hrel, upSet_empty hnear hreg hdT
        (Nat.le_add_right d p) hrel hsub]
      simp
  have t2 := Finset.sum_le_sum (s := Finset.range J) fun p hp =>
    Finset.sum_le_sum (s := Finset.range (2^(d+p))) fun q hq => by
      have hp := Finset.mem_range.mp hp
      have hq := Finset.mem_range.mp hq
      exact add_le_add (child p q (2*q) hp (by rw [pow_succ]; omega) (by omega))
        (child p q (2*q+1) hp (by rw [pow_succ]; omega) (by omega))
  refine (add_le_add t1 t2).trans ?_
  have e3 : ∀ p q, ((if Rel f W (d+p) q then c p*S p q (2*q) else 0) + A*T*(n*φb p q)) +
      ((if Rel f W (d+p) q then c p*S p q (2*q+1) else 0) + A*T*(n*φb p q)) =
      (if Rel f W (d+p) q then c p*(S p q (2*q) + S p q (2*q+1)) else 0) +
        2*A*T*n*φb p q := fun p q => by split_ifs <;> ring
  simp_rw [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left (rel_tree hD hW hhi hh0 d J)
    (by positivity : 0 ≤ 2*A*T*n)
  have h6 : (∫ x in Ioc 0 1 ∩ Pos f W, h x) ≤ ∫ x in Ioc 0 1 ∩ W, h x :=
    setIntegral_mono_set (hhi.mono_set inter_subset_left) (ae_of_all _ hh0)
      (ae_of_all _ fun x hx => ⟨hx.1, hx.2.1⟩)
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 24*A*T*n)
  unfold treeSum
  change _ + (_ + 2*A*T*n*∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φb p q) ≤
    _ + _ + 24*A*T*(n*∫ x in Ioc 0 1 ∩ W, h x)
  linarith

/-- **All moments of the local majorant.** One V for all exponents r, and the constant C r depends
on r only. -/
theorem thin_majorant_moments : ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
    ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ Z W : Set ℝ, MeasurableSet W → SharpCount.Near f T Z W →
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
      (∀ r : ℕ, Integrable (fun X => V X ^ r) (iidLaw (densLaw f) n) ∧
        (∫ X, V X ^ r ∂iidLaw (densLaw f) n) ≤
          (C r/A^3*(T^2*((∫ x in Ioc 0 1 ∩ W, f x) + volume.real (Ioc 0 1 ∩ Pos f W)) +
            T*√T*√(√T)*((∫ x in (0:ℝ)..1, |g x|) + 1)))^r) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (ups X B Z:ℝ) ≤ V X +
          24*A*T*((n:ℝ)*∫ x in Ioc 0 1 ∩ W, (histogram X B x - f x)^2) := by
  obtain ⟨M₀, hM₀, hch⟩ := cell_charge
  let M (r : ℕ) := 1 + M₀ r + M₀ (4*r)
  have hM (r) : 1 ≤ M r := by have := hM₀ r; have := hM₀ (4*r); unfold M; linarith
  refine ⟨fun r => 96*M r, fun r => by linarith [hM r], ?_⟩
  intro f g hD n T hT2 hn A hA hA1 Z W hW hnear
  have := hD.prob
  have hT : 0 < T := by linarith
  obtain ⟨d, J, hd, hlast, hlev⟩ := upper_scales hT2 hn
  have hdT : width d ≤ 1/T := by
    have h1 := (hlev 0 (Nat.zero_le _)).2.2
    rw [pow_zero, Real.sqrt_one, div_one, Real.sqrt_le_iff, add_zero, hn] at h1
    rw [le_div_iff₀ hT]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T^2)
    linarith [h1.2]
  have hdJ : (2:ℝ)^(d+J) ≤ T^3 := by
    have h1 := (hlev J le_rfl).2.1
    have h2 := width_mul (d+J)
    push_cast at h2
    have h3 : (0:ℝ) < 2^(d+J) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h3.le
    rw [mul_one] at this
    calc _ ≤ _ := this
      _ = (n:ℝ)*((2:ℝ)^(d+J)*width (d+J)) := by ring
      _ = T^3 := by rw [h2, mul_one, hn]
  let μ := iidLaw (densLaw f) n
  have hr (e k : ℕ) : left e k + width e = right e k := by
    rw [← right_sub_left e k, add_sub_cancel]
  have hK (j k : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧ Measurable K ∧
      (∀ r, Integrable (fun X => K X ^ r) μ ∧ (∫ X, K X ^ r ∂μ) ≤ 1 + M₀ r) ∧
      ∀ᵐ X ∂μ, j ≤ J → k < 2^(d+j) → ∀ B, FreePartition B →
        (j = J ∨ HasEnergyOn (timeCurve f X B T) (left (d+j) k) (right (d+j) k) 1) →
        upsTime f X B (Ioc (left (d+j) k) (left (d+j) k + width (d+j))) ≤ T/√((2:ℝ)^j)*K X := by
    by_cases h : j ≤ J ∧ k < 2^(d+j)
    · obtain ⟨h1, h2, h3⟩ := hlev j h.1
      obtain ⟨K, km, k2, k3, k4⟩ := hch f g hD n T hT hn (left (d+j) k) (width (d+j))
        (left_nonneg _ _) (width_pos _) (by rw [hr]; exact right_le h.2) h1 h2
      have k0 (X) : 0 ≤ K X := zero_le_two.trans (k2 X)
      refine ⟨K, k0, km, fun r => ⟨(k3 r).1, by linarith [(k3 r).2]⟩, ?_⟩
      filter_upwards [k4] with X hX _ _ B hB hstop
      refine (hX B hB ?_).1.trans (mul_le_mul_of_nonneg_right h3 (k0 X))
      rcases hstop with hj | hj
      · left; rw [hj]; exact hlast
      · right; rw [hr]; exact hj
    · refine ⟨fun _ => 0, fun _ => le_rfl, measurable_const, fun r => ⟨integrable_const _, ?_⟩,
        Eventually.of_forall fun X h1 h2 => (h ⟨h1, h2⟩).elim⟩
      have h1 : (0:ℝ)^r ≤ 1 := pow_le_one₀ le_rfl zero_le_one
      have := hM₀ r
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  choose K k0 km k1 kC using hK
  let V (X : Fin n → ℝ) := treeSum f W T A d J fun j k => K j k X
  have hV0 (X) : 0 ≤ V X := treeSum_nonneg hT hA fun j k => k0 j k X
  refine ⟨V, hV0, fun r => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · have hm : Mom μ r (M r) (treeSum f W T A d J fun _ _ => 1) V := by
        refine tree_moment hr1 (by linarith [hM r]) hT hA (fun j k => ?_) fun j k => ?_
        · refine Mom.of_pow hr1 (k0 j k) (km j k).aestronglyMeasurable (k1 j k r).1 (hM r) ?_
          have := hM₀ (4*r)
          exact (k1 j k r).2.trans (by unfold M; linarith)
        · refine Mom.of_pow hr1 (fun X => pow_nonneg (k0 j k X) 4)
            ((km j k).pow_const 4).aestronglyMeasurable ?_ (hM r) ?_
          · simpa only [← pow_mul] using (k1 j k (4*r)).1
          · have := hM₀ r
            simp only [← pow_mul]
            exact (k1 j k (4*r)).2.trans (by unfold M; linarith)
      obtain ⟨h1, h2⟩ := hm.pow hr1 (by linarith [hM r]) hV0
      refine ⟨h1, h2.trans (pow_le_pow_left₀ (mul_nonneg (by linarith [hM r]) hm.1) ?_ r)⟩
      refine (mul_le_mul_of_nonneg_left (tree_weights hD hT hA hA1 hW hd hdJ)
        (by linarith [hM r])).trans_eq (by ring)
  · have kC' : ∀ᵐ X ∂μ, ∀ j k, j ≤ J → k < 2^(d+j) → ∀ B, FreePartition B →
        (j = J ∨ HasEnergyOn (timeCurve f X B T) (left (d+j) k) (right (d+j) k) 1) →
        upsTime f X B (Ioc (left (d+j) k) (left (d+j) k + width (d+j))) ≤
          T/√((2:ℝ)^j) * K j k X :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => kC j k
    filter_upwards [kC', hD.reg n] with X hX hreg B hB
    exact tree_count hD hT hn hA hA1 hW hnear hdT hreg (fun j k => k0 j k X) hB
      fun j k hj hk => hX j k hj hk B hB

/-- **The tail of the local majorant.** For all exponents r and all s > 0, V exceeds s times the
bracket with probability at most (C r/(s A³))^r. -/
theorem thin_majorant_tail : ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
    ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ Z W : Set ℝ, MeasurableSet W → SharpCount.Near f T Z W →
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
      (∀ (r : ℕ) (s Q : ℝ), 0 < s → 0 < Q →
        T^2*((∫ x in Ioc 0 1 ∩ W, f x) + volume.real (Ioc 0 1 ∩ Pos f W)) +
          T*√T*√(√T)*((∫ x in (0:ℝ)..1, |g x|) + 1) ≤ Q →
        (iidLaw (densLaw f) n).real {X | s*Q ≤ V X} ≤ (C r/(A^3*s))^r) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (ups X B Z:ℝ) ≤ V X +
          24*A*T*((n:ℝ)*∫ x in Ioc 0 1 ∩ W, (histogram X B x - f x)^2) := by
  obtain ⟨C, hC, h⟩ := thin_majorant_moments
  refine ⟨C, hC, fun f g hD n T hT hn A hA hA1 Z W hW hnear => ?_⟩
  obtain ⟨V, h0, hm, hb⟩ := h f g hD n T hT hn A hA hA1 Z W hW hnear
  have := hD.prob
  have hT0 : 0 < T := by linarith
  refine ⟨V, h0, fun r s Q hs hQ hle => ?_, hb⟩
  obtain ⟨hi, he⟩ := hm r
  have hq : 0 ≤ T^2*((∫ x in Ioc 0 1 ∩ W, f x) + volume.real (Ioc 0 1 ∩ Pos f W)) +
      T*√T*√(√T)*((∫ x in (0:ℝ)..1, |g x|) + 1) := by
    have h1 : 0 ≤ ∫ x in Ioc 0 1 ∩ W, f x :=
      setIntegral_nonneg (measurableSet_Ioc.inter hW) fun x _ => hD.nonneg x
    have h2 : 0 ≤ ∫ x in (0:ℝ)..1, |g x| :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
    have h3 : 0 ≤ volume.real (Ioc 0 1 ∩ Pos f W) := measureReal_nonneg
    positivity
  have hc : 0 ≤ C r/A^3 := div_nonneg (hC r).le (by positivity)
  have he' : (∫ X, V X ^ r ∂iidLaw (densLaw f) n) ≤ (C r/A^3)^r*Q^r := by
    refine he.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc hq) (mul_le_mul_of_nonneg_left hle hc) r
  have h1 := markov_scale (Eventually.of_forall fun X => pow_nonneg (h0 X) r) hi he'
    (by positivity) (by positivity : 0 < s^r)
  have h2 : {X | s*Q ≤ V X} ⊆ {X | s^r*Q^r ≤ V X^r} := fun X hX => by
    change s^r*Q^r ≤ V X^r
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hX r
  refine (measureReal_mono h2 (measure_ne_top _ _)).trans (h1.trans_eq ?_)
  rw [← div_pow, div_div]

end OracleCount.AlmostSure
