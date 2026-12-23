module

public import SharpCount.Deficit
public import SharpCount.PerturbedBlock

/-! # The time windows of a few bins

Let p be an interval on which f' is close to a slope a, outside a small set D. Consider the parts in
p of some bins of a partition. Short parts have few windows, since there are few bins. A long part
that is not in D has a large loss. So the parts outside D meet few windows of length one in time. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B S : Bins} {D : Set ℝ} {a c F T ϱ : ℝ}
  {p b : ℝ × ℝ}

/-- Windows of length one cover an interval of times. -/
theorem time_windows (hD : Dens f g) (hF : ∀ x, f x ≤ F) (hT : 0 < T) {u v : ℝ} (huv : u ≤ v) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ F*((v-u)*T) + 1 ∧
      ∀ x ∈ Icc u v, ∃ s ∈ P, T*prim f x ∈ Icc s (s+1) := by
  classical
  let m := ⌊T*(prim f v - prim f u)⌋₊
  have h1 : prim f v - prim f u ≤ F*(v-u) := by
    rw [prim_sub hD.cont]
    have h2 := intervalIntegral.integral_mono_on (μ := volume) huv (hD.cont.intervalIntegrable u v)
      (intervalIntegrable_const (c := F)) fun x _ => hF x
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
  have h0 : 0 ≤ prim f v - prim f u := sub_nonneg.mpr (hD.mono huv)
  refine ⟨(Finset.range (m+1)).image fun j : ℕ => T*prim f u + j, ?_, fun x hx => ?_⟩
  · have h2 : (((Finset.range (m+1)).image fun j : ℕ => T*prim f u + j).card:ℝ) ≤ m+1 := by
      exact_mod_cast Finset.card_image_le.trans (by simp)
    have h3 : (m:ℝ) ≤ T*(prim f v - prim f u) := Nat.floor_le (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 hT.le
    linarith
  · have h2 : 0 ≤ T*(prim f x - prim f u) := mul_nonneg hT.le (sub_nonneg.mpr (hD.mono hx.1))
    have h3 : T*(prim f x - prim f u) ≤ T*(prim f v - prim f u) :=
      mul_le_mul_of_nonneg_left (by linarith [hD.mono hx.2]) hT.le
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_le_floor h3))), ?_⟩
    have h4 := Nat.floor_le h2
    have h5 := (Nat.lt_floor_add_one (T*(prim f x - prim f u))).le
    constructor <;> linarith

/-- The windows of one bin. The loss on the part pays for the windows of a long part. -/
theorem bin_windows (hD : Dens f g) (hF : ∀ x, f x ≤ F) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hB : FreePartition B) (hb : b ∈ B) (hc : 0 < c) (ha : c ≤ |a|) (hϱ : 1 ≤ ϱ)
    (hslope : ∀ u v, p.1 ≤ u → v ≤ p.2 → ϱ/T ≤ v-u → ¬ Icc u v ⊆ D →
      (∫ x in u..v, |g x - a|) ≤ c/8*(v-u)) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ (F*ϱ+1) + 40*(F+1)/(c^2*ϱ^2)*
        (n*∫ x in Ico b.1 b.2 ∩ Ico p.1 p.2, (histogram X B x - f x)^2) ∧
      ∀ x ∈ Icc p.1 p.2, x ∈ Ico b.1 b.2 → x ∈ D ∨ ∃ s ∈ P, T*prim f x ∈ Icc s (s+1) := by
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0)
  let u := max b.1 p.1
  let v := min b.2 p.2
  let I := ∫ x in Ico b.1 b.2 ∩ Ico p.1 p.2, (histogram X B x - f x)^2
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hmem {x : ℝ} (hx : x ∈ Icc p.1 p.2) (hx' : x ∈ Ico b.1 b.2) : x ∈ Icc u v :=
    ⟨max_le hx'.1 hx.1, le_min hx'.2.le hx.2⟩
  have hc0 : 0 ≤ 40*(F+1)/(c^2*ϱ^2)*(n*I) := by positivity
  by_cases h1 : Icc u v ⊆ D
  · exact ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
      fun x hx hx' => .inl (h1 (hmem hx hx'))⟩
  have huv : u ≤ v := by
    by_contra h2
    exact h1 (by rw [Icc_eq_empty h2]; exact empty_subset _)
  obtain ⟨P, hP, hP'⟩ := time_windows hD hF hT huv
  refine ⟨P, hP.trans ?_, fun x hx hx' => .inr (hP' x (hmem hx hx'))⟩
  have hw : 0 ≤ v-u := sub_nonneg.mpr huv
  by_cases hlen : ϱ/T ≤ v-u
  · -- a long part
    have hlen' : ϱ ≤ (v-u)*T := (div_le_iff₀ hT).mp hlen
    have h3 := flat_cost hD (c := sampleHeight X b.1 b.2) huv
      ((hslope u v (le_max_right _ _) (min_le_right _ _) hlen h1).trans (by gcongr))
    have h4 : (∫ x in u..v, (sampleHeight X b.1 b.2 - f x)^2) = I := by
      simp only [I]
      rw [Ico_inter_Ico, intervalIntegral.integral_of_le huv, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [hB.histogram_eq X hb
        ⟨(le_max_left _ _).trans hx.1, hx.2.trans_le (min_le_left _ _)⟩]
    rw [h4] at h3
    have h5 : c^2 ≤ a^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hc.le ha 2
    have h6 : c^2*(v-u)^3/40 ≤ I := le_trans (by gcongr) h3
    set y := (v-u)*T
    have hy1 : 1 ≤ y := hϱ.trans hlen'
    have h7 : c^2*y^3 ≤ 40*(n*I) := by
      have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 40*T^3)
      calc _ = 40*T^3*(c^2*(v-u)^3/40) := by simp only [y]; ring
        _ ≤ _ := this
        _ = _ := by rw [hn]; ring
    have h8 : (F+1)*y ≤ 40*(F+1)/(c^2*ϱ^2)*(n*I) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h9 : ϱ^2 ≤ y^2 := pow_le_pow_left₀ (by linarith) hlen' 2
      calc _ = (F+1)*(c^2*(ϱ^2*y)) := by ring
        _ ≤ (F+1)*(c^2*(y^2*y)) := by gcongr
        _ = (F+1)*(c^2*y^3) := by ring
        _ ≤ (F+1)*(40*(n*I)) := by gcongr
        _ = _ := by ring
    have h9 : 0 ≤ F*ϱ := by positivity
    linarith
  · have hlen' : (v-u)*T ≤ ϱ := ((lt_div_iff₀ hT).mp (not_le.mp hlen)).le
    have := mul_le_mul_of_nonneg_left hlen' hF0
    linarith

/-- **The windows of a few bins** in one interval p. -/
theorem piece_windows (hD : Dens f g) (hF : ∀ x, f x ≤ F) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hB : FreePartition B) (hS : S ⊆ B) (hc : 0 < c) (ha : c ≤ |a|) (hϱ : 1 ≤ ϱ)
    (h0 : 0 ≤ p.1) (h01 : p.1 ≤ p.2) (h1 : p.2 ≤ 1)
    (hslope : ∀ u v, p.1 ≤ u → v ≤ p.2 → ϱ/T ≤ v-u → ¬ Icc u v ⊆ D →
      (∫ x in u..v, |g x - a|) ≤ c/8*(v-u)) :
    ∃ P : Finset ℝ, (P.card:ℝ) ≤ S.card*(F*ϱ+1) + 40*(F+1)/(c^2*ϱ^2)*
        (n*∫ x in p.1..p.2, (histogram X B x - f x)^2) ∧
      ∀ x ∈ Icc p.1 p.2, (∃ b ∈ S, x ∈ Ico b.1 b.2) →
        x ∈ D ∨ ∃ s ∈ P, T*prim f x ∈ Icc s (s+1) := by
  classical
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0)
  choose! P hP hP' using fun b (hb : b ∈ S) =>
    bin_windows (X := X) hD hF hT hn hB (hS hb) hc ha hϱ hslope
  refine ⟨S.biUnion P, ?_, ?_⟩
  · have h2 : ((S.biUnion P).card:ℝ) ≤ ∑ b ∈ S, ((P b).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine (h2.trans (Finset.sum_le_sum hP)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hi : IntegrableOn (fun x => (histogram X B x - f x)^2) (Ico p.1 p.2) := by
      have := (hist_err_int hD.cont X hB h0 h01 h1).1
      rwa [← integrableOn_Icc_iff_integrableOn_Ioc (by simp),
        integrableOn_Icc_iff_integrableOn_Ico (by simp)] at this
    have h3 : (∑ b ∈ S, ∫ x in Ico b.1 b.2 ∩ Ico p.1 p.2, (histogram X B x - f x)^2) ≤
        ∫ x in p.1..p.2, (histogram X B x - f x)^2 := by
      rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ico.inter measurableSet_Ico)
        (fun b hb b' hb' hne => (hB.disjoint (hS hb) (hS hb') hne).mono inter_subset_left
          inter_subset_left) fun b _ => hi.mono_set inter_subset_right,
        intervalIntegral.integral_of_le h01, ← integral_Ico_eq_integral_Ioc]
      exact setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun _ hx => (iUnion₂_subset fun b _ => inter_subset_right) hx)
    gcongr
  · rintro x hx ⟨b, hb, hxb⟩
    rcases hP' b hb x hx hxb with h | ⟨s, hs, h⟩
    · exact .inl h
    · exact .inr ⟨s, Finset.mem_biUnion.mpr ⟨b, hb, hs⟩, h⟩

end OracleCount.AlmostSure
