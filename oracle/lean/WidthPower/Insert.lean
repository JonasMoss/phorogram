module
public import WidthPower.Raw
import Mathlib.Tactic

/-! A cut at a point of positive density can be imposed on any near-maximiser for a bounded cost. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B C D : Bins} {a p w Δ m U ε R L y z : ℝ} {f : ℝ → ℝ}

/-- Every admissible bin has height within ε of the average of the density. -/
def Flat (f : ℝ → ℝ) (X : Fin n → ℝ) (w ε : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l → |sampleHeight X l r-(∫ t in l..r, ext f t)/(r-l)| ≤ ε

/-- The density varies by at most ε over distances up to 6w. -/
def Slow (f : ℝ → ℝ) (w ε : ℝ) : Prop := ∀ x y, |x-y| ≤ 6*w → |ext f x-ext f y| ≤ ε

theorem avg_close (hf : H1Density f) {l r c : ℝ} (h : l < r) (hc : ∀ t ∈ Icc l r, |ext f t-c| ≤ ε) :
    |(∫ t in l..r, ext f t)/(r-l)-c| ≤ ε := by
  have h0 := sub_pos.mpr h
  have h1 := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const (μ := volume) (c := c-ε))
    (hf.dens.cont.intervalIntegrable _ _) (fun t ht => by linarith [(abs_le.mp (hc t ht)).1])
  have h2 := intervalIntegral.integral_mono_on h.le (hf.dens.cont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := c+ε)) (fun t ht => by linarith [(abs_le.mp (hc t ht)).2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [neg_le_sub_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ h0]; linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ h0]; linarith

theorem Flat.near (hf : H1Density f) (hX : Flat f X w ε) (hw : 0 < w) {l r x : ℝ} (h0 : 0 ≤ l)
    (h1 : r ≤ 1) (hl : w ≤ r-l) (hx : ∀ t ∈ Icc l r, |ext f t-ext f x| ≤ ε) :
    |sampleHeight X l r-ext f x| ≤ 2*ε := by
  have h2 := hX l r h0 h1 hl
  have h3 := avg_close hf (by linarith) hx
  linarith [abs_sub_le (sampleHeight X l r) ((∫ t in l..r, ext f t)/(r-l)) (ext f x)]

theorem Flat.point (hf : H1Density f) (hX : Flat f X w ε) (hw : 0 < w) (hB : Valid w B)
    (ho : Osc f ε B) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : |histogram X B x-ext f x| ≤ 2*ε := by
  obtain ⟨b,hb,hxb⟩ := hB.1.covers x hx
  rw [hB.1.histogram_eq X hb hxb]
  exact hX.near hf hw (hB.1.proper b hb).1 (hB.1.proper b hb).2.2 (hB.2 b hb)
    fun t ht => ho b hb t ht x (Ico_subset_Icc_self hxb)

theorem Flat.cap (hf : H1Density f) (hX : Flat f X w ε) (hw : 0 < w) (hU : ∀ x, ext f x ≤ U)
    {l r : ℝ} (h0 : 0 ≤ l) (h1 : r ≤ 1) (hl : w ≤ r-l) : sampleHeight X l r ≤ U+ε := by
  have h2 := (abs_le.mp (hX l r h0 h1 hl)).2
  have h3 := intervalIntegral.integral_mono_on (by linarith : l ≤ r)
    (hf.dens.cont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := U))
    (fun t _ => hU t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h3
  have h4 : (∫ t in l..r, ext f t)/(r-l) ≤ U := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Where the density is at least m. -/
def big (f : ℝ → ℝ) (m : ℝ) : Set ℝ := Ico 0 1 ∩ {x | m ≤ ext f x}

theorem big_meas (hf : H1Density f) (m : ℝ) : MeasurableSet (big f m) :=
  measurableSet_Ico.inter (measurableSet_le measurable_const hf.dens.cont.measurable)

/-- What the insertions preserve. -/
structure State (f : ℝ → ℝ) (a p w ε : ℝ) (X : Fin n → ℝ) (Δ : ℝ) (B : Bins) : Prop where
  max : NearMax w Δ (Extreme.Fast.criterion a p X) B
  osc : Osc f ε B

theorem insert_one (hf : H1Density f) (ha : 0 ≤ a) (hp : 0 ≤ p) (hm : 0 < m)
    (hU : ∀ x, ext f x ≤ U) (hmU : m ≤ U) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w Δ ε R L z : ℝ},
      0 < w → 0 ≤ R → w ≤ z → z ≤ 1-w → 0 ≤ Δ → 8*ε ≤ m → Flat f X w ε → Slow f w ε →
      m ≤ ext f z → LocalHeights X w z (ext f z) L → n*w*L^2 ≤ R → State f a p w ε X Δ B →
      ∃ D, State f a p w ε X (Δ+K*(1+R)) D ∧ HasCuts {z} D ∧
        (∀ y, 6*w ≤ |z-y| → HasCuts {y} B → HasCuts {y} D) ∧
        n*(∫ x in big f m, (histogram X D x-histogram X B x)^2) ≤ K*(1+Δ+R) := by
  obtain ⟨K₂,hK₂,hcap⟩ := Penalised.Extreme.Fast.curvature_cap (m := m/2) (U := 2*U)
    (by positivity) (by linarith) a
  obtain ⟨κ,hκ,hsq⟩ := dev_square (a := a) (m := m/2) ha (by positivity) (2*U)
  have hU0 : 0 < U := hm.trans_le hmU
  let P := p*(2*U)^a
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨12*P+6*K₂+2*((12*P+1)/κ+24)+1,by positivity,?_⟩
  intro n X B w Δ ε R L z hw hR hz hz1 hΔ hε hX hsl hfz hl hL hB
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hsl 0 0 (by simp; positivity))
  have hBv := hB.max.valid
  obtain ⟨C,hC,hr,hcard,hfine⟩ := exists_fineAt_five (z := z) hBv hw
  obtain ⟨D,hD,hcut,-,hDC,hDl,hCl⟩ := boundary_repair hw hz hz1 hC hfine
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hh {A : Bins} (hA : Valid w A) {e} (he : e ∈ A) :
      0 ≤ sampleHeight X e.1 e.2 ∧ sampleHeight X e.1 e.2 ≤ 2*U :=
    ⟨height_nonneg hw hA he,(hX.cap hf hw hU (hA.1.proper e he).1 (hA.1.proper e he).2.2
      (hA.2 e he)).trans (by linarith)⟩
  have hfee {A : Bins} (hA : Valid w A) (e) (he : e ∈ A) :
      0 ≤ sampleHeight X e.1 e.2^a*(1-sampleMass X e.1 e.2) ∧
      sampleHeight X e.1 e.2^a*(1-sampleMass X e.1 e.2) ≤ (2*U)^a := by
    obtain ⟨h1,h2⟩ := hh hA he
    obtain ⟨h3,h4⟩ := mass_bounds X e.1 e.2
    have h5 := rpow_le_rpow h1 h2 ha
    have h6 := rpow_nonneg h1 a
    exact ⟨mul_nonneg h6 (by linarith),(mul_le_of_le_one_right h6 (by linarith)).trans h5⟩
  have hU2 : 0 ≤ (2*U)^a := by positivity
  have p1 : p*Extreme.Fast.penalty a X C ≤ p*Extreme.Fast.penalty a X B + 10*P := by
    have h1 := fee_change (B := B) (C := C) (fun e he => (hfee hBv e he).1)
      (fun e he => (hfee hC e he).2)
    have h2 := refine_card hBv.1 hC.1 hr
    have h3 : (C.card:ℝ) ≤ B.card+5 := by exact_mod_cast hcard
    have h4 : ((C \ B).card:ℝ)*(2*U)^a ≤ 10*(2*U)^a := by gcongr; linarith
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h4 _)) hp
    change p*Extreme.Fast.penalty a X C ≤ _ at h5
    refine h5.trans_eq ?_
    unfold P Extreme.Fast.penalty; ring
  have p2 : p*Extreme.Fast.penalty a X D ≤ p*Extreme.Fast.penalty a X C + 2*P := by
    have h1 := fee_change (B := C) (C := D) (fun e he => (hfee hC e he).1)
      (fun e he => (hfee hD e he).2)
    have h3 : ((D \ C).card:ℝ) ≤ 2 := by exact_mod_cast hDC
    have h4 : ((D \ C).card:ℝ)*(2*U)^a ≤ 2*(2*U)^a := by gcongr
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h4 _)) hp
    change p*Extreme.Fast.penalty a X D ≤ _ at h5
    refine h5.trans_eq ?_
    unfold P Extreme.Fast.penalty; ring
  have hv2 : ext f z ∈ Icc (m/2) (2*U) := ⟨by linarith,by linarith [hU z]⟩
  have hrep := raw_repair (a := a) (K := K₂) hw hC hD hCl hDl hl hK₂.le (by
    intro l r h0 h1 h2 h3 h4
    have h5 : |sampleHeight X l r-ext f z| ≤ 2*ε := by
      refine hX.near hf hw h0 h1 h4 fun t ht => hsl _ _ (abs_le.mpr ⟨?_,?_⟩) <;>
        linarith [ht.1,ht.2]
    have h6 := abs_le.mp h5
    have h7 : sampleHeight X l r ∈ Icc (m/2) (2*U) := ⟨by linarith,by linarith [hU z]⟩
    have hm2 : 0 < m/2 := by positivity
    exact ⟨dev_nonneg ha (hm2.le.trans h7.1) (hm2.le.trans hv2.1) (fun h => by linarith),
      Penalised.Extreme.Fast.Bias.upper_curvature ha (hm2.trans_le h7.1) (hm2.trans_le hv2.1)
        fun t ht => hcap t (uIcc_subset_Icc h7 hv2 ht)⟩)
  have hrefine := raw_refine (a := a) (X := X) hBv.1 hC.1 hr
  have hdev (x) (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ dev a (histogram X C x) (histogram X B x) := by
    obtain ⟨e,he,hxe⟩ := hC.1.covers x hx
    obtain ⟨b,hb,heb,hv⟩ := child_values hBv.1 hC.1 hr X he
    rw [(hv x hxe).1,(hv x hxe).2]
    refine dev_nonneg ha (hh hC he).1 (hh hBv hb).1 fun h0 => ?_
    have hm' := hr.sum_sampleMass hBv.1 hC.1 hb X
    rw [← height_mass X (hBv.1.proper b hb).2.1,h0,mul_zero] at hm'
    have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => (mass_bounds X e.1 e.2).1).mp hm' e heb
    simp [sampleHeight,this]
  have hI0 : 0 ≤ ∫ x in Ico (0:ℝ) 1, dev a (histogram X C x) (histogram X B x) :=
    setIntegral_nonneg measurableSet_Ico hdev
  have hIle : n*(∫ x in Ico (0:ℝ) 1, dev a (histogram X C x) (histogram X B x)) ≤ Δ+10*P := by
    have h1 := hB.max.bound C hC
    rw [criterion_raw,criterion_raw] at h1
    rw [← hrefine]; linarith
  have hrw : n*(6*w*(K₂*L^2)) ≤ 6*K₂*R := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 6*K₂)
    linarith
  have hOD : Osc f ε D := by
    intro e he x hx y hy
    by_cases hec : e ∈ C
    · exact (hB.osc.mono hr) e hec x hx y hy
    · obtain ⟨h1,h2⟩ := hDl e he hec
      exact hsl _ _ (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  refine ⟨D,⟨⟨hD,fun A hA => ?_⟩,hOD⟩,?_,?_,?_⟩
  · have h1 := hB.max.bound A hA
    have h2 := mul_le_mul_of_nonneg_left hrep.1 hn
    have h3 := mul_nonneg hn hI0
    rw [← hrefine] at h3
    rw [criterion_raw] at h1 ⊢
    rw [criterion_raw] at h1 ⊢
    have h4 : 0 ≤ 2*((12*P+1)/κ+24)+1+(12*P+2*((12*P+1)/κ+24)+1)*R + 6*K₂ := by positivity
    linarith
  · intro y hy e he
    rw [Finset.mem_singleton.mp hy]
    exact hcut e he
  · intro y hy hBy t ht e he
    rw [Finset.mem_singleton.mp ht]
    by_cases hec : e ∈ C
    · obtain ⟨b,hb,h1,h2⟩ := hr e hec
      rcases hBy y (by simp) b hb with h|h
      · exact .inl (h2.trans h)
      · exact .inr (h.trans h1)
    · obtain ⟨h1,h2⟩ := hDl e he hec
      rcases le_abs.mp hy with h|h
      · right; linarith
      · left; linarith
  · have hS := big_meas hf m
    have hSs : big f m ⊆ Ico 0 1 := inter_subset_left
    have i0 (F : ℝ → ℝ → ℝ) := pair_int hBv.1 hC.1 hr X F
    have h1 : κ*(∫ x in big f m, (histogram X C x-histogram X B x)^2) ≤
        ∫ x in Ico (0:ℝ) 1, dev a (histogram X C x) (histogram X B x) := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on ((i0 fun u g => κ*(u-g)^2).mono_set hSs)
        ((i0 fun u g => dev a u g).mono_set hSs) hS fun x hx => ?_).trans
        (setIntegral_mono_set (i0 fun u g => dev a u g) ?_ (Eventually.of_forall hSs))
      · have hb := abs_le.mp (hX.point hf hw hBv hB.osc hx.1)
        obtain ⟨e,he,hxe⟩ := hC.1.covers x hx.1
        have hc := hh hC he
        rw [← hC.1.histogram_eq X he hxe] at hc
        have hxm : m ≤ ext f x := hx.2
        exact hsq _ hc _ ⟨by linarith,by linarith [hU x]⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using hdev x hx
    have i1 : IntegrableOn (fun x => (histogram X C x-histogram X B x)^2) (big f m) :=
      (i0 fun u g => (u-g)^2).mono_set hSs
    have i2' : IntegrableOn (fun x => (histogram X D x-histogram X C x)^2) (Ico 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp (boundary_dist_int hD.1 hC.1 X)
    have i3 : IntegrableOn (fun x => (histogram X D x-histogram X B x)^2) (big f m) :=
      ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
        (boundary_dist_int hD.1 hBv.1 X)).mono_set hSs
    have h2 := (setIntegral_mono_set i2' (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall hSs)).trans hrep.2
    have h3 := setIntegral_mono_on i3 (((i2'.mono_set hSs).const_mul 2).add (i1.const_mul 2)) hS
      (fun x _ => by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg ((histogram X D x-histogram X C x)-(histogram X C x-histogram X B x))])
    rw [integral_add' ((i2'.mono_set hSs).const_mul 2) (i1.const_mul 2),integral_const_mul,
      integral_const_mul] at h3
    have h4 : n*(∫ x in big f m, (histogram X C x-histogram X B x)^2) ≤ (Δ+10*P)/κ := by
      rw [le_div_iff₀ hκ]
      have := mul_le_mul_of_nonneg_left h1 hn
      linarith
    have h5 : n*(6*w*(4*L^2)) ≤ 24*R := by linarith
    have h6 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      h2 zero_le_two) _)) hn
    have h7 : (Δ+10*P)/κ ≤ (12*P+1)/κ*(1+Δ) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith [mul_nonneg hP hΔ]
    have h9 : 0 ≤ (12*P+6*K₂+1)*(1+Δ+R)+2*((12*P+1)/κ)*R+48*(1+Δ) := by positivity
    linarith

end OracleCount.WidthPower
