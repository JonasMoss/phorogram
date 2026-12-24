module

public import CountGap.Fixed
public import CountGap.Short
import Mathlib.Tactic

/-! # The counting bound on a mesh

A family with at most A^N partitions with N inner knots, fixed before the path is seen, stays
κ/A² per unit length above the optimum. -/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh

/-- The knots of a partition in increasing order. -/
theorem exists_knots {m : ℕ} (hm : 0 < m) {T : Finset ℕ} (hT : T ⊆ Ioo 0 m) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ κ 0 = 0 ∧ κ (T.card+1) = m ∧ ∀ G : ℕ → ℕ → ℕ → ℝ,
      tot G (insert 0 (insert m T)) 0 m = ∑ l ∈ range (T.card+1), stepOf G (κ l) (κ (l+1)) := by
  set s := insert 0 (insert m T) with hs
  have h1 : m ∉ T := fun h => (mem_Ioo.mp (hT h)).2.false
  have h0 : 0 ∉ insert m T := fun h => by
    rcases mem_insert.mp h with h | h
    · omega
    · exact (mem_Ioo.mp (hT h)).1.false
  have hc : s.card = T.card+2 := by rw [hs, card_insert_of_notMem h0, card_insert_of_notMem h1]
  have hle (x : ℕ) (hx : x ∈ s) : x ≤ m := by
    rcases mem_insert.mp hx with rfl | hx
    · omega
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact (mem_Ioo.mp (hT hx)).2.le
  let e := s.orderEmbOfFin hc
  have he (i) : e i ∈ s := s.orderEmbOfFin_mem hc i
  let κ (i : ℕ) : ℕ := if h : i < T.card+2 then e ⟨i,h⟩ else m+i
  have hκ : StrictMono κ := by
    intro i j hij
    by_cases hj : j < T.card+2
    · simp only [κ, dite_eq_left hj, dite_eq_left (hij.trans hj)]
      exact e.strictMono hij
    · by_cases hi : i < T.card+2
      · simp only [κ, dite_eq_left hi, dite_eq_right hj]
        have := hle _ (he ⟨i,hi⟩)
        omega
      · simp only [κ, dite_eq_right hi, dite_eq_right hj]
        omega
  have hmem (i : ℕ) (hi : i < T.card+2) : κ i ∈ s := by simp only [κ, dite_eq_left hi]; exact he _
  have hsur (x : ℕ) (hx : x ∈ s) : ∃ i < T.card+2, κ i = x := by
    have : x ∈ Set.range e := by rw [s.range_orderEmbOfFin hc]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, i.isLt, by simp only [κ, dite_eq_left i.isLt]⟩
  have k0 : κ 0 = 0 := by
    obtain ⟨i, hi, h⟩ := hsur 0 (mem_insert_self _ _)
    have := hκ.monotone (Nat.zero_le i)
    omega
  have km : κ (T.card+1) = m := by
    obtain ⟨i, hi, h⟩ := hsur m (mem_insert_of_mem (mem_insert_self _ _))
    have h2 := hκ.monotone (show i ≤ T.card+1 by omega)
    have := hle _ (hmem (T.card+1) (by omega))
    omega
  refine ⟨κ, hκ, k0, km, fun G => ?_⟩
  have h (j : ℕ) (hj : j ≤ T.card+1) :
      tot G s 0 (κ j) = ∑ l ∈ range j, stepOf G (κ l) (κ (l+1)) := by
    induction j with
    | zero => rw [k0, tot_self]; simp
    | succ j ih =>
      rw [tot_add G s (Nat.zero_le (κ j)) (hκ (Nat.lt_succ_self j)).le, ih (by omega),
        sum_range_succ, tot_bin (hmem j (by omega)) (hmem (j+1) (by omega)) fun k hk hjk => ?_]
      obtain ⟨i, -, rfl⟩ := hsur k hk
      exact hκ.monotone (hκ.lt_iff_lt.mp hjk)
  rw [← h _ le_rfl, km]

/-- The sum over the family of the exponential moments. -/
private theorem sum_exp_le {A : ℝ} (hA : 1 ≤ A) {m : ℕ} (𝒯 : Finset (Finset ℕ))
    (hT : ∀ T ∈ 𝒯, T ⊆ Ioo 0 m)
    (hc : ∀ N : ℕ, ((𝒯.filter fun T => T.card = N).card : ℝ) ≤ A^N) :
    ∑ T ∈ 𝒯, (Real.exp (-1) / A)^T.card ≤ 2 := by
  have hA' : 0 < A := by linarith
  have h1 (T) (h : T ∈ 𝒯) : T.card ∈ range (m+1) := mem_range.mpr (by
    have := card_le_card (hT T h)
    rw [Nat.card_Ioo] at this
    omega)
  rw [← sum_fiberwise_of_maps_to h1]
  have he : Real.exp (-1) ≤ 1/2 := by
    have := Real.exp_neg_one_lt_d9
    linarith
  have h2 (N) (_ : N ∈ range (m+1)) :
      ∑ T ∈ 𝒯 with T.card = N, (Real.exp (-1) / A)^T.card ≤ (1/2)^N := by
    rw [sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2], sum_const, nsmul_eq_mul]
    calc _ ≤ A^N * (Real.exp (-1)/A)^N := by gcongr; exact hc N
      _ = Real.exp (-1)^N := by rw [← mul_pow]; field_simp
      _ ≤ _ := by gcongr
  refine (sum_le_sum h2).trans ?_
  have := (summable_geometric_two).sum_le_tsum (range (m+1)) fun _ _ => by positivity
  rwa [tsum_geometric_two] at this

/-- **The counting bound on a mesh.** -/
theorem mesh_family : ∃ κ K : ℝ, 0 < κ ∧ ∀ A L : ℝ, 1 ≤ A → 1 ≤ L → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ m : ℕ, 1 ≤ m*δ → m*δ ≤ L →
    ∀ (𝒯 : Finset (Finset ℕ)) (h𝒯 : 𝒯.Nonempty), (∀ T ∈ 𝒯, T ⊆ Finset.Ioo 0 m) →
      (∀ N : ℕ, ((𝒯.filter fun T => T.card = N).card : ℝ) ≤ A^N) →
      (sharpC + κ/A^2) * (m*δ) - K ≤ ∫ x, 𝒯.inf' h𝒯
        (fun T => tot (cst δ (path δ x)) (insert 0 (insert m T)) 0 m) ∂gaussLaw := by
  obtain ⟨K₁, hK₁, hfix⟩ := fixed_le
  obtain ⟨K₂, hK₂, hover⟩ := best_over
  refine ⟨1/(6*Real.exp 6*K₁^2), K₂ + 2*Real.exp 1, by positivity, fun A L hA hL => ?_⟩
  have hA' : 0 < A := by linarith
  set ε := 1/(Real.exp 3*A*K₁)^2
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    refine (div_le_one (by positivity)).mpr (one_le_pow₀ ?_)
    have := Real.one_le_exp (show (0:ℝ) ≤ 3 by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hA) hK₁
  have hsq : K₁*√ε = Real.exp (-3)/A := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity), Real.exp_neg]
    field_simp
  obtain ⟨δ₀, hδ₀, hδ₁⟩ := hfix ε L hε (by linarith)
  refine ⟨min δ₀ (1/11), by positivity, fun δ hδ hδ' m hm hmL 𝒯 h𝒯 hT hc => ?_⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hm; norm_num at hm
  set ℓ := (m:ℝ)*δ
  have hℓ : wid δ 0 m = ℓ := by simp [wid, ℓ]
  let c (T : Finset ℕ) (x : ℕ → ℝ) : ℝ := tot (cst δ (path δ x)) (insert 0 (insert m T)) 0 m
  let B (x : ℕ → ℝ) : ℝ := best (cst δ (path δ x)) 0 m
  have hcB (T) (x) : B x ≤ c T x := best_le_tot (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) (Nat.zero_le _)
  let many := 𝒯.filter fun T => ℓ/6 < (T.card:ℝ)+1
  let E (T : Finset ℕ) (x : ℕ → ℝ) : ℝ := Real.exp (-(c T x - B x)/ε)
  have hη : 1/(6*Real.exp 6*K₁^2)/A^2 = ε/6 := by
    have : Real.exp 6 = Real.exp 3^2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; simp only [ε]; field_simp
  have cB : Continuous B := (best_cst_continuous δ 0 m).comp (path_cont δ)
  have cc (T) : Continuous (c T) :=
    (continuous_finsetSum _ fun _ _ => cst_continuous δ _ _ _).comp (path_cont δ)
  have hE0 (T x) : 0 ≤ E T x := (Real.exp_pos _).le
  have hE1 (T x) : E T x ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr (hcB T x)) hε.le))
  have cE (T) : Continuous (E T) := by
    have := cc T
    simp only [E]; fun_prop
  have iE (T) : Integrable (E T) gaussLaw :=
    (integrable_const (1:ℝ)).mono' (cE T).measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hE0 T x)]; exact hE1 T x)
  -- one partition
  have hone (T) (h : T ∈ 𝒯) : ∫ x, E T x ∂gaussLaw ≤ (Real.exp (-3)/A)^T.card := by
    obtain ⟨κ, hκ, k0, km, hκt⟩ := exists_knots hm0 (hT T h)
    have h1 := hδ₁ δ hδ (hδ'.trans (min_le_left _ _)) κ hκ (T.card+1) (Nat.succ_pos _)
      (by rw [k0, km, hℓ]; exact hmL)
    rw [k0, km, Nat.add_sub_cancel, hsq] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hE0 T))
      (cE T).measurable.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h1)
    refine lintegral_congr fun x => ?_
    simp only [E, c, B, hκt]
  -- the pointwise bound
  have hεℓ : ε/6*ℓ ≤ ℓ/6 := by nlinarith
  have hpt (x) : B x + ε/6*ℓ - max 0 (B x - 2*ℓ) -
      ∑ T ∈ many, ε/6*ℓ*Real.exp (ℓ/6) * E T x ≤ 𝒯.inf' h𝒯 (fun T => c T x) := by
    refine le_inf' _ _ fun T h => ?_
    have hpos (T') (_ : T' ∈ many) : 0 ≤ ε/6*ℓ*Real.exp (ℓ/6) * E T' x :=
      mul_nonneg (by positivity) (hE0 T' x)
    have h0 := sum_nonneg hpos
    have h1 := le_max_left 0 (B x - 2*ℓ)
    have h2 := le_max_right 0 (B x - 2*ℓ)
    by_cases hm' : T ∈ many
    · have h3 := single_le_sum hpos hm'
      have h4 := hcB T x
      rcases le_total (ε/6*ℓ) (c T x - B x) with h5 | h5
      · linarith
      have h6 : 1 ≤ Real.exp (ℓ/6) * E T x := by
        simp only [E]
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (c T x - B x)/ε ≤ ℓ/6 := by rw [div_le_iff₀ hε]; linarith
        rw [neg_div]; linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ ε/6*ℓ by positivity)
      linarith
    · have hfew : ((T.card+1:ℕ):ℝ) ≤ ℓ/6 := by
        by_contra! h3
        exact hm' (mem_filter.mpr ⟨h, by push_cast at h3; exact h3⟩)
      obtain ⟨κ, hκ, k0, km, hκt⟩ := exists_knots hm0 (hT T h)
      have h3 := few_bins hδ (path δ x) hκ (n := T.card+1) (by rw [k0, km, hℓ]; exact hfew)
      rw [k0, km, hℓ, ← hκt (cst δ (path δ x))] at h3
      change 3*ℓ ≤ c T x at h3
      linarith
  -- the means
  have iB : Integrable B gaussLaw := best_cst_integrable hδ 0 m
  have iO : Integrable (fun x => max 0 (B x - 2*ℓ)) gaussLaw :=
    (integrable_const (0:ℝ)).sup (iB.sub (integrable_const _))
  have iS : Integrable (fun x => ∑ T ∈ many, ε/6*ℓ*Real.exp (ℓ/6) * E T x) gaussLaw :=
    integrable_finsetSum _ fun T _ => (iE T).const_mul _
  have ic (T) (h : T ∈ 𝒯) : Integrable (c T) gaussLaw := by
    obtain ⟨κ, hκ, k0, km, hκt⟩ := exists_knots hm0 (hT T h)
    have e : c T = fun x => ∑ l ∈ range (T.card+1), modelCost 1 1 δ x (κ l) (κ (l+1)) := by
      ext x
      simp only [c, hκt]
      exact sum_congr rfl fun l _ => (modelCost_eq hδ x (hκ (Nat.lt_succ_self l))).symm
    rw [e]
    exact integrable_finsetSum _ fun l _ => modelCost_integrable 1 1 δ _ _
  have iI : Integrable (fun x => 𝒯.inf' h𝒯 (fun T => c T x)) gaussLaw := by
    have h := Finset.inf'_induction h𝒯 c (p := fun f => Integrable f gaussLaw)
      (fun _ h _ h' => h.inf h') fun T h => ic T h
    convert h using 1
    ext x
    rw [Finset.inf'_apply]
  have hB : sharpC*ℓ ≤ ∫ x, B x ∂gaussLaw := by
    rw [← modelRisk_eq hδ]; exact sharpC_mul_le hδ hm0
  have hS : ∫ x, ∑ T ∈ many, ε/6*ℓ*Real.exp (ℓ/6) * E T x ∂gaussLaw ≤ 2*Real.exp 1 := by
    rw [integral_finsetSum _ fun T _ => (iE T).const_mul _]
    have h1 (T) (h : T ∈ many) : ∫ x, ε/6*ℓ*Real.exp (ℓ/6) * E T x ∂gaussLaw ≤
        Real.exp 1 * (Real.exp (-1)/A)^T.card := by
      obtain ⟨h2, h3⟩ := mem_filter.mp h
      rw [integral_const_mul]
      have h4 : ε/6*ℓ ≤ Real.exp T.card := by
        linarith [Real.add_one_le_exp (T.card:ℝ)]
      have h5 : Real.exp (ℓ/6) ≤ Real.exp 1 * Real.exp T.card := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h6 : Real.exp (-3) = Real.exp (-1) * (Real.exp (-1) * Real.exp (-1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc _ ≤ Real.exp T.card * (Real.exp 1 * Real.exp T.card) * (Real.exp (-3)/A)^T.card := by
            gcongr
            exact hone T h2
        _ = Real.exp 1 * (Real.exp T.card * Real.exp (-1)^T.card)^2 *
              (Real.exp (-1)/A)^T.card := by rw [h6, div_pow, div_pow]; ring
        _ = _ := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            simp
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (sum_exp_le hA 𝒯 hT hc)) (Real.exp_pos _).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hO := hover δ hδ (hδ'.trans (min_le_right _ _)) m hm
  have hfin := integral_mono (((iB.add (integrable_const (ε/6*ℓ))).sub iO).sub iS) iI hpt
  have e1 : ∫ x, ((((B + fun _ => ε/6*ℓ) - fun x => max 0 (B x - 2*ℓ)) -
      fun x => ∑ T ∈ many, ε/6*ℓ*Real.exp (ℓ/6) * E T x : (ℕ → ℝ) → ℝ)) x ∂gaussLaw =
      ∫ x, B x ∂gaussLaw + ε/6*ℓ - ∫ x, max 0 (B x - 2*ℓ) ∂gaussLaw -
        ∫ x, ∑ T ∈ many, ε/6*ℓ*Real.exp (ℓ/6) * E T x ∂gaussLaw := by
    rw [integral_sub' ((iB.add (integrable_const _)).sub iO) iS,
      integral_sub' (iB.add (integrable_const _)) iO, integral_add' iB (integrable_const _)]
    simp
  rw [e1] at hfin
  rw [hη]
  change (sharpC + ε/6)*ℓ - _ ≤ ∫ x, 𝒯.inf' h𝒯 (fun T => c T x) ∂gaussLaw
  linarith

end OracleCount.CountGap
