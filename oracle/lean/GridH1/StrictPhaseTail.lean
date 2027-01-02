module

public import GridH1.StrictPhase

/-! A strict-chain level sum with arbitrarily small leading coefficient. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ}

set_option maxHeartbeats 1000000 in
theorem strict_phase_tail (hf : PosDens f g lam) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      (∫ X, U X ∂iidLaw (densLaw f) n) ≤ δ*gridOrder n G + C*(1+log n)*(n:ℝ)^(1/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → Unmergeable f X B →
        ∀ m t, GridSeq B G m t →
          ((∑ j ∈ Finset.range (m-1), strictLev g lam 1 n G (t j) (t (j+2)) : ℕ):ℝ) ≤
            C*m + U X := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨hi,sp⟩ := hf.spot
  let M := max 1 hi
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let H := 4*Γ+4
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨A,N,hA,hN,vis⟩ := separated_mean hf hH.le
  let J := ⌈2*M*N+1⌉₊
  let c := min 1 ((1:ℝ)*lam)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  let L := 2*log ((1+Γ)/c)+5
  have hlog := log_nonneg ((one_le_div hc).mpr (by linarith : c ≤ 1+Γ))
  have hL : 0 < L := by unfold L; positivity
  let W := 12*J*A*(4/c)
  have hw : 0 ≤ W := by unfold W; positivity
  obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ/(W+1) by positivity) (by norm_num : (3/4:ℝ) < 1)
  have small : W*(3/4:ℝ)^k₀ ≤ δ := by
    linarith [(lt_div_iff₀ (by positivity : 0 < W+1)).mp hk₀,
      show 0 < (3/4:ℝ)^k₀ by positivity]
  let C := 3*(k₀:ℝ)+(12*J*A+(24*H+3))*L
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N,eventually_ge_atTop 8]
    with n hnN hn8 G hg hg2
  obtain ⟨ht0,hn,_⟩ := cube_scale n
  let T := (n:ℝ)^(1/3:ℝ)
  have hn8' : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by omega
  have ht : 2 ≤ T := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by decide) ht0 ?_
    rw [← hn]; linarith
  have ht' : 0 < T := by linarith
  have htg : T ≤ G := (rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hg
  have hg0 : 0 < G := by exact_mod_cast ht'.trans_le htg
  have hq := criticalSize_pos hn0 hg0
  obtain ⟨K,hK,levels⟩ := strict_scales hf hc hc1 (min_le_right _ _) hn0 hg0 hg hg2
  obtain ⟨D,dm,d0,di,de,da⟩ := grid_cheap_all hf.toDens (by linarith) hn htg
  change (∫ X, D X ∂iidLaw (densLaw f) n) ≤ H*T at de
  have hv (k : ℕ) := vis n T ht hn hnN D dm d0 di de (cellLen c n G k)
    (lt_min one_pos (by positivity)) (min_le_left _ _)
  choose V vi v0 ve va using hv
  let μ := iidLaw (densLaw f) n
  let U (k : ℕ) (X : Fin n → ℝ) := 12*J*V k X + 24*D X + 3
  have ui (k) : Integrable (U k) μ :=
    (((vi k).const_mul _).add (di.const_mul _)).add (integrable_const _)
  let Z (X) := ∑ k ∈ Finset.Ico k₀ K, U k X
  have si : Integrable Z μ := integrable_finsetSum _ fun k _ => ui k
  refine ⟨Z,si,fun X => Finset.sum_nonneg fun k _ => by
    have := v0 k X
    have := d0 X
    unfold U
    positivity,?_,?_⟩
  swap
  · filter_upwards [ae_all_iff.mpr va] with X hV B hp hs m t s
    obtain ⟨Q,hQ,hd⟩ := da X
    have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hp hQ)
      (Nat.cast_nonneg n)).trans hd
    let F (k : ℕ) := 2*((posKnots B).image (stopCell g (cellLen c n G k))).card + 1
    have h1 := levels B m t s
    have h2 : ∑ k ∈ Finset.range K, F k ≤ k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, F k := by
      have h3 : Finset.range K ⊆ Finset.range k₀ ∪ Finset.Ico k₀ K := by
        intro k hk
        rcases lt_or_ge k k₀ with h | h
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hk⟩)
      refine (Finset.sum_le_sum_of_subset h3).trans ((Finset.sum_union_inter (s₁ := Finset.range k₀)
        (s₂ := Finset.Ico k₀ K) (f := F)).le.trans' (Nat.le_add_right _ _) |>.trans ?_)
      refine Nat.add_le_add_right ?_ _
      refine (Finset.sum_le_card_nsmul _ F (2*m+1) fun k _ => ?_).trans (by simp)
      have := (Finset.card_image_le (s := posKnots B)
        (f := stopCell g (cellLen c n G k))).trans (posKnots_card s)
      simp only [F]; omega
    have h3 : ((∑ k ∈ Finset.Ico k₀ K, F k : ℕ):ℝ) ≤ Z X := by
      unfold Z
      push_cast [F]
      apply Finset.sum_le_sum
      intro k _
      have hvisit := strict_visits hf.toDens sp hn0 (le_max_left 1 hi) (le_max_right 1 hi)
        hN (Nat.le_ceil _) hp hs (hV k _ _ hp.1 loss)
      unfold U J M
      linarith [show 0 ≤ (⌈2*max 1 hi*N+1⌉₊:ℝ)*V k X from
        mul_nonneg (Nat.cast_nonneg _) (v0 _ _),d0 X]
    have h4 := Nat.cast_le (α := ℝ) |>.mpr (h1.trans h2)
    rw [Nat.cast_add] at h4
    refine h4.trans (add_le_add ?_ h3)
    push_cast
    have h5 : 3*(k₀:ℝ) ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast s.pos hg0
    nlinarith
  unfold Z
  rw [integral_finsetSum _ fun k _ => ui k]
  let S := gridOrder n G
  have hlogn := log_nonneg hn1
  have aux : (K:ℝ) ≤ L*(1+log n) := by
    unfold L
    change (K:ℝ) ≤ 2*log ((1+Γ)/c) + 4*log n + 1 at hK
    nlinarith
  have ue (k : ℕ) : (∫ X, U k X ∂μ) ≤
      12*J*A*(S/c*(1/√((2:ℝ)^k))+√T) + (24*H+3)*T := by
    have h := (ve k).trans (mul_le_mul_of_nonneg_left (cell_term hc hc1 hn0 hg0 ht' hn k) hA)
    have ii : Integrable (fun X => 12*J*V k X + 24*D X) μ := ((vi k).const_mul _).add (di.const_mul _)
    unfold U
    rw [integral_add ii (integrable_const _),integral_add ((vi k).const_mul _) (di.const_mul _),
      integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold S
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12*(J:ℝ))]
  refine (Finset.sum_le_sum fun k (_ : k ∈ Finset.Ico k₀ K) => ue k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul]
  have hS : 0 ≤ S := gridOrder_nonneg
  have a1 : ((K-k₀:ℕ):ℝ) ≤ L*(1+log n) :=
    (show ((K-k₀:ℕ):ℝ) ≤ K by exact_mod_cast Nat.sub_le _ _).trans aux
  have a2 : √T ≤ T := by rw [sqrt_le_left ht'.le]; nlinarith
  have a3 := mul_le_mul_of_nonneg_right small hS
  have a4 := mul_le_mul_of_nonneg_right (show (12*J*A+(24*H+3))*L ≤ C by
      unfold C; exact le_add_of_nonneg_left (by positivity))
      (show 0 ≤ (1+log n)*T by positivity)
  calc
    _ ≤ 12*J*A*(S/c*(4*(3/4:ℝ)^k₀)+L*(1+log n)*T)+L*(1+log n)*((24*H+3)*T) := by
      have ar := root_tail k₀ K
      gcongr
    _ = W*(3/4:ℝ)^k₀*S + (12*J*A+(24*H+3))*L*((1+log n)*T) := by unfold W; ring
    _ ≤ _ := by rw [mul_assoc C]; exact add_le_add a3 a4

end OracleCount.GridH1
