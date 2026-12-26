module

public import GridH1.StrictScale
public import GridH1.CountOrder

/-! The least occupied count on intermediate grids for positive H¹ densities. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ}

private theorem absorb {n G : ℕ} (hn : (1:ℝ) ≤ n) (hg : (n:ℝ)^(3/4:ℝ) ≤ G) :
    (1+log n)*(n:ℝ)^(1/3:ℝ) ≤ 13*gridOrder n G := by
  have hn' : (0:ℝ) < n := by linarith
  have h1 := log_le_rpow_div hn'.le (by norm_num : (0:ℝ) < 1/12)
  have h2 := one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/12)
  calc _ ≤ (13*(n:ℝ)^(1/12:ℝ))*(n:ℝ)^(1/3:ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 13*((n:ℝ)^(4/15:ℝ)*((n:ℝ)^(3/4:ℝ))^(1/5:ℝ)) := by
      rw [mul_assoc,← rpow_mul hn'.le,← rpow_add hn',← rpow_add hn']; norm_num
    _ ≤ _ := by unfold gridOrder; gcongr

set_option maxHeartbeats 800000 in
theorem strict_upper_dens (hf : PosDens f g lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ≤ C*gridOrder n G := by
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
  obtain ⟨c₀,B,hc₀,hB,chain⟩ := strict_level_bound
  let c := min 1 (c₀*lam)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  let L := 2*log ((1+Γ)/c)+5
  have hlog := log_nonneg ((one_le_div hc).mpr (by linarith : c ≤ 1+Γ))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨13*B + 12*J*A*(4/c+13*L) + (24*H+3)*(13*L),by positivity,?_⟩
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
  obtain ⟨Z,zi,_,ze,za⟩ := chain hf G n hg0 hn0 hg2
  obtain ⟨D,dm,d0,di,de,da⟩ := grid_cheap_all hf.toDens (by linarith) hn htg
  change (∫ X, D X ∂iidLaw (densLaw f) n) ≤ H*T at de
  have hv (k : ℕ) := vis n T ht hn hnN D dm d0 di de (cellLen c n G k)
    (lt_min one_pos (by positivity)) (min_le_left _ _)
  choose V vi v0 ve va using hv
  let μ := iidLaw (densLaw f) n
  let U (k : ℕ) (X : Fin n → ℝ) := 12*J*V k X + 24*D X + 3
  have ui (k) : Integrable (U k) μ :=
    (((vi k).const_mul _).add (di.const_mul _)).add (integrable_const _)
  have si : Integrable (fun X => ∑ k ∈ Finset.range K, U k X) μ :=
    integrable_finsetSum _ fun k _ => ui k
  have bound : ∀ᵐ X ∂μ, gridMinOf f G X ≤ Z X + ∑ k ∈ Finset.range K, U k X := by
    filter_upwards [za, ae_all_iff.mpr va] with X hz hV
    obtain ⟨P,hp,he,hs⟩ := min_strict hf.cont X hg0
    obtain ⟨m,t,s⟩ := hp.1.gridSeq hg0
    obtain ⟨Q,hq,hd⟩ := da X
    have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hp hq)
      (Nat.cast_nonneg n)).trans hd
    rw [he]
    refine (Nat.cast_le.mpr (s.occupied_le X)).trans ((hz P hs m t s).trans
      (add_le_add le_rfl ?_))
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (levels P m t s))
      (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hv := strict_visits hf.toDens sp hn0 (le_max_left 1 hi) (le_max_right 1 hi)
      hN (Nat.le_ceil _) hp hs (hV k _ _ hp.1 loss)
    push_cast
    unfold U J M
    linarith
  refine (integral_mono_ae (counts_integrable hf.toDens n G).1 (zi.add si) bound).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add zi si,integral_finsetSum _ fun k _ => ui k]
  let S := gridOrder n G
  have hlogn := log_nonneg hn1
  have hcost := absorb hn1 hg
  have hK' : (K:ℝ)*T ≤ 13*L*S := by
    have aux : (K:ℝ) ≤ L*(1+log n) := by
      unfold L
      change (K:ℝ) ≤ 2*log ((1+Γ)/c) + 4*log n + 1 at hK
      nlinarith
    calc _ ≤ L*(1+log n)*T := by gcongr
      _ = L*((1+log n)*T) := by ring
      _ ≤ L*(13*S) := mul_le_mul_of_nonneg_left hcost hL.le
      _ = _ := by ring
  have ze' : (∫ X, Z X ∂μ) ≤ 13*B*S := by
    have h1 : 1+log n ≤ 13*S :=
      (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ T)).trans hcost
    exact ze.trans ((mul_le_mul_of_nonneg_left h1 hB.le).trans_eq (by ring))
  have ue (k : ℕ) : (∫ X, U k X ∂μ) ≤
      12*J*A*(S/c*(1/√((2:ℝ)^k))+√T) + (24*H+3)*T := by
    have h := (ve k).trans (mul_le_mul_of_nonneg_left (cell_term hc hc1 hn0 hg0 ht' hn k) hA)
    have ii : Integrable (fun X => 12*J*V k X + 24*D X) μ := ((vi k).const_mul _).add (di.const_mul _)
    unfold U
    rw [integral_add ii (integrable_const _),integral_add ((vi k).const_mul _) (di.const_mul _),
      integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold S
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12*(J:ℝ))]
  refine (add_le_add ze' (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => ue k)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
  have h1 : (K:ℝ)*√T ≤ 13*L*S := (mul_le_mul_of_nonneg_left
    (show √T ≤ T by rw [sqrt_le_left ht'.le]; nlinarith) (Nat.cast_nonneg K)).trans hK'
  have hS : 0 ≤ S := gridOrder_nonneg
  have h2 := mul_le_mul_of_nonneg_left (geometric_root K) (by positivity : 0 ≤ S/c)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by positivity : 0 ≤ 12*J*A)
  have h4 := mul_le_mul_of_nonneg_left hK' (by positivity : 0 ≤ 24*H+3)
  change _ ≤ _ * S
  rw [show S/c*4 = 4/c*S by ring] at h3
  linarith only [h3,h4]

/-- The conjectured upper bound for the least occupied count, including the
whole intermediate range. No monotonicity or derivative bound is required. -/
theorem grid_min_upper_positive (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → G ≤ n^2 →
      ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have := h.prob
  obtain ⟨lam,hf⟩ := h.posDens h0
  obtain ⟨C,hc,up⟩ := strict_upper_dens hf
  obtain ⟨A,ha,lo⟩ := grid_upper_mean h h0
  refine ⟨max A C,lt_max_of_lt_left ha,?_⟩
  filter_upwards [up] with n hn G hg hg2
  have hJ := gridOrder_nonneg (n := n) (G := G)
  rcases le_total (G:ℝ) ((n:ℝ)^(3/4:ℝ)) with h1|h1
  · have hi := counts_integrable h.dens n G
    rw [(ext_counts f n G).1,(ext_counts f n G).2,h.law_ext] at hi
    exact (integral_mono hi.1 hi.2 fun X => (counts_range f G X).2.1).trans
      ((lo n G hg h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ))
  have hu := hn G h1 hg2
  rw [(ext_counts f n G).1,h.law_ext] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ)

end OracleCount.GridH1
