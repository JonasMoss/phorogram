module

public import GridMiddle.Charge

open Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- Count the retained levels by their span, even when both endpoints
of the denominator range have logarithms comparable to log n. -/
theorem level_count {n G : ℕ} (I : Finset ℕ) (large : 500000000 ≤ 2*log n-log G)
    (bounds : ∀ j ∈ I, 3*gapLog n G-100 ≤ log G-2*log ((2:ℝ)^j) ∧
        log G-2*log ((2:ℝ)^j) ≤ 5*gapLog n G+14) :
    (I.card:ℝ) ≤ exp (gapLog n G/1000) := by
  rcases I.eq_empty_or_nonempty with rfl|hne
  · simp only [Finset.card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have l := (bounds _ (I.max'_mem hne)).1
  have r := (bounds _ (I.min'_mem hne)).2
  rw [log_pow] at l r
  have h2 : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [log_div (by norm_num) (by norm_num),log_one] at h
    linarith
  have sub : I ⊆ Finset.Icc (I.min' hne) (I.max' hne) :=
    fun j hj => Finset.mem_Icc.mpr ⟨I.min'_le _ hj,I.le_max' _ hj⟩
  have hc := Finset.card_le_card sub
  rw [Nat.card_Icc] at hc
  have ord := I.min'_le _ (I.max'_mem hne)
  have hc' : (I.card:ℝ) + I.min' hne ≤ I.max' hne + (1:ℝ) := by
    exact_mod_cast (show I.card + I.min' hne ≤ I.max' hne + 1 by omega)
  have hw := mul_le_mul_of_nonneg_left h2
    (sub_nonneg.mpr (show (I.min' hne:ℝ) ≤ I.max' hne by exact_mod_cast ord))
  have span : (I.card:ℝ) ≤ 2*gapLog n G+115 := by linarith
  have hx : 100000000 ≤ gapLog n G := by unfold gapLog; linarith
  have hb := add_one_le_exp (gapLog n G/2000)
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ gapLog n G/2000+1) hb 2
  rw [sq (exp _),← exp_add,show gapLog n G/2000+gapLog n G/2000 = gapLog n G/1000 by ring] at he
  exact span.trans (le_trans (by nlinarith [sq_nonneg (gapLog n G-100000000)]) he)

set_option maxHeartbeats 1200000 in
theorem dyadic_cover {n G Q : ℕ} {T H K L C q M κ ε : ℝ} (f : Frame n G Q T H K L)
    (fees : Fees n G C q M κ ε) (ht : T = (n:ℝ)^(1/3:ℝ)) :
    Cover n G Q T H κ K L ε C q M := by
  have hn := f.hn
  have hg := f.hg
  have hq := f.hq
  have ht0 := f.ht
  let I := (Finset.range (logBudget n)).filter fun j =>
    1 ≤ 8*((n:ℝ)/G)*(2:ℝ)^j ∧ (2:ℝ)^j ≤ 4/strip n G Q ∧ 16*T < K*((n:ℝ)/G)*(2*(2:ℝ)^j)^2
  let R (i : Fin I.card) := (2:ℝ)^((I.equivFin.symm i).val)
  let v (i : Fin I.card) := 64/(((n:ℝ)/G)*(R i)^2*(strip n G Q*Q))
  have hlev (i : Fin I.card) : LevelScale n G Q H (R i) (v i) := by
    have h := (Finset.mem_filter.mp (I.equivFin.symm i).property).2
    exact level_of_cut f (by unfold R; positivity) h.1 h.2.1 h.2.2
  choose J D A hs hm hr using fun i => make_block f (hlev i)
  let b (i : Fin I.card) : BandData := ⟨J i,D i,R i,A i,v i⟩
  refine ⟨I.card,b,fun i => ⟨hs i,hm i⟩,?_,?_⟩
  · intro u hu height
    obtain ⟨j,hsparse,hj,hc,hb⟩ := residual_dyadic hn hg hq f.hk.le hu
      (by linarith [f.cuts.1]) f.cuts.2
    rw [← ht] at hc
    have sc := level_of_cut f (by positivity : 0 < (2:ℝ)^j) hsparse hj hc
    have h := sc.lower
    rw [log_pow] at h
    have h2 := log_pos (by norm_num : (1:ℝ)<2)
    have hj' : (j:ℝ) < logBudget n := by
      refine lt_of_lt_of_le ?_ (Nat.le_ceil (9*log n/log 2))
      rw [lt_div_iff₀ h2]
      linarith [f.large,f.upper]
    have hi : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hj'),hsparse,hj,hc⟩
    refine ⟨I.equivFin ⟨j,hi⟩,?_⟩
    simpa only [b,v,R,Equiv.symm_apply_apply] using hb
  · have hκ := fees.hk
    have he := fees.he
    let B := κ*(Q*√(T*G/Q))*(ε/2)
    have hc := level_count I f.upper (by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have lev := level_of_cut f (by positivity : 0 < (2:ℝ)^j) h.1 h.2.1 h.2.2
      exact ⟨lev.lower,by unfold gapLog; linarith [lev.sparse]⟩)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      band_cost (b i) f fees (hs i).block (hr i))).trans ?_
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    change (I.card:ℝ)*(B/exp (gapLog n G/1000)) ≤ B
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hc (by unfold B; positivity)

theorem middle_visits {κ K L ε : ℝ} (hκ : 0 < κ) (hk : 1 ≤ K) (hl : 1 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      FewVisits n G 32 κ K L ε := by
  obtain ⟨C,q,M,hC,hq,hM,h⟩ := fewVisits_of_cover
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp ht
  filter_upwards [ht2.eventually_ge_atTop 100000000,h ε he, budget_small (log_pos (by norm_num : (1:ℝ)<2)),budget_small hq,
    eventually_ge_atTop 1, ht.eventually_ge_atTop 100000000, ht.eventually_ge_atTop (100000*log K),
    ht.eventually_ge_atTop (100000*log L),ht2.eventually_ge_atTop (10000*log C),
    ht2.eventually_ge_atTop (10000*log (M+1)),ht2.eventually_ge_atTop (-10000*(log κ+log ε))]
    with n hlarge hp bp bk hn large k l c m cost G lo up
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at lo
    exact (by positivity : 0 < n^3).not_ge (by simpa using lo))
  have hx := gap_lower (by linarith : 1 ≤ log n) hg up
  have f := frame_of_grid hn hg (by linarith : 0 < K) (by linarith : 0 < L) large lo
    (by unfold gapLog at hx; linarith) (by linarith) (by linarith)
  have fees : Fees n G C q M κ ε :=
    ⟨by linarith,hM,hκ,he,by linarith,by linarith,by linarith,bp G hg up,bk G hg up⟩
  have hgn := up.1
  refine hp G hg hgn 32 κ K L ?_ (cube_scale n).2.1 ?_ f.hq ?_ hκ (dyadic_cover f fees rfl)
  · apply (log_le_log_iff (by norm_num) f.ht).mp
    linarith [f.cube,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  · have ht0 := f.ht
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) ht0.ne']
    linarith [f.cube,f.lower,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  · apply (log_le_log_iff (by norm_num) f.hh).mp
    linarith [f.rad,f.win,f.upper,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]

end OracleCount.GridMiddle
