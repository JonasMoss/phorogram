module

public import Count.WindowMax
public import Count.WindowKnot
public import GridCounts.Transfer

/-! One integrable bound per grid cell for the fluctuation of the empirical
process inside the cell. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem avoid_grid (n G : ℕ) :
    ∀ᵐ X ∂iidLaw linearLaw n, ∀ e : ℕ, ∀ i, cdf (X i) ≠ cdf ((e:ℝ)/G) := by
  refine ae_all_iff.mpr fun e => ?_
  have h : ∀ᵐ t ∂linearLaw.map cdf, t ≠ cdf ((e:ℝ)/G) := by
    rw [linearLaw_map_cdf]
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h' := ae_of_ae_map continuous_cdf.measurable.aemeasurable h
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => linearLaw) i).quasiMeasurePreserving.ae h'

theorem cell_width {G e : ℕ} (he : e < G) :
    1/(2*(G:ℝ)) ≤ cdf (((e:ℝ)+1)/G) - cdf ((e:ℝ)/G) ∧
      cdf (((e:ℝ)+1)/G) - cdf ((e:ℝ)/G) ≤ 3/(2*(G:ℝ)) := by
  have hG : (0:ℝ) < G := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 : ((e+1:ℕ):ℝ) ≤ G := by exact_mod_cast he
  push_cast at h1
  have h0 : (0:ℝ) ≤ e := Nat.cast_nonneg _
  have e1 : cdf (((e:ℝ)+1)/G) - cdf ((e:ℝ)/G) = 1/(2*(G:ℝ)) + (2*e+1)/(2*(G:ℝ)*G) := by
    unfold cdf; field_simp; ring
  have h2 : (2*(e:ℝ)+1)/(2*(G:ℝ)*G) ≤ 1/G := by
    rw [div_le_div_iff₀ (by positivity) hG]; nlinarith
  have h3 : 0 ≤ (2*(e:ℝ)+1)/(2*(G:ℝ)*G) := by positivity
  have h4 : 3/(2*(G:ℝ)) = 1/(2*(G:ℝ)) + 1/G := by field_simp; norm_num
  rw [e1,h4]
  exact ⟨by linarith,by linarith⟩

theorem cell_max : ∃ M : ℝ, 0 ≤ M ∧ ∀ n G : ℕ, 3 ≤ G → 2*G ≤ n →
    ∃ K : ℕ → (Fin n → ℝ) → ℝ, (∀ e, Integrable (K e) (iidLaw linearLaw n)) ∧ (∀ e X, 0 ≤ K e X) ∧
      (∀ e, ∫ X, K e X ∂iidLaw linearLaw n ≤ M) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ e < G, ∀ x ∈ Ioc ((e:ℝ)/G) (((e:ℝ)+1)/G),
        ((n:ℝ)*leftCDF X x - n*cdf x - (gridCum X G e - n*cdf ((e:ℝ)/G)))^2 ≤ K e X*(2*((n:ℝ)/G)) := by
  obtain ⟨M,hM,hmax⟩ := fixed_sample_max
  refine ⟨M,hM,?_⟩
  intro n G hG hn
  have hG' : (0:ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  have hG3 : (3:ℝ) ≤ G := by exact_mod_cast hG
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnG : 2*(G:ℝ) ≤ n := by exact_mod_cast hn
  let b (e : ℕ) := cdf (((e:ℝ)+1)/G) - cdf ((e:ℝ)/G)
  have key (e : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ K X) ∧
      ∫ X, K X ∂iidLaw linearLaw n ≤ M ∧ (e < G → ∀ᵐ X ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        (preState (1/√((n:ℝ)*b e)) (windowJumps (cdf ((e:ℝ)/G)) (b e) (sampleTimes n X)) t)^2 ≤ K X) := by
    by_cases he : e < G
    · obtain ⟨hb1,hb2⟩ := cell_width he
      have hb : 0 < b e := lt_of_lt_of_le (by positivity) hb1
      have hnb : 1 ≤ (n:ℝ)*b e := by
        calc 1 = 2*(G:ℝ)*(1/(2*(G:ℝ))) := by field_simp
          _ ≤ n*b e := by gcongr
      have ha : 0 ≤ cdf ((e:ℝ)/G) := by unfold cdf; positivity
      have hab : cdf ((e:ℝ)/G) + b e ≤ 1 := by
        have h1 : ((e+1:ℕ):ℝ) ≤ G := by exact_mod_cast he
        push_cast at h1
        have h2 : ((e:ℝ)+1)/G ≤ 1 := (div_le_one hG').mpr h1
        have h3 : 0 ≤ ((e:ℝ)+1)/G := by positivity
        unfold b cdf; nlinarith
      have hhalf : b e ≤ 1/2 := hb2.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      obtain ⟨K,_,h2,h3,h4,h5⟩ := hmax n hn0 _ (b e) (1/√((n:ℝ)*b e)) ha hb hab hhalf (by positivity)
        ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb))
        (by rw [div_pow,sq_sqrt (by positivity)]; field_simp)
      exact ⟨K,h3,h2,h4,fun _ => h5⟩
    · exact ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,by simpa using hM,fun h => absurd h he⟩
  choose K h1 h2 h3 h4 using key
  refine ⟨K,h1,h2,h3,?_⟩
  have h4' : ∀ᵐ X ∂iidLaw linearLaw n, ∀ e : ℕ, e < G → ∀ t ∈ Icc (0:ℝ) 1,
      (preState (1/√((n:ℝ)*b e)) (windowJumps (cdf ((e:ℝ)/G)) (b e) (sampleTimes n X)) t)^2 ≤ K e X :=
    ae_all_iff.mpr fun e => by
      by_cases he : e < G
      · filter_upwards [h4 e he] with X hX _ using hX
      · exact ae_of_all _ fun _ h => absurd h he
  filter_upwards [h4',avoid_grid n G,linearLaw_pi_interior n,sampleTimes_injective n] with X hX hav hx hi e he x hxe
  obtain ⟨hb1,hb2⟩ := cell_width he
  have hb : 0 < b e := lt_of_lt_of_le (by positivity) hb1
  have hnb : 1 ≤ (n:ℝ)*b e := by
    calc 1 = 2*(G:ℝ)*(1/(2*(G:ℝ))) := by field_simp
      _ ≤ n*b e := by gcongr
  have he1 : ((e:ℝ)+1)/G ≤ 1 := by
    have h1 : ((e+1:ℕ):ℝ) ≤ G := by exact_mod_cast he
    push_cast at h1
    exact (div_le_one hG').mpr h1
  have he0 : (e:ℝ)/G ∈ Icc (0:ℝ) 1 := ⟨by positivity,(hxe.1.le.trans hxe.2).trans he1⟩
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨he0.1.trans hxe.1.le,hxe.2.trans he1⟩
  have hw : cdf x ∈ Ioc (cdf ((e:ℝ)/G)) (cdf ((e:ℝ)/G)+b e) := by
    refine ⟨strictMonoOn_cdf he0 hx1 hxe.1,?_⟩
    unfold b
    rw [add_sub_cancel]
    exact strictMonoOn_cdf.monotoneOn hx1 ⟨by positivity,he1⟩ hxe.2
  have hpre := window_preState (w := sampleTimes n X) hi hb hnb hw
  have hleft : (n:ℝ)*leftCDF X x = before (sampleTimes n X) (cdf x) := by
    have : leftCDF X x = before (sampleTimes n X) (cdf x)/n := by
      change leftCDF X x = (∑ i, if cdf (X i) < cdf x then (1:ℝ) else 0) / n
      simp_rw [fun i => strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self (hx i)) hx1]
      rfl
    rw [this]; field_simp
  have hbase : (∑ i, if cdf (X i) ≤ cdf ((e:ℝ)/G) then (1:ℝ) else 0) = gridCum X G e := by
    unfold gridCum
    rw [Finset.sum_boole]
    congr 2
    refine Finset.filter_congr fun i _ => ?_
    rw [← strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self (hx i)) he0]
    exact ⟨fun h => h.lt_of_ne (hav e i),fun h => h.le⟩
  change preState (1/√((n:ℝ)*b e)) (windowJumps (cdf ((e:ℝ)/G)) (b e) (sampleTimes n X)) ((cdf x-cdf ((e:ℝ)/G))/b e) =
    (before (sampleTimes n X) (cdf x) - (n:ℝ)*cdf x -
      ((∑ i, if cdf (X i) ≤ cdf ((e:ℝ)/G) then (1:ℝ) else 0) - (n:ℝ)*cdf ((e:ℝ)/G)))/√((n:ℝ)*b e) at hpre
  rw [hbase,← hleft] at hpre
  have h := hX e he ((cdf x-cdf ((e:ℝ)/G))/b e)
    ⟨div_nonneg (by linarith [hw.1]) hb.le,(div_le_one hb).mpr (by linarith [hw.2])⟩
  rw [hpre,div_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (h2 e X))
  calc (n:ℝ)*b e ≤ n*(3/(2*(G:ℝ))) := by gcongr
    _ = 3/2*((n:ℝ)/G) := by ring
    _ ≤ _ := by have : 0 < (n:ℝ)/G := by positivity
                linarith

end OracleCount
