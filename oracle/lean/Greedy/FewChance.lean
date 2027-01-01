import Greedy.FewPlaces

/-!
# Many good places with high probability

`good_places` puts the parts together: many tame windows in the counts, and tame counts make good
places.
-/

open MeasureTheory ProbabilityTheory Set Filter GreedyLimits OracleCount GreedyPool GreedyAffine
open OracleCount.GeneralPilot (sampleLaw)
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise GrownTree

variable {κ M : ℕ} {b : ℝ}

/-- An event for the counts of a sample from the linear density has the probability it has for a uniform
sample. -/
theorem counts_law (hb : 0 < b) (hb' : b ≤ 2) {n : ℕ} (hn : 0 < n) (Q : (ℕ → ℝ) → Prop) :
    (sampleLaw (line b) n).real {X | Q (counts b X)} = (iidLaw uniformTime n).real {u | Q (tal u)} := by
  have h := density hb.le hb'
  have h1 := uniform_law h.dens n
  rw [h.law_ext] at h1
  exact h1.measureReal_preimage (tal_measurable hn Q).nullMeasurableSet

theorem good_places (hb : 0 < b) (hb' : b ≤ 2) (hκ : 1 ≤ κ) (M : ℕ) : ∃ A c : ℝ, len κ M + 4 ≤ A ∧ 0 < c ∧
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ Gs : Finset ℝ, Gs.Nonempty → ∃ Bad : Set (Fin n → ℝ),
      (sampleLaw (line b) n).real Bad ≤ η ∧ ∀ X ∉ Bad, Function.Injective X → (∀ i, X i ∈ Icc (0:ℝ) 1) →
        ∃ F : Finset ℕ, c*scale n ≤ F.card ∧ ∀ j ∈ F, 1 ≤ spot κ M A n j ∧
          spot κ M A n j + len κ M + 1 ≤ scale n ∧ ∃ ζ, Good b A κ M Gs (spot κ M A n j) ζ X := by
  have hw := (wid_big hκ).1
  have ht := tol_pos hb hκ
  have hH : 0 < high b κ := by linarith [(tol_high hb hκ).2]
  have hl : 0 < len κ M := by have := len_pos (M := M) hκ; linarith
  set θ := tol b κ/8 with hθdef
  have hθ : 0 < θ := by positivity
  set V := 14*wid κ with hVdef
  have hV : 0 < V := by positivity
  obtain ⟨Ka, hKa⟩ := far_prob hθ hV (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨Kb, hKb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 5/3)).eventually_ge_atTop
    (8*high b κ/tol b κ)).exists_forall_of_atTop
  obtain ⟨Kc, hKc⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
    ((len κ M+4)/(6*wid κ))).exists_forall_of_atTop
  set k0 := max Ka (max Kb Kc)
  have kb := hKb k0 ((le_max_left _ _).trans (le_max_right _ _))
  have kc := hKc k0 ((le_max_right _ _).trans (le_max_right _ _))
  rw [div_le_iff₀ ht, mul_comm] at kb
  rw [div_le_iff₀ (by positivity), mul_comm] at kc
  set A := 6*wid κ*2^k0 with hA
  have hA0 : 0 < A := by positivity
  set C := 2*(len κ M+2*A)+1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨p, hp, T0, hT0, tube⟩ := tube_prob (V := V) (C := C) (Λ := 2*high b κ) hθ hC0 (by positivity)
    (k0 := k0) (fun h => hKa k0 (le_max_left _ _) h)
  refine ⟨A, p/(64*(len κ M+1)), kc, by positivity, fun η hη => ?_⟩
  obtain ⟨k1, hk1⟩ := far_prob hθ hV (by positivity : 0 < p*η/16)
  have hfar := @hk1 k1 le_rfl
  set B := 2^k1*V + 2*(C+1) with hB
  have h2k : (1:ℝ) ≤ 2^k1 := one_le_pow₀ (by norm_num)
  have hBV : 2^k1*V ≤ B := by rw [hB]; linarith
  have hVB : V ≤ B := (le_mul_of_one_le_left hV.le h2k).trans hBV
  have hCB : 2*(C+1) ≤ B := by rw [hB]; linarith [show 0 < 2^k1*V by positivity]
  have hB1 : 1 ≤ B := by linarith
  set q := ⌈10*B⌉₊
  have hq : 10*B ≤ q := Nat.le_ceil _
  have hq0 : (0:ℝ) < q := by linarith
  obtain ⟨D, N, hD, near⟩ := near_prob
  filter_upwards [windows (κ := κ) (M := M) hb hb' hκ hA0.le hB1 hq, slack_small D hB1 hθ, eventually_ge_atTop N,
    eventually_ge_atTop 1, scale_grows.eventually_ge_atTop T0, scale_grows.eventually_ge_atTop 2,
    scale_grows.eventually_ge_atTop (8*(high b κ+1)/tol b κ*2),
    scale_grows.eventually_ge_atTop (256*q^2*(len κ M+1)/(p*η)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/η)] with n hwin hsl hnN hn1 hnT hnT2 hnT3 hnT4 hnη Gs hGs
  have hn : 0 < n := hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨m, hm, hm1, hm2, hwin⟩ := hwin
  obtain ⟨W, hW1, hW2, tube⟩ := tube (scale n) hnT
  set T := scale n
  have hT : 0 < T := by linarith
  have hTT : 1 ≤ T^2 := one_le_pow₀ (by linarith)
  set V0 := ⌈12*wid κ*T^2+1⌉₊
  have hV1 : 12*wid κ*T^2 + 1 ≤ V0 := Nat.le_ceil _
  have hV2 : (V0:ℝ) ≤ V*T^2 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*wid κ*T^2+1)).le
    have h2 : 2 ≤ 2*wid κ*T^2 := by nlinarith
    rw [hVdef]; linarith
  have hV0 : 0 < V0 := Nat.ceil_pos.mpr (by positivity)
  have hVB2 : ((2^k1*V0:ℕ):ℝ) ≤ B*T^2 := by
    push_cast
    calc (2:ℝ)^k1*V0 ≤ 2^k1*(V*T^2) := by gcongr
      _ = 2^k1*V*T^2 := by ring
      _ ≤ _ := by gcongr
  have hWB : (W:ℝ) ≤ B*T^2 := hW2.trans (by gcongr)
  have hTB : T^2 ≤ B*T^2 := le_mul_of_one_le_left (by positivity) hB1
  set s := start b κ M A n
  have sW (j : ℕ) (hj : j < m*q) : s j + W ≤ n := by
    obtain ⟨_, _, _, _, h5, _⟩ := hwin j hj
    exact_mod_cast (by linarith : (s j:ℝ)+W ≤ n)
  let Q (z : ℝ) (τ : ℕ → ℝ) : Prop := Many n V0 k0 W T z (shape b κ Gs n) s (m*q) (p*(m*q:ℕ)/4) τ
  refine ⟨{X | ¬ Q (2*θ) (counts b X)}, ?_, fun X hX hinj hu => ?_⟩
  · rw [counts_law hb hb' hn fun τ => ¬ Q (2*θ) τ]
    obtain ⟨Ω, mΩ, P, Y, hY, hnear⟩ := near n hnN fun τ => ¬ Q (2*θ) τ
    have h1 := hnear {ω | ¬ Q θ (walk Y ω)} fun ω τ hτ hclose hno => hτ <|
      hno.near hclose sW fun k v hv hk => hsl k v hv (by
        rcases hk with hk | ⟨rfl, hk⟩
        · have : (v:ℝ) ≤ 2^k*V0 := by exact_mod_cast hk
          refine this.trans (mul_le_mul_of_nonneg_left (hV2.trans (by gcongr)) (by positivity))
        · rw [pow_zero, one_mul]
          exact (by exact_mod_cast hk : (v:ℝ) ≤ W).trans hWB)
    have hqN : 0 < q := by exact_mod_cast hq0
    have h2 := many_tame (n := n) (V0 := V0) (k0 := k0) (k1 := k1) (W := W) (T := T) (θ := θ) (y := shape b κ Gs n)
      (s := s) hY hqN hm hp
      (fun j hj => by obtain ⟨_, _, _, h4, _, _⟩ := hwin j hj; exact_mod_cast hVB2.trans h4)
      (fun i j hj hij => by
        obtain ⟨_, _, _, _, _, h6⟩ := hwin j hj
        have := h6 i hij
        have h7 : (s i:ℝ) + W + 2*((2^k1*V0:ℕ):ℝ) ≤ s j := by linarith
        exact_mod_cast h7)
      (fun j hj => tube hY n V0 (s j) (shape b κ Gs n) hV0 hV2 fun i i' h0 hi hi' => by
        obtain ⟨_, _, h3, _, h5, _⟩ := hwin j hj
        have h0' : (s j:ℝ) ≤ i := by exact_mod_cast h0
        have hi2 : (i:ℝ) ≤ s j + W := by exact_mod_cast hi
        exact shape_slow hb hb' hn hκ (by linarith) (h3.trans h0') (by
          exact_mod_cast (by linarith : (i:ℝ)+i' ≤ n)))
      (fun j _ => hfar hY V0 (s j) (s j+W) T hV0 hT hV2)
    refine h1.trans ?_
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have e1 : (q:ℝ)*(4/(p*m)) ≤ η/4 := by
      have h3 : 16*q/(p*η) ≤ m := by
        refine le_trans ?_ hm2
        rw [le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) hnT4
        field_simp; norm_num
      rw [div_le_iff₀ (by positivity)] at h3
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have e2 : 4*(p*η/16)/p = η/4 := by field_simp; norm_num
    have e3 : 1/(n:ℝ)^3 ≤ η/4 := by
      have h3 : (n:ℝ) ≤ n^3 := le_self_pow₀ hn1' (by norm_num)
      refine (one_div_le_one_div_of_le (by linarith) h3).trans ?_
      rw [div_le_iff₀ hη] at hnη
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [e2] at h2
    linarith
  · obtain ⟨F, hF1, hF2, hF3⟩ := not_not.mp hX
    refine ⟨F, ?_, fun j hj => ?_⟩
    · refine le_trans ?_ hF2
      have := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ p/4)
      refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
      field_simp; norm_num
    · have hj' := Finset.mem_range.mp (hF1 hj)
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := hwin j hj'
      have hs0 : T/4 + 1 ≤ spot κ M A n j - A := by
        have : 0 ≤ (len κ M+1)*j := by positivity
        change T/4+1 ≤ T/4 + 1 + A + (len κ M+1)*j - A
        linarith
      have i0 := (idx_le hb hb' hn (by linarith) (by linarith : spot κ M A n j - A ≤ spot κ M A n j + len κ M + A) (by linarith)).2
      have i1 := (idx_le hb hb' hn le_rfl (by linarith : 0 ≤ spot κ M A n j - A) (by linarith)).1
      rw [(idx_ends hn).1, sub_zero] at i1
      have f1 : (s j:ℝ) ≤ idx b n (spot κ M A n j - A) := Nat.floor_le i1
      have f2 : idx b n (spot κ M A n j - A) < s j + 1 := Nat.lt_floor_add_one _
      refine ⟨h1, by linarith, tame_good hb hb' hn hκ hinj hu hGs hnT2 ?_ hs0 (by linarith) f1 f2 ?_ (sW j hj') hV1 (by linarith) hA
        ((show 2*θ = tol b κ/4 by rw [hθdef]; ring) ▸ hF3 j hj)⟩
      · have e : high b κ*(2/T^2) ≤ high b κ*(2/T) := by
          gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
        have e2 : high b κ*(2/T) + 2/T = 2*(high b κ+1)/T := by ring
        have e3 : 2*(high b κ+1)/T ≤ tol b κ/4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ht] at hnT3
          rw [div_le_iff₀ hT]; linarith
        linarith
      · push_cast
        have e : C*T^2 = 2*T^2*(len κ M + 2*A) + T^2 := by rw [hC]; ring
        have e2 : spot κ M A n j + len κ M + A - (spot κ M A n j - A) = len κ M+2*A := by ring
        rw [e2] at i0
        linarith

end GreedyFew
