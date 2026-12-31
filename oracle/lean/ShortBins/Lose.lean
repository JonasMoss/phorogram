import ShortBins.Charge
import ShortBins.Steps
import Mathlib.Tactic

/-! # The loss grows with the number of bins

At a least width w ≤ 1/n the fit with k bins earns at least about min(k, n)/(2 n² w), by isolating
observations. So its loss is at least a multiple of min(k, n), up to a constant (`many_lose`). -/

open MeasureTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open ClosePair GeneralPilot SharpRisk BinNumber CountCurve FrequencyRule

variable {n k : ℕ} {f : ℝ → ℝ} {w a b F M s τ : ℝ} {X : Fin n → ℝ}

theorem pts_empty (X : Fin n → ℝ) (a : ℝ) : pts X a a = 0 := by
  rw [pts, card_eq_zero, inside, filter_eq_empty_iff]
  intro i _ hi; simp only [Set.Ico_self, Set.mem_empty_iff_false] at hi

/-- **A partition that isolates about j observations.** -/
theorem isolate_some (hw : 0 < w) (hwn : w ≤ 1/n) (hX : Tame f M s X) {j : ℕ} (h1 : 2*j+2 ≤ k)
    (h2 : k*w ≤ 1) (hj : (j:ℝ) + 2*M ≤ pts X 0 1) :
    ∃ l, Chain w 0 1 l ∧ l.length = k ∧ ((j:ℝ) - 2*M)/(n^2*w) ≤ total (gain X) l := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hX.few 0 0 le_rfl le_rfl zero_le_one (by simp))
  have h0 : (0:ℝ) ≤ 1/w := by positivity
  have hK : k ≤ ⌊1/w⌋₊ := Nat.le_floor (by rwa [le_div_iff₀ hw])
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (1/w)
  rw [le_div_iff₀ hw] at f1
  rw [div_lt_iff₀ hw] at f2
  obtain ⟨m, hm⟩ : ∃ m, ⌊1/w⌋₊ = m+1 := ⟨⌊1/w⌋₊-1, by omega⟩
  rw [hm] at f1 f2 hK
  push_cast at f1 f2
  let P (q : ℕ) : Prop := pts X 0 (q*w) ≤ j
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = Nat.findGreatest P m := ⟨_, rfl⟩
  have hqm : q ≤ m := hq ▸ Nat.findGreatest_le m
  have hP : P q := by
    rw [hq]
    exact Nat.findGreatest_spec (Nat.zero_le m) (by simp only [P, Nat.cast_zero, zero_mul, pts_empty]; omega)
  have hqm' : (q:ℝ) ≤ m := by exact_mod_cast hqm
  have hroom : (q:ℝ)*w + w ≤ 1 := by nlinarith
  have hqw : (q:ℝ)*w ≤ 1 := by linarith
  have hcell (u v : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 1) (h3 : v - u ≤ w) : (pts X u v:ℝ) ≤ M :=
    hX.few u v h0 h1 h2 (h3.trans hwn)
  -- the points to the left of q w
  have hleft : (j:ℝ) - M ≤ pts X 0 (q*w) := by
    rcases Nat.lt_or_ge q m with hlt | hge
    · have hn : ¬P (q+1) := by
        rw [hq]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      have h3 : j < pts X 0 ((q+1:ℕ)*w) := not_le.mp hn
      have h4 : ((q+1:ℕ):ℝ)*w ≤ 1 := by push_cast; linarith
      have h5 := pts_add (X := X) (show 0 ≤ (q:ℝ)*w by positivity)
        (show (q:ℝ)*w ≤ (q+1:ℕ)*w by gcongr; omega)
      have h6 := hcell (q*w) ((q+1:ℕ)*w) (by positivity) (by gcongr; omega) h4 (by push_cast; linarith)
      have h7 : (j:ℝ) < pts X 0 ((q+1:ℕ)*w) := by exact_mod_cast h3
      linarith
    · have e : q = m := le_antisymm hqm hge
      have h5 := pts_add (X := X) (show 0 ≤ (q:ℝ)*w by positivity) hqw
      have h6 := pts_add (X := X) (show (q:ℝ)*w ≤ q*w + w by linarith) hroom
      have h7 := hcell (q*w) (q*w+w) (by positivity) (by linarith) hroom (by linarith)
      have h8 := hcell (q*w+w) 1 (by positivity) hroom le_rfl (by rw [e]; linarith)
      linarith
  have hw1 : 1 ≤ k := by omega
  rcases Nat.eq_zero_or_pos q with h | h
  · obtain ⟨l, a1, a2, a3⟩ := split_one hw (gain_splits X) k 0 1 hw1 (by linarith)
    refine ⟨l, a1, a2, le_trans ?_ (le_trans (gain_nonneg (X := X) (e := (0, 1)) zero_le_one) a3)⟩
    rw [h, Nat.cast_zero, zero_mul, pts_empty, Nat.cast_zero] at hleft
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨p, rfl⟩ : ∃ p, q = p+1 := ⟨q-1, by omega⟩
  obtain ⟨l, a1, a2, a3⟩ := grid (X := X) hw p 0 ((p+1:ℕ)*w) (by push_cast; linarith)
  have hinner : (j:ℝ) - 2*M ≤ pts X 0 (0+p*w) := by
    rw [zero_add]
    have h5 := pts_add (X := X) (show 0 ≤ (p:ℝ)*w by positivity)
      (show (p:ℝ)*w ≤ (p+1:ℕ)*w by gcongr; omega)
    have h6 := hcell (p*w) ((p+1:ℕ)*w) (by positivity) (by gcongr; omega) hqw (by push_cast; linarith)
    linarith
  have hval : ((j:ℝ) - 2*M)/(n^2*w) ≤ total (gain X) l := le_trans (by gcongr) a3
  -- the last bin
  rcases a1.compress (X := X) hw with rfl | ⟨r, l', b1, b2, b3, b4, b5⟩
  · simp at a2
  have hPp : pts X 0 ((p+1:ℕ)*w) ≤ j := hP
  have c1 : l'.length + 1 ≤ 2*j+1 := by split_ifs at b3 <;> omega
  have hc := (a1.cap_ge hw).2
  have hB := Chain.cons b1 b2
  have hlastbin : Chain w (((p+1:ℕ):ℝ)*w) 1 [(((p+1:ℕ):ℝ)*w, 1)] := .cons (by linarith) (.nil _)
  have hT := hB.append hlastbin
  have hcap : k ≤ cap w (((0, r)::l') ++ [(((p+1:ℕ):ℝ)*w, 1)]) := by
    have g : m + 1 - (p+1) ≤ ⌊(1 - ((p+1:ℕ):ℝ)*w)/w⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hw, Nat.cast_sub (by omega)]; push_cast; linarith
    simp only [cap, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at b5 hc ⊢
    omega
  obtain ⟨l₂, d1, d2, d3⟩ := hT.refine hw (gain_splits X) k (by simp; omega) hcap
  refine ⟨l₂, d1, d2, hval.trans (b4.trans (le_trans ?_ d3))⟩
  rw [total_append]
  have := gain_nonneg (X := X) (e := (((p+1:ℕ):ℝ)*w, 1)) (by simpa using hqw)
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢; linarith

/-- The loss is at least the score, up to 2F. -/
theorem loss_score {c : Fin (k+1) → ℝ} (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hc : BinNumber.Cuts c) :
    -score X (cutBins c) - 2*F ≤ histLoss f X (cutBins c) := by
  have h1 := gap_sum (X := X) h hc
  have h2 : -score X (cutBins c) - F ≤ gapOf f X (cutBins c)/2 := by
    rw [h1, score_eq hc, neg_neg]
    have key (j : Fin k) : sampleMass X (c j.castSucc) (c j.succ)^2/(c j.succ - c j.castSucc) -
        F*sampleMass X (c j.castSucc) (c j.succ) ≤ sampleMass X (c j.castSucc) (c j.succ)/
          (c j.succ - c j.castSucc)*massErr f X (c j.castSucc) (c j.succ) := by
      have hl := sub_pos.mpr (hc.lt j)
      obtain ⟨p0, p1⟩ := true_mass h hF (hc.mem j.castSucc).1 (hc.lt j).le (hc.mem j.succ).2
      set a := c j.castSucc
      set b := c j.succ
      have u0 : 0 ≤ sampleMass X a b := by rw [mass_pts]; positivity
      have h3 : (prim f b - prim f a)/(b-a) ≤ F := by rw [div_le_iff₀ hl]; exact p1
      have e : sampleMass X a b/(b-a)*massErr f X a b = sampleMass X a b^2/(b-a) -
          (prim f b - prim f a)/(b-a)*sampleMass X a b := by unfold massErr; ring
      rw [e]; gcongr
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left (mass_total hc X) hF0
    linarith
  have h3 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  unfold gapOf at h2
  linarith

/-- **The loss grows with the number of bins.** -/
theorem many_lose {d : Fin (k+1) → ℝ} {u : ℝ} (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w) (hwn : w ≤ 1/n) (hu1 : 1 ≤ u) (hu : (n:ℝ)^2*w ≤ u)
    (hX : Tame f M s X) (hM : 1 ≤ M) (hMn : 4*M ≤ n) (hs : 4*s ≤ 1) (hτ : τ ≤ 1)
    (hd : NearBest w τ X d) (hk : k*w ≤ 1) :
    min (k:ℝ) n ≤ (16+8*F)*(u*M)*(1 + histLoss f X (cutBins d)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ histLoss f X (cutBins d) := histLoss_nonneg _ _ _
  set L := histLoss f X (cutBins d)
  have huM : 1 ≤ u*M := one_le_mul_of_one_le_of_one_le hu1 hM
  have big : ∀ y : ℝ, 0 ≤ y → y ≤ 9 → y ≤ (16+8*F)*(u*M)*(1+L) := fun y _ hy => by
    have h1 : (16+8*F)*1*1 ≤ (16+8*F)*(u*M)*(1+L) := by gcongr; linarith
    linarith
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · refine (min_le_left _ _).trans (big k (by positivity) ?_)
    have : (k:ℝ) ≤ 2 := by exact_mod_cast hk2.le
    linarith
  obtain ⟨j, hj⟩ : ∃ j, j = min ((k-2)/2) (n/4) := ⟨_, rfl⟩
  have hjk : 2*j+2 ≤ k := by omega
  have hjn : 4*(j:ℝ) ≤ n := by exact_mod_cast (show 4*j ≤ n by omega)
  have hr : min (k:ℝ) n ≤ 4*j+4 := by
    rcases le_total ((k-2)/2) (n/4) with h1 | h1
    · refine (min_le_left _ _).trans ?_
      exact_mod_cast (show k ≤ 4*j+4 by omega)
    · refine (min_le_right _ _).trans ?_
      exact_mod_cast (show n ≤ 4*j+4 by omega)
  have hall : (3/4)*(n:ℝ) ≤ pts X 0 1 := by
    have h1 := (abs_le.mp (hX.close 0 1 le_rfl zero_le_one le_rfl)).1
    have h2 : prim f 1 - prim f 0 = 1 := by simp [prim, h.mass]
    rw [massErr, h2, mass_pts] at h1
    have h3 : 3/4 ≤ (pts X 0 1:ℝ)/n := by linarith
    rwa [le_div_iff₀ hn'] at h3
  obtain ⟨l, l1, l2, l3⟩ := isolate_some hw hwn hX hjk hk (by linarith)
  obtain ⟨e, b1, b2⟩ := to_cuts l1 l2
  have h4 := hd.best e b1
  have h5 := gain_cuts (b1.cuts hw) X
  rw [b2] at h5
  have h6 := loss_score (X := X) h hF0 hF (hd.wide.cuts hw)
  have h7 : ((j:ℝ) - 2*M)/(n^2*w) ≤ L + 2*F + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at h7
  have h8 : (L + 2*F + 1)*(n^2*w) ≤ (L+2*F+1)*u := by gcongr
  have h9 : (L+2*F+1)*u ≤ (L+2*F+1)*(u*M) := by gcongr; exact le_mul_of_one_le_right (by linarith) hM
  have h10 : M ≤ u*M := le_mul_of_one_le_left (by linarith) hu1
  have h11 : 0 ≤ F*(u*M)*L := by positivity
  have h12 : 0 ≤ u*M*L := by positivity
  have e : (16+8*F)*(u*M)*(1+L) = 16*(u*M) + 8*F*(u*M) + 16*(u*M*L) + 8*(F*(u*M)*L) := by ring
  have e2 : (L+2*F+1)*(u*M) = u*M*L + 2*F*(u*M) + u*M := by ring
  rw [e]; linarith

/-- Every histogram with k bins loses at least a multiple of 1/k². -/
theorem least_bias (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) :
    ∃ a > 0, ∀ {n k : ℕ} {w : ℝ} (X : Fin n → ℝ) (d : Fin (k+1) → ℝ), 0 < w → 0 < k → WideCuts w d →
      a/k^2 ≤ histLoss f X (cutBins d) := by
  have hI : 0 < FewKnots.slopeI f := Tolerance.slopeInt_pos h hne
  have hS : 0 < (FewKnots.slopeI f)^3/12 := by positivity
  obtain ⟨m, hm, H⟩ := bias_lower h hF (half_pos hS)
  refine ⟨(FewKnots.slopeI f)^3/24/(m+1)^2, by positivity, fun {n k w} X d hw hk hd => ?_⟩
  obtain ⟨l, h1, h2, -, h4⟩ := fit_chain h hw hd X
  have h5 := H w 0 l hw le_rfl h1
  have h6 : 0 ≤ total (noise (ext f) X) l := h1.total_nonneg hw.le fun e he => noise_nonneg he
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h7 : ((max (longs 0 l + 1) m : ℕ):ℝ) ≤ (m+1)*k := by
    have := longs_le 0 l
    rw [h2] at this
    have g : max (longs 0 l + 1) m ≤ (m+1)*k := by
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    exact_mod_cast g
  have h8 : (0:ℝ) < (max (longs 0 l + 1) m : ℕ) := by
    exact_mod_cast lt_of_lt_of_le hm (le_max_right _ _)
  rw [h4]
  calc _ = ((FewKnots.slopeI f)^3/12 - (FewKnots.slopeI f)^3/12/2)/((m+1)*k)^2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
    _ ≤ _ := h5
    _ ≤ _ := by linarith

end OracleCount.ShortBins
