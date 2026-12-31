import Greedy.GrownCluster
import Greedy.GrownPoor

/-!
# Noise and scores of all bins at very small least widths

`tame_ls`, `tame_log`: on the two events of GrownCluster.lean the hypotheses `Tame` hold with
Δ = 1/(n^2 w) for least squares and Δ = log(1/(nw))/n for the likelihood, if w ≤ n^(-1-ε).
-/

open MeasureTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised OracleCount.TautString OracleCount.StringSlope

variable {f : ℝ → ℝ} {n : ℕ} {Y : Fin n → ℝ} {b B K : ℝ}

theorem cut_walls (c : Cut (List.ofFn Y)) : loCdf Y c.x ≤ (c.k:ℝ)/n ∧ (c.k:ℝ)/n ≤ upCdf Y c.x := by
  have h1 : (((List.ofFn Y).countP fun y => y < c.x : ℕ):ℝ) ≤ c.k := by exact_mod_cast c.below
  have h2 : (c.k:ℝ) ≤ ((List.ofFn Y).countP fun y => y ≤ c.x : ℕ) := by exact_mod_cast c.above
  rw [GrownTree.countP_ofFn] at h1 h2
  unfold loCdf upCdf
  constructor <;> gcongr

theorem err_gap {l r : Cut (List.ofFn Y)} (h0 : 0 ≤ l.x) (hlr : l.x ≤ r.x) (h1 : r.x ≤ 1) :
    |err (ext f) l r| ≤ gapErr f Y l.x r.x := by
  have e1 := SharpCount.prim_ext (f := f) (x := l.x) ⟨h0, hlr.trans h1⟩
  have e2 := SharpCount.prim_ext (f := f) (x := r.x) ⟨h0.trans hlr, h1⟩
  have a1 := (abs_le.mp (gam_le_gapErr (f := f) (X := Y) (y := l.x) (z := r.x) true false)).2
  have a2 := (abs_le.mp (gam_le_gapErr (f := f) (X := Y) (y := l.x) (z := r.x) false true)).1
  simp only [gam, ite_true, Bool.false_eq_true, ite_false] at a1 a2
  have hl := cut_walls l
  have hr := cut_walls r
  rw [err, mass_eq, e1, e2, abs_le]
  constructor <;> linarith [hl.1, hl.2, hr.1, hr.2]

theorem count_gap {l r : Cut (List.ofFn Y)} (hn : 0 < n) (hlr : l.x ≤ r.x) :
    r.k - l.k ≤ TautString.cnt Y (Icc l.x r.x) := by
  have e : StringSlope.cnt Y l.x r.x = TautString.cnt Y (Icc l.x r.x) := by
    classical
    simp only [StringSlope.cnt, TautString.cnt]
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simp only [indicator_apply]
  have h := cnt_eq (X := Y) hn hlr
  have hl := cut_walls l
  have hr := cut_walls r
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ((r.k:ℝ) - l.k)/n ≤ StringSlope.cnt Y l.x r.x / n := by
    rw [h, sub_div]; linarith [hl.1, hr.2]
  rw [div_le_div_iff_of_pos_right hn', e] at h1
  have h2 : r.k ≤ TautString.cnt Y (Icc l.x r.x) + l.k := by
    have : (r.k:ℝ) ≤ TautString.cnt Y (Icc l.x r.x) + l.k := by linarith
    exact_mod_cast this
  omega

/-- The noise of all bins, from the bound for all intervals. -/
theorem noise_all (hf : H1Density f) (hS : Shape (ext f) b B K) (hn : 3 ≤ n) (hG : GridErr f n Y)
    {l r : Cut (List.ofFn Y)} (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) :
    err (ext f) l r^2 ≤ 3200*B^2*(B*(r.x-l.x)*(Real.log n/n) + (Real.log n/n)^2) := by
  have hB := hS.one_le
  have hl : 0 ≤ Real.log n/n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have := Real.log_nonneg this
    positivity
  have h2 := (err_gap (f := f) h0 hlr.le h1).trans (hG.gapErr hf (M := B) (fun x hx => by
    rw [← ext_eq (f := f) hx]; exact hS.upper x hx) hB hn h0 hlr.le h1)
  have hp : ∫ x in l.x..r.x, f x = prim (ext f) r.x - prim (ext f) l.x := by
    rw [SharpCount.prim_ext ⟨h0, hlr.le.trans h1⟩, SharpCount.prim_ext ⟨h0.trans hlr.le, h1⟩,
      prim_diff hf h0 hlr.le h1]
  rw [hp] at h2
  have p1 := hS.prim_high h0 hlr.le h1
  have p0 := hS.prim_low h0 hlr.le h1
  have hw := sub_pos.mpr hlr
  have p2 : 0 ≤ prim (ext f) r.x - prim (ext f) l.x := (mul_nonneg hS.pos.le hw.le).trans p0
  set p := prim (ext f) r.x - prim (ext f) l.x
  unfold errBound at h2
  set ℓ := Real.log n/n
  have hs := Real.sq_sqrt (show 0 ≤ p*ℓ by positivity)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  refine h3.trans ?_
  have h4 : (√(p*ℓ)+ℓ)^2 ≤ 2*(p*ℓ+ℓ^2) := by nlinarith [sq_nonneg (√(p*ℓ)-ℓ)]
  calc _ = 1600*B^2*(√(p*ℓ)+ℓ)^2 := by ring
    _ ≤ 1600*B^2*(2*(B*(r.x-l.x)*ℓ+ℓ^2)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

/-- The mass of a bin of width at most log n/n. -/
theorem mass_short (hf : H1Density f) (hS : Shape (ext f) b B K) (hn : 3 ≤ n) (hG : GridErr f n Y)
    {l r : Cut (List.ofFn Y)} (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1)
    (hw : r.x-l.x ≤ Real.log n/n) : mass l r ≤ 81*B^2*(Real.log n/n) := by
  have hB := hS.one_le
  have hN := noise_all hf hS hn hG h0 hlr h1
  have p1 := hS.prim_high h0 hlr.le h1
  have hw0 := sub_pos.mpr hlr
  set ℓ := Real.log n/n
  have hl : 0 < ℓ := hw0.trans_le hw
  have h2 : err (ext f) l r^2 ≤ (80*B^2*ℓ)^2 := by
    refine hN.trans ?_
    have a1 : B*(r.x-l.x)*ℓ ≤ B*ℓ*ℓ := by gcongr
    calc _ ≤ 3200*B^2*(B*ℓ*ℓ+ℓ^2) := by gcongr
      _ = 3200*B^2*ℓ^2*(B+1) := by ring
      _ ≤ 3200*B^2*ℓ^2*(2*B^2) := by gcongr; nlinarith
      _ = _ := by ring
  have h3 := (abs_le.mp (abs_le_of_sq_le_sq h2 (by positivity))).2
  have h4 : B*(r.x-l.x) ≤ B^2*ℓ := by
    calc _ ≤ B*ℓ := by gcongr
      _ ≤ _ := by gcongr; nlinarith
  unfold err at h3
  linarith

section scores
variable {N : ℕ} {L W C₁ ε : ℝ}

/-- N observations in width W/n, in the units of the likelihood. -/
theorem log_short (hB : 1 ≤ B) (hL : 0 < L) (hW : 0 < W) {D : ℝ} (h1 : -Real.log W ≤ D)
    (hD0 : 0 < D) (hN : (N:ℝ) ≤ C₁*L)
    (h2 : 2 ≤ N → (N:ℝ)*Real.exp (-(4*L/(N-1))) ≤ 6*B*W) :
    2*N*Real.log (N/W) ≤ 2*D + (2*C₁*Real.log (6*B)+16)*L := by
  have hlB : 0 ≤ Real.log (6*B) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ C₁ := by
    by_contra h
    have : C₁*L < 0 := mul_neg_of_neg_of_pos (not_le.mp h) hL
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rcases (by omega : N = 0 ∨ N = 1 ∨ 2 ≤ N) with rfl | rfl | h
  · simp; positivity
  · rw [Nat.cast_one, one_div, Real.log_inv]
    have : 0 ≤ (2*C₁*Real.log (6*B)+16)*L := by positivity
    linarith
  · have hN2 : (2:ℝ) ≤ N := by exact_mod_cast h
    have a1 : (N:ℝ)/W ≤ 6*B*Real.exp (4*L/(N-1)) := by
      have := h2 h
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      rw [div_le_iff₀ hW]; linarith
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a2
    have a3 : 2*N*(4*L/(N-1)) ≤ 16*L := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have a4 : 2*N*Real.log (6*B) ≤ 2*(C₁*L)*Real.log (6*B) := by gcongr
    calc _ ≤ 2*N*(Real.log (6*B) + 4*L/(N-1)) := by gcongr
      _ = 2*N*Real.log (6*B) + 2*N*(4*L/(N-1)) := by ring
      _ ≤ _ := by linarith

/-- N observations in width W/n, in the units of least squares. -/
theorem ls_short (hB : 1 ≤ B) (hε : 0 < ε) (hL : 0 < L) (hW : 0 < W) {D : ℝ} (h1 : 1/W ≤ D)
    (hD : Real.exp (ε*L) ≤ D) (hC : 0 ≤ C₁) (hN : (N:ℝ) ≤ C₁*L)
    (h2 : 2 ≤ N → (N:ℝ)*Real.exp (-(4*L/(N-1))) ≤ 6*B*W) :
    (N:ℝ)^2/W ≤ ((1+8/ε)^2 + 12*B*C₁/ε)*D := by
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have t1 : 0 ≤ 12*B*C₁/ε*D := by positivity
  have t2 : 0 ≤ (1+8/ε)^2*D := by positivity
  rcases le_or_gt (N:ℝ) (1+8/ε) with h | h
  · calc (N:ℝ)^2/W = N^2*(1/W) := by ring
      _ ≤ (1+8/ε)^2*D := by gcongr
      _ ≤ _ := by linarith
  · have h8 : 0 < 8/ε := by positivity
    have hN1 : (1:ℝ) < N := by linarith
    have hN2 : 2 ≤ N := by exact_mod_cast hN1
    have a0 : 4*L/((N:ℝ)-1) ≤ ε*L/2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 8 ≤ ε*((N:ℝ)-1) := by
        rw [mul_comm, ← div_le_iff₀ hε]; linarith
      nlinarith
    have a1 : (N:ℝ)/W ≤ 6*B*Real.exp (ε*L/2) := by
      have := h2 hN2
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      rw [div_le_iff₀ hW]
      have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a0) (show 0 ≤ 6*B*W by positivity)
      linarith
    have a2 : L ≤ 2/ε*Real.exp (ε*L/2) := by
      have := Real.add_one_le_exp (ε*L/2)
      calc L = 2/ε*(ε*L/2) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have a3 : Real.exp (ε*L/2)*Real.exp (ε*L/2) = Real.exp (ε*L) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (N:ℝ)^2/W = N*(N/W) := by ring
      _ ≤ (C₁*(2/ε*Real.exp (ε*L/2)))*(6*B*Real.exp (ε*L/2)) := by
          refine mul_le_mul (hN.trans (by gcongr)) a1 (by positivity) (by positivity)
      _ = 12*B*C₁/ε*(Real.exp (ε*L/2)*Real.exp (ε*L/2)) := by ring
      _ ≤ 12*B*C₁/ε*D := by rw [a3]; gcongr
      _ ≤ _ := by linarith
end scores

/-- What a short bin contains. -/
theorem short_count (hf : H1Density f) (hS : Shape (ext f) b B K) (hn : 3 ≤ n) (hG : GridErr f n Y)
    (hC : Spaced n (6*B) Y) {l r : Cut (List.ofFn Y)} (h0 : 0 ≤ l.x) (hlr : l.x < r.x)
    (h1 : r.x ≤ 1) (hw : r.x-l.x ≤ Real.log n/n) :
    ∃ N : ℕ, (r.k:ℝ) - l.k = N ∧ (N:ℝ) ≤ 81*B^2*Real.log n ∧
      (2 ≤ N → (N:ℝ)*Real.exp (-(4*Real.log n/(N-1))) ≤ 6*B*(n*(r.x-l.x))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm := mass_short hf hS hn hG h0 hlr h1 hw
  have hm0 := mass_nonneg hlr
  have hlen : ((List.ofFn Y).length:ℝ) = n := by simp
  unfold mass at hm hm0
  rw [hlen] at hm hm0
  have hk : l.k ≤ r.k := by
    have : (0:ℝ) ≤ (r.k:ℝ)-l.k := by
      by_contra h
      exact absurd hm0 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp h) hn'))
    exact_mod_cast sub_nonneg.mp this
  refine ⟨r.k-l.k, by push_cast [hk]; ring, ?_, fun h2 =>
    hC l.x r.x h0 hlr.le h1 _ h2 (count_gap (by omega) hlr.le)⟩
  rw [div_le_iff₀ hn'] at hm
  push_cast [hk]
  refine hm.trans (le_of_eq ?_); field_simp

/-- The two bounds of `Tame` follow from the bound for the scores. -/
theorem tame_of (hf : H1Density f) (hS : Shape (ext f) b B K) (hn : 3 ≤ n) (hG : GridErr f n Y)
    {s : Cut (List.ofFn Y) → Cut (List.ofFn Y) → ℝ} {w ε D C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hD : ε*Real.log n ≤ D) (hw : w ≤ Real.log n/n) (hC : 6400*B^3/ε ≤ C)
    (hs : ∀ l r : Cut (List.ofFn Y), 0 ≤ l.x → r.x ≤ 1 → w ≤ r.x-l.x → r.x-l.x ≤ Real.log n/n →
      l.x < r.x → s l r ≤ C*D) : Tame (ext f) s w (Real.log n/n) C (D/n) := by
  have hB := hS.one_le
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hB3 : 1 ≤ B^3 := one_le_pow₀ hB
  have hlen : ((List.ofFn Y).length:ℝ) = n := by simp
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have key : 6400*B^3*(Real.log n/n) ≤ C*(D/n) := by
    calc 6400*B^3*(Real.log n/n) = 6400*B^3/ε*(ε*Real.log n/n) := by field_simp
      _ ≤ C*(D/n) := by gcongr
  have hl : 0 < Real.log n/n := by positivity
  refine ⟨?_, by positivity, hl, ?_, hw, fun l r h0 h1 h2 => ?_, fun l r h0 h1 h2 h3 h4 => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hC
    rw [le_div_iff₀ hε]; linarith
  · refine le_trans ?_ key
    exact le_mul_of_one_le_left hl.le (by linarith)
  · have hlr : l.x < r.x := by linarith
    refine (noise_all hf hS hn hG h0 hlr h1).trans ?_
    set ℓ := Real.log n/n
    have hwd := sub_pos.mpr hlr
    calc _ = 3200*B^2*(B*(r.x-l.x)*ℓ+ℓ*ℓ) := by ring
      _ ≤ 3200*B^2*(B*(r.x-l.x)*ℓ+B*(r.x-l.x)*ℓ) := by
          gcongr; nlinarith
      _ = 6400*B^3*ℓ*(r.x-l.x) := by ring
      _ ≤ _ := by gcongr
  · rw [hlen]
    refine (hs l r h0 h1 h2 h3.le h4).trans (le_of_eq ?_); field_simp
  · refine (mass_short hf hS hn hG h0 h4 h1 h3.le).trans (le_trans ?_ key)
    have : B^2 ≤ B^3 := pow_le_pow_right₀ hB (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le

theorem tame_ls (hf : H1Density f) (hS : Shape (ext f) b B K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ Y : Fin n → ℝ, GridErr f n Y → Spaced n (6*B) Y → ∀ w : ℝ, 0 < w →
      w ≤ Real.log n/n → Real.exp (ε*Real.log n) ≤ 1/(n*w) →
        Tame (ext f) (lsScore (X := List.ofFn Y)) w (Real.log n/n) C (1/(n*w)/n) := by
  have hB := hS.one_le
  refine ⟨max (6400*B^3/ε) ((1+8/ε)^2 + 12*B*(81*B^2)/ε), fun n hn Y hG hC w hw hwl hD => ?_⟩
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hD0 : 0 < 1/(n*w) := by positivity
  refine tame_of hf hS hn hG hε hε1 (by linarith [Real.add_one_le_exp (ε*Real.log n)]) hwl
    (le_max_left _ _) fun l r h0 h1 h2 h3 h4 => ?_
  obtain ⟨N, e, n1, n2⟩ := short_count hf hS hn hG hC h0 h4 h1 h3
  have hwd := sub_pos.mpr h4
  have := ls_short (W := n*(r.x-l.x)) hB hε hL (by positivity) (one_div_le_one_div_of_le
    (by positivity) (by gcongr)) hD (by positivity) n1 n2
  have e2 : lsScore l r = (N:ℝ)^2/(n*(r.x-l.x)) := by unfold lsScore; rw [e]; simp
  rw [e2]
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0.le)

theorem tame_log (hf : H1Density f) (hS : Shape (ext f) b B K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ Y : Fin n → ℝ, GridErr f n Y → Spaced n (6*B) Y → ∀ w : ℝ, 0 < w →
      w ≤ Real.log n/n → ε*Real.log n ≤ Real.log (1/(n*w)) →
        Tame (ext f) (logScore (X := List.ofFn Y)) w (Real.log n/n) C (Real.log (1/(n*w))/n) := by
  have hB := hS.one_le
  have hlB : 0 ≤ Real.log (6*B) := Real.log_nonneg (by linarith)
  refine ⟨max (6400*B^3/ε) (2 + (2*(81*B^2)*Real.log (6*B)+16)/ε),
    fun n hn Y hG hC w hw hwl hD => ?_⟩
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hD0 : 0 < Real.log (1/(n*w)) := lt_of_lt_of_le (by positivity) hD
  refine tame_of hf hS hn hG hε hε1 hD hwl
    (le_max_left _ _) fun l r h0 h1 h2 h3 h4 => ?_
  obtain ⟨N, e, n1, n2⟩ := short_count hf hS hn hG hC h0 h4 h1 h3
  have hwd := sub_pos.mpr h4
  have := log_short (W := n*(r.x-l.x)) hB hL (by positivity) (D := Real.log (1/(n*w)))
    (by rw [one_div, Real.log_inv, neg_le_neg_iff]; exact Real.log_le_log (by positivity) (by gcongr))
    hD0 n1 n2
  have e2 : logScore l r = 2*N*Real.log (N/(n*(r.x-l.x))) := by
    unfold logScore height; rw [e]; congr 2; simp [div_div]
  rw [e2]
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0.le))
  have h5 : (2*(81*B^2)*Real.log (6*B)+16)*Real.log n ≤
      (2*(81*B^2)*Real.log (6*B)+16)/ε*Real.log (1/(n*w)) := by
    calc _ = (2*(81*B^2)*Real.log (6*B)+16)/ε*(ε*Real.log n) := by field_simp
      _ ≤ _ := by gcongr
  linarith

end GrownTree
