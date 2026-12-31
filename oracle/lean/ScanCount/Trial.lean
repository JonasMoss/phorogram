import ScanCount.Cell
import ScanCount.Match
import ShortBins.Grid
import Mathlib.Tactic

/-! # A good partition with any given number of bins -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The score of a partition in units of 1/d², without the part common to all partitions. -/
def rr (f : ℝ → ℝ) (X : Fin n → ℝ) (d : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  d^2*ShortBins.total (ShortBins.bias f) l - d^2*ShortBins.total (ShortBins.noise f X) l +
    2*(d^2*ShortBins.total (cen f X) l)

theorem rr_gain (hf : Continuous f) (hn : 0 < n) {w : ℝ} (hw : 0 < w) (h : Chain w 0 1 l) (d : ℝ) :
    rr f X d l = d^2*(ShortBins.square f (0, 1) - ShortBins.total (ShortBins.gain X) l + 2*com f X) := by
  rw [h.gain_eq hw hf, Chain.risk_cen h hw hf hn, rr]; ring

/-- **A partition that follows a plan.** -/
theorem Reg.follow (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {J : ℕ} {α v u y : ℕ → ℝ} {ζ : ℝ}
    (hζ : 0 < ζ) (hp : Plan f g J α v u y ζ) : ∀ i ≤ J, ∀ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ ε ∧ ∀ X, ∃ l, Chain (w n) 0 ((i:ℝ)/J) l ∧
        (l.length:ℝ) ≤ dd w n*(∑ j ∈ Finset.range i, 1/(J:ℝ)*(u j + y j)) + i ∧
        dd w n^2*ShortBins.total (ShortBins.bias f) l ≤ (∑ j ∈ Finset.range i, 1/(J:ℝ)*(α j/u j^2)) + ε ∧
        (∑ j ∈ Finset.range i, 1/(J:ℝ)*(v j*y j)) - ε - Y X ≤
          dd w n^2*ShortBins.total (ShortBins.noise f X) l := by
  intro i
  induction i with
  | zero =>
    intro _ ε hε
    refine Eventually.of_forall fun n => ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, by simpa using hε.le,
      fun X => ⟨[], by simpa using Chain.nil (w := w n) 0, by simp, by simpa using hε.le, by simpa using hε.le⟩⟩
  | succ i ih =>
    intro hi ε hε
    have hJ : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have e : ((i+1:ℕ):ℝ)/J - (i:ℝ)/J = 1/J := by push_cast; ring
    have hlt : (i:ℝ)/J < ((i+1:ℕ):ℝ)/J := by have : 0 < 1/(J:ℝ) := by positivity
                                             linarith
    have h1 : ((i+1:ℕ):ℝ)/J ≤ 1 := by rw [div_le_one hJ]; exact_mod_cast hi
    filter_upwards [ih (by omega) (ε/2) (half_pos hε), h.cell hw (A := (i:ℝ)/J) (B := ((i+1:ℕ):ℝ)/J)
      (by positivity) hlt h1 hζ (hp.top i hi) (hp.v_nonneg i hi) (hp.low i hi) (hp.u_pos i hi)
      (hp.y_nonneg i hi) (hp.y_le i hi) (half_pos hε)] with n ⟨Y, y1, y2, y3, y4⟩ ⟨Z, z1, z2, z3, z4⟩
    refine ⟨fun X => Y X + Z X, fun X => add_nonneg (y1 X) (z1 X), y2.add z2, ?_, fun X => ?_⟩
    · rw [integral_add y2 z2]; linarith
    · obtain ⟨l, l1, l2, l3, l4⟩ := y4 X
      obtain ⟨m, m1, m2, m3, m4⟩ := z4 X
      rw [e] at m2 m3 m4
      refine ⟨l ++ m, l1.append m1, ?_, ?_, ?_⟩
      · rw [List.length_append, Finset.sum_range_succ, mul_add]; push_cast; linarith
      · rw [ShortBins.total_append, Finset.sum_range_succ, mul_add]; linarith
      · rw [ShortBins.total_append, Finset.sum_range_succ, mul_add]; linarith

set_option maxHeartbeats 1000000 in
/-- **Every number of bins between δ and M units has a good partition.** -/
theorem Reg.trial (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {δ M η : ℝ} (hδ : 0 < δ) (hM : δ ≤ M)
    (hη : 0 < η) : ∃ P, F ≤ P ∧ ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧
      Integrable Y (sampleLaw f n) ∧ ∫ X, Y X ∂sampleLaw f n ≤ η ∧ ∀ᵐ X ∂sampleLaw f n, ∀ k : ℕ,
        δ ≤ k/dd w n → k/dd w n ≤ M → ∃ p, F ≤ 2*p ∧ p ≤ P ∧ ∃ l, Chain (w n) 0 1 l ∧ l.length = k ∧
          rr f X (dd w n) l ≤ curve f g p - p*(k/dd w n) + η + Y X := by
  have hF := h.F_pos
  have hM0 : 0 < M := hδ.trans_le hM
  obtain ⟨P, hP, J, hJ, ζ, hζ, hplan⟩ := h.exists_plan (δ := δ/2) (M := M) (η := η/8) (by positivity)
    (by linarith) (by positivity)
  have hP0 : 0 < P := by linarith
  refine ⟨P, hP, ?_⟩
  set s := η/(8*P) with hs
  have hs0 : 0 < s := by positivity
  set R := ⌈M/s⌉₊ with hR
  have hmesh : ∀ i : ℕ, ∃ p α v u y, δ/2 + i*s ≤ M → F ≤ 2*p ∧ p ≤ P ∧ Plan f g J α v u y ζ ∧
      mid J (fun j => u j + y j) = δ/2 + i*s ∧ mid J (fun j => α j/u j^2) ≤ P*M ∧
        mid J (fun j => α j/u j^2) - mid J (fun j => v j*y j) ≤ curve f g p - p*(δ/2 + i*s) + η/8 := fun i => by
    by_cases hi : δ/2 + i*s ≤ M
    · obtain ⟨p, p1, p2, α, v, u, y, p3⟩ := hplan (δ/2 + i*s) (by linarith [show 0 ≤ (i:ℝ)*s by positivity]) hi
      exact ⟨p, α, v, u, y, fun _ => ⟨p1, p2, p3⟩⟩
    · exact ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' hi⟩
  choose p α v u y hq using hmesh
  -- one good partition for every point of the mesh
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (R+1), δ/2 + i*s ≤ M →
      ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ min (η/8) (η/(2*(R+1))) ∧ ∀ X, ∃ l, Chain (w n) 0 1 l ∧
        (l.length:ℝ) ≤ dd w n*(δ/2+i*s) + J ∧
        dd w n^2*ShortBins.total (ShortBins.bias f) l ≤ mid J (fun j => α i j/u i j^2) + min (η/8) (η/(2*(R+1))) ∧
        mid J (fun j => v i j*y i j) - min (η/8) (η/(2*(R+1))) - Y X ≤
          dd w n^2*ShortBins.total (ShortBins.noise f X) l := by
    refine (Filter.eventually_all_finset _).mpr fun i _ => ?_
    by_cases hi : δ/2 + i*s ≤ M
    · obtain ⟨_, _, q1, q2, _⟩ := hq i hi
      filter_upwards [h.follow hw hζ q1 J le_rfl (min (η/8) (η/(2*(R+1)))) (by positivity)] with n hn _
      have e : (J:ℝ)/J = 1 := div_self (by exact_mod_cast hJ.ne')
      rw [e] at hn
      rw [← q2]; exact hn
    · exact Eventually.of_forall fun n h' => absurd h' hi
  set ε := min (η/8) (η/(8*(P*M+η))) with hε
  have hε0 : 0 < ε := by positivity
  have t1 : Tendsto (fun n => J/dd w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (dd_top hw)
  have t2 : Tendsto (fun n => 2*M*(dd w n*w n)) atTop (𝓝 0) := by simpa using (width_zero hw).const_mul (2*M)
  filter_upwards [hev, cross_fact h hw hε0, t1.eventually (gt_mem_nhds (half_pos hδ)), t1.eventually (gt_mem_nhds hs0),
    t2.eventually (gt_mem_nhds one_pos), (dd_top hw).eventually_gt_atTop 0, hw.positive, eventually_gt_atTop 0]
    with n hn ⟨Z, z1, z2, z3, z4⟩ b1 b2 b3 hd hw0 hn0
  set d := dd w n
  set m := min (η/8) (η/(2*(R+1))) with hm
  have hm1 : m ≤ η/8 := min_le_left _ _
  have hchoose : ∀ i : ℕ, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ m ∧ (i ∈ Finset.range (R+1) → δ/2 + i*s ≤ M → ∀ X, ∃ l, Chain (w n) 0 1 l ∧
        (l.length:ℝ) ≤ d*(δ/2+i*s) + J ∧
        d^2*ShortBins.total (ShortBins.bias f) l ≤ mid J (fun j => α i j/u i j^2) + m ∧
        mid J (fun j => v i j*y i j) - m - Y X ≤ d^2*ShortBins.total (ShortBins.noise f X) l) := fun i => by
    by_cases hi : i ∈ Finset.range (R+1) ∧ δ/2 + i*s ≤ M
    · obtain ⟨Y, y1, y2, y3, y4⟩ := hn i hi.1 hi.2
      exact ⟨Y, y1, y2, y3, fun _ _ => y4⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, by simp only [integral_zero]; positivity,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Y y1 y2 y3 y4 using hchoose
  refine ⟨fun X => (∑ i ∈ Finset.range (R+1), Y i X) + Z X,
    fun X => add_nonneg (Finset.sum_nonneg fun i _ => y1 i X) (z1 X),
    (integrable_finsetSum _ fun i _ => y2 i).add z2, ?_, ?_⟩
  · rw [integral_add (integrable_finsetSum _ fun i _ => y2 i) z2, integral_finsetSum _ fun i _ => y2 i]
    have h1 := Finset.sum_le_card_nsmul (Finset.range (R+1)) _ m fun i _ => y3 i
    rw [Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ((R+1:ℕ):ℝ)*m ≤ η/2 := by
      push_cast
      calc ((R:ℝ)+1)*m ≤ (R+1)*(η/(2*(R+1))) := by gcongr; exact min_le_right _ _
        _ = η/2 := by field_simp
    have h3 : ε ≤ η/8 := min_le_left _ _
    linarith
  filter_upwards [z4] with X hX k hk1 hk2
  set κ := (k:ℝ)/d with hκ
  have hkd : (k:ℝ) = d*κ := by rw [hκ]; field_simp
  set r := κ - J/d - δ/2 with hr
  have hr0 : 0 ≤ r := by linarith
  set i := ⌊r/s⌋₊ with hi
  have i1 : (i:ℝ)*s ≤ r := by rw [← le_div_iff₀ hs0]; exact Nat.floor_le (by positivity)
  have i2 : r < (i+1)*s := by rw [← div_lt_iff₀ hs0]; exact Nat.lt_floor_add_one _
  have hJd : 0 ≤ (J:ℝ)/d := by positivity
  have i3 : δ/2 + i*s ≤ M := by linarith
  have i4 : i ∈ Finset.range (R+1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff, hi, hR]
    refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_)
    gcongr; linarith
  obtain ⟨q1, q2, _, _, q3, q4⟩ := hq i i3
  obtain ⟨l, l1, l2, l3, l4⟩ := y4 i i4 i3 X
  have hlen : l.length ≤ k := by
    have : (l.length:ℝ) ≤ k := by
      refine l2.trans ?_
      have : d*(δ/2+i*s) ≤ d*(κ - J/d) := by gcongr; linarith
      rw [hkd]
      have e : d*(κ-J/d) = d*κ - J := by field_simp
      linarith
    exact_mod_cast this
  have hcap : k ≤ ShortBins.cap (w n) l := by
    have h1 := (l1.cap_ge hw0).1
    have h2 : 2*(k:ℝ) ≤ 1/w n := by
      rw [le_div_iff₀ hw0, hkd]
      calc 2*(d*κ)*w n = 2*κ*(d*w n) := by ring
        _ ≤ 2*M*(d*w n) := by gcongr
        _ ≤ 1 := b3.le
    have h3 : (l.length:ℝ) ≤ k := by exact_mod_cast hlen
    rw [sub_zero] at h1
    have : (k:ℝ) ≤ ShortBins.cap (w n) l := by linarith
    exact_mod_cast this
  obtain ⟨l', a1, a2, a3⟩ := l1.refine hw0 (ShortBins.gain_splits X) k hlen hcap
  refine ⟨p i, q1, q2, l', a1, a2, ?_⟩
  have h1 : rr f X d l' ≤ rr f X d l := by
    rw [rr_gain h.dens.cont hn0 hw0 a1, rr_gain h.dens.cont hn0 hw0 l1]
    gcongr
  have h2 := (abs_le.mp (hX l l1)).2
  have hb0 : 0 ≤ d^2*ShortBins.total (ShortBins.bias f) l := by
    refine mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact SharpRisk.bias_nonneg (by linarith [(Chain.mem l1 hw0 e he).2.1])
  have h3 : ε*(d^2*ShortBins.total (ShortBins.bias f) l) ≤ η/8 := by
    calc _ ≤ ε*(P*M+η) := by gcongr; linarith
      _ ≤ η/(8*(P*M+η))*(P*M+η) := by gcongr; exact min_le_right _ _
      _ = η/8 := by field_simp
  have h4 : Y i X ≤ ∑ i ∈ Finset.range (R+1), Y i X :=
    Finset.single_le_sum (f := fun i => Y i X) (fun i _ => y1 i X) i4
  have h5 : ε ≤ η/8 := min_le_left _ _
  have hp0 : 0 ≤ p i := by linarith
  have h6 : p i*κ ≤ p i*(δ/2+i*s) + η/4 := by
    have a : κ - (δ/2+i*s) ≤ 2*s := by linarith
    have b : p i*(κ - (δ/2+i*s)) ≤ P*(2*s) :=
      (mul_le_mul_of_nonneg_left a hp0).trans (mul_le_mul_of_nonneg_right q2 (by positivity))
    have e : P*(2*s) = η/4 := by rw [hs]; field_simp; norm_num
    linarith
  change _ ≤ curve f g (p i) - p i*κ + η + (_ + Z X)
  refine h1.trans ?_
  rw [rr]
  linarith

end OracleCount.ScanCount
