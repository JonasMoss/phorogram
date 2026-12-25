module

public import TameBins.ProfileLawInterface
public import TameBins.ProfileTailsPower
public import TameBins.SparseEndsMain
import Mathlib.Tactic

/-!
# The window of a leading end

At the level `n ψ (A n) = 1` the region is `u > v A n`, and the window is `2 v A n < u < A n / v`.
`window`: all clauses of `Window`. `total_lim`: the limit of `total g / A n`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse (place Frame)
open TameBins.Sparse.Ends
open TameBins.Exhaust (seg)

variable {f : ℝ → ℝ} {e : End} {D : Set ℝ} {a p u v w x V W L : ℝ} {A : ℕ → ℝ} {n : ℕ}

/-! ## Places -/

/-- The start of the places with `X < u < W` in the region `u > V`. -/
def start (e : End) (f : ℝ → ℝ) (n : ℕ) (V X W : ℝ) : ℝ :=
  if e.ρ = 1 then tail (e.psi f) n V - tail (e.psi f) n X else tail (e.psi f) n W

/-- The end of the places with `X < u < W` in the region `u > V`. -/
def stop (e : End) (f : ℝ → ℝ) (n : ℕ) (V X W : ℝ) : ℝ :=
  if e.ρ = 1 then tail (e.psi f) n V - tail (e.psi f) n W else tail (e.psi f) n X

theorem dir_pt (e : End) (u : ℝ) : e.σ * (e.σ * e.pt u) = e.pt u := by
  rw [← mul_assoc, e.sq_dir, one_mul]

theorem dir_sub (e : End) (x : ℝ) : e.σ * (e.σ * x - e.z) = x - e.σ * e.z := by
  rw [mul_sub, ← mul_assoc, e.sq_dir, one_mul]

theorem place_eq (e : End) (f : ℝ → ℝ) (n : ℕ) (hi : IntegrableOn (e.psi f) (Ioi V))
    (hu : V < u) : place (fun x => f (e.σ * x)) n (left e V) (e.σ * e.pt u) =
      if e.ρ = 1 then tail (e.psi f) n V - tail (e.psi f) n u else tail (e.psi f) n u := by
  have he : MeasurableEmbedding fun x : ℝ => e.σ * x := measurableEmbedding_mulLeft₀ e.dir_ne
  have key : ∀ T : Set ℝ, MeasurableSet T → left e V ≤ e.σ * e.pt u →
      Ioc (left e V) (e.σ * e.pt u) = (fun x => e.σ * x) ⁻¹' (e.pt '' T) →
      place (fun x => f (e.σ * x)) n (left e V) (e.σ * e.pt u) = n * ∫ t in T, e.psi f t := by
    intro T hT h1 h2
    rw [place, intervalIntegral.integral_of_le h1, h2,
      (measurePreserving_dir e).setIntegral_preimage_emb he f, e.setIntegral_slice hT]
  have hx : e.σ * e.pt u = e.σ * e.z + Real.exp (e.ρ * u) := by
    rw [← e.mul_pt]; ring
  split_ifs with h
  · have hz : e.z = 0 := by
      rcases e.kind with h3 | h3
      · exact h3.2
      · rw [h] at h3; norm_num at h3
    have h1 : left e V = Real.exp V := by rw [left, ite_eq_left h]
    rw [hz, mul_zero, zero_add, h, one_mul] at hx
    rw [tail_sub hi le_rfl hu.le]
    refine key _ measurableSet_Ioc ?_ ?_
    · rw [h1, hx]; exact Real.exp_le_exp.2 hu.le
    · ext t
      rw [mem_preimage, e.mem_slice, dir_sub, hz, mul_zero, sub_zero, h, one_mul, h1, hx]
      constructor
      · rintro ⟨h2, h3⟩
        have h4 := (Real.exp_pos V).trans h2
        exact ⟨h4, (Real.lt_log_iff_exp_lt h4).2 h2, (Real.log_le_iff_le_exp h4).2 h3⟩
      · rintro ⟨h4, h2, h3⟩
        exact ⟨(Real.lt_log_iff_exp_lt h4).1 h2, (Real.log_le_iff_le_exp h4).1 h3⟩
  · have h' : e.ρ = -1 := e.rho.resolve_left h
    have h1 : left e V = e.σ * e.z := by rw [left, ite_eq_right h]
    rw [h', neg_one_mul] at hx
    rw [tail, ← integral_Ici_eq_integral_Ioi]
    refine key _ measurableSet_Ici ?_ ?_
    · rw [h1, hx]; linarith [Real.exp_pos (-u)]
    · ext t
      rw [mem_preimage, e.mem_slice, dir_sub, h', neg_one_mul, h1, hx, mem_Ici, le_neg]
      constructor
      · rintro ⟨h2, h3⟩
        have h4 := sub_pos.2 h2
        exact ⟨h4, (Real.log_le_iff_le_exp h4).2 (by linarith)⟩
      · rintro ⟨h4, h2⟩
        have := (Real.log_le_iff_le_exp h4).1 h2
        exact ⟨sub_pos.1 h4, by linarith⟩

theorem Power.tail_lt {ψ : ℝ → ℝ} (h : Power ψ p a) (hn : 1 ≤ n) (hx : a ≤ x) (hxy : x < w) :
    tail ψ n w < tail ψ n x := by
  have h1 := h.tail_drop (n := n) hx hxy.le
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have := mul_pos (sub_pos.2 hxy) (mul_pos h2 (h.pos w (hx.trans hxy.le)))
  linarith

theorem Power.tail_lt_iff {ψ : ℝ → ℝ} (h : Power ψ p a) (hn : 1 ≤ n) (hx : a ≤ x) (hw : a ≤ w) :
    tail ψ n w < tail ψ n x ↔ x < w := by
  refine ⟨fun h1 => ?_, h.tail_lt hn hx⟩
  by_contra! h2
  rcases h2.eq_or_lt with h3 | h3
  · rw [h3] at h1; exact h1.false
  · exact (h1.trans (h.tail_lt hn hw h3)).false

/-- The window in the coordinate `u`. -/
theorem mem_between (h : Power (e.psi f) p a) (hn : 1 ≤ n) (hV : a ≤ V) {X : ℝ} (hX : V ≤ X)
    (hW : V ≤ W) : x ∈ between (fun x => f (e.σ * x)) n (left e V) (right e V)
      (start e f n V X W) (stop e f n V X W) ↔ e.σ * x ∈ e.pt '' Ioo X W := by
  have hi := h.int.mono_set (Ioi_subset_Ioi hV)
  have key : ∀ u, V < u → (place (fun x => f (e.σ * x)) n (left e V) (e.σ * e.pt u) ∈
      Ioo (start e f n V X W) (stop e f n V X W) ↔ u ∈ Ioo X W) := by
    intro u hu
    have h1 := h.tail_lt_iff hn (hV.trans hX) (hV.trans hu.le)
    have h2 := h.tail_lt_iff hn (hV.trans hu.le) (hV.trans hW)
    rw [place_eq e f n hi hu, start, stop]
    split_ifs
    · rw [mem_Ioo, sub_lt_sub_iff_left, sub_lt_sub_iff_left, h1, h2, mem_Ioo]
    · rw [mem_Ioo, h1, h2, and_comm, mem_Ioo]
  have hback : ∀ u, e.pt u = e.σ * x → x = e.σ * e.pt u := fun u h1 => by
    rw [h1, ← mul_assoc, e.sq_dir, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, h3⟩ := (mem_seg e V x).1 h1
    refine ⟨u, (key u hu).1 ?_, h3⟩
    rw [← hback u h3]; exact h2
  · rintro ⟨u, hu, h3⟩
    have hu' : V < u := hX.trans_lt hu.1
    refine ⟨(mem_seg e V x).2 ⟨u, hu', h3⟩, ?_⟩
    rw [hback u h3]; exact (key u hu').2 hu

theorem strength_eq (e : End) (f : ℝ → ℝ) (n : ℕ) (h : e.pt u = e.σ * x) :
    strength (fun x => f (e.σ * x)) n (e.σ * e.z) x = n * e.psi f u := by
  have h3 : x - e.σ * e.z = Real.exp (e.ρ * u) := by rw [← e.mul_pt, h, dir_sub]
  simp only [strength, h3, ← h, End.psi]

/-! ## The window -/

/-- `f` falls in the region. -/
theorem region_anti (h : Arm f e a) (hs : Falls f e a) (hV : a ≤ V) :
    AntitoneOn (fun x => f (e.σ * x)) (seg (left e V) (right e V)) := by
  have hd : ∀ x ∈ seg (left e V) (right e V),
      HasDerivAt (fun x => f (e.σ * x)) (deriv f (e.σ * x) * e.σ) x := by
    intro x hx
    obtain ⟨u, hu, h1⟩ := (mem_seg e V x).1 hx
    have h2 := ((h.smooth u (hV.trans (le_of_lt hu))).differentiableAt one_ne_zero).hasDerivAt
    rw [h1] at h2
    exact h2.comp x (by simpa using (hasDerivAt_id x).const_mul e.σ)
  have hi := (Exhaust.isOpen_seg (left e V) (right e V)).interior_eq
  refine antitoneOn_of_deriv_nonpos (Exhaust.ordConnected_seg _ _).convex
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hi ▸ hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [hi] at hx
  rw [(hd x hx).deriv, mul_comm]
  exact (hs _ (e.arm_mono hV ((mem_seg e V x).1 hx))).le

/-- The bounds of `n ψ` in the region and the window. -/
theorem Power.window_bounds {ψ : ℝ → ℝ} (h : Power ψ p a) (hA : IsLevel ψ a A)
    (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < A n ∧ a ≤ A n * v ∧
      (∀ u, A n * v ≤ u → n * ψ u ≤ v ^ (-p) + 1) ∧
      ∀ u, A n * v ≤ u → u ≤ A n * (1 / v) → v ^ p / 2 ≤ n * ψ u := by
  have hv0 := hv.1
  have h1 : (1 / v) ^ (-p) = v ^ p := by rw [one_div, Real.inv_rpow hv0.le, Real.rpow_neg hv0.le,
    inv_inv]
  have h2 := h.scaled hA (one_div_pos.2 hv0)
  rw [h1] at h2
  filter_upwards [eventually_ge_atTop 1, hA, h.level_ge hA hv0 a,
    (h.scaled hA hv0).eventually_lt_const (lt_add_one _),
    h2.eventually_const_lt (half_lt_self (Real.rpow_pos_of_pos hv0 p))] with n h3 h4 h5 h6 h7
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨h3, h.a_pos.trans_le h4.1, h5, fun u hu => ?_, fun u hu hu' => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (h.antitone h5 (h5.trans hu) hu) hn).trans h6.le
  · exact h7.le.trans (mul_le_mul_of_nonneg_left
      (h.antitone (h5.trans hu) (h5.trans (hu.trans hu')) hu') hn)

/-- The two ends and the length of the window are of order `A n`. -/
theorem window_sizes (h : Power (e.psi f) p a) (hA : IsLevel (e.psi f) a A)
    (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * A n ≤ start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)) ∧
      c * A n ≤ stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)) -
        start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)) ∧
      c * A n ≤ tail (e.psi f) n (A n * v) -
        stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)) := by
  have hv0 := hv.1
  have h0 : 2 * v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  have h00 : 0 < 1 / v := by positivity
  obtain ⟨c₁, k1, h1⟩ := h.tail_scaled hA hv0 (show v < 2 * v by linarith)
  obtain ⟨c₂, k2, h2⟩ := h.tail_scaled hA (show 0 < 2 * v by linarith) h0
  obtain ⟨c₃, k3, h3⟩ := h.tail_scaled hA h00 (show 1 / v < 2 * (1 / v) by linarith)
  refine ⟨min c₁ (min c₂ c₃), lt_min k1 (lt_min k2 k3), ?_⟩
  filter_upwards [h1, h2, h3, hA, h.level_ge hA (show 0 < 2 * (1 / v) by positivity) a]
    with n h4 h5 h6 h7 h8
  have h9 : 0 < A n := h.a_pos.trans_le h7.1
  have g1 : min c₁ (min c₂ c₃) * A n ≤ c₁ * A n := by gcongr; exact min_le_left _ _
  have g2 : min c₁ (min c₂ c₃) * A n ≤ c₂ * A n := by
    gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have g3 : min c₁ (min c₂ c₃) * A n ≤ c₃ * A n := by
    gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have g4 := h.tail_nonneg (n := n) h8
  unfold start stop
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem Power.log_small {ψ : ℝ → ℝ} (h : Power ψ p a) (hA : IsLevel ψ a A) {c : ℝ} (hc : 0 < c)
    (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ c * A n := by
  have h1 := h.level_pow hA (s := 1 / 2) (by linarith [h.lt])
  have h2 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left
    C).bound hc
  filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually h2] with n h3 h4
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
  exact (le_abs_self _).trans (h4.trans (by gcongr))

theorem window (hf : Density f) (hD : IsDomain f D) (harm : Arm f e a) (hs : Falls f e a)
    (h : Power (e.psi f) p a) (hA : IsLevel (e.psi f) a A) (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) :
    Window (fun x => f (e.σ * x)) {x | e.σ * x ∈ D} (v ^ p / 2) (v ^ (-p) + 1) (e.σ * e.z)
      (fun n => left e (A n * v)) (fun n => right e (A n * v))
      (fun n => tail (e.psi f) n (A n * v))
      (fun n => start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)))
      (fun n => stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v))) := by
  have hv0 := hv.1
  have hv1 : v < 1 := hv.2.trans (by norm_num)
  have h0 : v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  obtain ⟨c, hc, hsize⟩ := window_sizes h hA hv
  have hb := h.window_bounds hA hv
  have hY := (h.tail_div hA hv0).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hε : 0 < v ^ p / 2 := half_pos (Real.rpow_pos_of_pos hv0 p)
  have hM : 0 < v ^ (-p) + 1 := by positivity
  -- the window in the coordinate `u`
  have hmem : ∀ᶠ n in atTop, ∀ x ∈ between (fun x => f (e.σ * x)) n (left e (A n * v))
      (right e (A n * v)) (start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)))
      (stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v))),
      ∃ u, A n * (2 * v) < u ∧ u < A n * (1 / v) ∧ e.pt u = e.σ * x := by
    filter_upwards [hb] with n ⟨h1, h2, h3, _⟩ x hx
    obtain ⟨u, hu, h4⟩ := (mem_between h h1 h3 (by gcongr; linarith) (by gcongr)).1 hx
    exact ⟨u, hu.1, hu.2, h4⟩
  refine ⟨?_, ?_, ?_, ?_, fun C => ?_, fun C => ?_, ?_, fun L η hL hη => ?_⟩
  · filter_upwards [hb] with n ⟨h1, _, h3, h4, _⟩
    exact frame hf hD harm h3 (h4 _ le_rfl) h1
  · filter_upwards [hb] with n ⟨_, _, h3, _⟩ using region_anti harm hs h3
  · obtain ⟨s, hs1, hs2⟩ := exists_between (show (2 / 3 : ℝ) < 1 / p by
      rw [lt_div_iff₀ (by linarith [h.one_lt])]; linarith [h.lt])
    rw [lt_div_iff₀ (by linarith [h.one_lt])] at hs2
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (s - 2 / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hsize, h.level_pow hA hs2, h1.eventually_ge_atTop (24 / c),
      eventually_gt_atTop 0] with n h2 h3 h4 h5
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h5
    refine le_trans ?_ h2.1
    rw [div_le_iff₀ hc] at h4
    calc 24 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) ^ (s - 2 / 3) * c) * (n : ℝ) ^ (2 / 3 : ℝ) := by
          gcongr
      _ = c * ((n : ℝ) ^ (s - 2 / 3) * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = c * (n : ℝ) ^ s := by rw [← Real.rpow_add hn]; ring_nf
      _ ≤ c * A n := by gcongr
  · exact tendsto_atTop_mono' _ (hsize.mono fun n hn => hn.2.1)
      ((h.level_top hA).const_mul_atTop hc)
  · filter_upwards [hsize, h.log_small hA hc C] with n h1 h2
    linarith [h1.2.2]
  · filter_upwards [hsize, h.log_small hA hc C, hY, eventually_gt_atTop 0] with n h1 h2 h3 h4
    rw [div_lt_iff₀ (Nat.cast_pos.2 h4)] at h3
    linarith [h1.2.2]
  · filter_upwards [hb, hmem] with n ⟨_, h2, _, _, h3⟩ h4 x hx
    obtain ⟨u, hu1, hu2, h5⟩ := h4 x hx
    rw [strength_eq e f n h5]
    exact h3 u (le_trans (by gcongr; linarith) hu1.le) hu2.le
  · obtain ⟨b, hb'⟩ := h.late 2 (by linarith [h.lt])
    filter_upwards [hb, hmem, h.level_ge hA (show 0 < 2 * v by linarith) b,
      h.level_ge hA (show 0 < 2 * v by linarith)
        (2 * (v ^ (-p) + 1) * (L / (v ^ p / 2)) / η)]
      with n ⟨h1, h2, h3, h4, h5⟩ h6 h7 h8 x hx x' hx'
    obtain ⟨u, hu1, hu2, hu⟩ := h6 x hx
    obtain ⟨u', hu1', hu2', hu'⟩ := h6 x' hx'
    have hback : ∀ {u x}, e.pt u = e.σ * x → x = e.σ * e.pt u := fun h1 => by
      rw [h1, ← mul_assoc, e.sq_dir, one_mul]
    have hvv : A n * v ≤ A n * (2 * v) := by gcongr; linarith
    have hi := h.int.mono_set (Ioi_subset_Ioi h3)
    rw [strength_eq e f n hu, strength_eq e f n hu', hback hu, hback hu',
      place_eq e f n hi (hvv.trans_lt hu1), place_eq e f n hi (hvv.trans_lt hu1')]
    have h9 : ∀ s t : ℝ, |(if e.ρ = 1 then tail (e.psi f) n (A n * v) - s else s) -
        (if e.ρ = 1 then tail (e.psi f) n (A n * v) - t else t)| = |s - t| := fun s t => by
      split_ifs
      · rw [sub_sub_sub_cancel_left, abs_sub_comm]
      · rfl
    rw [h9]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    -- the claim for `s ≤ t`
    have key : ∀ s t, A n * (2 * v) < s → s ≤ t → t < A n * (1 / v) →
        |tail (e.psi f) n s - tail (e.psi f) n t| ≤ L →
          |n * e.psi f s - n * e.psi f t| ≤ η := by
      intro s t hs hst ht hle
      have hsv := hvv.trans hs.le
      have hs0 : 0 < s := (mul_pos h2 hv0).trans_le hsv
      have ht0 : 0 < t := hs0.trans_le hst
      have k1 := h.tail_drop (n := n) (h3.trans hsv) hst
      have k2 := h5 t (hsv.trans hst) ht.le
      have k3 : (t - s) * (v ^ p / 2) ≤ L :=
        (mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 hst)).trans
          (k1.trans ((le_abs_self _).trans hle))
      rw [← le_div_iff₀ hε] at k3
      have k4 : s ^ (2 : ℝ) * e.psi f s ≤ t ^ (2 : ℝ) * e.psi f t :=
        hb' (h7.trans hs.le) (h7.trans (hs.le.trans hst)) hst
      rw [Real.rpow_two, Real.rpow_two] at k4
      have k5 := mul_le_mul_of_nonneg_left k4 hn
      have k6 := h4 s hsv
      have k7 : 0 ≤ n * e.psi f s := mul_nonneg hn (h.pos s (h3.trans hsv)).le
      have k8 := mul_le_mul_of_nonneg_left
        (h.antitone (h3.trans hsv) (h3.trans (hsv.trans hst)) hst) hn
      rw [abs_of_nonneg (sub_nonneg.2 k8)]
      have k9 : 2 * (v ^ (-p) + 1) * (L / (v ^ p / 2)) ≤ η * t := by
        rw [div_le_iff₀ hη] at h8
        nlinarith [hs.trans_le hst]
      have k10 : t * (n * e.psi f s - n * e.psi f t) ≤ 2 * (t - s) * (n * e.psi f s) := by
        refine le_of_mul_le_mul_left ?_ ht0
        nlinarith [mul_nonneg k7 (sq_nonneg (t - s))]
      have k11 : 2 * (t - s) * (n * e.psi f s) ≤ 2 * (L / (v ^ p / 2)) * (v ^ (-p) + 1) := by
        have := div_nonneg hL.le hε.le
        gcongr
      refine le_of_mul_le_mul_left ?_ ht0
      linarith
    intro hle
    rcases le_total u u' with h10 | h10
    · exact key u u' hu1 h10 hu2' hle
    · rw [abs_sub_comm] at hle ⊢
      exact key u' u hu1' h10 hu2 hle

/-! ## The limit of the integrals -/

theorem total_eq (h : Power (e.psi f) p a) (hn : 1 ≤ n) (hV : a ≤ V) {X : ℝ} (hX : V ≤ X)
    (hW : V ≤ W) (g : ℝ → ℝ) : total g (fun x => f (e.σ * x)) n (e.σ * e.z) (left e V) (right e V)
      (start e f n V X W) (stop e f n V X W) =
        ∫ u in Ioo X W, g (n * e.psi f u) * (n * e.psi f u) := by
  have he : MeasurableEmbedding fun x : ℝ => e.σ * x := measurableEmbedding_mulLeft₀ e.dir_ne
  have h1 : between (fun x => f (e.σ * x)) n (left e V) (right e V)
      (start e f n V X W) (stop e f n V X W) = (fun x => e.σ * x) ⁻¹' (e.pt '' Ioo X W) := by
    ext x; exact mem_between h hn hV hX hW
  have h2 := (measurePreserving_dir e).setIntegral_preimage_emb he
    (fun y => g (strength (fun x => f (e.σ * x)) n (e.σ * e.z) (e.σ * y)) * (n * f y))
    (e.pt '' Ioo X W)
  simp only [← mul_assoc e.σ e.σ, e.sq_dir, one_mul] at h2
  rw [total, h1, h2, e.setIntegral_slice measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [End.psi, strength_eq e f n (dir_pt e u).symm, End.psi]
  ring

theorem total_lim (h : Power (e.psi f) p a) (hA : IsLevel (e.psi f) a A)
    (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    Tendsto (fun n => total g (fun x => f (e.σ * x)) n (e.σ * e.z) (left e (A n * v))
      (right e (A n * v)) (start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v)))
      (stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v))) / A n) atTop
      (𝓝 (∫ w in 2 * v..1 / v, g (w ^ (-p)) * w ^ (-p))) := by
  have hv0 := hv.1
  have h0 : 2 * v ≤ 1 / v := by rw [le_div_iff₀ hv0]; nlinarith [hv.2]
  have hb := h.window_bounds hA hv
  have hε : 0 < v ^ p / 2 := half_pos (Real.rpow_pos_of_pos hv0 p)
  have hG : ContinuousOn (fun t => g t * t) (Ioi 0) := hg.mul continuousOn_id
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := v ^ p / 2) (b := v ^ (-p) + 1)).exists_bound_of_continuousOn
      (hG.mono fun t ht => hε.trans_le ht.1)
  have h1 : Tendsto (fun n : ℕ => ∫ w in 2 * v..1 / v,
      g (n * e.psi f (A n * w)) * (n * e.psi f (A n * w))) atTop
      (𝓝 (∫ w in 2 * v..1 / v, g (w ^ (-p)) * w ^ (-p))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hb] with n ⟨k1, k2, k3, k4, k5⟩
      rw [uIoc_of_le h0]
      refine ContinuousOn.aestronglyMeasurable (fun w hw => ?_) measurableSet_Ioc
      have k6 : A n * v ≤ A n * w := by gcongr; linarith [hw.1]
      have k7 : A n * w ≤ A n * (1 / v) := by gcongr; exact hw.2
      have k8 := hε.trans_le (k5 _ k6 k7)
      have k9 : ContinuousWithinAt (fun w => n * e.psi f (A n * w)) (Ioc (2 * v) (1 / v)) w :=
        ((h.cont _ (k3.trans k6)).comp (t := Ici a) (f := fun w => A n * w)
          (continuous_const_mul _).continuousWithinAt fun y hy => k3.trans (by
            have := hy.1; show A n * v ≤ A n * y; gcongr; linarith)).const_mul _
      exact ContinuousAt.comp_continuousWithinAt (g := fun t => g t * t)
        (hG.continuousAt (Ioi_mem_nhds k8)) k9
    · filter_upwards [hb] with n ⟨k1, k2, k3, k4, k5⟩
      refine .of_forall fun w hw => ?_
      rw [uIoc_of_le h0] at hw
      have k6 : A n * v ≤ A n * w := by gcongr; linarith [hw.1]
      have k7 : A n * w ≤ A n * (1 / v) := by gcongr; exact hw.2
      exact hK _ ⟨k5 _ k6 k7, k4 _ k6⟩
    · refine .of_forall fun w hw => ?_
      rw [uIoc_of_le h0] at hw
      have hw0 : 0 < w := by linarith [hw.1]
      exact (hG.continuousAt (Ioi_mem_nhds (Real.rpow_pos_of_pos hw0 _))).tendsto.comp
        (h.scaled hA hw0)
  refine h1.congr' ?_
  filter_upwards [hb] with n ⟨k1, k2, k3, _⟩
  have k4 : A n * (2 * v) ≤ A n * (1 / v) := by gcongr
  have k5 : A n * v ≤ A n * (2 * v) := by gcongr; linarith
  rw [total_eq h k1 k3 k5 (k5.trans k4), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le k4,
    intervalIntegral.integral_comp_mul_left (fun u => g (n * e.psi f u) * (n * e.psi f u)) k2.ne',
    smul_eq_mul, inv_mul_eq_div]

end TameBins.Profile.Tails
