module

public import MeshExcess.Basic

/-! # Sets with gaps at many scales

Section 7 of `oracle/notes/phi-law-finite.md`, steps (7.4) and (7.5), in the form of the plan of
stage 4 in section 10. Nothing here is about paths.

* `gap_of_drop`: if f - Kθ² is concave and f falls by c h² from θ to θ + h, then f falls with slope
  at least ch/2 on a whole interval in [θ, θ + 3h].
* `gap_cover`: a set with a gap of relative size c next to each of its points, at each of m suitable
  scales, has measure at most (1 - c/4)^m + η. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

/-! ### Semiconcave functions -/

/-- Difference quotients of a semiconcave function. -/
theorem semi_quot {f : ℝ → ℝ} {K : ℝ} (hf : ConcaveOn ℝ univ fun t => f t - K * t^2)
    {x y u v : ℝ} (hxy : x < y) (hyu : y ≤ u) (huv : u < v) :
    (f v - f u) / (v - u) ≤ (f y - f x) / (y - x) + K * (v + u - y - x) := by
  have hxv : x < v := by linarith
  have h1 : (((f v - K*v^2) - (f u - K*u^2)) / (v - u)) ≤
      (((f y - K*y^2) - (f x - K*x^2)) / (y - x)) := by
    rcases hyu.eq_or_lt with rfl | hyu
    · exact hf.slope_anti_adjacent (mem_univ x) (mem_univ v) hxy huv
    · exact (hf.slope_anti_adjacent (mem_univ y) (mem_univ v) hyu huv).trans
        (hf.slope_anti_adjacent (mem_univ x) (mem_univ u) hxy hyu)
  have h2 : 0 < v - u := sub_pos.2 huv
  have h3 : 0 < y - x := sub_pos.2 hxy
  have e1 : ((f v - K*v^2) - (f u - K*u^2)) / (v - u) = (f v - f u) / (v - u) - K * (v + u) := by
    field_simp; ring
  have e2 : ((f y - K*y^2) - (f x - K*x^2)) / (y - x) = (f y - f x) / (y - x) - K * (y + x) := by
    field_simp; ring
  rw [e1, e2] at h1
  linarith

/-- (7.4) without derivatives. N is the number of pieces of [θ, θ + h]. -/
theorem gap_of_drop {f : ℝ → ℝ} {K c h θ : ℝ} (hf : ConcaveOn ℝ univ fun t => f t - K * t^2)
    (hK : 0 ≤ K) (hh : 0 < h) (hd : f (θ + h) ≤ f θ - c * h^2) {N : ℕ} (hN : 0 < N)
    (hNc : 12 * K ≤ c * N) :
    ∃ t, θ ≤ t ∧ t + h/N ≤ θ + 3*h ∧ ∀ x ∈ Icc t (t + h/N), ∀ y, 0 < y → y ≤ h/N →
      f x + c * h * y / 2 ≤ f (x - y) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  set s := h/N with hs
  have hs0 : 0 < s := div_pos hh hN0
  have hNs : N * s = h := by rw [hs]; field_simp
  -- one piece with a large fall
  obtain ⟨i, hi, hi2⟩ : ∃ i < N, f (θ + (i+1:ℕ)*s) - f (θ + i*s) ≤ -(c*h*s) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.sum_range_sub (fun i : ℕ => f (θ + i*s)) N
    have h2 : ∑ i ∈ Finset.range N, (-(c*h*s)) ≤
        ∑ i ∈ Finset.range N, (f (θ + (i+1:ℕ)*s) - f (θ + i*s)) :=
      Finset.sum_le_sum fun i hi => (hcon i (Finset.mem_range.1 hi)).le
    have h3 : ∑ i ∈ Finset.range N, (-(c*h*s)) <
        ∑ i ∈ Finset.range N, (f (θ + (i+1:ℕ)*s) - f (θ + i*s)) :=
      Finset.sum_lt_sum_of_nonempty (by simpa using hN.ne') fun i hi =>
        hcon i (Finset.mem_range.1 hi)
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    simp only [Nat.cast_zero, zero_mul, add_zero, hNs] at h3
    have : (N:ℝ) * (-(c*h*s)) = -(c*h^2) := by
      calc _ = -(c*h*(N*s)) := by ring
        _ = _ := by rw [hNs]; ring
    linarith
  set t := θ + i*s with ht
  have hi3 : ((i:ℝ)+1) * s ≤ h := by
    rw [← hNs]; gcongr; exact_mod_cast hi
  have hsh : s ≤ h := by
    have : (0:ℝ) ≤ i * s := by positivity
    linarith
  have e : θ + ((i+1:ℕ):ℝ)*s = t + s := by rw [ht]; push_cast; ring
  rw [e] at hi2
  refine ⟨t + 2*s, by rw [ht]; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)], by
    rw [ht]; linarith, fun x hx y hy hys => ?_⟩
  have h1 := semi_quot hf (x := t) (y := t+s) (u := x-y) (v := x) (by linarith)
    (by linarith [hx.1]) (by linarith)
  have e2 : x - (x-y) = y := by ring
  have e3 : t + s - t = s := by ring
  rw [e2, e3] at h1
  have h2 : (f (t+s) - f t)/s ≤ -(c*h) := by
    rw [div_le_iff₀ hs0]; linarith
  have h3 : K * (x + (x-y) - (t+s) - t) ≤ c*h/2 := by
    have h4 : x + (x-y) - (t+s) - t ≤ 6*s := by linarith [hx.2]
    calc _ ≤ K * (6*s) := by gcongr
      _ = 12*K*s/2 := by ring
      _ ≤ c*N*s/2 := by gcongr
      _ = _ := by rw [mul_assoc, hNs]
  have h5 : (f x - f (x-y))/y ≤ -(c*h)/2 := by linarith
  rw [div_le_iff₀ hy] at h5
  linarith

/-! ### Covering -/

/-- Next to each point of G there is an interval of length c h without points of G. -/
def Gap (G : Set ℝ) (c h : ℝ) : Prop :=
  ∀ θ ∈ G, ∃ t, θ ≤ t ∧ t + c*h ≤ θ + 3*h ∧ ∀ x ∈ Icc t (t + c*h), x ∉ G

/-- Bound for the measure in every interval, linear in the length. -/
def LinBound (G : Set ℝ) (r s : ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → volume (G ∩ Icc x y) ≤ ENNReal.ofReal (r * (y - x) + s)

theorem LinBound.mono {G : Set ℝ} {r s r' s' : ℝ} (h : LinBound G r s) (hr : r ≤ r')
    (hs : s ≤ s') : LinBound G r' s' := fun x y hxy => (h x y hxy).trans
  (ENNReal.ofReal_le_ofReal (by have := sub_nonneg.2 hxy; gcongr))

/-- One scale. -/
theorem gap_step {G : Set ℝ} {c h r s : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hG : Gap G c h) (hL : LinBound G r s) :
    LinBound G (r * (1 - c/4) + s/(2*h)) (4*h*r + 2*s) := by
  -- induction over the number of steps of length 4h
  have key : ∀ (n : ℕ) (x y : ℝ), x ≤ y → y - x ≤ 4*h*n →
      volume (G ∩ Icc x y) ≤ ENNReal.ofReal (n * (r * ((4-c)*h) + 2*s)) := by
    intro n
    induction n with
    | zero =>
      intro x y hxy h1
      have : y = x := by simp at h1; linarith
      subst this
      have h2 : volume (G ∩ Icc y y) = 0 :=
        measure_mono_null (inter_subset_right.trans (Icc_self y).subset) Real.volume_singleton
      rw [h2]; exact zero_le
    | succ n ih =>
      intro x y hxy h1
      push_cast at h1
      have hB : 0 ≤ r * ((4-c)*h) + 2*s := by
        have : 0 ≤ (4-c)*h := mul_nonneg (by linarith) hh.le
        positivity
      rcases (G ∩ Icc x y).eq_empty_or_nonempty with he | hne
      · rw [he]; simp
      obtain ⟨θ, hθ, hθ2⟩ : ∃ θ ∈ G ∩ Icc x y, θ < sInf (G ∩ Icc x y) + h :=
        exists_lt_of_csInf_lt hne (by linarith)
      set z := sInf (G ∩ Icc x y)
      have hb : BddBelow (G ∩ Icc x y) := ⟨x, fun a ha => ha.2.1⟩
      have hzx : x ≤ z := le_csInf hne fun a ha => ha.2.1
      have hzθ : z ≤ θ := csInf_le hb hθ
      obtain ⟨t, ht1, ht2, ht3⟩ := hG θ hθ.1
      have hsub : G ∩ Icc x y ⊆ (G ∩ Icc z t) ∪ (G ∩ Icc (t + c*h) (z + 4*h)) ∪
          (G ∩ Icc (z + 4*h) (max (z+4*h) y)) := by
        intro a ha
        have hza : z ≤ a := csInf_le hb ha
        by_cases h3 : a ≤ t
        · exact .inl (.inl ⟨ha.1, hza, h3⟩)
        by_cases h4 : a < t + c*h
        · exact absurd ha.1 (ht3 a ⟨(not_le.1 h3).le, h4.le⟩)
        by_cases h5 : a ≤ z + 4*h
        · exact .inl (.inr ⟨ha.1, not_lt.1 h4, h5⟩)
        · exact .inr ⟨ha.1, (not_le.1 h5).le, ha.2.2.trans (le_max_right _ _)⟩
      have hch : 0 < c*h := by positivity
      have h6 := hL z t (hzθ.trans ht1)
      have h7 := hL (t + c*h) (z + 4*h) (by linarith)
      have h8 := ih (z+4*h) (max (z+4*h) y) (le_max_left _ _) (by
        have : (0:ℝ) ≤ 4*h*n := by positivity
        rcases max_cases (z+4*h) y with ⟨h9, -⟩ | ⟨h9, -⟩ <;> rw [h9] <;> nlinarith)
      calc volume (G ∩ Icc x y) ≤ volume (G ∩ Icc z t) + volume (G ∩ Icc (t + c*h) (z + 4*h)) +
            volume (G ∩ Icc (z + 4*h) (max (z+4*h) y)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
        _ ≤ ENNReal.ofReal (r*(t - z) + s) + ENNReal.ofReal (r*(z + 4*h - (t + c*h)) + s) +
            ENNReal.ofReal (n * (r * ((4-c)*h) + 2*s)) := by gcongr
        _ = ENNReal.ofReal (((n+1:ℕ):ℝ) * (r * ((4-c)*h) + 2*s)) := by
          have h10 : 0 ≤ r*(t-z) := mul_nonneg hr (by linarith)
          have h11 : 0 ≤ r*(z + 4*h - (t + c*h)) := mul_nonneg hr (by linarith)
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by positivity)]
          congr 1; push_cast; ring
  intro x y hxy
  have hd := sub_nonneg.2 hxy
  refine (key ⌈(y-x)/(4*h)⌉₊ x y hxy ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have := Nat.le_ceil ((y-x)/(4*h))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (y-x)/(4*h) by positivity)).le
    have hB : 0 ≤ r * ((4-c)*h) + 2*s := by
      have : 0 ≤ (4-c)*h := mul_nonneg (by linarith) hh.le
      positivity
    calc _ ≤ ((y-x)/(4*h) + 1) * (r * ((4-c)*h) + 2*s) := by gcongr
      _ = (r * (1 - c/4) + s/(2*h)) * (y-x) + (r * ((4-c)*h) + 2*s) := by field_simp; ring
      _ ≤ _ := by
        have : r * ((4-c)*h) ≤ 4*h*r := by nlinarith [mul_nonneg hr hh.le]
        linarith

/-- **(7.5).** For m scales, chosen one after the other. -/
theorem gap_cover {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (m : ℕ) : ∀ {h₀ η : ℝ}, 0 < h₀ → 0 < η →
    ∃ S : Finset ℝ, S.card ≤ m ∧ (∀ h ∈ S, 0 < h ∧ h ≤ h₀) ∧
      ∀ G : Set ℝ, (∀ h ∈ S, Gap G c h) → LinBound G ((1 - c/4)^m + η) η := by
  classical
  induction m with
  | zero =>
    intro h₀ η _ hη
    refine ⟨∅, by simp, by simp, fun G _ x y hxy => ?_⟩
    calc volume (G ∩ Icc x y) ≤ volume (Icc x y) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (y - x) := Real.volume_Icc
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sub_nonneg.2 hxy])
  | succ m ih =>
    intro h₀ η hh hη
    set h := min h₀ (min (η/32) 1) with hdef
    have h0 : 0 < h := by positivity
    have h1 : h ≤ η/32 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : h ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    set η' := min (h*η) 1 with hη'
    have h3 : 0 < η' := by positivity
    have h4 : η' ≤ h*η := min_le_left _ _
    have h5 : η' ≤ 1 := min_le_right _ _
    obtain ⟨S, hS1, hS2, hS3⟩ := ih (h₀ := h₀) (η := η'/4) hh (by positivity)
    refine ⟨insert h S, (Finset.card_insert_le _ _).trans (by omega), ?_, fun G hG => ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨h0, min_le_left _ _⟩
      · exact hS2 x hx
    have hq0 : 0 ≤ 1 - c/4 := by linarith
    have hq1 : (1 - c/4)^m ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have hqm : 0 ≤ (1 - c/4)^m := pow_nonneg hq0 m
    have h6 := gap_step hc hc1 h0 (by positivity) (by positivity)
      (hG h (Finset.mem_insert_self _ _)) (hS3 G fun x hx => hG x (Finset.mem_insert_of_mem hx))
    have h7 : η'/4/(2*h) ≤ η/8 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h8 : h*η ≤ η := by nlinarith
    refine h6.mono ?_ ?_
    · calc _ = (1 - c/4)^(m+1) + η'/4*(1-c/4) + η'/4/(2*h) := by rw [pow_succ]; ring
        _ ≤ (1 - c/4)^(m+1) + η'/4*1 + η/8 := by gcongr; linarith
        _ ≤ _ := by linarith
    · have : 4*h*((1 - c/4)^m + η'/4) ≤ 4*h*(1+1/4) := by gcongr
      linarith

end OracleCount.PhiFinite
