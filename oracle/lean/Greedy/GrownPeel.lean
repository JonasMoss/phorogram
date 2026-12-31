import Greedy.GrownCost

/-!
# The cut next to an observation

Cuts may be at every real number, with least width w. A best cut lies at an observation
(`cut_at_point`). One of its two parts then has an observation at its end. If w is far below 1/n, that
part has a cut with a huge gain: it takes off a bin of width w with the observation in it (`peel`,
`ls_peel`, `log_peel`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {X : List ℝ} {l c r d : Cut X} {s : Cut X → Cut X → ℝ}

theorem gap_near (X : List ℝ) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ ∀ y ∈ X, y ≠ x → η ≤ |y-x| := by
  induction X with
  | nil => exact ⟨δ, hδ, le_rfl, by simp⟩
  | cons z Z ih =>
    obtain ⟨η, h1, h2, h3⟩ := ih
    by_cases hz : z = x
    · refine ⟨η, h1, h2, fun y hy hne => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hz hne
      · exact h3 y hy hne
    · refine ⟨min η |z-x|, lt_min h1 (abs_pos.mpr (sub_ne_zero.mpr hz)), (min_le_left _ _).trans h2,
        fun y hy hne => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 y hy hne)

/-- A best cut away from the ends lies at an observation, if it gains anything. -/
theorem cut_at_point (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore) {w : ℝ}
    (h : Best (realRule w) (scoreGain s) l c r) (hq : 0 < quad l c r) (hp : 0 < height l c)
    (hp' : 0 < height c r) (h1 : w < c.x-l.x) (h2 : w < r.x-c.x) :
    X.countP (fun y => y < c.x) < X.countP fun y => y ≤ c.x := by
  by_contra hn
  have c0 := c.below
  have c3 := c.above
  have k1 : X.countP (fun y => y < c.x) = c.k := by omega
  have k2 : X.countP (fun y => y ≤ c.x) = c.k := by omega
  obtain ⟨c1, c2⟩ := h.1.1
  obtain ⟨η, e1, e2, e3⟩ := gap_near X c.x (δ := min (min (c.x-l.x-w) (r.x-c.x-w))
    (min (c.x-l.x) (r.x-c.x)/2)) (by
      have := sub_pos.mpr c1; have := sub_pos.mpr c2
      refine lt_min (lt_min (by linarith) (by linarith)) (by positivity))
  simp only [le_min_iff] at e2
  obtain ⟨⟨a1, a2⟩, a3⟩ := e2
  have a4 := min_le_left (c.x-l.x) (r.x-c.x)
  have a5 := min_le_right (c.x-l.x) (r.x-c.x)
  let d₁ : Cut X := ⟨c.x+η, c.k, by
    rw [← k2]
    refine List.countP_mono_left fun y hy h' => ?_
    simp only [decide_eq_true_eq] at h' ⊢
    by_contra hlt
    have := e3 y hy (by rintro rfl; exact hlt le_rfl)
    rw [abs_of_pos (by linarith)] at this; linarith, by
    rw [← k2]
    refine List.countP_mono_left fun y hy h' => ?_
    simp only [decide_eq_true_eq] at h' ⊢; linarith⟩
  let d₂ : Cut X := ⟨c.x-η, c.k, by
    rw [← k1]
    refine List.countP_mono_left fun y hy h' => ?_
    simp only [decide_eq_true_eq] at h' ⊢; linarith, by
    rw [← k1]
    refine List.countP_mono_left fun y hy h' => ?_
    simp only [decide_eq_true_eq] at h' ⊢
    have := e3 y hy h'.ne
    rw [abs_of_neg (by linarith)] at this; linarith⟩
  have p1 := sub_pos.mpr c1
  have p2 := sub_pos.mpr c2
  obtain ⟨L, L1, -, hL⟩ := support hX hs (fun _ _ _ h => h.1) h hp hp'
  have hL0 : 0 < L := (lt_min hp hp').trans_le L1
  have t1 := hL d₁ ⟨⟨by change _ < c.x+η; linarith, by change c.x+η < _; linarith⟩,
    by change _ ≤ c.x+η-_; linarith, by change _ ≤ _-(c.x+η); linarith⟩
  have t2 := hL d₂ ⟨⟨by change _ < c.x-η; linarith, by change c.x-η < _; linarith⟩,
    by change _ ≤ c.x-η-_; linarith, by change _ ≤ _-(c.x-η); linarith⟩
  have m1 : mass c d₁ = 0 := by simp [mass, d₁]
  have m2 : mass c d₂ = 0 := by simp [mass, d₂]
  rw [m1] at t1; rw [m2] at t2
  change (height l c - height c r)*(0 - L*(c.x+η-c.x)) ≤ 0 at t1
  change (height l c - height c r)*(0 - L*(c.x-η-c.x)) ≤ 0 at t2
  have hLη : 0 < L*η := by positivity
  have e : height l c = height c r := by
    have b1 : 0 ≤ (height l c - height c r)*(L*η) := by linarith
    have b2 : (height l c - height c r)*(L*η) ≤ 0 := by linarith
    have := (mul_eq_zero.mp (le_antisymm b2 b1)).resolve_right hLη.ne'
    linarith
  rw [quad_eq ⟨c1, c2⟩, ← height_mul c1, ← height_mul c2, e,
    show height c r*(c.x-l.x)*(r.x-c.x) - height c r*(r.x-c.x)*(c.x-l.x) = 0 by ring] at hq
  simp at hq

/-- The cut d takes a bin of width w with at least one observation off an end of the bin. -/
def Peels (w : ℝ) (l d r : Cut X) : Prop :=
  d.x-l.x = w ∧ 1/(X.length:ℝ) ≤ mass l d ∨ r.x-d.x = w ∧ 1/(X.length:ℝ) ≤ mass d r

/-- If observations lie at c, one of the two parts can be peeled. -/
theorem peel (hc : X.countP (fun y => y < c.x) < X.countP fun y => y ≤ c.x) {w : ℝ} (hw : 0 < w)
    (h1 : 2*w ≤ c.x-l.x) (h2 : 2*w ≤ r.x-c.x) :
    (∃ d, realRule w l d c ∧ Peels w l d c) ∨ ∃ d, realRule w c d r ∧ Peels w c d r := by
  have one {a b : Cut X} (h : a.k + 1 ≤ b.k) : 1/(X.length:ℝ) ≤ mass a b := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (a.k:ℝ) + 1 ≤ b.k := by exact_mod_cast h
    linarith
  by_cases hk : c.k < X.countP fun y => y ≤ c.x
  · right
    refine ⟨cutAt X (c.x+w), ⟨⟨?_, ?_⟩, ?_, ?_⟩, .inl ⟨?_, one ?_⟩⟩
    · change c.x < c.x+w; linarith
    · change c.x+w < r.x; linarith
    · change w ≤ c.x+w-c.x; linarith
    · change w ≤ r.x-(c.x+w); linarith
    · change c.x+w-c.x = w; ring
    · refine Nat.succ_le_of_lt (hk.trans_le (List.countP_mono_left fun y hy h' => ?_))
      simp only [decide_eq_true_eq] at h' ⊢; linarith
  · left
    let d : Cut X := ⟨c.x-w, X.countP fun y => y < c.x-w, le_rfl,
      List.countP_mono_left fun y hy h' => by simp only [decide_eq_true_eq] at h' ⊢; exact h'.le⟩
    refine ⟨d, ⟨⟨?_, ?_⟩, ?_, ?_⟩, .inr ⟨?_, one ?_⟩⟩
    · change l.x < c.x-w; linarith
    · change c.x-w < c.x; linarith
    · change w ≤ c.x-w-l.x; linarith
    · change w ≤ c.x-(c.x-w); linarith
    · change c.x-(c.x-w) = w; ring
    · refine Nat.succ_le_of_lt (lt_of_lt_of_le ?_ (not_lt.mp hk))
      refine lt_of_le_of_lt (List.countP_mono_left fun y hy h' => ?_) hc
      simp only [decide_eq_true_eq] at h' ⊢; linarith

/-- The gain of such a cut is at least G, in bins of height at most H. -/
def Spike (s : Cut X → Cut X → ℝ) (w H G : ℝ) : Prop :=
  ∀ l d r : Cut X, Inside l d r → 0 < height l r → height l r ≤ H → Peels w l d r →
    G ≤ scoreGain s l d r

theorem ls_peel (hX : X ≠ []) {w H : ℝ} (hw : 0 < w) (hH : 4*H*(X.length*w) ≤ 1) :
    Spike (lsScore : Cut X → Cut X → ℝ) w H (1/(X.length*w)/2) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  intro l d r hd h0 hh hp
  have hlr := hd.1.trans hd.2
  simp only [scoreGain, lsScore_sq hX hd.1, lsScore_sq hX hd.2, lsScore_sq hX hlr]
  have a1 := sq_line hd.1 (height l r)
  have a2 := sq_line hd.2 (height l r)
  have a3 : sq l r = height l r^2*(r.x-l.x) := rfl
  have a4 := height_mul hlr
  have a5 := mass_add l d r
  have key {m q : ℝ} (hm : 1/(X.length:ℝ) ≤ m) (hq : q*w = m^2) :
      1/(X.length*w)/2/X.length ≤ q - 2*height l r*m := by
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
    have e : q = m*(m/w) := by field_simp; linarith
    have b1 : 1/(X.length*w) ≤ m/w := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hm hw.le
    have b2 : 2*height l r ≤ 1/(X.length*w)/2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hh (show 0 ≤ (X.length:ℝ)*w by positivity)
      linarith
    calc 1/(X.length*w)/2/X.length = 1/(X.length:ℝ)*(1/(X.length*w)/2) := by ring
      _ ≤ m*(m/w - 2*height l r) := by gcongr; linarith
      _ = _ := by rw [e]; ring
  have own {a b : Cut X} (h : a.x < b.x) (e : b.x-a.x = w) : sq a b*w = mass a b^2 := by
    rw [← height_mul h, sq, e]; ring
  have fin : 1/(X.length*w)/2/X.length ≤ sq l d + sq d r - sq l r := by
    have hHw : 0 ≤ height l r^2*w := by positivity
    rcases hp with ⟨e, hm⟩ | ⟨e, hm⟩
    · have := key hm (own hd.1 e)
      have e2 : r.x-d.x = r.x-l.x-w := by linarith
      rw [e2] at a2
      rw [a3]
      have : mass d r = height l r*(r.x-l.x) - mass l d := by linarith
      rw [this] at a2
      linarith
    · have := key hm (own hd.2 e)
      have e2 : d.x-l.x = r.x-l.x-w := by linarith
      rw [e2] at a1
      rw [a3]
      have : mass l d = height l r*(r.x-l.x) - mass d r := by linarith
      rw [this] at a1
      linarith
  rw [div_le_iff₀ hn] at fin
  linarith

theorem log_peel (hX : X ≠ []) {w H : ℝ} (hw : 0 < w)
    (hH : 2*(Real.log H+1) ≤ Real.log (1/(X.length*w))) :
    Spike (logScore : Cut X → Cut X → ℝ) w H (Real.log (1/(X.length*w))/2) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  intro l d r hd h0 hh hp
  have hlr := hd.1.trans hd.2
  simp only [scoreGain, logScore_mass hX]
  have a1 := log_line hd.1 h0
  have a2 := log_line hd.2 h0
  have a4 := height_mul hlr
  have a5 := mass_add l d r
  set E := Real.log (1/(X.length*w))
  have hlH := Real.log_le_log h0 hh
  have key {a b : Cut X} (h : a.x < b.x) (e : b.x-a.x = w) (hm : 1/(X.length:ℝ) ≤ mass a b)
      (hE : 0 ≤ E) :
      E/2/(2*X.length) ≤ mass a b*(Real.log (height a b) - Real.log (height l r) - 1) := by
    have b1 : 1/(X.length*w) ≤ height a b := by
      have := height_mul h
      rw [e] at this
      rw [← div_div, div_le_iff₀ hw]; linarith
    have b2 : E ≤ Real.log (height a b) := Real.log_le_log (by positivity) b1
    have b3 : E/2 ≤ Real.log (height a b) - Real.log (height l r) - 1 := by linarith
    calc E/2/(2*X.length) ≤ E/2/X.length := by
          refine div_le_div_of_nonneg_left (by linarith) hn (by linarith)
      _ = 1/X.length*(E/2) := by ring
      _ ≤ _ := mul_le_mul hm b3 (by linarith) (mass_nonneg h)
  by_cases hE : 0 ≤ E
  · have fin : E/2/(2*X.length) ≤ mass l d*Real.log (height l d) + mass d r*Real.log (height d r) -
        mass l r*Real.log (height l r) := by
      have hHw : 0 ≤ height l r*w := by positivity
      rcases hp with ⟨e, hm⟩ | ⟨e, hm⟩
      · have := key hd.1 e hm hE
        have e2 : height l r*(r.x-d.x) = mass l r - height l r*w := by
          rw [← a4]; rw [← e]; ring
        rw [a5] at e2 ⊢
        linarith
      · have := key hd.2 e hm hE
        have e2 : height l r*(d.x-l.x) = mass l r - height l r*w := by
          rw [← a4]; rw [← e]; ring
        rw [a5] at e2 ⊢
        linarith
    rw [div_le_iff₀ (by positivity)] at fin
    linarith
  · -- the gain is not negative
    have : mass l r*Real.log (height l r) ≤
        mass l d*Real.log (height l d) + mass d r*Real.log (height d r) := by
      have e : height l r*(d.x-l.x) + height l r*(r.x-d.x) = mass l r := by rw [← a4]; ring
      rw [a5] at e ⊢
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*(X.length:ℝ) by positivity)
    linarith

end GrownTree
