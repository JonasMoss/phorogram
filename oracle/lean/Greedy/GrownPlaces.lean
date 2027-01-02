import Greedy.GrownReads

/-!
# The good places of a sample

A place is good if it lies in the middle part of the slope and its block is good. If few blocks are
bad, the good places have length at least (v-u)/4 (`good_places`).
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {l r c d e : Cut X} {f : ℝ → ℝ} {b B K : ℝ} {τ : ℕ → ℝ} {n : ℕ}

/-- In a block without swings the noise is small on all scales. -/
theorem still_of_block (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n) {g K' j : ℕ}
    {ε ε' ρ x : ℝ} (hρ : 0 < ρ) (hnρ : 1 ≤ n*ρ) (g1 : n*ρ ≤ g) (g2 : g ≤ 2*(n*ρ))
    (hK : 2*B+3 ≤ K') (hε : 16*ε' ≤ ε) (hε0 : 0 ≤ ε') (hsmall : 3/(n:ℝ) ≤ ε/2*ρ^2)
    (hx : x ∈ Icc (0:ℝ) 1) (hj : |n*prim f x - j*g| ≤ g)
    (hno : ∀ i < n, ¬ Swing n g K' ε' τ i j) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (x1 : l.x ≤ x)
    (x2 : x ≤ r.x) (hw : ρ ≤ r.x-l.x) : Still f l r (ε*(r.x-l.x)^2) := by
  have hB := h.one_le
  have hn' : (0:ℝ) < n := by
    by_contra hneg
    have : (n:ℝ) = 0 := le_antisymm (not_lt.mp hneg) n.cast_nonneg
    rw [this, zero_mul] at hnρ; linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hg' : (1:ℝ) ≤ g := hnρ.trans g1
  set w := r.x-l.x with hwdef
  have hw0 : 0 < w := hρ.trans_le hw
  have hw1 : w ≤ 1 := by linarith
  -- the scale
  obtain ⟨i, i1, i2⟩ : ∃ i : ℕ, (2:ℝ)^i*ρ ≤ w ∧ w < 2^(i+1)*ρ := by
    have hq : 1 ≤ w/ρ := by rwa [one_le_div hρ]
    obtain ⟨i, i1, i2⟩ := exists_nat_pow_near hq one_lt_two
    exact ⟨i, by rwa [← le_div_iff₀ hρ], by rwa [← div_lt_iff₀ hρ]⟩
  have hin : i < n := by
    have a1 : (2:ℝ)^i ≤ n := by
      have : (2:ℝ)^i*ρ ≤ n*ρ := (i1.trans hw1).trans hnρ
      exact le_of_mul_le_mul_right this hρ
    have a2 : 2^i ≤ n := by exact_mod_cast a1
    exact Nat.lt_two_pow_self.trans_le a2
  have hs := hno i hin
  simp only [Swing, not_exists, not_and, not_lt] at hs
  set base := j*g - K'*2^i*g
  set E := ε'*(2^i*g:ℝ)^2/n with hE
  have p1 : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  have read (m : ℕ) (hm : m ≤ n) (hmj : |(m:ℝ) - j*g| ≤ K'*(2^i*g)) : |τ m - τ base| ≤ E := by
    have hmj' := abs_le.mp hmj
    have q1 : m ≤ j*g + K'*2^i*g := by
      have : (m:ℝ) ≤ ((j*g + K'*2^i*g : ℕ):ℝ) := by push_cast; linarith [hmj'.2]
      exact_mod_cast this
    have q2 : j*g ≤ m + K'*2^i*g := by
      have : ((j*g : ℕ):ℝ) ≤ ((m + K'*2^i*g : ℕ):ℝ) := by push_cast; linarith [hmj'.1]
      exact_mod_cast this
    have q3 : base ≤ m := by omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le q3
    exact hs v (by omega) hm
  have one (c : Cut X) (c1 : l.x ≤ c.x) (c2 : c.x ≤ r.x) :
      -(E+1) ≤ c.k - n*prim f c.x - τ base ∧ c.k - n*prim f c.x - τ base ≤ E+2 := by
    have hc : c.x ∈ Icc (0:ℝ) 1 := ⟨h0.trans c1, c2.trans h1⟩
    have hF0 : 0 ≤ prim f c.x := by
      have := h.prim_low le_rfl hc.1 hc.2
      rw [prim_zero, sub_zero, sub_zero] at this
      exact (mul_nonneg h.pos.le hc.1).trans this
    have hF1 : prim f c.x ≤ 1 := by
      have := h.prim_low hc.1 hc.2 le_rfl
      rw [h.total] at this
      linarith [mul_nonneg h.pos.le (sub_nonneg.mpr hc.2)]
    have hnF0 : 0 ≤ n*prim f c.x := by positivity
    have hnF1 : n*prim f c.x ≤ n := mul_le_of_le_one_right hn'.le hF1
    have hd := (h.dist hx hc).2.1
    have hxc : |c.x-x| ≤ w := by rw [abs_le]; constructor <;> linarith
    have hfar : |n*prim f c.x - j*g| ≤ (2*B+1)*(2^i*g) := by
      have t1 := abs_sub_le (n*prim f c.x) (n*prim f x) (j*g)
      have t2 : |n*prim f c.x - n*prim f x| ≤ 2*B*(2^i*g) := by
        rw [← mul_sub, abs_mul, abs_of_pos hn']
        calc _ ≤ n*(B*w) := by gcongr; exact hd.trans (by gcongr)
          _ ≤ n*(B*(2^(i+1)*ρ)) := by gcongr
          _ = 2*B*(2^i*(n*ρ)) := by ring
          _ ≤ _ := by gcongr
      have t3 : (g:ℝ) ≤ 2^i*g := le_mul_of_one_le_left (by linarith) p1
      linarith
    have hfar' := abs_le.mp hfar
    have t4 : 1 ≤ (2:ℝ)^i*g := one_le_mul_of_one_le_of_one_le p1 hg'
    have t5 : (2*B+3)*(2^i*(g:ℝ)) ≤ K'*(2^i*g) := by gcongr
    set i₀ := ⌊n*prim f c.x⌋₊
    set i₁ := ⌈n*prim f c.x⌉₊
    have a1 : (i₀:ℝ) ≤ n*prim f c.x := Nat.floor_le hnF0
    have a2 : n*prim f c.x < i₀+1 := Nat.lt_floor_add_one _
    have a3 : n*prim f c.x ≤ i₁ := Nat.le_ceil _
    have a4 : (i₁:ℝ) < n*prim f c.x+1 := Nat.ceil_lt_add_one hnF0
    have a5 : i₁ ≤ n := Nat.ceil_le.mpr hnF1
    have a6 : i₀ ≤ n := by exact_mod_cast a1.trans hnF1
    have b1 := hR.low c i₀ (by omega) hc.1 hc.2 (by rw [hn]; exact a1)
    have b2 := hR.high c i₁ (by omega) hc.1 hc.2 (by rw [hn]; exact a3)
    have r1 := abs_le.mp (read i₀ a6 (by
      rw [abs_le]; constructor <;> linarith [hfar'.1, hfar'.2]))
    have r2 := abs_le.mp (read i₁ a5 (by
      rw [abs_le]; constructor <;> linarith [hfar'.1, hfar'.2]))
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
  intro c d c1 c2 d1 d2
  obtain ⟨u1, u2⟩ := one c c1 c2
  obtain ⟨v1, v2⟩ := one d d1 d2
  have e1 : n*err f c d = (d.k - n*prim f d.x) - (c.k - n*prim f c.x) := by
    unfold err mass; rw [hn]; field_simp; ring
  have e2 : n*|err f c d| ≤ 2*E+3 := by
    rw [← abs_of_pos hn', ← abs_mul, e1, abs_le]
    constructor <;> linarith
  have e3 : E ≤ 4*ε'*n*w^2 := by
    rw [hE, div_le_iff₀ hn']
    have : (2:ℝ)^i*g ≤ 2*(n*w) := by
      calc (2:ℝ)^i*g ≤ 2^i*(2*(n*ρ)) := by gcongr
        _ = 2*(n*(2^i*ρ)) := by ring
        _ ≤ _ := by gcongr
    calc ε'*(2^i*g:ℝ)^2 ≤ ε'*(2*(n*w))^2 := by gcongr
      _ = _ := by ring
  have e4 : 3 ≤ ε/2*w^2*n := by
    rw [div_le_iff₀ hn'] at hsmall
    refine hsmall.trans ?_
    have : 0 ≤ ε := by linarith
    gcongr
  refine le_of_mul_le_mul_left ?_ hn'
  have e5 : 16*ε'*(n*w^2) ≤ ε*(n*w^2) := by gcongr
  linarith

/-- **Most places on the slope are good.** -/
theorem good_places (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n) {K' : ℕ}
    {R M Λ ρ ε ε' a₀ C η u v κ : ℝ} (hs : SlopeOn f u v κ) (hN : Nice n R M Λ K' ε' a₀ C η τ)
    (hρ : 0 < ρ) (hnρ : 1 ≤ n*ρ) (g1 : n*ρ ≤ blockSteps R Λ) (g2 : blockSteps R Λ ≤ 2*(n*ρ))
    (ht : cellSteps R M ≤ blockSteps R Λ) (ht0 : 0 < cellSteps R M) (hgn : blockSteps R Λ ≤ n)
    (hK : 2*B+3 ≤ K') (hε : 16*ε' ≤ ε) (hε0 : 0 ≤ ε') (hsmall : 3/(n:ℝ) ≤ ε/2*ρ^2) (hη0 : 0 ≤ η)
    (hη : 2*η/b ≤ (v-u)/4) :
    ∃ Z : Set ℝ, (∀ x ∈ Z, u+(v-u)/4 ≤ x ∧ x+(v-u)/4 ≤ v) ∧
      (∀ x ∈ Z, ∀ l r : Cut X, 0 ≤ l.x → r.x ≤ 1 → l.x ≤ x → x ≤ r.x → ρ ≤ r.x-l.x →
        Still f l r (ε*(r.x-l.x)^2)) ∧
      (∀ x ∈ Z, ∀ c : Cut X, 0 ≤ c.x → c.x ≤ 1 → |c.x-x| ≤ ρ →
        ¬ BadCell n (cellSteps R M) (steps M) (first M) (blocks M) (a₀*√(Real.log M))
          (4*√(Real.log M)) (slope M) (calm C M) τ ⌊n*prim f c.x/cellSteps R M⌋₊) ∧
      ∀ l r : Cut X, l.x = 0 → r.x = 1 → (v-u)/4 ≤ len Z l r := by
  classical
  have hB := h.one_le
  have hbp := h.pos
  have hn' : (0:ℝ) < n := by
    by_contra hneg
    have : (n:ℝ) = 0 := le_antisymm (not_lt.mp hneg) n.cast_nonneg
    rw [this, zero_mul] at hnρ; linarith
  set g := blockSteps R Λ
  set t := cellSteps R M
  have hg1 : (1:ℝ) ≤ g := hnρ.trans g1
  have hg0 : 0 < g := by exact_mod_cast (show (0:ℝ) < g by linarith)
  have hg' : (0:ℝ) < g := by linarith
  have ht' : (0:ℝ) < t := by exact_mod_cast ht0
  have hu := hs.left
  have hv := hs.right
  have huv := sub_pos.mpr hs.lt
  let j (x : ℝ) : ℕ := ⌊n*prim f x/g⌋₊
  let V : Set ℝ := Icc (u+(v-u)/4) (v-(v-u)/4)
  let bad (x : ℝ) : Prop := BadBlock n t g K' ε' a₀ C M τ (j x)
  have hV : ∀ x ∈ V, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ prim f x ∧ prim f x ≤ 1 := by
    intro x hx
    have a1 := h.prim_low le_rfl hx.1 hx.2
    have a2 := h.prim_low hx.1 hx.2 le_rfl
    rw [prim_zero, sub_zero, sub_zero] at a1
    rw [h.total] at a2
    have a3 := mul_nonneg hbp.le hx.1
    have a4 := mul_nonneg hbp.le (sub_nonneg.mpr hx.2)
    constructor <;> linarith
  have hj1 : ∀ x ∈ Icc (0:ℝ) 1, (j x:ℝ)*g ≤ n*prim f x := fun x hx => by
    rw [← le_div_iff₀ hg']
    exact Nat.floor_le (div_nonneg (mul_nonneg hn'.le (hF x hx).1) hg'.le)
  have hj2 : ∀ x, n*prim f x < ((j x:ℝ)+1)*g := fun x => by
    rw [← div_lt_iff₀ hg']; exact Nat.lt_floor_add_one _
  refine ⟨{x ∈ V | ¬ bad x}, fun x hx => ⟨hx.1.1, by linarith [hx.1.2]⟩, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hb⟩ l r h0 h1 x1 x2 hw
    refine still_of_block h hR hn hρ hnρ g1 g2 hK hε hε0 hsmall (hV x hx) (j := j x) ?_
      (fun i hi hsw => hb (.inl ⟨i, hi, hsw⟩)) h0 h1 x1 x2 hw
    rw [abs_le]; constructor <;> linarith [hj1 x (hV x hx), hj2 x]
  · rintro x ⟨hx, hb⟩ c h0 h1 hc hcell
    refine hb (.inr ⟨_, ?_, hcell⟩)
    set k := ⌊n*prim f c.x/t⌋₊
    have k1 : (k:ℝ)*t ≤ n*prim f c.x := by
      rw [← le_div_iff₀ ht']
      exact Nat.floor_le (div_nonneg (mul_nonneg hn'.le (hF _ ⟨h0, h1⟩).1) ht'.le)
    have k2 : n*prim f c.x < ((k:ℝ)+1)*t := by
      rw [← div_lt_iff₀ ht']; exact Nat.lt_floor_add_one _
    have k3 : |n*prim f c.x - n*prim f x| ≤ B*g := by
      rw [← mul_sub, abs_mul, abs_of_pos hn']
      calc _ ≤ n*(B*ρ) := by
            gcongr
            exact (h.dist (hV x hx) ⟨h0, h1⟩).2.1.trans (by gcongr)
        _ = B*(n*ρ) := by ring
        _ ≤ _ := by gcongr
    have k4 := abs_le.mp k3
    have k5 : (t:ℝ) ≤ g := by exact_mod_cast ht
    have k6 : (2*B+3)*(g:ℝ) ≤ K'*g := by gcongr
    have k7 : (g:ℝ) ≤ B*g := le_mul_of_one_le_left hg'.le hB
    rw [abs_le]; constructor <;> linarith [hj1 x (hV x hx), hj2 x]
  · intro l r hl hr
    let F := (Finset.range (n/g+1)).filter fun i => BadBlock n t g K' ε' a₀ C M τ i
    have hcard : (F.card:ℝ) ≤ η*(n/g+1 : ℕ) :=
      hN.2 F (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.mp hi).2
    let S (i : ℕ) : Set ℝ := {x ∈ Icc (0:ℝ) 1 | j x = i}
    have hS (i : ℕ) : volume.real (S i) ≤ g/(n*b) := by
      have h2 : volume (S i) ≤ ENNReal.ofReal (g/(n*b)) := by
        refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, abs_sub_comm, le_div_iff₀ (by positivity)]
        have a1 := (h.dist hx.1 hy.1).1
        have a2 : n*|prim f y - prim f x| ≤ g := by
          rw [← abs_of_pos hn', ← abs_mul, mul_sub, abs_le]
          have b1 := hj1 x hx.1
          have b2 := hj2 x
          have b3 := hj1 y hy.1
          have b4 := hj2 y
          rw [hx.2] at b1 b2
          rw [hy.2] at b3 b4
          constructor <;> linarith
        calc |y-x| * (n*b) = n*(b*|y-x|) := by ring
          _ ≤ n*|prim f y - prim f x| := by gcongr
          _ ≤ _ := a2
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have hcov : V ⊆ ({x ∈ V | ¬ bad x} ∩ Ioc l.x r.x) ∪ ⋃ i ∈ F, S i := by
      intro x hx
      by_cases hb : bad x
      · refine .inr ?_
        simp only [mem_iUnion]
        refine ⟨j x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hb⟩, hV x hx, rfl⟩
        have : j x ≤ n/g := by
          rw [← Nat.floor_div_eq_div (K := ℝ)]
          refine Nat.floor_le_floor ?_
          gcongr
          exact mul_le_of_le_one_right hn'.le (hF x (hV x hx)).2
        omega
      · refine .inl ⟨⟨hx, hb⟩, ?_, ?_⟩
        · rw [hl]; linarith [hx.1]
        · rw [hr]; exact (hV x hx).2
    have hfin : volume (({x ∈ V | ¬ bad x} ∩ Ioc l.x r.x) ∪ ⋃ i ∈ F, S i) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := volume (Icc (0:ℝ) 1)) (by simp) (measure_mono ?_)
      refine union_subset (fun x hx => hV x hx.1.1) ?_
      exact iUnion₂_subset fun i _ x hx => hx.1
    have h3 := (measureReal_mono hcov hfin).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_biUnion_finset_le _ _) _))
    have h4 : volume.real V = (v-u)/2 := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have h5 : ∑ i ∈ F, volume.real (S i) ≤ (v-u)/4 := by
      refine le_trans ?_ hη
      refine (Finset.sum_le_sum fun i _ => hS i).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h6 : ((n/g+1 : ℕ):ℝ) ≤ 2*(n/g) := by
        push_cast
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := g)
        have h7 : (1:ℝ) ≤ n/g := by rw [one_le_div hg']; exact_mod_cast hgn
        linarith
      calc (F.card:ℝ)*(g/(n*b)) ≤ η*(2*(n/g))*(g/(n*b)) := by
            gcongr; exact hcard.trans (by gcongr)
        _ = _ := by field_simp
    rw [h4] at h3
    have : len {x ∈ V | ¬ bad x} l r = volume.real ({x ∈ V | ¬ bad x} ∩ Ioc l.x r.x) := rfl
    rw [this]; linarith

end GrownTree
