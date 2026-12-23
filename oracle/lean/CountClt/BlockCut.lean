module

public import CountClt.BlockCost
public import CountClt.Cutter
public import CountClt.PiecesClass
public import Mathlib.Tactic

/-! # Lemma 4: a cut in a block

`steep_cut`: on the event of `shape_prob`, and with the guards outside the block, all optimal
partitions of every interval around the block have the knot of the shape. So it is a cut. First, the
path moves by at most a constant plus a multiple of the distance (`Ready.height_le`). Then a long
bin across the block is not optimal, as it is worse than J equal parts of it (`Ready.no_long`). So
there are knots close to the mark on both sides (`Ready.exists_knot`), and the chain between them is
a cheapest one (`Ready.cheapest`). The forced knot finishes the proof. The density has to be steep
in the block only. Outside it is enough that the bias of a bin has the order of the third power of
its length (`Long`). `block_cut` is the case of a sloped density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

/-- The path of a block that has a mark x, with the guards. The path is close to g in the block. -/
structure Ready (f : ℝ → ℝ) (Λ B K e : ℝ) (g : ℝ → ℝ) (n : ℕ) (T c d x : ℝ) (w : Batch) :
    Prop where
  cont : Continuous f
  dens : H1Density f
  posΛ : 0 < Λ
  posB : 0 ≤ B
  pose : 0 ≤ e
  oneT : 1 ≤ T
  size : (n:ℝ) = T^3
  unit : T = (n:ℝ)^(1/3:ℝ)
  lo : 0 ≤ c
  hi : d ≤ 1
  left : c < x
  right : x < d
  lip : LipK K g
  close : ∀ σ z, c ≤ z → (z < d ∨ z = d ∧ σ z = false) →
    |height (lawTime (densLaw f)) Λ n T w x σ z - g (T*(z-x))| ≤ e
  guard : Guard f n B c d w

section Paths
variable {f g : ℝ → ℝ} {Λ B K e T a b c d x z p m : ℝ} {n : ℕ} {w : Batch} {σ : ℝ → Bool}
  {P : Bins}

theorem Ready.posT (h : Ready f Λ B K e g n T c d x w) : 0 < T := one_pos.trans_le h.oneT

theorem Ready.posn (h : Ready f Λ B K e g n T c d x w) : 0 < n := by
  have h1 : (0:ℝ) < n := by rw [h.size]; exact pow_pos h.posT 3
  exact_mod_cast h1

theorem Ready.posK (h : Ready f Λ B K e g n T c d x w) : 0 ≤ K := by
  simpa using (abs_nonneg _).trans (h.lip 1 0)

/-- Left heights differ by the noise. -/
theorem Ready.noise_eq (h : Ready f Λ B K e g n T c d x w) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ z)
    (h2 : z ≤ 1) : height (lawTime (densLaw f)) Λ n T w x (fun _ => false) z -
      height (lawTime (densLaw f)) Λ n T w x (fun _ => false) y = Λ * noise f n w y z := by
  have h3 := countIn_mono (Iio_subset_Iio h1) w
  have h4 : (cnt w y z : ℝ) = countIn (Iio z) w - countIn (Iio y) w := by
    rw [cnt, count_ico_sub, Nat.cast_sub h3]
  rw [height_eq h.posT, height_eq h.posT, noise, ← h.unit, h4, ← densLaw_time h.dens h0 h1 h2]
  simp only [sideCnt, Bool.false_eq_true, ite_false]
  ring

/-- A bound for left heights passes to marked heights. -/
theorem Ready.height_lim (h : Ready f Λ B K e g n T c d x w) {u s : ℝ} (hz : z < s)
    {β : ℝ → ℝ} (hβ : Continuous β)
    (h1 : ∀ v ∈ Ico z s, |height (lawTime (densLaw f)) Λ n T w x (fun _ => false) v - u| ≤ β v)
    (σ : ℝ → Bool) : |height (lawTime (densLaw f)) Λ n T w x σ z - u| ≤ β z := by
  have := h.dens.prob
  cases hσ : σ z with
  | false =>
    rw [height_congr (σ := fun _ => false) hσ]
    exact h1 z ⟨le_rfl, hz⟩
  | true =>
    have hF := continuous_lawTime (densLaw f)
    set F := lawTime (densLaw f)
    have h2 : ∀ᶠ v in 𝓝[>] z,
        |Λ*((countIn (Iic z) w - n*F v - compL F n w x)/T) - u| ≤ β v := by
      filter_upwards [count_right w z, Ioo_mem_nhdsGT hz] with v hv hv'
      have := h1 v ⟨hv'.1.le, hv'.2⟩
      rw [height_eq h.posT] at this
      simp only [sideCnt, Bool.false_eq_true, ite_false] at this
      rwa [hv.1] at this
    have h3 : height F Λ n T w x σ z = Λ*((countIn (Iic z) w - n*F z - compL F n w x)/T) := by
      rw [height_eq h.posT, sideCnt, hσ]; rfl
    rw [h3]
    have l1 := ((show Continuous fun v => |Λ*((countIn (Iic z) w - n*F v - compL F n w x)/T) - u|
      by fun_prop).tendsto z).mono_left (nhdsWithin_le_nhds (s := Ioi z))
    exact le_of_tendsto_of_tendsto l1 ((hβ.tendsto z).mono_left nhdsWithin_le_nhds) h2

/-- The constant for the increments of the path. -/
def rough (Λ B K e : ℝ) : ℝ := 2*e + K + Λ*B + Λ

/-- **Increments of the path** from a point in the block to any other point (4.2). -/
theorem Ready.height_le (h : Ready f Λ B K e g n T c d x w) (hp : p ∈ Ioo c d) (h0 : 0 ≤ z)
    (h1 : z ≤ 1) (hσ : σ z = true → z < 1) :
    |height (lawTime (densLaw f)) Λ n T w x σ z - height (lawTime (densLaw f)) Λ n T w x σ p| ≤
      rough Λ B K e * (1 + T*|z-p|) := by
  have hT := h.posT
  have hK := h.posK
  have hΛ := h.posΛ
  have he := h.pose
  have hcd : c < d := h.left.trans h.right
  have hΛB : 0 ≤ Λ*B := mul_nonneg hΛ.le h.posB
  have h2 := h.close σ p hp.1.le (.inl hp.2)
  -- the distance within the block
  have hg (y : ℝ) : |g (T*(y-x)) - g (T*(p-x))| ≤ K*(T*|y-p|) := by
    have := h.lip (T*(y-x)) (T*(p-x))
    rwa [show T*(y-x) - T*(p-x) = T*(y-p) by ring, abs_mul, abs_of_pos hT] at this
  have fin {D : ℝ} (hD : 0 ≤ D)
      (hz : |height (lawTime (densLaw f)) Λ n T w x σ z -
        height (lawTime (densLaw f)) Λ n T w x σ p| ≤ 2*e + Λ*B + (K+Λ)*D) (hDz : D = T*|z-p|) :
      |height (lawTime (densLaw f)) Λ n T w x σ z - height (lawTime (densLaw f)) Λ n T w x σ p| ≤
        rough Λ B K e * (1 + T*|z-p|) := by
    rw [← hDz, rough]
    refine hz.trans ?_
    have : 0 ≤ (2*e + Λ*B)*D := by positivity
    nlinarith
  rcases lt_or_ge z c with hz | hz
  · have h3 := h.close (fun _ => false) c le_rfl (.inl hcd)
    have h4 := h.height_lim (u := height (lawTime (densLaw f)) Λ n T w x (fun _ => false) c) hz
      (β := fun v => Λ*(B + T*(c-v))) (by fun_prop) (fun v hv => by
        rw [abs_sub_comm, h.noise_eq (h0.trans hv.1) hv.2.le (hcd.le.trans h.hi), abs_mul,
          abs_of_pos hΛ, h.unit]
        exact mul_le_mul_of_nonneg_left (h.guard.1 v (h0.trans hv.1) hv.2.le) hΛ.le) σ
    have h5 := hg c
    have e1 : |z-p| = p-z := by rw [abs_sub_comm]; exact abs_of_pos (by linarith [hp.1])
    have e2 : |c-p| = p-c := by rw [abs_sub_comm]; exact abs_of_pos (by linarith [hp.1])
    rw [e2] at h5
    refine fin (D := T*(p-z)) (mul_nonneg hT.le (by linarith [hp.1])) ?_ (by rw [e1])
    have h6 : K*(T*(p-c)) ≤ K*(T*(p-z)) := by gcongr
    have h7 : Λ*(T*(c-z)) ≤ Λ*(T*(p-z)) := by gcongr; exact hp.1.le
    rw [abs_le] at h2 h3 h4 h5 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  rcases lt_or_ge z d with hz' | hz'
  · have h3 := h.close σ z hz (.inl hz')
    have h5 := hg z
    refine fin (D := T*|z-p|) (by positivity) ?_ rfl
    have : 0 ≤ Λ*(T*|z-p|) := by positivity
    rw [abs_le] at h2 h3 h5 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
  · have h3 := h.close (fun _ => false) d hcd.le (.inr ⟨rfl, rfl⟩)
    have h8 (v : ℝ) (hv : d ≤ v) (hv1 : v ≤ 1) :
        |height (lawTime (densLaw f)) Λ n T w x (fun _ => false) v -
          height (lawTime (densLaw f)) Λ n T w x (fun _ => false) d| ≤ Λ*(B + T*(v-d)) := by
      rw [h.noise_eq (h.lo.trans hcd.le) hv hv1, abs_mul, abs_of_pos hΛ, h.unit]
      exact mul_le_mul_of_nonneg_left (h.guard.2 v hv hv1) hΛ.le
    have h4 : |height (lawTime (densLaw f)) Λ n T w x σ z -
        height (lawTime (densLaw f)) Λ n T w x (fun _ => false) d| ≤ Λ*(B + T*(z-d)) := by
      cases hσz : σ z with
      | false =>
        rw [height_congr (σ := fun _ => false) hσz]
        exact h8 z hz' h1
      | true =>
        exact h.height_lim (hσ hσz) (β := fun v => Λ*(B + T*(v-d))) (by fun_prop)
          (fun v hv => h8 v (hz'.trans hv.1) hv.2.le) σ
    have h5 := hg d
    have e1 : |z-p| = z-p := abs_of_pos (by linarith [hp.2])
    have e2 : |d-p| = d-p := abs_of_pos (by linarith [hp.2])
    rw [e2] at h5
    refine fin (D := T*(z-p)) (mul_nonneg hT.le (by linarith [hp.2])) ?_ (by rw [e1])
    have h6 : K*(T*(d-p)) ≤ K*(T*(z-p)) := by gcongr
    have h7 : Λ*(T*(z-d)) ≤ Λ*(T*(z-p)) := by gcongr; exact hp.2.le
    rw [abs_le] at h2 h3 h4 h5 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-! ### Knots near the mark -/

/-- The interval [a,b) contains the block. -/
structure Around (a b c d : ℝ) : Prop where
  a0 : 0 ≤ a
  ac : a ≤ c
  db : d ≤ b
  b1 : b ≤ 1

/-- The bias of a bin that meets the block has the order of the third power of its length, and m is
large. J is the number of parts of a long bin. -/
structure Long (f : ℝ → ℝ) (Λ S β C m : ℝ) (J : ℕ) (c d : ℝ) : Prop where
  lip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)
  low : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → (∃ p ∈ Ioo c d, l ≤ p ∧ p ≤ r) → β*(r-l)^3 ≤ bias f l r
  posJ : 0 < J
  parts : 2*S^2 ≤ β*J^2
  one : 1 ≤ m
  big : 8*C^2*J^2 < Λ^2*β*m^2

/-- **A function with the biases of f in local units.** -/
theorem unit_bias (hf : Continuous f) (hΛ : 0 < Λ) (hT : 0 < T) (x : ℝ) {l r : ℝ} (h : l < r) :
    bias (fun t => (f (x + 1/T*t) - 0)/(1/(Λ*T))) (T*(l-x)) (T*(r-x)) = T^3*Λ^2*bias f l r := by
  have e (z : ℝ) : x + 1/T*(T*(z-x)) = z := by field_simp; ring
  rw [CountClt.bias_scale hf (by positivity) (by positivity) 0
    (mul_lt_mul_of_pos_left (sub_lt_sub_right h x) hT), e, e]
  field_simp

/-- **No long bin across the block.** J equal parts have a smaller bias. The noise of the parts has
only the order of the length. -/
theorem Ready.no_long (h : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) (hp : p ∈ Ioo c d) {S β : ℝ} {J : ℕ}
    (hL : Long f Λ S β (rough Λ B K e) m J c d) {l r : ℝ} (he : (l,r) ∈ P) (h1 : m ≤ T*(p-l))
    (h2 : m ≤ T*(r-p)) : False := by
  have hT := h.posT
  have hn := h.posn
  have hm := hL.one
  have hJ : (0:ℝ) < J := by exact_mod_cast hL.posJ
  obtain ⟨h3, h4, h5⟩ := hP.part.proper _ he
  simp only at h3 h4 h5
  have hl0 := hab.a0.trans h3
  have hr1 := h5.trans hab.b1
  have hC : 0 ≤ rough Λ B K e := by
    have := h.posK; have := h.posΛ; have := h.posB; have := h.pose; unfold rough; positivity
  set C := rough Λ B K e
  obtain ⟨H, hH⟩ : ∃ H, H = T*(r-l) := ⟨_, rfl⟩
  have hH2 : 2*m ≤ H := by rw [hH]; linarith
  have hH0 : 0 < H := by linarith
  -- the parts
  let v (i : ℕ) : ℝ := l + i*((r-l)/J)
  have hlp : l ≤ p := by by_contra! h; nlinarith
  have hpr : p ≤ r := by by_contra! h; nlinarith
  have hrl : 0 < (r-l)/J := div_pos (sub_pos.mpr h4) hJ
  have hvm : Monotone v := fun i j hij => by simp only [v]; gcongr
  have v0 : v 0 = l := by simp [v]
  have vJ : v J = r := by simp only [v]; field_simp; ring
  have vs (i : ℕ) : v (i+1) - v i = (r-l)/J := by simp only [v]; push_cast; ring
  have vin (i : ℕ) (hi : i ≤ J) : l ≤ v i ∧ v i ≤ r := ⟨v0 ▸ hvm (Nat.zero_le i), vJ ▸ hvm hi⟩
  have hs3 (φ : ℝ × ℝ → ℝ) := hP.part.sum_three he φ
  have pA := hP.part.left_of he
  have pB := hP.part.right_of he
  simp only at hs3 pA pB
  have pN : PartOn l r (seqBins v J) := seqBins_partOn hvm v0 vJ
  have pNB := pN.union pB h4.le h5
  have h6 := hP.le_marked h.cont hn (h3.trans_lt (h4.trans_le h5))
    (pA.union pNB h3 (h4.le.trans h5)) hP.left hP.right
  change ∑ e ∈ P, markBin f n w σ e ≤ ∑ e ∈ _, markBin f n w σ e at h6
  rw [hs3, Finset.sum_union (pA.disjoint pNB), Finset.sum_union (pN.disjoint pB),
    seqBins_sum hvm _ (fun z => by simp [markBin])] at h6
  have h7 : markBin f n w σ (l,r) ≤ ∑ i ∈ Finset.range J, markBin f n w σ (v i, v (i+1)) := by
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg Λ)
  have step {l r : ℝ} (a1 : 0 ≤ l) (a2 : l < r) (a3 : r ≤ 1) :=
    bin_step (w := w) (σ := σ) h.cont h.dens hT h.size a1 a2 a3 (unit_bias h.cont h.posΛ hT x a2)
  -- the bin
  have h9 : Λ^2*β*H^3 ≤ Λ^2 * markBin f n w σ (l,r) := by
    rw [step hl0 h4 hr1, CountClt.step, unit_bias h.cont h.posΛ hT x h4]
    have a1 := mul_le_mul_of_nonneg_left (hL.low l r hl0 h4 hr1 ⟨p, hp, hlp, hpr⟩)
      (show 0 ≤ T^3*Λ^2 by positivity)
    have a2 : 0 ≤ (height (lawTime (densLaw f)) Λ n T w x σ r -
        height (lawTime (densLaw f)) Λ n T w x σ l)^2/(T*(r-x) - T*(l-x)) :=
      div_nonneg (sq_nonneg _) (by rw [← mul_sub]; exact mul_nonneg hT.le (by linarith))
    calc _ = T^3*Λ^2*(β*(r-l)^3) := by rw [hH]; ring
      _ ≤ _ := by simp only; linarith
  -- one part
  have h10 (i : ℕ) (hi : i < J) :
      Λ^2 * markBin f n w σ (v i, v (i+1)) ≤ 16*C^2*H*J + Λ^2*S^2*H^3/J^3 := by
    have a1 := vin i hi.le
    have a2 := vin (i+1) hi
    have a3 : v i < v (i+1) := by have := vs i; linarith
    have ht (i : ℕ) (hi : i ≤ J) : |height (lawTime (densLaw f)) Λ n T w x σ (v i) -
        height (lawTime (densLaw f)) Λ n T w x σ p| ≤ C*(2*H) := by
      have b1 := vin i hi
      refine (h.height_le (σ := σ) hp (hl0.trans b1.1) (b1.2.trans hr1) fun hσ =>
        (b1.2.trans hr1).lt_of_ne fun h10 => ?_).trans (mul_le_mul_of_nonneg_left ?_ hC)
      · have : v i = b := le_antisymm (b1.2.trans h5) (h10 ▸ hab.b1)
        rw [this, hP.right] at hσ
        exact Bool.false_ne_true hσ
      · have b2 : T*|v i - p| ≤ H := by
          rw [hH]
          refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hT.le <;> nlinarith
        linarith
    rw [step (hl0.trans a1.1) a3 (a2.2.trans hr1), CountClt.step, unit_bias h.cont h.posΛ hT x a3]
    have b1 := bias_high h.cont hL.lip (hl0.trans a1.1) a3.le (a2.2.trans hr1)
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ T^3*Λ^2 by positivity)
    have b3 := abs_le.mp (ht i hi.le)
    have b4 := abs_le.mp (ht (i+1) hi)
    have b5 : (height (lawTime (densLaw f)) Λ n T w x σ (v (i+1)) -
        height (lawTime (densLaw f)) Λ n T w x σ (v i))^2 ≤ (4*C*H)^2 :=
      sq_le_sq' (by linarith [b3.2, b4.1]) (by linarith [b3.1, b4.2])
    have b6 : T*(v (i+1)-x) - T*(v i-x) = H/J := by
      rw [← mul_sub, sub_sub_sub_cancel_right, vs, hH]; ring
    simp only
    rw [b6]
    rw [vs] at b2
    refine add_le_add ((div_le_div_of_nonneg_right b5 (by positivity)).trans (le_of_eq ?_))
      (b2.trans (le_of_eq ?_))
    · field_simp; ring
    · rw [hH]; ring
  rw [Finset.mul_sum] at h8
  have h11 := h9.trans (h8.trans (Finset.sum_le_sum fun i hi => h10 i (Finset.mem_range.mp hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h11
  have h12 : (J:ℝ)*(16*C^2*H*J + Λ^2*S^2*H^3/J^3) = 16*C^2*J^2*H + Λ^2*H^3*(S^2/J^2) := by
    field_simp
  have h13 : S^2/J^2 ≤ β/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hL.parts]
  have h14 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ Λ^2*H^3 by positivity)
  have hβ : 0 < β := by
    by_contra! h15
    have := hL.big
    have h16 : Λ^2*β*m^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h15)
        (sq_nonneg _)
    linarith [show 0 ≤ 8*C^2*(J:ℝ)^2 by positivity]
  have h15 : (2*m)^2 ≤ H^2 := pow_le_pow_left₀ (by linarith) hH2 2
  have h16 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ Λ^2*β/2 by positivity)
  have h17 : 16*C^2*J^2 < Λ^2*β/2*H^2 := by linarith [hL.big]
  have h18 := mul_lt_mul_of_pos_right h17 hH0
  rw [h12] at h11
  linarith

/-- **A knot near every point of the block.** -/
theorem Ready.exists_knot (h : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) {S β : ℝ} {J : ℕ} (hL : Long f Λ S β (rough Λ B K e) m J c d)
    (h1 : c < p) (h2 : p + m/T < d) : ∃ q ∈ P, T*|q.1-p| ≤ m := by
  have hT := h.posT
  have hm := hL.one
  have hmT : 0 < m/T := by positivity
  have hpd : p < d := by linarith
  obtain ⟨q, hq, hq1, hq2⟩ := hP.part.covers p ⟨hab.ac.trans h1.le, hpd.trans_le hab.db⟩
  by_cases h3 : T*(p-q.1) ≤ m
  · exact ⟨q, hq, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq1)]⟩
  have h4 : T*(q.2-p) < m := by
    by_contra! h5
    exact h.no_long hab hP ⟨h1, hpd⟩ hL hq (not_le.mp h3).le h5
  have h5 : q.2 - p < m/T := by rw [lt_div_iff₀ hT]; linarith
  obtain ⟨u, hu, hu1, hu2⟩ := hP.part.covers q.2 ⟨by linarith [hab.ac], by linarith [hab.db]⟩
  have h6 : u.1 = q.2 := by
    rcases hP.part.sep u hu q hq with rfl | h6 | h6
    · exact absurd hu2 (lt_irrefl _)
    · linarith
    · exact le_antisymm hu1 h6
  exact ⟨u, hu, by rw [h6, abs_of_pos (sub_pos.mpr hq2)]; exact h4.le⟩

/-! ### The chain between two knots -/

/-- The chain of an optimal partition between two knots is a cheapest chain. -/
theorem Ready.cheapest (h : Ready f Λ B K e g n T c d x w) (hab : Around a b c d)
    (hP : WinMin f n a b w σ P) {φ : ℝ → ℝ} (hφ : ∀ l r, 0 ≤ l → l < r → r ≤ 1 →
      bias φ (T*(l-x)) (T*(r-x)) = T^3*Λ^2*bias f l r) {s u : ℝ} (hs : ∃ q ∈ P, q.1 = s)
    (hu : ∃ q ∈ P, q.1 = u) (has : a < s) (hsu : s < u) (hub : u < b) :
    ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = s ∧ t k = u ∧ (∀ i < k, (t i, t (i+1)) ∈ P) ∧
      CountClt.IsChain (pathL (lawTime (densLaw f)) Λ n T w x)
        (pathU (lawTime (densLaw f)) Λ n T w x) k (fun i => T*(t i-x))
        (fun i => height (lawTime (densLaw f)) Λ n T w x σ (t i)) ∧
      CountClt.Cheapest (pathL (lawTime (densLaw f)) Λ n T w x)
        (pathU (lawTime (densLaw f)) Λ n T w x) φ k (fun i => T*(t i-x))
        (fun i => height (lawTime (densLaw f)) Λ n T w x σ (t i)) := by
  have hT := h.posT
  have hn := h.posn
  set F := lawTime (densLaw f) with hF
  -- three parts
  obtain ⟨pA, pR, hAR⟩ := cut_at hP.part (hsu.trans hub) hs
  obtain ⟨q, hq, hq1⟩ := hu
  obtain ⟨pM, pB, hMB⟩ := cut_at pR hub
    ⟨q, Finset.mem_filter.mpr ⟨hq, by rw [hq1]; exact hsu.le⟩, hq1⟩
  set A := leftPart s P
  set R := rightPart s P
  set Mi := leftPart u R
  set Q := rightPart u R
  have hMP : Mi ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sum3 (φ : ℝ × ℝ → ℝ) : ∑ e ∈ P, φ e = ∑ e ∈ A, φ e + (∑ e ∈ Mi, φ e + ∑ e ∈ Q, φ e) := by
    rw [← hAR, Finset.sum_union (pA.disjoint pR), ← hMB, Finset.sum_union (pM.disjoint pB)]
  obtain ⟨k, t, t1, t2, t3, t4, t5⟩ := part_list pM hsu
  have hs0 : 0 ≤ s := hab.a0.trans has.le
  have hu1 : u ≤ 1 := hub.le.trans hab.b1
  have hst (τ : ℝ → Bool) (e : ℝ × ℝ) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1) :
      Λ^2 * markBin f n w τ e = CountClt.step φ (T*(e.1-x), height F Λ n T w x τ e.1)
        (T*(e.2-x), height F Λ n T w x τ e.2) :=
    bin_step h.cont h.dens hT h.size h0 h1 h2 (hφ _ _ h0 h1 h2)
  refine ⟨k, t, t2, t3, fun i hi => hMP (t4 i hi), ⟨fun i hi => ?_, fun i _ => ?_⟩, ?_⟩
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_right (t1 i hi) x) hT
  · unfold height
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  -- another chain
  intro k' t' y' hC a1 a2 a3 a4
  simp only [t2, t3] at a1 a2 a3 a4
  obtain ⟨ρ, hρ⟩ := chain_marks hC
  let v (i : ℕ) : ℝ := x + t' (min i k')/T
  have hv (i : ℕ) : T*(v i - x) = t' (min i k') := by
    simp only [v, add_sub_cancel_left, mul_div_cancel₀ _ hT.ne']
  have hvm : Monotone v := monotone_nat_of_le_succ fun i => by
    have : t' (min i k') ≤ t' (min (i+1) k') := by
      rcases lt_or_ge i k' with h1 | h1
      · rw [min_eq_left h1.le, min_eq_left h1]; exact (hC.mono i h1).le
      · rw [min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ i))]
    simp only [v]; gcongr
  have back {z z' : ℝ} (h1 : T*(z-x) = T*(z'-x)) : z = z' := by
    have := mul_left_cancel₀ hT.ne' h1; linarith
  have v0 : v 0 = s := back (by rw [hv, Nat.zero_min]; exact a1)
  have vk : v k' = u := back (by rw [hv, min_self]; exact a3)
  -- marks
  let τ (z : ℝ) : Bool := if s ≤ z ∧ z ≤ u then ρ (T*(z-x)) else σ z
  have hy (i : ℕ) (hi : i ≤ k') : height F Λ n T w x τ (v i) = y' i := by
    have h1 : s ≤ v i := v0 ▸ hvm (Nat.zero_le i)
    have h2 : v i ≤ u := vk ▸ hvm hi
    have h3 : τ (v i) = ρ (t' i) := by
      change (if _ then _ else _) = _
      rw [ite_eq_left ⟨h1, h2⟩, hv, min_eq_left hi]
    rw [← hρ i hi, height, h3, hv, min_eq_left hi]
  have hτs : height F Λ n T w x τ s = height F Λ n T w x σ s := by
    rw [← v0, hy 0 (Nat.zero_le _), v0, a2]
  have hτu : height F Λ n T w x τ u = height F Λ n T w x σ u := by
    rw [← vk, hy k' le_rfl, vk, a4]
  have hτ (z : ℝ) (hz : z ≤ s ∨ u ≤ z) : height F Λ n T w x τ z = height F Λ n T w x σ z := by
    by_cases h1 : s ≤ z ∧ z ≤ u
    · rcases hz with h2 | h2
      · rw [le_antisymm h2 h1.1, hτs]
      · rw [le_antisymm h1.2 h2, hτu]
    · exact height_congr (ite_eq_right h1)
  have pN : PartOn s u (seqBins v k') := seqBins_partOn hvm v0 vk
  have h6 := hP.le_marked h.cont hn (has.trans (hsu.trans hub)) (ρ := τ)
    (pA.union (pN.union pB hsu.le hub.le) has.le (hsu.trans hub).le)
    (by simp only [τ]; rw [ite_eq_right (fun h => h.1.not_gt has)]; exact hP.left)
    (by simp only [τ]; rw [ite_eq_right (fun h => h.2.not_gt hub)]; exact hP.right)
  change ∑ e ∈ P, markBin f n w σ e ≤ ∑ e ∈ _, markBin f n w τ e at h6
  rw [sum3, Finset.sum_union (pA.disjoint (pN.union pB hsu.le hub.le)),
    Finset.sum_union (pN.disjoint pB)] at h6
  have posΛ2 : 0 < Λ^2 := pow_pos h.posΛ 2
  have eA : ∑ e ∈ A, markBin f n w τ e = ∑ e ∈ A, markBin f n w σ e :=
    Finset.sum_congr rfl fun e he => by
      obtain ⟨h1, h2, h3⟩ := pA.proper e he
      refine mul_left_cancel₀ posΛ2.ne' ?_
      have h4 := hab.a0.trans h1
      have h5 := h3.trans (hsu.le.trans hu1)
      rw [hst τ e h4 h2 h5, hst σ e h4 h2 h5, hτ _ (.inl h3), hτ _ (.inl (h2.le.trans h3))]
  have eQ : ∑ e ∈ Q, markBin f n w τ e = ∑ e ∈ Q, markBin f n w σ e :=
    Finset.sum_congr rfl fun e he => by
      obtain ⟨h1, h2, h3⟩ := pB.proper e he
      refine mul_left_cancel₀ posΛ2.ne' ?_
      have h4 := (hs0.trans hsu.le).trans h1
      have h5 := h3.trans hab.b1
      rw [hst τ e h4 h2 h5, hst σ e h4 h2 h5, hτ _ (.inr h1), hτ _ (.inr (h1.trans h2.le))]
  rw [eA, eQ] at h6
  have h7 : ∑ e ∈ Mi, markBin f n w σ e ≤ ∑ e ∈ seqBins v k', markBin f n w τ e := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 posΛ2.le
  rw [t5, seqBins_sum hvm _ (fun z => by simp [markBin]), Finset.mul_sum, Finset.mul_sum] at h8
  refine (le_of_eq ?_).trans (h8.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := pM.proper _ (t4 i (Finset.mem_range.mp hi))
    exact (hst σ _ (hs0.trans h1) h2 (h3.trans hu1)).symm
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have h1 : v i < v (i+1) := by
      have := hC.mono i hi
      simp only [v, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      gcongr
    have h2 : 0 ≤ v i := hs0.trans (v0 ▸ hvm (Nat.zero_le i))
    have h3 : v (i+1) ≤ 1 := (vk ▸ hvm hi : v (i+1) ≤ u).trans hu1
    rw [hst τ _ h2 h1 h3, CountClt.step]
    simp only
    rw [hy i hi.le, hy (i+1) hi, hv, hv, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]

/-- **The mark is a cut**, if f is steep in the block. -/
theorem Ready.splits (h : Ready f Λ B K e g n T c d x w) (hs : SteepOn Λ f c d) (hΛ : 1 ≤ Λ)
    {S β : ℝ} {J : ℕ} (hL : Long f Λ S β (rough Λ B K e) m J c d) {C₁ M ρ γ : ℝ}
    (h1 : countIn {x} w = 1) (hC : C₁ = 61*(Λ^2)^2) (hM : M = 5*(Λ^2)^2) (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hργ : ρ + γ ≤ 1/(11000*(Λ^2)^2))
    (hsh : CountClt.Shape (pathL (lawTime (densLaw f)) Λ n T w x)
      (pathU (lawTime (densLaw f)) Λ n T w x) C₁ M (2+2*m) ρ γ)
    (hc : c < x - (2+2*m)/T) (hd : x + (2+2*m)/T < d) : Splits f n w c d x := by
  have hT := h.posT
  have hm := hL.one
  subst hC hM
  refine splits_of_knot h.cont h.posn ⟨h.left, h.right⟩ fun a b ha hac hdb hb σ P hP => ?_
  have hab : Around a b c d := ⟨ha, hac, hdb, hb⟩
  have e1 : (2+2*m)/T = (2+m)/T + m/T := by rw [← add_div]; congr 1; ring
  have hmT : 0 < m/T := by positivity
  have hmT' : 0 < (2+m)/T := by positivity
  have e2 : T*((2+m)/T) = 2+m := mul_div_cancel₀ _ hT.ne'
  obtain ⟨q, hq, hq1⟩ := h.exists_knot (p := x - (2+m)/T) hab hP hL (by linarith)
    (by linarith [h.right])
  obtain ⟨r, hr, hr1⟩ := h.exists_knot (p := x + (2+m)/T) hab hP hL (by linarith [h.left])
    (by linarith)
  have hq2 : -(2+2*m) ≤ T*(q.1-x) ∧ T*(q.1-x) ≤ -2 := by
    rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT] at hq1
    have := abs_le.mp hq1
    rw [show T*(q.1-(x-(2+m)/T)) = T*(q.1-x) + T*((2+m)/T) by ring, e2] at this
    constructor <;> linarith
  have hr2 : 2 ≤ T*(r.1-x) ∧ T*(r.1-x) ≤ 2+2*m := by
    rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT] at hr1
    have := abs_le.mp hr1
    rw [show T*(r.1-(x+(2+m)/T)) = T*(r.1-x) - T*((2+m)/T) by ring, e2] at this
    constructor <;> linarith
  have hqx : q.1 < x := by by_contra! h2; nlinarith
  have hxr : x < r.1 := by by_contra! h2; nlinarith
  have haq : a < q.1 := by
    have : -((2+2*m)/T) ≤ q.1 - x := by rw [← neg_div, div_le_iff₀ hT]; linarith
    linarith
  have hrb : r.1 < b := by
    have : r.1 - x ≤ (2+2*m)/T := by rw [le_div_iff₀ hT]; linarith
    linarith
  obtain ⟨k, t, t1, t2, t3, hch, hmin⟩ := h.cheapest hab hP
    (φ := fun t => (f (x + 1/T*t) - 0)/(1/(Λ*T)))
    (fun l r _ hlr _ => unit_bias h.cont h.posΛ hT x hlr) ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ haq
    (hqx.trans hxr) hrb
  -- the slopes in the block
  have hin {t : ℝ} (h1 : -(2+2*m) ≤ t) (h2 : t ≤ 2+2*m) : c ≤ x + 1/T*t ∧ x + 1/T*t ≤ d := by
    have h3 : 1/T*t ≤ (2+2*m)/T := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h2 hT.le
    have h4 : -((2+2*m)/T) ≤ 1/T*t := by
      rw [one_div_mul_eq_div, ← neg_div]; exact div_le_div_of_nonneg_right h1 hT.le
    constructor <;> linarith
  have hloc {F : ℝ → ℝ} (hF : UpOn Λ F c d) (s t : ℝ) (h1 : -(2+2*m) ≤ s) (h2 : s ≤ t)
      (h3 : t ≤ 2+2*m) : t - s ≤ Λ*T*(F (x + 1/T*t) - F (x + 1/T*s)) ∧
        Λ*T*(F (x + 1/T*t) - F (x + 1/T*s)) ≤ Λ^2*(t - s) := by
    have hΛ0 := h.posΛ
    obtain ⟨a1, a2⟩ := hF (x + 1/T*s) (x + 1/T*t) (hin h1 (h2.trans h3)).1 (by gcongr)
      (hin (h1.trans h2) h3).2
    have e3 : x + 1/T*t - (x + 1/T*s) = (t-s)/T := by ring
    rw [e3] at a1 a2
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ Λ*T by positivity)
    have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ Λ*T by positivity)
    rw [show Λ*T*((t-s)/T/Λ) = t-s by field_simp] at a3
    rw [show Λ*T*(Λ*((t-s)/T)) = Λ^2*(t-s) by field_simp] at a4
    exact ⟨a3, a4⟩
  have eφ (F : ℝ → ℝ) (s t : ℝ) : (F (x + 1/T*t) - 0)/(1/(Λ*T)) - (F (x + 1/T*s) - 0)/(1/(Λ*T)) =
      Λ*T*(F (x + 1/T*t) - F (x + 1/T*s)) := by
    have := h.posΛ.ne'
    field_simp; ring
  obtain ⟨i, hi, i1, i2⟩ : ∃ i ≤ k, T*(t i - x) = 0 ∧
      height (lawTime (densLaw f)) Λ n T w x σ (t i) = 0 := by
    rcases hs with hs | hs
    · exact CountClt.forced_knot (one_le_pow₀ hΛ) hρ hγ hργ
        (fun s t h1 h2 h3 => by rw [eφ f]; exact hloc hs s t h1 h2 h3) hsh hch
        (by simp only [t1]; exact hq2.1) (by simp only [t1]; exact hq2.2)
        (by simp only [t2]; exact hr2.1) (by simp only [t2]; exact hr2.2) hmin
    · exact CountClt.forced_knot_anti (one_le_pow₀ hΛ) hρ hγ hργ
        (fun s t h1 h2 h3 => by
          have := hloc hs s t h1 h2 h3
          rw [eφ f t s]
          rwa [show -f (x + 1/T*t) - -f (x + 1/T*s) = f (x + 1/T*s) - f (x + 1/T*t) by ring]
            at this) hsh hch
        (by simp only [t1]; exact hq2.1) (by simp only [t1]; exact hq2.2)
        (by simp only [t2]; exact hr2.1) (by simp only [t2]; exact hr2.2) hmin
  have hix : t i = x := by
    rcases mul_eq_zero.mp i1 with h2 | h2
    · exact absurd h2 hT.ne'
    · linarith
  have hik : i < k := hi.lt_of_ne fun h2 => by rw [h2, t2] at hix; exact hxr.ne' hix
  refine ⟨?_, _, t3 i hik, hix⟩
  by_contra hσ
  rw [Bool.not_eq_false] at hσ
  simp only [hix, height, hσ, ite_true, sub_self, mul_zero, pathU_zero h1] at i2
  exact (div_pos h.posΛ hT).ne' i2

end Paths

/-- A cutter for the blocks in which f is steep. In other blocks the position need not be a cut. -/
structure SteepCutter (f : ℝ → ℝ) (Λ b B p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch)
    (τ : ℕ → ℝ → ℝ → Batch → ℝ) (n : ℕ) : Prop where
  event : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)
  likely : ∀ c d, IsBlock n b c d → p ≤ (poissonSample (densLaw f) n).real (G n c d)
  own : ∀ c d, IsBlock n b c d → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ n c d w' = τ n c d w
  middle : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d,
    (3*c + d)/4 ≤ τ n c d w ∧ τ n c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → SteepOn Λ f c d → ∀ w ∈ G n c d, Guard f n B c d w →
    Splits f n w c d (τ n c d w)

/-- The same without the bound for the bias of all bins: `cut` asks for it for the bins that meet the
block only. -/
structure SteepCutterAt (f : ℝ → ℝ) (Λ β b B p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch)
    (τ : ℕ → ℝ → ℝ → Batch → ℝ) (n : ℕ) : Prop where
  event : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)
  likely : ∀ c d, IsBlock n b c d → p ≤ (poissonSample (densLaw f) n).real (G n c d)
  own : ∀ c d, IsBlock n b c d → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ n c d w' = τ n c d w
  middle : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d,
    (3*c + d)/4 ≤ τ n c d w ∧ τ n c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → SteepOn Λ f c d →
    (∀ l r, 0 ≤ l → l < r → r ≤ 1 → (∃ p ∈ Ioo c d, l ≤ p ∧ p ≤ r) → β*(r-l)^3 ≤ bias f l r) →
    ∀ w ∈ G n c d, Guard f n B c d w → Splits f n w c d (τ n c d w)

/-- **Lemma 4 for steep blocks**, with constants that serve all densities with the same bounds. A
block in which f is steep has, with a probability bounded below, a position that is a cut if the
guards hold. The position and the event use the data in the block only. Outside the block f may
have kinks. -/
theorem steep_cut_unif {lo hi S β Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hβ : 0 < β) (hΛ1 : 1 ≤ Λ)
    {B : ℝ} (hB' : 0 ≤ B) : ∃ (b p : ℝ) (G : (ℝ → ℝ) → ℕ → ℝ → ℝ → Set Batch)
      (τ : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ), 0 < b ∧ 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℝ → ℝ, Bounds f lo hi S → Continuous f → H1Density f →
        [IsProbabilityMeasure (densLaw f)] → SteepCutterAt f Λ β b B p (G f) (τ f) n := by
  have hΛ : 0 < Λ := by linarith
  let D := (Λ^2)^2
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ hΛ1)
  let C₁ := 61*D
  let M := 5*D
  let ρ := 1/(22000*D)
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by unfold ρ; rw [div_le_one (by positivity)]; linarith
  have hC : 0 < C₁ := by positivity
  have hM : 0 < M := by positivity
  let K := C₁ + (M+1)/ρ + 1
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 1 (2*S^2/β))
  have hJ1 : (1:ℝ) ≤ J := (le_max_left _ _).trans hJ
  let u := 8*rough Λ B K (ρ+Λ)^2*J^2/(Λ^2*β)
  have hu : 0 ≤ u := by positivity
  let m := u + 1
  have hm : 1 ≤ m := by unfold m; linarith
  let b := 4*(2+2*m)+4
  have hb : 0 < b := by positivity
  obtain ⟨q, hq, hsp⟩ := shape_prob_unif hlo hhi hΛ hC hM hρ hρ1 hρ hb
  refine ⟨b, q, fun f => shapeEvent (lawTime (densLaw f)) Λ C₁ M ρ ρ b,
    fun f => shapeMark (lawTime (densLaw f)) Λ C₁ M ρ ρ b, hb, hq, ?_⟩
  have hTlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsp, hTlim.eventually_ge_atTop 1] with n hsp hT1 f hbd hf hd _
  have : NullSingletonClass (densLaw f) := densLaw_null
  replace hsp := hsp (densLaw f) (hbd.steady hf hd)
  refine ⟨fun c d hB => (hsp c d hB).1, fun c d hB => (hsp c d hB).2.1,
    fun c d hB => (hsp c d hB).2.2.1, fun c d hB w hw => ?_, fun c d hB hs hlow w hw hG => ?_⟩
  · have := (hsp c d hB).2.2.2 w hw
    exact ⟨this.1, this.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hsp c d hB).2.2.2 w hw
  obtain ⟨hc, hd1, hb1, -⟩ := hB
  set x := shapeMark (lawTime (densLaw f)) Λ C₁ M ρ ρ b n c d w
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hR : (2+2*m)/T < (d-c)/4 := by rw [div_lt_iff₀ hT]; unfold b at hb1; linarith
  have hR0 : 0 < (2+2*m)/T := by positivity
  have hlong : Long f Λ S β (rough Λ B K (ρ+Λ)) m J c d :=
    { lip := hbd.lip, low := hlow, posJ := by exact_mod_cast one_pos.trans_le hJ1, one := hm
      parts := by
        have h1 := (le_max_right _ _).trans hJ
        rw [div_le_iff₀' hβ] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
      big := by
        have h1 : 8*rough Λ B K (ρ+Λ)^2*J^2 = Λ^2*β*u := by unfold u; field_simp
        rw [h1]
        exact mul_lt_mul_of_pos_left (by unfold m; nlinarith) (by positivity) }
  have hready : Ready f Λ B K (ρ+Λ) (target C₁ M ρ) n T c d x w :=
    { cont := hf, dens := hd, posΛ := hΛ, posB := hB', pose := by positivity
      oneT := hT1, size := hn, unit := hTdef, lo := hc, hi := hd1
      left := by linarith, right := by linarith, lip := target_lip hC hM hρ
      guard := hG
      close := fun σ z hz1 hz2 => by
        by_cases hzx : z = x
        · rw [hzx, height, sub_self, mul_zero, target_zero hM hρ, sub_zero]
          have h6 : Λ/T ≤ Λ := div_le_self hΛ.le hT1
          have h7 : 0 < Λ/T := by positivity
          split_ifs
          · rw [pathU_zero h3, abs_of_pos h7]; linarith
          · rw [pathL_zero, abs_zero]; positivity
        · have h6 : T*(z-x) ≠ 0 := mul_ne_zero hT.ne' (sub_ne_zero.mpr hzx)
          have h7 : x + T*(z-x)/T = z := by rw [mul_div_cancel_left₀ _ hT.ne']; ring
          obtain ⟨h8, h9⟩ := h5 _ h6 (by rw [h7]; exact hz1)
          rw [h7] at h8 h9
          have h10 : target C₁ M ρ (T*(z-x)) ≤ height (lawTime (densLaw f)) Λ n T w x σ z ∧
              height (lawTime (densLaw f)) Λ n T w x σ z ≤ target C₁ M ρ (T*(z-x)) + ρ := by
            unfold height
            split_ifs with hσ
            · exact h9 (hz2.resolve_right fun h => by simp [hσ] at h)
            · exact h8 (hz2.elim le_of_lt fun h => h.1.le)
          exact abs_le.mpr ⟨by linarith [h10.1], by linarith [h10.2]⟩ }
  refine hready.splits hs hΛ1 hlong h3 rfl rfl hρ.le hρ (le_of_eq ?_)
    (h4 _ (by linarith) (by unfold b; linarith)) (by linarith) (by linarith)
  change 1/(22000*D) + 1/(22000*D) = 1/(11000*D)
  have := (one_pos.trans_le hD).ne'
  field_simp
  norm_num

/-- `steep_cut_unif` for one density. -/
theorem steep_cut {f : ℝ → ℝ} {S β Λ : ℝ} (hf : Continuous f) (hd : H1Density f)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hlip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)) (hβ : 0 < β)
    (hlow : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → β*(r-l)^3 ≤ bias f l r) (hΛ1 : 1 ≤ Λ) {B : ℝ}
    (hB' : 0 ≤ B) : ∃ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ),
      0 < b ∧ 0 < p ∧ ∀ᶠ n : ℕ in atTop, SteepCutter f Λ b B p G τ n := by
  have := hd.prob
  obtain ⟨lo, hi, _, hbd⟩ := exists_bounds hf hpos ⟨S, hlip⟩
  have hhi : 0 < hi := hbd.lo_pos.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  obtain ⟨b, p, G, τ, hb, hp, h⟩ := steep_cut_unif (S := S) hbd.lo_pos hhi hβ hΛ1 hB'
  refine ⟨b, p, G f, τ f, hb, hp, h.mono fun n h => ?_⟩
  have h := h f ⟨hbd.lo_pos, hbd.low, hbd.high, hlip⟩ hf hd
  exact ⟨h.event, h.likely, h.own, h.middle,
    fun c d hB hs => h.cut c d hB hs fun l r h1 h2 h3 _ => hlow l r h1 h2 h3⟩

/-- **Lemma 4.** Every block has, with a probability bounded below, a position that is a cut if the
guards hold. The position and the event use the data in the block only. -/
theorem block_cut {f : ℝ → ℝ} (h : Sloped f) (hf : Continuous f) : HasCutter f := by
  intro B hB
  obtain ⟨Λ, hΛ, hs⟩ := h.slope
  obtain ⟨S, -, hS⟩ := h.lip
  obtain ⟨β, hβ, hlow⟩ := h.kinked.bias_low hf
  obtain ⟨b, p, G, τ, hb, hp, hc⟩ := steep_cut hf h.h1 h.pos hS hβ hlow
    (hs.elim (fun h => h.one_le hΛ) fun h => h.one_le hΛ) hB
  refine ⟨b, p, G, τ, hb, hp, hc.mono fun n h => ⟨h.event, h.likely, h.own, h.middle, ?_⟩⟩
  exact fun c d hB => h.cut c d hB (SteepOn.sub hs hB.1 hB.2.1)

end OracleCount.CLT
