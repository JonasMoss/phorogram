import MenuOrder.Shift

/-! # A block without knots: the chain -/

open Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g g' w w' : ℕ → ℝ} {i j k l q r m M : ℕ} {T : ℝ} {c c' : ℕ → ℕ → ℝ}

theorem opt_after (c' : ℕ → ℕ → ℝ) (h : On c M q) :
    opt c' M ≤ opt c' q + binSum c (fun i j => if q ≤ i then c' i j else 0) M := by
  revert h
  induction M using chain_ind c with
  | h0 =>
    intro h
    have : q = 0 := by have := h.le; omega
    subst this; simp [binSum_zero]
  | hs M hM ih =>
    intro h
    rcases h.cases_top with rfl | ⟨-, h1⟩
    · have := binSum_nonneg (c := c) (f := fun i j => if q ≤ i then c' i j else 0) (m := q)
        fun i j h1 h2 => by rw [ite_eq_right (by omega)]
      linarith
    · rw [binSum_pos _ _ hM, ite_eq_left h1.le]
      have := opt_le c' (prev_lt c hM)
      have := ih h1
      linarith

theorem slope_mem {α : ℕ → ℝ} (ha : ∀ l < M, 0 ≤ α l ∧ α l ≤ T) (h : i < j) (hj : j ≤ M) :
    0 ≤ MeshExcess.slope α i j ∧ MeshExcess.slope α i j ≤ T := by
  have hp := len_pos h
  have e : psum α j - psum α i = ∑ l ∈ Finset.Ico i j, α l := psum_sub _ h.le
  rw [MeshExcess.slope, e]
  refine ⟨div_nonneg (Finset.sum_nonneg fun l hl => (ha l ?_).1) hp.le, ?_⟩
  · have := (Finset.mem_Ico.1 hl).2; omega
  · rw [div_le_iff₀ hp]
    refine (Finset.sum_le_sum fun l hl => (ha l ?_).2).trans (le_of_eq ?_)
    · have := (Finset.mem_Ico.1 hl).2; omega
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h.le]; ring

theorem ref_change {α : ℕ → ℝ} (ha : ∀ l < M, 0 ≤ α l ∧ α l ≤ T) (h : l ≤ r) (hr : r ≤ M) {a b F : ℝ}
    (ha' : 0 ≤ a ∧ a ≤ T) (hb' : 0 ≤ b ∧ b ≤ T) (hab : |a - b| ≤ F) :
    (psum (fun l => (α l - b)^2) r - psum (fun l => (α l - b)^2) l) -
      (psum (fun l => (α l - a)^2) r - psum (fun l => (α l - a)^2) l) ≤ ((r:ℝ) - l) * (2*T*F) := by
  rw [psum_sub _ h, psum_sub _ h, ← Finset.sum_sub_distrib, ← Nat.cast_sub h, ← Nat.card_Ico,
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
  have h1 := ha q (by have := (Finset.mem_Ico.1 hq).2; omega)
  have h2 : |2*α q - a - b| ≤ 2*T := by rw [abs_le]; constructor <;> linarith
  calc (α q - b)^2 - (α q - a)^2 = (a - b) * (2*α q - a - b) := by ring
    _ ≤ |a - b| * |2*α q - a - b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ F * (2*T) := mul_le_mul hab h2 (abs_nonneg _) ((abs_nonneg _).trans hab)
    _ = _ := by ring

/-- **No knots in the block,** except one at a point t without a price. -/
theorem no_knots {t : ℕ} (hw : ∀ q, 0 ≤ w q) (hlt : l ≤ t) (htr : t ≤ r) (hwt : w' t = 0) (hlr : l < r) (hr : r ≤ M) (hT : 1 ≤ T)
    (hg : ∀ q, (q ≤ l ∨ r ≤ q) → psum g' q = psum g q) (hww : ∀ q, (q ≤ l ∨ r ≤ q) → w' q = w q)
    (ha : ∀ l < M, 0 ≤ α l ∧ α l ≤ T)
    (hS : ∀ q, On (ruled w α g) M q → 0 < q →
      |MeshExcess.slope g (prev (ruled w α g) q) q| ≤ T)
    (hF : 2 * var α M ≤ T) (hD : ∀ q, l < q → q < r → |psum g q - psum g' t| ≤ T * ((r:ℝ) - l)) :
    opt (ruled w' α g') M ≤ opt (ruled w α g) M + 20 * T * ((r:ℝ) - l) *
      knotSum (ruled w α g) (fun i q j => if l < q ∧ q < r then ph α i q j else 0) M := by
  set c := ruled w α g with hc
  set c' := ruled w' α g' with hc'
  set F := knotSum c (fun i q j => if l < q ∧ q < r then ph α i q j else 0) M with hFd
  have hF0 : 0 ≤ F := knotSum_nonneg fun i k j _ _ _ => by
    split_ifs; exacts [ph_nonneg _ _ _ _, le_rfl]
  have hFT : F ≤ T := (knotSum_cut (ph_nonneg α) _).trans ((ph_sum _ _ _).trans hF)
  have hb : (1:ℝ) ≤ (r:ℝ) - l := one_le_len hlr
  set b := (r:ℝ) - l with hbd
  have agree : ∀ i j, (i ≤ l ∨ r ≤ i) → (j ≤ l ∨ r ≤ j) → c' i j = c i j := fun i j hi hj => by
    simp only [hc, hc', ruled, pen, base]; rw [hg i hi, hg j hj, hww i hi, hww j hj]
  have hbase : ∀ i j, i < j → base α g i j ≤ c i j := fun i j h => by
    have := len_pos h
    have h1 := hw i; have h2 := hw j
    have : 0 ≤ 1 * (1/((j:ℝ) - i)) := by positivity
    simp only [hc, ruled, pen]; linarith
  -- the first knot after the block
  obtain ⟨j, hjM, hrj, hqr⟩ := hit c (by omega : 0 < r) hr
  have hj0 : 0 < j := by omega
  have hqj := prev_lt c hj0
  have hj' := hjM.le
  have t1 := opt_after c' hjM
  have t2 := binSum_tail c hjM
  rw [binSum_self, binSum_self] at t2
  have t3 : binSum c (fun i a => if j ≤ i then c' i a else 0) M =
      binSum c (fun i a => if j ≤ i then c i a else 0) M := binSum_congr fun i a h1 h2 => by
    split_ifs with h3
    · exact agree _ _ (Or.inr (by omega)) (Or.inr (by omega))
    · rfl
  rw [t3] at t1
  suffices h : opt c' j ≤ opt c j + 20*T*b*F by linarith
  have low : ∀ i, i ≤ l → opt c' i ≤ opt c i := fun i hi =>
    opt_mono fun a e h1 h2 => (agree a e (Or.inl (by omega)) (Or.inl (by omega))).le
  have ej := opt_prev c hj0
  set q := prev c j with hq
  rcases Nat.lt_or_ge l q with hlq | hlq
  swap
  · -- no knot in the block
    have h1 := opt_le c' hqj
    rw [agree q j (Or.inl hlq) (Or.inr hrj)] at h1
    have := low q hlq
    have : 0 ≤ 20*T*b*F := by positivity
    linarith
  -- the first knot in the block
  obtain ⟨p, hp, hlp, hil⟩ := hit c (by omega : 0 < l+1) (by omega : l + 1 ≤ q)
  have hpq := hp.le
  have hp0 : 0 < p := by omega
  have hip := prev_lt c hp0
  have ep := opt_prev c hp0
  set i := prev c p with hi
  have hil' : i ≤ l := by omega
  have onq : On c j q := On.top.step hj0
  have onp : On c j p := onq.trans hp
  -- the means of all these bins are close
  have cl {s : ℕ → ℕ → ℝ} (hs : ∀ i k j, i < k → k < j → c i k + c k j ≤ c i j →
      |s k j - s i k| ≤ ph α i k j) {a : ℕ} (hla : l < a) (ho : On c j a) :
      |s (prev c a) a - s q j| ≤ F := by
    refine (walk hs (by omega) ho).trans ?_
    refine le_trans ?_ (knotSum_le_of_on (fun i k j => ?_) hjM)
    · have h1 := knotSum_pos c (fun i k j => if a ≤ k then ph α i k j else 0) hj0
      have h2 := knotSum_pos c (fun i k j => if l < k ∧ k < r then ph α i k j else 0) hj0
      rw [h1, h2]
      refine add_le_add (knotSum_mono fun i k e h3 h4 h5 => ?_) ?_
      · split_ifs with h6 h7
        · exact le_rfl
        · exact absurd ⟨by omega, by omega⟩ h7
        · exact ph_nonneg _ _ _ _
        · exact le_rfl
      · split_ifs with h5 h6 h7
        · exact le_rfl
        · exact absurd ⟨hlq, hqr⟩ h7
        · exact ph_nonneg _ _ _ _
        all_goals exact le_rfl
    · split_ifs; exacts [ph_nonneg _ _ _ _, le_rfl]
  have clα := fun a h h' => cl (s := MeshExcess.slope α) (a := a)
    (fun i k j h1 h2 _ => jump_le h1 h2) h h'
  have clg := fun a h h' => cl (s := MeshExcess.slope g) (a := a) (ruled_slopes hw) h h'
  have w1 := len_pos hip
  have w2 := len_pos hqj
  have qpb : (q:ℝ) - p ≤ b := by
    have : (q:ℝ) ≤ r := by exact_mod_cast hqr.le
    have : (l:ℝ) ≤ p := by exact_mod_cast (show l ≤ p by omega)
    linarith
  have qp0 : 0 ≤ (q:ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
  have cip : c i p = base α g i p + 1/((p:ℝ) - i) + (w i + w p) := by
    simp only [hc, ruled, pen, one_mul]
  have cqj : c q j = base α g q j + 1/((j:ℝ) - q) + (w q + w j) := by
    simp only [hc, ruled, pen, one_mul]
  have wi := hw i; have wp := hw p; have wq := hw q; have wj := hw j
  -- merging everything
  have merge (a : ℝ) (e : ℝ) (h1 : quad α g a (MeshExcess.slope g i j) p -
      quad α g a (MeshExcess.slope g i j) i - e ≤ base α g i p)
      (h2 : opt c p + (quad α g a (MeshExcess.slope g i j) q - quad α g a (MeshExcess.slope g i j) p) - e
        ≤ opt c q)
      (h3 : quad α g a (MeshExcess.slope g i j) j - quad α g a (MeshExcess.slope g i j) q - e ≤
        base α g q j) (he : 3*e ≤ 20*T*b*F) : opt c' j ≤ opt c j + 20*T*b*F := by
    have h4 := opt_le c' (show i < j by omega)
    rw [agree i j (Or.inl hil') (Or.inr hrj)] at h4
    have h5 := low i hil'
    have h6 : c i j = base α g i j + 1/((j:ℝ) - i) + (w i + w j) := by
      simp only [hc, ruled, pen, one_mul]
    have h7 : 1/((j:ℝ) - i) ≤ 1/((p:ℝ) - i) := one_div_le_one_div_of_le w1
      (sub_le_sub_right (by exact_mod_cast (show p ≤ j by omega)) _)
    have h8 := base_quad α g (show i < j by omega) a (MeshExcess.slope g i j)
    have h9 : 0 ≤ ((j:ℝ) - i) * (MeshExcess.slope α i j - a)^2 := by
      have := len_pos (show i < j by omega); positivity
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h8
    have : 0 ≤ 1/((j:ℝ) - q) := by positivity
    linarith
  have triv (a s : ℝ) {i j : ℕ} (h : i < j) (ha : MeshExcess.slope α i j = a) :
      quad α g a s j - quad α g a s i ≤ base α g i j := by
    have := base_ge_quad α g h (a := a) (s := s) (F := 0) (by rw [ha]; simp)
    simpa using this
  have F2 : F^2 ≤ T*F := by rw [sq]; exact mul_le_mul_of_nonneg_right hFT hF0
  by_cases c1 : ((p:ℝ) - i)*F ≤ (2*T+1)*b
  · refine merge (MeshExcess.slope α q j) (5*T*b*F) ?_ ?_ ?_ ?_
    · have := base_ge_quad α g hip (s := MeshExcess.slope g i j) (clα p (by omega) onp)
      have : ((p:ℝ) - i)*F^2 ≤ 3*T*b*F := by
        calc ((p:ℝ) - i)*F^2 = (((p:ℝ) - i)*F)*F := by ring
          _ ≤ ((2*T+1)*b)*F := mul_le_mul_of_nonneg_right c1 hF0
          _ ≤ (3*T*b)*F := by gcongr; linarith
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have := mid_ge hbase hp (a := MeshExcess.slope α q j) (s := MeshExcess.slope g i j) (F := F)
        fun a h1 h2 => clα a (by omega) (onq.trans h1)
      have : ((q:ℝ) - p)*F^2 ≤ b*(T*F) := mul_le_mul qpb F2 (sq_nonneg _) (by linarith)
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have := triv (MeshExcess.slope α q j) (MeshExcess.slope g i j) hqj rfl
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have : 0 ≤ T*b*F := by positivity
      linarith
  by_cases c2 : ((j:ℝ) - q)*F ≤ (2*T+1)*b
  · have cl2 : ∀ a, l < a → On c j a →
        |MeshExcess.slope α (prev c a) a - MeshExcess.slope α i p| ≤ 2*F := fun a h1 h2 => by
      have h3 := clα a h1 h2
      have h4 := clα p (by omega) onp
      rw [abs_sub_comm] at h4
      exact (abs_sub_le _ _ _).trans (by linarith)
    refine merge (MeshExcess.slope α i p) (5*T*b*F) ?_ ?_ ?_ ?_
    · have := triv (MeshExcess.slope α i p) (MeshExcess.slope g i j) hip rfl
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have := mid_ge hbase hp (a := MeshExcess.slope α i p) (s := MeshExcess.slope g i j) (F := 2*F)
        fun a h1 h2 => cl2 a (by omega) (onq.trans h1)
      have : ((q:ℝ) - p)*F^2 ≤ b*(T*F) := mul_le_mul qpb F2 (sq_nonneg _) (by linarith)
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have := base_ge_quad α g hqj (a := MeshExcess.slope α i p) (s := MeshExcess.slope g i j)
        ((abs_sub_comm _ _).trans_le (clα p (by omega) onp))
      have : ((j:ℝ) - q)*F^2 ≤ 3*T*b*F := by
        calc ((j:ℝ) - q)*F^2 = (((j:ℝ) - q)*F)*F := by ring
          _ ≤ ((2*T+1)*b)*F := mul_le_mul_of_nonneg_right c2 hF0
          _ ≤ (3*T*b)*F := by gcongr; linarith
      have : 0 ≤ T*b*F := by positivity
      linarith
    · have : 0 ≤ T*b*F := by positivity
      linarith
  -- both outer bins are long: one knot at t
  push Not at c1 c2
  have hFp : 0 < F := by
    rcases hF0.eq_or_lt with h | h
    · rw [← h, mul_zero] at c1
      have : 0 < (2*T+1)*b := by positivity
      linarith
    · exact h
  have hpr : p ≤ r := by omega
  have hlq' := hlq.le
  have lp : (l:ℝ) ≤ p := by exact_mod_cast (show l ≤ p by omega)
  have lq : (l:ℝ) ≤ q := by exact_mod_cast hlq'
  have pr : (p:ℝ) ≤ r := by exact_mod_cast hpr
  have qr : (q:ℝ) ≤ r := by exact_mod_cast hqr.le
  have lt' : (l:ℝ) ≤ t := by exact_mod_cast hlt
  have tr' : (t:ℝ) ≤ r := by exact_mod_cast htr
  obtain ⟨k1, k0, k2, k4, k3⟩ := move_knot (T := T) (b := b) (F := F) (u₁ := (p:ℝ) - t) (u₂ := (q:ℝ) - t)
    (w₁ := (p:ℝ) - i) (w₂ := (j:ℝ) - q) (G₁ := psum g p - psum g i) (G₂ := psum g j - psum g q)
    (x := psum g p - psum g' t) (X := psum g q - psum g' t) hT hFp hFT hb
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    w1 w2 c1 c2 (hD p (by omega) (by omega)) (hD q hlq hqr)
    (hS p (hjM.trans onp) hp0) (hS j hjM hj0) (clg p (by omega) onp)
  have hit' : i < t := by
    have : (i:ℝ) < t := by linarith
    exact_mod_cast this
  have htj : t < j := by
    have : (t:ℝ) < j := by linarith
    exact_mod_cast this
  have a1 := opt_le c' htj
  have a2 := opt_le c' hit'
  have a3 := low i hil'
  set μ := MeshExcess.slope α i p with hμ
  set ν := MeshExcess.slope α q j with hν
  set s := MeshExcess.slope g q j with hsd
  have b1 : c' i t ≤ (psum (fun l => (α l - μ)^2) t - psum (fun l => (α l - μ)^2) i) +
      (psum g' t - psum g i)^2/((t:ℝ) - i) + 1/((t:ℝ) - i) + w i := by
    have h1 := bias_ref α hit' μ
    have : 0 ≤ ((t:ℝ) - i) * (MeshExcess.slope α i t - μ)^2 := by have := len_pos hit'; positivity
    have : c' i t = base α g' i t + 1/((t:ℝ) - i) + (w' i + w' t) := by simp only [hc', ruled, pen, one_mul]
    rw [this, hwt, hww i (Or.inl hil'), base, sub_div, hg i (Or.inl hil')]; linarith
  have b2 : c' t j ≤ (psum (fun l => (α l - ν)^2) j - psum (fun l => (α l - ν)^2) t) +
      (psum g j - psum g' t)^2/((j:ℝ) - t) + 1/((j:ℝ) - t) + w j := by
    have h1 := bias_ref α htj ν
    have : 0 ≤ ((j:ℝ) - t) * (MeshExcess.slope α t j - ν)^2 := by have := len_pos htj; positivity
    have : c' t j = base α g' t j + 1/((j:ℝ) - t) + (w' t + w' j) := by simp only [hc', ruled, pen, one_mul]
    rw [this, hwt, hww j (Or.inr hrj), base, sub_div, hg j (Or.inr hrj)]; linarith
  have b3 : base α g i p = (psum (fun l => (α l - μ)^2) p - psum (fun l => (α l - μ)^2) i) +
      (psum g p - psum g i)^2/((p:ℝ) - i) := by
    have h1 := bias_ref α hip μ
    rw [← hμ, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h1
    rw [h1, base, sub_div]; ring
  have b4 : base α g q j = (psum (fun l => (α l - ν)^2) j - psum (fun l => (α l - ν)^2) q) +
      (psum g j - psum g q)^2/((j:ℝ) - q) := by
    have h1 := bias_ref α hqj ν
    rw [← hν, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h1
    rw [h1, base, sub_div]; ring
  have b5 := mid_ge hbase hp (a := ν) (s := s) (F := F) fun a h1 h2 => clα a (by omega) (onq.trans h1)
  unfold quad at b5
  -- the cells between t and p
  have mμ := slope_mem ha hip (by omega)
  have mν := slope_mem ha hqj hj'
  have cμν := clα p (by omega) onp
  have b8 {x : ℝ} (hx : x ≤ b) : x*(2*T*F) ≤ b*(2*T*F) := by gcongr
  have b6 : (psum (fun l => (α l - μ)^2) t - psum (fun l => (α l - μ)^2) p) -
      (psum (fun l => (α l - ν)^2) t - psum (fun l => (α l - ν)^2) p) ≤ b*(2*T*F) := by
    rcases le_total t p with h | h
    · have h2 := ref_change (α := α) ha h (by omega : p ≤ M) mμ mν cμν
      have := b8 (x := (p:ℝ) - t) (by linarith)
      linarith
    · have h2 := ref_change (α := α) ha h (by omega : t ≤ M) mν mμ ((abs_sub_comm _ _).trans_le cμν)
      have := b8 (x := (t:ℝ) - p) (by linarith)
      linarith
  have b7 : ((q:ℝ) - p)*F^2 ≤ b*(T*F) := mul_le_mul qpb F2 (sq_nonneg _) (by linarith)
  have e1 : (p:ℝ) - i - ((p:ℝ) - t) = (t:ℝ) - i := by ring
  have e2 : (j:ℝ) - q + ((q:ℝ) - t) = (j:ℝ) - t := by ring
  have e3 : psum g p - psum g i - (psum g p - psum g' t) = psum g' t - psum g i := by ring
  have e4 : psum g j - psum g q + (psum g q - psum g' t) = psum g j - psum g' t := by ring
  have e5 : (q:ℝ) - t - ((p:ℝ) - t) = (q:ℝ) - p := by ring
  have e6 : psum g q - psum g' t - (psum g p - psum g' t) = psum g q - psum g p := by ring
  rw [e1, e2, e3, e4, e5, e6] at k3
  rw [e1] at k2
  rw [e2] at k4
  change _ ≤ _ + (2*s*(psum g q - psum g p) - s^2*((q:ℝ) - p)) + _ at k3
  have b10 : 4*F ≤ 4*(T*b*F) := by
    have : 1*1*F ≤ T*b*F := by gcongr
    linarith
  have b11 : 0 ≤ 1/((p:ℝ) - i) := by positivity
  have b12 : 0 ≤ 1/((j:ℝ) - q) := by positivity
  have : 0 ≤ T*b*F := by positivity
  linarith

end OracleCount.MenuOrder
