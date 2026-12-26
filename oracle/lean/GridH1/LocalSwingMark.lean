module
public import GridH1.LocalProbe

/-! Swing trials in a parent interval with a data-dependent integer offset. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle

def localProbe (τ : ℕ → ℝ) (n : ℕ) (l H : ℝ) (j : ℤ) (i : ℕ) : Set Batch :=
  {w | |(countIn (Ioo l (τ i)) w:ℝ) - n*(τ i-l) - j*H| ≤ 2*H}

variable {τ : ℕ → ℝ} {n Q G : ℕ} {l r L H q : ℝ} {S : Finset ℕ}

private theorem offset_event (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hh : 1 ≤ H) (hL : 1 ≤ L) (size : n*(r-l) ≤ L*H^2) (k : ℕ) :
    ∃ E : Set Batch, MeasurableSet[regionField (Ioc l r)] E ∧
      (batchLaw n).real Eᶜ ≤ 2*exp (-(2*(k+1:ℝ))) ∧
      ∀ w ∈ E, ∀ i, τ i ∈ Ioc l r → ∀ j, w ∈ localProbe τ n l H j i →
        |(j:ℝ)| ≤ (L+6)*exp k := by
  let T := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have hn' : (n:ℝ) = T^3 := (cube_scale n).2.1
  let x := 2*(k+1:ℝ)
  obtain ⟨E,m,p,b⟩ := zone_max ht hn' (mul_nonneg ht.le hl)
    (mul_lt_mul_of_pos_left hlr ht) (mul_le_of_le_one_right ht.le hr) (by positivity : 0 < x)
  unfold zone at m
  rw [mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne'] at m
  refine ⟨E,m,p,?_⟩
  intro w hw i hi j hj
  have hp : 0 < H := by linarith
  have osc : |(countIn (Ioo l (τ i)) w:ℝ) - n*(τ i-l)| ≤ H*(L+k+1) + 2*x/3 := by
    have cont : Continuous fun y => |(countIn (Ioo l (τ i)) w:ℝ) - n*(y-l)| := by fun_prop
    refine le_of_tendsto ((cont.tendsto _).mono_left (nhdsWithin_le_nhds (s := Iio (τ i)))) ?_
    have ev : ∀ᶠ y in 𝓝[<] (τ i), ∀ a : Fin w.1, w.2 a < τ i → w.2 a < y := by
      apply eventually_all.mpr
      intro a
      by_cases ha : w.2 a < τ i
      · filter_upwards [Ioo_mem_nhdsLT ha] with y h _ using h.1
      exact Eventually.of_forall fun _ h => (ha h).elim
    filter_upwards [ev,Ioo_mem_nhdsLT hi.1] with y hy hy'
    have eq : countIn (Ioc l y) w = countIn (Ioo l (τ i)) w := by
      unfold countIn
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mem_Ioc,mem_Ioo,show w.2 a ≤ y ↔ w.2 a < τ i from
        ⟨fun h => h.trans_lt hy'.2,fun h => (hy a h).le⟩]
    have h := b w hw (T*y) ⟨by gcongr; exact hy'.1.le,by gcongr; exact hy'.2.le.trans hi.2⟩
    rw [batchZ_inc ht hn' (by gcongr; exact hy'.1.le), zone, mul_div_cancel_left₀ _ ht.ne',
      mul_div_cancel_left₀ _ ht.ne', eq, show T^2*(T*y-T*l) = n*(y-l) by rw [hn']; ring,
      abs_div,abs_of_pos ht,div_le_iff₀ ht] at h
    have root : √(2*(T*r-T*l)*x)*T ≤ H*(L+k+1) := by
      have hn0 : 0 < T*r-T*l := sub_pos.mpr (mul_lt_mul_of_pos_left hlr ht)
      have hpos : 0 < L := by linarith
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [mul_pow,sq_sqrt (by positivity)]
      calc _ = 4*(n*(r-l))*((k:ℝ)+1) := by unfold x; rw [hn']; ring
        _ ≤ 4*(L*H^2)*((k:ℝ)+1) := by gcongr
        _ ≤ _ := by nlinarith only [sq_nonneg (H*(L-(k+1)))]
    refine h.trans ?_
    rw [add_mul,show 2*(1/T)*x/3*T = 2*x/3 by field_simp]
    exact add_le_add root le_rfl
  have tri := abs_sub_le (j*H) ((countIn (Ioo l (τ i)) w:ℝ) - n*(τ i-l)) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hp,abs_sub_comm] at tri
  have hh' : |(countIn (Ioo l (τ i)) w:ℝ) - n*(τ i-l) - j*H| ≤ 2*H := hj
  apply le_of_mul_le_mul_right _ hp
  have hk : (k:ℝ)+1 ≤ exp k := add_one_le_exp _
  have hu : L+6+6*k ≤ (L+6)*exp k := by nlinarith
  unfold x at osc
  nlinarith only [tri,hh',osc,mul_le_mul_of_nonneg_right hu hp.le,hh,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]

def scanCount (τ : ℕ → ℝ) (n Q : ℕ) (l H : ℝ) (S : Finset ℕ) (j : ℤ) :=
  hitTotal S (localScan S (localProbe τ n l H j) (clockSwing τ n Q H) (2*Q))

/-- On absence of swings, the scan count pays for a cover by intervals of length 2Q. -/
theorem scanCount_cover {w : Batch} {j : ℤ} (hQ : 0 < Q)
    (fail : ∀ i ∈ S, w ∈ localProbe τ n l H j i → w ∉ clockSwing τ n Q H i) :
    ∃ R ⊆ S, R.card = scanCount τ n Q l H S j w ∧
      ∀ i ∈ S, w ∈ localProbe τ n l H j i → ∃ u ∈ R, u ≤ i ∧ i < u+2*Q :=
  localScan_cover (by positivity) fail

private theorem scan_bad (ht : Monotone τ) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hh : 1 ≤ H) (hL : 1 ≤ L) (size : n*(r-l) ≤ L*H^2)
    (inside : ∀ i ∈ S, τ i ∈ Ioc l r) (hq : q ≤ 1)
    (chance : ∀ i ∈ S, q ≤ (batchLaw n).real (clockSwing τ n Q H i))
    {p : ℕ} (hp : 3 ≤ p*q) (k : ℕ) :
    ∃ B : Set Batch, MeasurableSet[regionField (Ioc l r)] B ∧
      (batchLaw n).real B ≤ (2*(L+6)+3)*exp (-(2*k)) ∧
      ∀ w ∉ B, ∀ j, scanCount τ n Q l H S j w ≤ p*k := by
  obtain ⟨E,m,e,offset⟩ := offset_event (τ := τ) hn hl hlr hr hh hL size k
  let R := (L+6)*exp k
  have rp : 0 ≤ R := mul_nonneg (by linarith) (exp_pos _).le
  let J := Finset.Icc (-⌊R⌋) ⌊R⌋
  let F (j : ℤ) := {w | p*k < scanCount τ n Q l H S j w}
  have past (j : ℤ) (i) (_ : i ∈ S) : MeasurableSet[regionField (Ioo l (τ i))]
      (localProbe τ n l H j i) :=
    region_count measurableSet_Ioo measurableSet_Ioo Subset.rfl
      (t := {x : ℕ | |(x:ℝ) - n*(τ i-l) - j*H| ≤ 2*H}) (Set.to_countable _).measurableSet
  have swing (i) (_ : i ∈ S) := clockSwing_meas ht n Q i H
  have left (i) (hi : i ∈ S) := (inside i hi).1
  refine ⟨Eᶜ ∪ ⋃ j ∈ J, F j, ?_, ?_, ?_⟩
  · let _ := regionField (Ioc l r)
    refine m.compl.union (Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_lt measurable_const (measurable_hitTotal ?_))
    intro i hi
    exact region_mono measurableSet_Ioo measurableSet_Ioc
      (fun _ h => ⟨h.1,h.2.le.trans (inside i hi).2⟩) _ (localScan_past ht (past j) swing left i hi)
  · have one (j : ℤ) (_ : j ∈ J) : (batchLaw n).real (F j) ≤ exp (-(3*k)) := by
      refine (localScan_tail ht hq (past j) swing left chance (p*k)).trans ?_
      have t : 1-q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
      refine (pow_le_pow_left₀ (by linarith) t (p*k)).trans ?_
      rw [← exp_natCast_mul, exp_le_exp, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) k)]
    have card : (J.card:ℝ) ≤ (2*(L+6)+1)*exp k := by
      have h0 := Int.floor_nonneg.mpr rp
      unfold J
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      unfold R at *
      linarith [Int.floor_le ((L+6)*exp k),add_one_le_exp (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
    refine (measureReal_union_le _ _).trans ((add_le_add e
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum one))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    calc _ ≤ 2*exp (-(2*k)) + (2*(L+6)+1)*exp k*exp (-(3*k)) := by gcongr; linarith
      _ = _ := by rw [mul_assoc,← exp_add, show (k:ℝ)+-(3*k) = -(2*k) by ring]; ring
  · intro w hw j
    obtain ⟨good,small⟩ := not_or.mp hw
    by_contra! big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
    obtain ⟨hi,hit⟩ := Finset.mem_filter.mp hi
    rw [localScan] at hit
    have hj : |(j:ℝ)| ≤ R := offset w (not_not.mp good) i (inside i hi) j hit.1
    have hj' : j ∈ J := by
      rw [Finset.mem_Icc, neg_le,Int.le_floor,Int.le_floor,Int.cast_neg]
      exact ⟨by linarith [(abs_le.mp hj).1],(abs_le.mp hj).2⟩
    exact small (mem_iUnion₂.mpr ⟨j,hj',big⟩)

private theorem mark_event {I : Set ℝ} (hI : MeasurableSet I)
    {B : ℕ → Set Batch} (m : ∀ k, MeasurableSet[regionField I] (B k))
    {C : ℝ} (hc : 1 ≤ C)
    (prob : ∀ k, (batchLaw n).real (B k) ≤ C*exp (-(2*k))) (u : ℕ) :
    ∃ Y : Batch → ℝ, Measurable[regionField I] Y ∧
      (∫⁻ w, ENNReal.ofReal (exp (Y w)) ∂batchLaw n) ≤ 3 ∧
      ∀ w, ∃ k, w ∉ B k ∧ (k:ℝ) ≤ Y w + log C + 1 ∨ u ≤ Y w + log C + 1 := by
  let F (k : ℕ) := (B k).indicator (fun _ => exp (k:ℝ))
  let V (w : Batch) := 1 + ∑ k ∈ Finset.range u, F k w
  have fp (k w) : 0 ≤ F k w := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have v1 (w) : 1 ≤ V w := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => fp k w)
  have vp (w) : 0 < V w := zero_lt_one.trans_le (v1 w)
  have cp : 0 < C := by linarith
  refine ⟨fun w => log (V w) - log C, ?_, ?_, fun w => ?_⟩
  · let _ := regionField I
    exact ((measurable_const.add (Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (m k))).log).sub_const _
  · have fm (k) : MeasurableSet (B k) := region_le hI _ (m k)
    have fi (k) : Integrable (F k) (batchLaw n) := (integrable_const _).indicator (fm k)
    have si := integrable_finsetSum (Finset.range u) fun k _ => fi k
    have vi : Integrable V (batchLaw n) := (integrable_const _).add si
    have fe (k : ℕ) (_ : k ∈ Finset.range u) :
        (∫ w, F k w ∂batchLaw n) ≤ C*(1/2:ℝ)^k := by
      unfold F
      rw [integral_indicator (fm k),setIntegral_const,smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (prob k) (exp_pos _).le).trans ?_
      rw [mul_assoc,← exp_add,show -(2*(k:ℝ))+k = k*(-1:ℝ) by ring,exp_natCast_mul]
      have h : exp (-1) ≤ 1/2 := by
        rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
      gcongr
    have ve : (∫ w, V w ∂batchLaw n) ≤ 3*C := by
      unfold V
      rw [integral_add (integrable_const _) si,integral_const,probReal_univ,one_smul,
        integral_finsetSum _ fun k _ => fi k]
      refine (add_le_add le_rfl (Finset.sum_le_sum fe)).trans ?_
      rw [← Finset.mul_sum]
      have hs : ∑ k ∈ Finset.range u, (1/2:ℝ)^k ≤ 2 := by
        rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
        linarith [show 0 ≤ (1/2:ℝ)^u by positivity]
      nlinarith
    simp_rw [exp_sub,exp_log (vp _),exp_log cp]
    rw [← ofReal_integral_eq_lintegral_ofReal (vi.div_const C)
      (ae_of_all _ fun w => div_nonneg (vp w).le cp.le), integral_div]
    exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ cp).mpr ve)).trans (by norm_num)
  · let k := ⌊log (V w)⌋₊+1
    have low : log (V w) < k := by unfold k; push_cast; exact Nat.lt_floor_add_one _
    have high : (k:ℝ) ≤ log (V w)+1 := by
      unfold k; push_cast; exact add_le_add (Nat.floor_le (log_nonneg (v1 w))) le_rfl
    refine ⟨k,?_⟩
    by_cases h : k < u
    · refine Or.inl ⟨fun bad => ?_,by linarith⟩
      have sub := Finset.single_le_sum (f := fun j => F j w) (fun j _ => fp j w) (Finset.mem_range.mpr h)
      rw [show F k w = exp k from indicator_of_mem bad _] at sub
      rw [log_lt_iff_lt_exp (vp w)] at low
      unfold V at low; linarith
    · exact Or.inr (by linarith [Nat.cast_le (α := ℝ) |>.mpr (le_of_not_gt h)])

/-- Sum the scan counts on any selected parents, with arbitrary integer offsets.
The number p of trials per unit of mark depends only on the density bounds. -/
theorem local_swing_marks {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ (p : ℕ) (T D : ℝ), 0 < p ∧ 1 ≤ T ∧ 0 < D ∧
    ∀ {τ : ℕ → ℝ} {n G Q N : ℕ} {H L : ℝ}, Clock τ n G c₁ c₂ →
      T ≤ H → H^2 = (n:ℝ)/G*Q → 1 ≤ L → n*width N ≤ L*H^2 →
      ∀ S : ℕ → Finset ℕ, (∀ a < 2^N, ∀ i ∈ S a, i+2*Q ≤ G ∧ τ i ∈ Ioc (left N a) (right N a)) →
      ∀ {f g : ℝ → ℝ}, Dens f g →
      ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
        (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ D*(1+log n) ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ A : Finset ℕ, (∀ a ∈ A, a < 2^N) → ∀ j : ℕ → ℤ,
          (∑ a ∈ A, (scanCount τ n Q (left N a) H (S a) (j a) (times f X):ℝ)) ≤
            p*(Z X + 2*(nodes N A:ℝ) + A.card*(log (2*(L+6)+3)+1)) := by
  obtain ⟨q,T,hq,hq',hT,chance⟩ := clockSwing_chance h₁ h₂
  obtain ⟨D,hD,marks⟩ := marked_leaves
  let p := ⌈3/q⌉₊
  have hp : 3 ≤ p*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have pp : 0 < p := Nat.ceil_pos.mpr (by positivity)
  refine ⟨p,T,D,pp,hT,hD,?_⟩
  intro τ n G Q N H L clk hH he hL size S inside f g hf
  let C := 2*(L+6)+3
  have leaf (a : ℕ) : ∃ Y : Batch → ℝ, Measurable[regionField (treeCell N 0 a)] Y ∧
      (∫⁻ w, ENNReal.ofReal (exp (Y w)) ∂batchLaw n) ≤ 3 ∧
      ∀ w, a < 2^N → ∀ j, (scanCount τ n Q (left N a) H (S a) j w:ℝ) ≤
        p*(Y w + (log C+1)) := by
    by_cases ha : a < 2^N
    swap
    · exact ⟨fun _ => 0, measurable_const, by simp, fun _ h => (ha h).elim⟩
    have hu : n*(right N a-left N a) ≤ L*H^2 := by rwa [right_sub_left]
    choose B m b small using scan_bad clk.mono clk.npos (left_nonneg N a)
      (left_lt_right N a) (right_le ha) (hT.trans hH) hL hu
      (S := S a) (fun i hi => (inside a ha i hi).2) hq'
      (fun i hi => chance clk (inside a ha i hi).1 hH he) hp
    obtain ⟨Y,mY,eY,good⟩ := mark_event measurableSet_Ioc m (by unfold C; linarith : 1 ≤ C) b (S a).card
    have eq : Ioc (left N a) (right N a) = treeCell N 0 a := by
      unfold treeCell right left width
      push_cast
      rw [pow_zero,mul_one,mul_one]
    rw [eq] at mY
    refine ⟨Y,mY,eY,fun w _ j => ?_⟩
    obtain ⟨k,hk⟩ := good w
    rw [← add_assoc]
    rcases hk with ⟨out,le⟩ | le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg p))
      exact_mod_cast small k w out j
    · have h : scanCount τ n Q (left N a) H (S a) j w ≤ (S a).card :=
        Finset.card_filter_le _ _
      exact (Nat.cast_le.mpr h).trans (le.trans (le_mul_of_one_le_left
        ((Nat.cast_nonneg _).trans le) (by exact_mod_cast pp)))
  choose Y m e h using leaf
  obtain ⟨Z,i,z,b,good⟩ := marks n N clk.npos Y m e hf
  refine ⟨Z,i,z,b,?_⟩
  filter_upwards [good] with X hX A valid j
  refine (Finset.sum_le_sum fun a ha => h a (times f X) (valid a ha) (j a)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hX A valid) le_rfl) (Nat.cast_nonneg _)

end OracleCount.GridH1
