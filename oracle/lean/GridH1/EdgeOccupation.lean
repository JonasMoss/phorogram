module

public import GridMiddle.Affine
public import GridH1.FastHits
public import GridH1.SpotClock

/-! Occupation on an auxiliary grid with a nonuniform clock. -/

open Set MeasureTheory Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle SharpRisk
variable {τ : ℕ → ℝ} {c₁ c₂ : ℝ}

variable {n G D : ℕ} {h C : ℝ} {S : Finset ℕ}

def clockProbe (τ : ℕ → ℝ) (h : ℝ) (F : ℕ → ℝ) (i : ℕ) : Set Batch :=
  {w | |(countIn (dirCell τ true 0 0 i) w:ℝ) - F i| ≤ h}

theorem clockProbe_past (ht : Monotone τ) {i j : ℕ} (hji : j ≤ i) (F : ℕ → ℝ) :
    MeasurableSet[regionField (dirCell τ true 0 0 i)] (clockProbe τ h F j) := by
  have hm := region_count (dirCell_meas τ true 0 0 i) (dirCell_meas τ true 0 0 j)
    (dirCell_subset ht le_rfl hji)
  exact hm (t := {k : ℕ | |(k:ℝ) - F j| ≤ h}) (Set.to_countable _).measurableSet

theorem measurable_clockProbe (ht : Monotone τ) (h : ℝ) (F : ℕ → ℝ) (i : ℕ) :
    MeasurableSet (clockProbe τ h F i) :=
  region_le (dirCell_meas τ true 0 0 i) _ (clockProbe_past ht le_rfl F)

/-- Use k short blocks, capped by the deterministic number of sites. -/
def edgeBudget (C : ℝ) (n G D k : ℕ) (h : ℝ) :=
  min (D+1) (3*k*(2*hitBudget C n G (D/k) h))

theorem clock_occupation : ∃ C : ℝ, 1 ≤ C ∧ ∀ {τ : ℕ → ℝ} {n G : ℕ} {c₁ c₂ : ℝ},
    Clock τ n G c₁ c₂ → ∀ (D : ℕ) (h : ℝ), 0 < h →
    ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ G) → (∀ i ∈ S, ∀ j ∈ S, j ≤ i+D) →
    ∀ (F : ℕ → ℝ) (k : ℕ), (poissonSample uniformTime n).real
      {w | edgeBudget (C/√c₁) n G D k h < hitTotal S (clockProbe τ h F) w} ≤ (1/2:ℝ)^k := by
  obtain ⟨C,hC,atom⟩ := dirCell_atom
  refine ⟨C,hC,?_⟩
  intro τ n G c₁ c₂ clk D h hh S hs hd F k
  have ht := clk.mono
  have hn := clk.npos
  have hg := clk.gpos
  have hc₁ := clk.pos
  let P := poissonSample uniformTime n
  let E := clockProbe τ h F
  have hc : 0 < C := by linarith
  have cap (w : Batch) : hitTotal S E w ≤ D+1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    refine (Finset.card_le_card (t := Finset.Icc (S.min' h) (S.min' h+D)) ?_).trans (by
      rw [Nat.card_Icc]; omega)
    exact fun j hj => Finset.mem_Icc.mpr ⟨S.min'_le j hj,hd _ (S.min'_mem h) j hj⟩
  by_cases hk : k = 0
  · rw [hk,pow_zero]; exact measureReal_le_one
  have span : ∀ i ∈ S, ∀ j ∈ S, j < i+k*(D/k+1) :=
    fun i hi j hj => (hd i hi j hj).trans_lt (Nat.add_lt_add_left
      (Nat.lt_mul_div_succ D (Nat.pos_of_ne_zero hk)) i)
  refine le_trans (measureReal_mono (s₂ := {w | 3*k*(2*hitBudget (C/√c₁) n G (D/k) h) <
      hitTotal S E w}) ?_) ?_
  · intro w hw
    exact (min_lt_iff.mp hw).resolve_left (cap w).not_gt
  refine le_trans (fast_hits (fun i _ => measurable_clockProbe ht h F i)
    (by unfold hitBudget; positivity) ?_ (3*k) k span) ?_
  swap
  · rw [pow_mul,← mul_pow]; norm_num
  intro T hT m i hi hd
  have hs' : ∀ j ∈ T, j ≤ G := fun j hj => hs j (hT hj)


  let A := atHit T E m i
  have ha : MeasurableSet[regionField (dirCell τ true 0 0 i)] A :=
    @measurable_atHit Batch T E (regionField (dirCell τ true 0 0 i)) m i hi (fun _ _ hji => clockProbe_past ht hji F)
  let B := (6*h+1)*(C/√c₁)/√((n:ℝ)/G)
  have hb : 0 ≤ B := by unfold B; positivity
  have pair (j : ℕ) (hj : j ∈ T.filter (i < ·)) :
      P.real (A ∩ E j) ≤ P.real A * B * (1/√((j:ℝ)-i)) := by
    obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
    let x := F j - F i - 3*h
    let V := {w | x < (countIn (dirCell τ true 0 i j) w:ℝ) ∧ (countIn (dirCell τ true 0 i j) w:ℝ) < x+6*h}
    have hv : MeasurableSet[regionField (dirCell τ true 0 i j)] V := by
      exact region_count (dirCell_meas τ true 0 i j) (dirCell_meas τ true 0 i j)
        Subset.rfl (t := {k : ℕ | x < (k:ℝ) ∧ (k:ℝ) < x+6*h}) (Set.to_countable _).measurableSet
    have sub : A ∩ E j ⊆ A ∩ V := by
      intro w hw
      have h1 := abs_le.mp (show |(countIn (dirCell τ true 0 0 i) w:ℝ) - F i| ≤ h from hw.1.1)
      have h2 := abs_le.mp (show |(countIn (dirCell τ true 0 0 j) w:ℝ) - F j| ≤ h from hw.2)
      rw [dirCell_split ht (Nat.zero_le i) hij.le,Nat.cast_add] at h2
      refine ⟨hw.1,?_,?_⟩ <;> unfold x <;> linarith
    have hprob : P.real V ≤ (6*h+1)*((C/√c₁)/(√((n:ℝ)/G)*√((j:ℝ)-i))) := by
      apply countInterval_upper (by positivity)
      intro z
      convert atom clk true 0 i j j hij le_rfl (by simpa [Inside] using hs' j hj) z using 1; ring
    refine (measureReal_mono sub).trans ?_
    rw [show P.real (A ∩ V) = P.real A * P.real V from region_pair n
      (dirCell_meas τ true 0 0 i) (dirCell_meas τ true 0 i j) (dirCell_disjoint ht le_rfl) ha hv]
    exact (mul_le_mul_of_nonneg_left hprob measureReal_nonneg).trans_eq (by unfold B; ring)
  refine (Finset.sum_le_sum pair).trans ?_
  rw [← Finset.mul_sum]
  have hcost : 4*(6*h+1)*(C/√c₁)*√((D/k:ℕ):ℝ)/√((n:ℝ)/G) ≤ hitBudget (C/√c₁) n G (D/k) h := by
    unfold hitBudget
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have hcost' : B*(2*√((D/k:ℕ):ℝ)) ≤ (hitBudget (C/√c₁) n G (D/k) h:ℝ)/2 := by
    exact le_trans (le_of_eq (by unfold B; ring)) (div_le_div_of_nonneg_right hcost (by norm_num : (0:ℝ) ≤ 2))
  rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(hitBudget (C/√c₁) n G (D/k) h:ℝ)/4 =
    (hitBudget (C/√c₁) n G (D/k) h:ℝ)/2 by ring]
  rw [mul_assoc,mul_comm ((hitBudget (C/√c₁) n G (D/k) h:ℝ)/2)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (root_window i hd) hb).trans hcost') measureReal_nonneg

variable {f g : ℝ → ℝ} {A B lo hi : ℝ}
theorem edge_union (hf₀ : Dens f g) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (n G : ℕ), 0 < n → ∀ (p : ℝ)
    (F : (ℕ × ℕ) × ℕ × ℕ → Set Batch), (∀ z, MeasurableSet (F z)) →
    (∀ z, (poissonSample uniformTime n).real (F z) ≤ p) →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ ((G:ℝ)+1)^2*(n+1)*(2*n+1)*(M*√n)*p ∧
      ∀ X ∈ E, ∀ D ≤ G, ∀ i ≤ G, ∀ a ≤ n, ∀ b ≤ 2*n, times f X ∉ F ((D,i),a,b) := by
  obtain ⟨M,hM,hf⟩ := failure_transfer
  refine ⟨M,hM,?_⟩
  intro n G hn p F hm hp
  let I := (Finset.range (G+1) ×ˢ Finset.range (G+1)) ×ˢ
    (Finset.range (n+1) ×ˢ Finset.range (2*n+1))
  let U := ⋃ z ∈ I, F z
  have hu : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet (fun z _ => hm z)
  refine ⟨(times f ⁻¹' U)ᶜ,((hf₀.measurable_times n) hu).compl,?_,?_⟩
  · rw [compl_compl]
    refine (hf hf₀ n hn U hu).trans ?_
    have ht : (poissonSample uniformTime n).real U ≤ ∑ _z ∈ I, p := by
      refine (measureReal_biUnion_finset_le I F).trans (Finset.sum_le_sum ?_)
      intro z _
      exact hp z
    have hm0 : 0 < M := by linarith
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ M*√n)).trans_eq ?_
    simp only [Finset.sum_const,nsmul_eq_mul,I,Finset.card_product,Finset.card_range]
    push_cast
    ring
  intro X hx D hd i hi a ha b hb
  have hz : ((D,i),a,b) ∈ I := by
    simp only [I,Finset.mem_product,Finset.mem_range]
    omega
  exact fun h => hx (mem_iUnion₂.mpr ⟨_,hz,h⟩)

/-- The first knot is the edge under examination. Reversing the two knots
and the two counts leaves the line unchanged. -/
def edgeLine (G H a b p q i : ℕ) : ℝ :=
  p + ((i:ℝ)/H - (a:ℝ)/G)*(((q:ℝ)-p)/((b:ℝ)/G-(a:ℝ)/G))

def window (G H a : ℕ) (w : ℝ) :=
  (Finset.range (H+1)).filter fun i : ℕ => |(i:ℝ)/H-(a:ℝ)/G| ≤ w

theorem edge_event_radius (hf : Dens f g) (s : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G H : ℕ, G ≤ n^2 → 0 < H →
    ∀ w h : ℝ, 0 < h → ∃ E : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) h
          (edgeLine G H a b p q)) (times f X) ≤
            edgeBudget C n H ⌈2*w*H⌉₊ (logBudget n) h := by
  obtain ⟨c,d,hc,_,_,clk⟩ := spotClock_good hf s hA hB
  obtain ⟨J,hJ,hp⟩ := clock_occupation
  obtain ⟨M,hM,hu⟩ := edge_union hf
  have hj : 0 < J := by linarith
  have hm : 0 < M := by linarith
  refine ⟨J/√c,by positivity, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*M/ε)] with n hn hN G H hs hH w h hh
  let D := ⌈2*w*H⌉₊
  let F (z : (ℕ × ℕ) × ℕ × ℕ) := {t : Batch |
    edgeBudget (J/√c) n H D (logBudget n) h < hitTotal (window G H z.1.1 w)
      (clockProbe (spotClock f A B H) h (edgeLine G H z.1.1 z.1.2 z.2.1 z.2.2)) t}
  have ht := clk n H hn hH
  have hmeas (z) : MeasurableSet (F z) := measurableSet_lt measurable_const
    (measurable_hitTotal fun j _ => measurable_clockProbe ht.mono h _ j)
  have hprob (z) : (poissonSample uniformTime n).real (F z) ≤ (1/2:ℝ)^logBudget n := by
    refine hp ht D h hh (window G H z.1.1 w) ?_ ?_ _ _
    · exact fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    intro i hi j hj
    have h1 := (abs_le.mp (Finset.mem_filter.mp hi).2).1
    have h2 := (abs_le.mp (Finset.mem_filter.mp hj).2).2
    have he : ((j:ℝ)-i)/H ≤ 2*w := by rw [sub_div]; linarith
    have h3 := (div_le_iff₀ (by positivity : (0:ℝ) < H)).mp he
    exact_mod_cast (show (j:ℝ) ≤ i+(D:ℝ) by linarith [show 2*w*H ≤ D from Nat.le_ceil _])
  obtain ⟨E,_,hE,hx⟩ := hu n G hn _ F hmeas hprob
  refine ⟨E,hE.trans ?_,fun X hX a ha b hb p h₁ q h₂ =>
    le_of_not_gt (hx X hX a ha b hb p h₁ q (by omega))⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  apply polynomial_slack hm hε hn hN hs
  have hle : 9*log n ≤ (logBudget n:ℝ)*log 2 :=
      (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  rw [div_pow,one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  norm_num
  exact hle

theorem edge_event (hf : Dens f g) (s : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G H : ℕ, G ≤ n^2 → 0 < H →
    ∀ w : ℝ, ∃ E : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) 1
          (edgeLine G H a b p q)) (times f X) ≤
            edgeBudget C n H ⌈2*w*H⌉₊ (logBudget n) 1 := by
  obtain ⟨C,hC,ev⟩ := edge_event_radius hf s hA hB
  refine ⟨C,hC,fun ε hε => ?_⟩
  filter_upwards [ev ε hε] with n hn G H hg hh w
  exact hn G H hg hh w 1 one_pos

end OracleCount.GridH1
