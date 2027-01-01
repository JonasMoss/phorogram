import Greedy.FewChance
import Greedy.PoolAny

/-!
# Few odd parts are not enough

Greedy trees grow from the starts in a list, on one sample from the density 1 + b(x - 1/2), and all
their cuts are pooled. If the list has at most K different odd parts, the best histogram on the pool
loses more than the best histogram by at least δ n^(-2/3), with probability tending to one
(`few_starts`). Here δ depends only on b and K. With `greedy_starts` this gives the equivalence
`reaches_best_iff`.
-/

open MeasureTheory ProbabilityTheory Set Filter GreedyLimits OracleCount GreedyPool GreedyAffine GreedyStuck
open OracleCount.GeneralPilot (sampleLaw oracleLoss sampleLaw_prob oracle_risk)
open GreedyMany (coefficient)
open scoped Topology
noncomputable section
namespace GreedyFew

/-- The number of different odd parts in a list. -/
def oddCount (js : List ℕ) : ℕ := (js.map GreedyStarts.oddPart).toFinset.card

/-- The boundaries of the starting bins: all i/j with j in the list. -/
def marks (X : List ℝ) (js : List ℕ) : Set (Cut X) := {c | ∃ j ∈ js, ∃ i ≤ j, c = mark X j i}

variable {b : ℝ}

theorem null_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ Z : Set Ω, (∀ ω ∉ Z, p ω) ∧ P.real Z = 0 :=
  ⟨{ω | ¬ p ω}, fun ω hω => by by_contra hno; exact hω hno, by rw [measureReal_def, ae_iff.mp h, ENNReal.toReal_zero]⟩

/-- One spacing between w and 2w for each odd part. -/
theorem spacings {T w : ℝ} (hw : 0 < w) (js : List ℕ) (hj : ∀ j ∈ js, 0 < j ∧ j * w ≤ T) :
    ∃ Gs : Finset ℝ, Gs.card ≤ oddCount js ∧ (∀ g ∈ Gs, w ≤ g ∧ g ≤ 2*w) ∧
      ∀ j ∈ js, ∃ g ∈ Gs, ∃ i : ℕ, T = g*(j*2^i) := by
  classical
  let N (j : ℕ) : ℕ := GreedyStarts.bandCount ⌊T/w⌋₊ j
  have hle (j : ℕ) (h : j ∈ js) : j ≤ ⌊T/w⌋₊ := Nat.le_floor ((le_div_iff₀ hw).mpr (hj j h).2)
  have hN (j : ℕ) (h : j ∈ js) := GreedyStarts.bandCount_spec (hj j h).1 (hle j h)
  have hpos (j : ℕ) (h : j ∈ js) : (0:ℝ) < N j := by
    have h2 := (hN j h).2
    exact_mod_cast (by change 0 < GreedyStarts.bandCount _ _; omega : 0 < N j)
  refine ⟨js.toFinset.image fun j => T/N j, ?_, fun g hg => ?_, fun j h => ⟨T/N j, Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr h, rfl⟩, ?_⟩⟩
  · have e : oddCount js = (js.toFinset.image GreedyStarts.oddPart).card := by
      unfold oddCount; congr 1; ext a; simp
    rw [e]
    let φ (o : ℕ) : ℝ := if h : ∃ j ∈ js, GreedyStarts.oddPart j = o then T/N h.choose else 0
    refine (Finset.card_le_card (t := (js.toFinset.image GreedyStarts.oddPart).image φ) fun g hg => ?_).trans Finset.card_image_le
    obtain ⟨j, h, rfl⟩ := Finset.mem_image.mp hg
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ h, ?_⟩
    have h := List.mem_toFinset.mp h
    have hex : ∃ j' ∈ js, GreedyStarts.oddPart j' = GreedyStarts.oddPart j := ⟨j, h, rfl⟩
    simp only [φ, dite_eq_left hex]
    obtain ⟨h', e'⟩ := hex.choose_spec
    have : N hex.choose = N j :=
      (GreedyStarts.bandCount_eq_iff ⟨(hj _ h').1, hle _ h'⟩ ⟨(hj j h).1, hle j h⟩).mpr e'
    rw [this]
  · obtain ⟨j, h, rfl⟩ := Finset.mem_image.mp hg
    have h := List.mem_toFinset.mp h
    have hT : 0 ≤ T/w := div_nonneg ((mul_nonneg (Nat.cast_nonneg j) hw.le).trans (hj j h).2) hw.le
    have a1 : (N j:ℝ) ≤ T/w := (by exact_mod_cast (hN j h).1 : (N j:ℝ) ≤ ⌊T/w⌋₊).trans (Nat.floor_le hT)
    have a2 : T/w ≤ 2*N j := by
      have h2 : ((⌊T/w⌋₊+1:ℕ):ℝ) ≤ ((2*N j:ℕ):ℝ) := by exact_mod_cast (hN j h).2
      push_cast at h2
      exact (Nat.lt_floor_add_one _).le.trans h2
    rw [le_div_iff₀ hw] at a1
    rw [div_le_iff₀ hw] at a2
    exact ⟨(le_div_iff₀ (hpos j h)).mpr (by linarith), (div_le_iff₀ (hpos j h)).mpr (by linarith)⟩
  · have := (hpos j h).ne'
    have e : (N j:ℝ) = j*2^(⌊T/w⌋₊/j).log2 := by simp only [N, GreedyStarts.bandCount]; push_cast; ring
    exact ⟨(⌊T/w⌋₊/j).log2, by rw [← e]; field_simp⟩

/-- **Few odd parts are not enough.** The density is f(x) = 1 + b(x - 1/2) with 0 < b ≤ 2. For every K
there are δ > 0 and ρ > 0 such that the following has probability at least 1 - η for all large n,
whatever η > 0. Take any list of starts between 1 and ρ n^(1/3) with at most K different odd parts,
and any greedy trees from them. Then every histogram whose knots are cuts of these trees or
boundaries of the starting bins loses at least L_* + δ n^(-2/3), where L_* is the least loss of all
histograms. The exceptional set `Bad` does not depend on the choice of the trees. -/
theorem few_starts (hb : 0 < b) (hb' : b ≤ 2) (K : ℕ) : ∃ δ > 0, ∃ ρ > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop,
    ∀ js : List ℕ, (∀ j ∈ js, 0 < j ∧ j ≤ ρ*(n:ℝ)^(1/3:ℝ)) → oddCount js ≤ K →
      ∃ Bad : Set (Fin n → ℝ), (sampleLaw (line b) n).real Bad ≤ η ∧ ∀ X ∉ Bad, ∀ pick,
        AllGreedy (line b) js X pick → ∀ S ⊆ pool pick js ∪ marks (List.ofFn X) js,
          oracleLoss (line b) X + δ*(n:ℝ)^(-(2/3):ℝ) ≤ poolLoss (line b) S := by
  set κ := K+2 with hκdef
  have hκ : 1 ≤ κ := by omega
  have hκ0 : (0:ℝ) < κ := by exact_mod_cast hκ
  have hw := (wid_big hκ).1
  have hw0 : 0 < wid κ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, Long b κ M := by
    have hp : 0 < 1000000*(b^2*(κ:ℝ)^5) := by positivity
    obtain ⟨M, h⟩ := exists_nat_ge ((16*high b κ^2 + 1 + 900000*(b^2*(κ:ℝ)^5))/(1000000*(b^2*(κ:ℝ)^5)))
    exact ⟨M, (div_le_iff₀ hp).mp h⟩
  obtain ⟨A, c, hA, hc, hgood⟩ := good_places hb hb' hκ M
  refine ⟨c, hc, 1/wid κ, by positivity, fun η hη => ?_⟩
  filter_upwards [hgood η hη, eventually_gt_atTop 0, scale_grows.eventually_ge_atTop (wid κ)] with n hn hn0 hnT js hjs hK
  have hT := scale_pos hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have small (j : ℕ) (hj : j ∈ 1 :: js) : 0 < j ∧ j * wid κ ≤ scale n := by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨one_pos, by simpa using hnT⟩
    · obtain ⟨h1, h2⟩ := hjs j hj
      refine ⟨h1, ?_⟩
      have := mul_le_mul_of_nonneg_right h2 hw0.le
      change _ ≤ 1/wid κ*scale n*wid κ at this
      rwa [show 1/wid κ*scale n*wid κ = scale n by field_simp] at this
  obtain ⟨Gs, hG1, hG2, hG3⟩ := spacings hw0 (1 :: js) small
  have hG4 : Gs.card + 1 ≤ κ := by
    have : oddCount (1 :: js) ≤ oddCount js + 1 := by
      simp only [oddCount, List.map_cons, List.toFinset_cons]; exact Finset.card_insert_le _ _
    omega
  have hG5 : Gs.Nonempty := by
    obtain ⟨g, hg, _⟩ := hG3 1 (by simp); exact ⟨g, hg⟩
  obtain ⟨Bad, hBad, hBad'⟩ := hn Gs hG5
  have hreg : ∀ᵐ X ∂sampleLaw (line b) n, (Function.Injective X ∧ ∀ i, 0 < X i ∧ X i < 1) ∧
      ∀ cs, GreedyStuck.Cuts (left (List.ofFn X)) cs (right (List.ofFn X)) →
        oracleLoss (line b) X ≤ GreedyStuck.loss (line b) (left (List.ofFn X)) cs (right (List.ofFn X)) :=
    (ae_reg hb.le hb' n).and (oracle_le (GreedyAffine.density hb.le hb') hn0)
  have hp := sampleLaw_prob (GreedyAffine.density hb.le hb') n
  obtain ⟨Z, hZ, hZ0⟩ := null_set hreg
  refine ⟨Bad ∪ Z, (measureReal_union_le _ _).trans (by rw [hZ0, add_zero]; exact hBad), fun X hX pick hpick S hS => ?_⟩
  obtain ⟨hX1, hX2⟩ := not_or.mp hX
  obtain ⟨⟨hinj, hu⟩, horacle⟩ := hZ X hX2
  obtain ⟨F, hF1, hF2⟩ := hBad' X hX1 hinj fun i => ⟨(hu i).1.le, (hu i).2.le⟩
  refine le_poolLoss fun cs h1 h2 => ?_
  have hsep (i j : ℕ) (hij : i < j) : spot κ M A n i + len κ M < spot κ M A n j := by
    have h3 : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h4 : 0 < len κ M := by have := len_pos (M := M) hκ; linarith
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ len κ M + 1)
    unfold spot; linarith
  obtain ⟨cs', b1, b2, _⟩ := repair_all hb hn0 hG4 (fun g hg => (hG2 g hg).1) hA hM (spot κ M A n) F hF2
    (fun i _ j _ hne => (lt_or_gt_of_ne hne).imp (hsep i j) (hsep j i)) h1 (by
      intro i hi d hd d1 d2
      obtain ⟨_, _, ζ, hζ⟩ := hF2 i hi
      have hd01 := h1.mem d hd
      rcases hS (h2 d hd) with ⟨j, hj, hd'⟩ | ⟨j, hj, i', hi', rfl⟩
      · obtain ⟨g, hg, a, hga⟩ := hG3 j (List.mem_cons_of_mem _ hj)
        exact hζ.pool hb hn0 hκ hA (hpick j hj) hg (hG2 g hg).1 (hG2 g hg).2 (hjs j hj).1 hga hd' hd01.1.le hd01.2.le d1 d2
      · obtain ⟨g, hg, a, hga⟩ := hG3 j (List.mem_cons_of_mem _ hj)
        refine ⟨g, hg, (2^a*i' : ℤ), ?_⟩
        rw [mark_grid (hjs j hj).1 hga, sub_self, abs_zero]; norm_num)
  have h3 := mul_le_mul_of_nonneg_left (horacle cs' b1) hn'.le
  have e : (n:ℝ)*(n:ℝ)^(-(2/3):ℝ) = scale n := by
    unfold scale; nth_rewrite 1 [← Real.rpow_one (n:ℝ)]; rw [← Real.rpow_add hn']; norm_num
  refine le_of_mul_le_mul_left ?_ hn'
  rw [mul_add, show (n:ℝ)*(c*(n:ℝ)^(-(2/3):ℝ)) = c*((n:ℝ)*(n:ℝ)^(-(2/3):ℝ)) by ring, e]
  linarith

/-- Lists of positive starts whose maximum is o(n^(1/3)). -/
structure SmallLists (js : ℕ → List ℕ) : Prop where
  pos : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j
  small : Tendsto (fun n : ℕ => ((js n).foldr max 0 : ℕ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)

/-- **The right starts are needed.** For a linear density and lists of positive starts with maximum
o(n^(1/3)), the pooled greedy cuts reach the best constant if and only if the number of different odd
parts in the list tends to infinity. -/
theorem reaches_best_iff (hb : 0 < b) (hb' : b ≤ 2) {js : ℕ → List ℕ} (h : SmallLists js) :
    ReachesBest (line b) js (coefficient b) ↔ Tendsto (fun n => oddCount (js n)) atTop atTop := by
  refine ⟨fun ⟨U, hU, hU1, _, hU2⟩ => ?_, fun ho => greedy_starts hb hb' ⟨h.pos, h.small, ho⟩⟩
  by_contra hno
  obtain ⟨K, hK⟩ : ∃ K, ∃ᶠ n in atTop, oddCount (js n) ≤ K := by
    simp only [tendsto_atTop, not_forall] at hno
    obtain ⟨K, hK⟩ := hno
    exact ⟨K, (not_eventually.mp hK).mono fun n hn => (not_le.mp hn).le⟩
  obtain ⟨δ, hδ, ρ, hρ, few⟩ := few_starts hb hb' K
  have hd := GreedyAffine.density hb.le hb'
  obtain ⟨_, _, hi⟩ := oracle_risk hd
  obtain ⟨n, hnK, hn, hpos, hsmall, hUi, hUn, hlt, hn0⟩ := (hK.and_eventually ((few (1/2) (by norm_num)).and (h.pos.and
    ((h.small.eventually_lt_const hρ).and (hU.and (hU1.and ((hU2.eventually_lt_const (by positivity : 0 < δ/2)).and
      (eventually_gt_atTop 0)))))))).exists
  have hp := sampleLaw_prob hd n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨Bad, hB1, hB2⟩ := hn (js n) (fun j hj => ⟨hpos j hj, by
    have h1 : (j:ℝ) ≤ ((js n).foldr max 0 : ℕ) := by exact_mod_cast le_foldr hj
    exact h1.trans ((div_lt_iff₀ hT).mp hsmall).le⟩) hnK
  have hiL : Integrable (fun X => U n X - oracleLoss (line b) X) (sampleLaw (line b) n) := hUi.sub (hi n hn0).1
  set v := δ*(n:ℝ)^(-(2/3):ℝ)
  have hv : 0 < v := by positivity
  have h0 : 0 ≤ᵐ[sampleLaw (line b) n] fun X => U n X - oracleLoss (line b) X := by
    filter_upwards [hUn] with X hX
    obtain ⟨g, hg⟩ := exists_greedy (line_cont b) (List.ofFn X)
    obtain ⟨a1, a2⟩ := hX (fun _ => g) (fun _ _ => hg) _ Subset.rfl
    exact sub_nonneg.mpr (a1.trans a2)
  have hcov : ∀ᵐ X ∂sampleLaw (line b) n, X ∈ Bad ∪ {X | v ≤ U n X - oracleLoss (line b) X} := by
    filter_upwards [hUn] with X hX
    by_cases hBX : X ∈ Bad
    · exact Or.inl hBX
    · obtain ⟨g, hg⟩ := exists_greedy (line_cont b) (List.ofFn X)
      obtain ⟨a1, a2⟩ := hX (fun _ => g) (fun _ _ => hg) _ Subset.rfl
      have := hB2 X hBX (fun _ => g) (fun _ _ => hg) _ subset_union_left
      exact Or.inr (by change v ≤ _; linarith)
  have hP : 1/2 ≤ (sampleLaw (line b) n).real {X | v ≤ U n X - oracleLoss (line b) X} := by
    have h1 : (sampleLaw (line b) n).real (Bad ∪ {X | v ≤ U n X - oracleLoss (line b) X}) = 1 := by
      have h2 := measureReal_congr (eventuallyEqSet_univ.mpr hcov)
      rw [probReal_univ] at h2; exact h2
    have h2 := measureReal_union_le (μ := sampleLaw (line b) n) Bad {X | v ≤ U n X - oracleLoss (line b) X}
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg h0 hiL v
  have h3 := (mul_le_mul_of_nonneg_left hP hv.le).trans hmk
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  have e : (n:ℝ)^(2/3:ℝ)*(v*(1/2)) = δ/2 := by
    have : (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(-(2/3):ℝ) = 1 := by rw [← Real.rpow_add hn']; norm_num
    simp only [v]; linear_combination δ/2*this
  rw [e] at h4
  exact absurd hlt (not_lt.mpr h4)

end GreedyFew
