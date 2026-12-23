module

public import PhiFinite.LevelDefs
public import PhiFinite.FirmPath
import Mathlib.Tactic

/-! # The level depends on the outside only

9.5 of `oracle/notes/phi-law-finite.md`. The lines and the cost of the chains without a knot in the
window use the path only at points outside of the open window (`lev_congr`). So the level does not
change if the inside is replaced (`lev_bend`) or if the window becomes coarse (`lev_win`). For fixed
outer knots the heights that are allowed in `lev` are a half line, so the infimum may be taken over
rational heights, and the level is measurable (`lev_measurable`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {δ e : ℝ} {S S' : Set ℕ} {a c N M : ℕ} {g g' : ℕ → ℝ}

/-! ### Chains that avoid a set -/

/-- `wall_avoid` for all sets without the two ends. -/
theorem wall_avoid_of (hδ : 0 < δ) (he : 0 < e) (h0 : 0 ∉ S) (hM : M ∉ S) (g : ℕ → ℝ) (k : ℕ)
    (hk : k ∈ chain δ e S M g) : k ∉ S := by
  intro hkS
  have hb := wall_nonneg (S := S) (M := M) hδ he g
  have hc (i j : ℕ) (h : i < j) : 0 ≤ finCost δ e (wall δ e S M g) g i j :=
    finCost_nonneg hδ he (hb j) g h
  obtain ⟨h1, h2⟩ := pts_cost (fun i j h _ => hc i j h) hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => h0 (h ▸ hkS)
  have hM0 : 0 < M := hk0.trans_le h1
  have h3 := opt_prev (finCost δ e (wall δ e S M g) g) hk0
  have h4 := prev_lt (finCost δ e (wall δ e S M g) g) hk0
  have h5 := opt_nonneg hc (prev (finCost δ e (wall δ e S M g) g) k)
  have h6 := finCost_nonneg (b := 0) hδ he le_rfl g h4
  have h7 := opt_le_one (finCost δ e (wall δ e S M g) g) hM0
  rw [finCost_site, wall_zero δ e M g hM] at h7
  rw [finCost_site] at h3
  have h8 : wall δ e S M g k = 1 + finCost δ e 0 g 0 M := by
    unfold wall; exact ite_eq_left hkS
  linarith

theorem chain_cost_of (hδ : 0 < δ) (he : 0 < e) (h0 : 0 ∉ S) (hM : M ∉ S) (g : ℕ → ℝ) :
    chainCost δ e g (chain δ e S M g) = cost δ e S M g := by
  rw [cost, ← nextSum_pts, chainCost_eq]
  refine nextSum_congr fun i j h => ?_
  rw [finCost_site δ e (wall δ e S M g),
    wall_zero δ e M g (wall_avoid_of hδ he h0 hM g j h.2.1), add_zero]

/-! ### Two paths with the same outside -/

/-- The point k is not in the open window. -/
def Outside (a N k : ℕ) : Prop := k ≤ a ∨ a + N ≤ k

/-- The paths agree at the points outside, with the flags. -/
def SameOut (a N : ℕ) (g g' : ℕ → ℝ) : Prop :=
  ∀ k, Outside a N k → psum g k = psum g' k ∧ flagF g k = flagF g' k

theorem SameOut.symm (h : SameOut a N g g') : SameOut a N g' g :=
  fun k hk => ⟨(h k hk).1.symm, (h k hk).2.symm⟩

theorem SameOut.finCost (h : SameOut a N g g') {b b' : ℕ → ℝ} {i j : ℕ} (hi : Outside a N i)
    (hj : Outside a N j) (hb : b j = b' j) : finCost δ e b g i j = finCost δ e b' g' i j := by
  unfold PhiFinite.finCost baseCost
  rw [(h i hi).1, (h j hj).1, (h i hi).2, (h j hj).2, hb]

theorem SameOut.halfCost (h : SameOut a N g g') {i j k : ℕ} (hi : Outside a N i)
    (hj : Outside a N j) (hk : Outside a N k) :
    halfCost δ e g i j (flagF g k) = halfCost δ e g' i j (flagF g' k) := by
  unfold PhiFinite.halfCost baseCost
  rw [(h i hi).1, (h j hj).1, (h k hk).2]

theorem SameOut.slope (h : SameOut a N g g') {i j : ℕ} (hi : Outside a N i)
    (hj : Outside a N j) : MeshExcess.slope g i j = MeshExcess.slope g' i j := by
  unfold MeshExcess.slope
  rw [(h i hi).1, (h j hj).1]

theorem SameOut.kink (h : SameOut a N g g') {i j : ℕ} (hi : i < a) (hj : a + N ≤ j) :
    kink δ g i a j = kink δ g' i a j := by
  unfold PhiFinite.kink
  rw [h.slope (.inl le_rfl) (.inr hj), h.slope (.inl hi.le) (.inl le_rfl)]

theorem SameOut.menu {ρ Y : ℝ} (h : SameOut a N g g') {i j : ℕ} (hm : Menu δ ρ Y a N M g i j) :
    Menu δ ρ Y a N M g' i j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm
  rw [h.slope (.inl h1.le) (.inl le_rfl)] at h8
  rw [h.slope (.inl le_rfl) (.inr h2)] at h9
  rw [h.kink h1 h2] at h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem SameOut.lineCost (h : SameOut a N g g')
    (hb : ∀ k, Outside a N k → wall δ e S M g k = wall δ e S' M g' k) {i j : ℕ} (hi : i < a)
    (hj : a + N ≤ j) (x : ℝ) : lineCost δ e S a M g i j x = lineCost δ e S' a M g' i j x := by
  unfold PhiFinite.lineCost
  dsimp only
  have oa : Outside a N a := .inl le_rfl
  have oi : Outside a N i := .inl hi.le
  have oj : Outside a N j := .inr hj
  have h1 : opt (PhiFinite.finCost δ e (wall δ e S M g) g) i =
      opt (PhiFinite.finCost δ e (wall δ e S' M g') g') i := by
    refine PhiFinite.opt_congr fun k l h1 h2 => ?_
    have ol : Outside a N l := .inl (by omega)
    exact h.finCost (.inl (by omega)) ol (hb l ol)
  have h2 : opt (fun k l => PhiFinite.finCost δ e (wall δ e S M g) g (j+k) (j+l)) (M-j) =
      opt (fun k l => PhiFinite.finCost δ e (wall δ e S' M g') g' (j+k) (j+l)) (M-j) := by
    refine PhiFinite.opt_congr fun k l h1 h2 => ?_
    have ol : Outside a N (j+l) := .inr (by omega)
    exact h.finCost (.inr (by omega)) ol (hb _ ol)
  rw [h1, h2, h.halfCost oi oa oi, h.halfCost oa oj oj, hb j oj, h.kink hi hj]

theorem mem_outside {k : ℕ} (h : k ∉ S ∪ Ioo a (a+N)) : Outside a N k := by
  by_contra h1
  unfold Outside at h1
  exact h (.inr ⟨by omega, by omega⟩)

theorem SameOut.cost_le (h : SameOut a N g g') (hδ : 0 < δ) (he : 0 < e) (h0 : 0 ∉ S) (hM : M ∉ S)
    (ha : a + N ≤ M) (hM0 : 0 < M) :
    cost δ e (S ∪ Ioo a (a+N)) M g' ≤ cost δ e (S ∪ Ioo a (a+N)) M g := by
  have h1 : 0 ∉ S ∪ Ioo a (a+N) := by simp [h0]
  have h2 : M ∉ S ∪ Ioo a (a+N) := by
    rintro (h3 | h3)
    · exact hM h3
    · exact absurd h3.2 (by omega)
  have hav := wall_avoid_of hδ he h1 h2 g
  refine (cost_le_chain g' (chain_part δ e _ hM0 g) hav).trans (le_of_eq ?_)
  rw [← chain_cost_of hδ he h1 h2 g, chainCost_eq, chainCost_eq]
  exact nextSum_congr fun i j hij => (h.finCost (mem_outside (hav i hij.1))
    (mem_outside (hav j hij.2.1)) rfl).symm

/-- The level is a function of the outside. -/
theorem lev_congr (h : SameOut a N g g')
    (hb : ∀ k, Outside a N k → wall δ e S M g k = wall δ e S' M g' k)
    (hc : cost δ e (S ∪ Ioo a (a+N)) M g = cost δ e (S' ∪ Ioo a (a+N)) M g') (ρ Y u : ℝ) :
    lev δ e ρ Y S a N M u g = lev δ e ρ Y S' a N M u g' := by
  unfold lev
  congr 2
  ext x
  have key {T T' : Set ℕ} {f f' : ℕ → ℝ} (h : SameOut a N f f')
      (hb : ∀ k, Outside a N k → wall δ e T M f k = wall δ e T' M f' k)
      (hc : cost δ e (T ∪ Ioo a (a+N)) M f = cost δ e (T' ∪ Ioo a (a+N)) M f')
      (hx : 0 ≤ x ∧ ∃ i j, Menu δ ρ Y a N M f i j ∧ u < PhiFinite.kink δ f i a j ∧
        PhiFinite.lineCost δ e T a M f i j x ≤ cost δ e (T ∪ Ioo a (a+N)) M f ∧
        ∀ i' j', Menu δ ρ Y a N M f i' j' → PhiFinite.kink δ f i' a j' ≤ u →
          PhiFinite.lineCost δ e T a M f i j x ≤ PhiFinite.lineCost δ e T a M f i' j' x) :
      0 ≤ x ∧ ∃ i j, Menu δ ρ Y a N M f' i j ∧ u < PhiFinite.kink δ f' i a j ∧
        PhiFinite.lineCost δ e T' a M f' i j x ≤ cost δ e (T' ∪ Ioo a (a+N)) M f' ∧
        ∀ i' j', Menu δ ρ Y a N M f' i' j' → PhiFinite.kink δ f' i' a j' ≤ u →
          PhiFinite.lineCost δ e T' a M f' i j x ≤ PhiFinite.lineCost δ e T' a M f' i' j' x := by
    obtain ⟨h0, i, j, h1, h2, h3, h4⟩ := hx
    refine ⟨h0, i, j, h.menu h1, ?_, ?_, fun i' j' h5 h6 => ?_⟩
    · rwa [← h.kink h1.1 h1.2.1]
    · rwa [← h.lineCost hb h1.1 h1.2.1, ← hc]
    · have h7 := h4 i' j' (h.symm.menu h5) (by rwa [h.kink h5.1 h5.2.1])
      rwa [h.lineCost hb h1.1 h1.2.1, h.lineCost hb h5.1 h5.2.1] at h7
  exact ⟨key h hb hc, key h.symm (fun k hk => (hb k hk).symm) hc.symm⟩

/-! ### The claims -/

theorem lev_nonneg {δ : ℝ} (hδ : 0 < δ) (e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) (u : ℝ) (g : ℕ → ℝ) :
    0 ≤ lev δ e ρ Y S a N M u g := by
  refine Real.sInf_nonneg ?_
  rintro x (rfl | hx)
  · positivity
  · exact hx.1

/-- The last step of the window stays, and a+N is even. So the flags outside do not change. -/
theorem bend_same (hN : 0 < N) (hN2 : Even N) (g h : ℕ → ℝ) :
    SameOut (c*N) N (bend (c*N) (N-1) g h) g := by
  have h1 (l : ℕ) (hl : l < c*N ∨ c*N + N ≤ l + 1) : bend (c*N) (N-1) g h l = g l :=
    ite_eq_right (by omega)
  intro k hk
  refine ⟨bend_out _ _ _ _ (hk.imp_right fun h => by omega), ?_⟩
  have he : Even (c*N) := hN2.mul_left c
  unfold flagF
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rw [h1 (k-1) (by unfold Outside at hk; omega)]
  by_cases h2 : Odd k ∧ 2 ≤ k
  · rw [h1 (k-2) ?_]
    obtain ⟨x, hx⟩ := he
    obtain ⟨y, hy⟩ := hN2
    obtain ⟨z, hz⟩ := h2.1
    unfold Outside at hk
    omega
  · have h3 (q : Prop) : ¬(Odd k ∧ 2 ≤ k ∧ q) := fun h4 => h2 ⟨h4.1, h4.2.1⟩
    simp only [h3, or_false]

/-- The level does not change if the inside is replaced. The last step of the window stays. -/
theorem lev_bend {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k)
    {N c M : ℕ} (hN : 0 < N) (hN2 : Even N) (hM : Even M) (hc : (c+1)*N ≤ M) (u : ℝ)
    (g h : ℕ → ℝ) :
    lev δ e ρ Y S (c*N) N M u (bend (c*N) (N-1) g h) = lev δ e ρ Y S (c*N) N M u g := by
  have h1 := bend_same (c := c) hN hN2 g h
  have ha : c*N + N ≤ M := by linarith
  have h0 : 0 ∉ S := fun h2 => by simpa using hS 0 h2
  have h2 : M ∉ S := fun h2 => Nat.not_even_iff_odd.2 (hS M h2) hM
  refine lev_congr h1 (fun k _ => ?_) (le_antisymm ?_ ?_) ρ Y u
  · unfold wall
    rw [h1.finCost (.inl (Nat.zero_le _)) (.inr ha) rfl]
  · exact h1.symm.cost_le hδ he h0 h2 ha (by omega)
  · exact h1.cost_le hδ he h0 h2 ha (by omega)

theorem win_inside (hN : 0 < N) (hN2 : Even N) {k : ℕ} (hk : k ∈ win N c) :
    k ∈ Ioo (c*N) (c*N+N) := by
  obtain ⟨h1, h2⟩ := hk
  have h3 : k = N * (k/N) + k % N := (Nat.div_add_mod k N).symm
  have h4 := Nat.mod_lt k hN
  rw [h2, mul_comm] at h3
  have h5 : k ≠ c*N := fun h => Nat.not_even_iff_odd.2 h1 (h ▸ hN2.mul_left c)
  exact ⟨by omega, by omega⟩

/-- The level does not depend on whether the window is coarse. -/
theorem lev_win {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k)
    {N c M : ℕ} (hN : 0 < N) (hN2 : Even N) (hM : Even M) (hc : (c+1)*N ≤ M) (u : ℝ) (g : ℕ → ℝ) :
    lev δ e ρ Y (S ∪ win N c) (c*N) N M u g = lev δ e ρ Y S (c*N) N M u g := by
  have _ := And.intro hδ (And.intro he (And.intro hS (And.intro hM hc)))
  have h1 : win N c ⊆ Ioo (c*N) (c*N+N) := fun k hk => win_inside hN hN2 hk
  refine lev_congr (fun _ _ => ⟨rfl, rfl⟩) (fun k hk => ?_) ?_ ρ Y u
  · have h2 : k ∈ S ∪ win N c ↔ k ∈ S := by
      refine ⟨fun h3 => h3.resolve_right fun h4 => ?_, .inl⟩
      have h5 := h1 h4
      unfold Outside at hk
      have := h5.1
      have := h5.2
      omega
    unfold wall
    by_cases h3 : k ∈ S
    · rw [ite_eq_left h3, ite_eq_left (h2.2 h3)]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.1 h4)]
  · rw [union_assoc, union_eq_self_of_subset_left h1]

/-- It does not depend on whether c is in T. From `lev_win`. -/
theorem levelKink_win {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y s U : ℝ) {N m c : ℕ} (hN : 0 < N)
    (hN2 : Even N) (hc : c < m) (T : Finset ℕ) :
    levelKink δ e ρ Y s U N m c (insert c T) = levelKink δ e ρ Y s U N m c (T.erase c) := by
  have h1 : odds N (insert c T) = odds N (T.erase c) ∪ win N c := by
    ext k
    simp only [odds, win, mem_union, mem_ofPred_eq, Finset.mem_insert, Finset.mem_erase]
    tauto
  have h2 : (c+1)*N ≤ N*m := by rw [mul_comm]; exact Nat.mul_le_mul_left N hc
  unfold levelKink
  simp only [h1, lev_win hδ he ρ Y (fun k hk => (hk : k ∈ odds N (T.erase c)).1) hN hN2
    (hN2.mul_right m) h2]

/-! ### The level is measurable -/

theorem lineCost_eq (x : ℝ) (i j : ℕ) : lineCost δ e S a M g i j x =
    lineCost δ e S a M g i j 0 - 2 * √δ * kink δ g i a j * x := by
  unfold lineCost; ring

/-- The height x is allowed for a level with the outer knots i, j. -/
def LevOk (δ e ρ Y : ℝ) (S : Set ℕ) (a N M i j : ℕ) (x : ℝ) (p : ℝ × (ℕ → ℝ)) : Prop :=
  Menu δ ρ Y a N M p.2 i j ∧ p.1 < kink δ p.2 i a j ∧
    lineCost δ e S a M p.2 i j x ≤ cost δ e (S ∪ Ioo a (a+N)) M p.2 ∧
    ∀ i' j', Menu δ ρ Y a N M p.2 i' j' → kink δ p.2 i' a j' ≤ p.1 →
      lineCost δ e S a M p.2 i j x ≤ lineCost δ e S a M p.2 i' j' x

theorem LevOk.mono (hδ : 0 < δ) {ρ Y x y : ℝ} {i j : ℕ} {p : ℝ × (ℕ → ℝ)}
    (h : LevOk δ e ρ Y S a N M i j x p) (hxy : x ≤ y) : LevOk δ e ρ Y S a N M i j y p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hk : 0 < kink δ p.2 i a j := h1.2.2.2.2.2.2.2.2.2
  refine ⟨h1, h2, ?_, fun i' j' h5 h6 => ?_⟩
  · rw [lineCost_eq] at h3 ⊢
    have : 2*√δ*kink δ p.2 i a j*x ≤ 2*√δ*kink δ p.2 i a j*y := by gcongr
    linarith
  · have h7 := h4 i' j' h5 h6
    rw [lineCost_eq x, lineCost_eq x] at h7
    rw [lineCost_eq y, lineCost_eq y]
    have h8 : 0 ≤ 2*√δ*((kink δ p.2 i a j - kink δ p.2 i' a j')*(y-x)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    linarith

theorem kink_measurable (δ : ℝ) (i p j : ℕ) : Measurable fun g => kink δ g i p j :=
  ((slope_measurable p j).sub (slope_measurable i p)).div_const _

theorem lineCost_measurable (δ e : ℝ) (S : Set ℕ) (a M i j : ℕ) (x : ℝ) :
    Measurable fun g => lineCost δ e S a M g i j x := by
  have h1 := finCost_measurable δ e (wall_measurable δ e S M)
  have h2 (i j k : ℕ) : Measurable fun g => halfCost δ e g i j (flagF g k) :=
    ((baseCost_measurable _ i j).add_const _).add ((flagF_measurable k).const_mul _)
  exact ((((((opt_measurable h1 i).add (h2 i a i)).add (h2 a j j)).add
    (wall_measurable δ e S M j)).add (opt_measurable (fun k l => h1 (j+k) (j+l)) (M-j)))).sub
      (((kink_measurable δ i a j).const_mul _).mul_const _)

theorem cost_measurable (δ e : ℝ) (S : Set ℕ) (M : ℕ) : Measurable (cost δ e S M) :=
  opt_measurable (finCost_measurable δ e (wall_measurable δ e S M)) M

theorem menu_measurable (δ ρ Y : ℝ) (a N M i j : ℕ) :
    MeasurableSet {g : ℕ → ℝ | Menu δ ρ Y a N M g i j} := by
  unfold Menu
  have h1 (i j : ℕ) : MeasurableSet {g : ℕ → ℝ | |MeshExcess.slope g i j| ≤ 2*Y*√δ} :=
    measurableSet_le (slope_measurable i j).norm measurable_const
  have h2 : MeasurableSet {g : ℕ → ℝ | 0 < kink δ g i a j} :=
    measurableSet_lt measurable_const (kink_measurable δ i a j)
  have h3 (q : Prop) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
      MeasurableSet {g : ℕ → ℝ | q ∧ g ∈ A} := (MeasurableSet.const q).inter hA
  exact h3 _ (h3 _ (h3 _ (h3 _ (h3 _ (h3 _ (h3 _ ((h1 i a).inter ((h1 a j).inter h2))))))))

theorem levOk_measurable (δ e ρ Y : ℝ) (S : Set ℕ) (a N M i j : ℕ) (x : ℝ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | LevOk δ e ρ Y S a N M i j x p} := by
  have h1 (i j : ℕ) : MeasurableSet {p : ℝ × (ℕ → ℝ) | Menu δ ρ Y a N M p.2 i j} :=
    measurable_snd (menu_measurable δ ρ Y a N M i j)
  have h2 (i j : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => kink δ p.2 i a j :=
    (kink_measurable δ i a j).comp measurable_snd
  have h3 (i j : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => lineCost δ e S a M p.2 i j x :=
    (lineCost_measurable δ e S a M i j x).comp measurable_snd
  have h4 : Measurable fun p : ℝ × (ℕ → ℝ) => cost δ e (S ∪ Ioo a (a+N)) M p.2 :=
    (cost_measurable δ e _ M).comp measurable_snd
  have h5 : MeasurableSet {p : ℝ × (ℕ → ℝ) | ∀ i' j', Menu δ ρ Y a N M p.2 i' j' →
      kink δ p.2 i' a j' ≤ p.1 →
        lineCost δ e S a M p.2 i j x ≤ lineCost δ e S a M p.2 i' j' x} := by
    have e1 : {p : ℝ × (ℕ → ℝ) | ∀ i' j', Menu δ ρ Y a N M p.2 i' j' →
        kink δ p.2 i' a j' ≤ p.1 →
          lineCost δ e S a M p.2 i j x ≤ lineCost δ e S a M p.2 i' j' x} =
        ⋂ i', ⋂ j', {p : ℝ × (ℕ → ℝ) | Menu δ ρ Y a N M p.2 i' j'}ᶜ ∪
          ({p | kink δ p.2 i' a j' ≤ p.1}ᶜ ∪
            {p | lineCost δ e S a M p.2 i j x ≤ lineCost δ e S a M p.2 i' j' x}) := by
      ext p
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
    rw [e1]
    exact MeasurableSet.iInter fun i' => MeasurableSet.iInter fun j' => (h1 i' j').compl.union
      ((measurableSet_le (h2 i' j') measurable_fst).compl.union
        (measurableSet_le (h3 i j) (h3 i' j')))
  exact (h1 i j).inter ((measurableSet_lt measurable_fst (h2 i j)).inter
    ((measurableSet_le (h3 i j) h4).inter h5))

theorem lev_measurable {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => lev δ e ρ Y S a N M p.1 p.2 := by
  have _ := he
  refine measurable_of_Iio fun r => ?_
  have e1 : (fun p : ℝ × (ℕ → ℝ) => lev δ e ρ Y S a N M p.1 p.2) ⁻¹' Iio r =
      {_p | 1/δ < r} ∪ ⋃ q : ℚ, ⋃ _ : 0 ≤ (q:ℝ) ∧ (q:ℝ) < r, ⋃ i : ℕ, ⋃ j : ℕ,
        {p | LevOk δ e ρ Y S a N M i j q p} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop]
    let A : Set ℝ := {x | 0 ≤ x ∧ ∃ i j, LevOk δ e ρ Y S a N M i j x p}
    have h0 : BddBelow ({1/δ} ∪ A) := ⟨0, fun x hx => hx.elim
      (fun h => (by positivity : 0 ≤ 1/δ).trans_eq (Eq.symm h)) fun h => h.1⟩
    change sInf ({1/δ} ∪ A) < r ↔ _
    rw [csInf_lt_iff h0 ⟨1/δ, .inl rfl⟩]
    constructor
    · rintro ⟨x, rfl | ⟨h0, i, j, h1⟩, hx⟩
      · exact .inl hx
      · obtain ⟨q, h2, h3⟩ := exists_rat_btwn hx
        exact .inr ⟨q, ⟨h0.trans h2.le, h3⟩, i, j, LevOk.mono hδ h1 h2.le⟩
    · rintro (h | ⟨q, ⟨h0, h2⟩, i, j, h1⟩)
      · exact ⟨_, .inl rfl, h⟩
      · exact ⟨q, .inr ⟨h0, i, j, h1⟩, h2⟩
  rw [e1]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      levOk_measurable δ e ρ Y S a N M i j q)

end OracleCount.PhiFinite
