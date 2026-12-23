module

public import AlmostSure.Cut
import Mathlib.Tactic

/-! # Moving the knots of a state to the left (package S3, first part)

If all knots move to the left by small amounts, then no observation changes its bin, full bins stay
full, the count does not change and the cost changes little. So the value of a block is an infimum
over states with rational knots, or knots at the block ends. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b l m r x v q t : ℝ} {P Q : Bins} {f g : ℝ → ℝ} {n K : ℕ} {L R : Prop}
  {s : Cells} {ι : Type*} {F : Filter ι}

/-! ### Limits from the left -/

/-- The number of observations to the left of x is continuous from the left. -/
theorem below_left (w : Batch) {u : ι → ℝ} (hu : Tendsto u F (𝓝 x)) (hx : ∀ᶠ i in F, u i ≤ x) :
    ∀ᶠ i in F, below w (u i) = below w x := by
  have h1 : ∀ᶠ i in F, ∀ j, w.2 j < x → w.2 j < u i :=
    eventually_all.mpr fun j => by
      by_cases h : w.2 j < x
      · filter_upwards [hu.eventually_const_lt h] with i hi _ using hi
      · exact Eventually.of_forall fun i h' => (h h').elim
  classical
  filter_upwards [h1, hx] with i h2 h3
  refine le_antisymm (below_mono w h3) ?_
  rw [below, below, countIn_eq, countIn_eq]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => h2 j hj)

theorem cnt_left (w : Batch) {u v : ι → ℝ} (hu : Tendsto u F (𝓝 l)) (hv : Tendsto v F (𝓝 r))
    (hul : ∀ᶠ i in F, u i ≤ l) (hvr : ∀ᶠ i in F, v i ≤ r) (huv : ∀ᶠ i in F, u i ≤ v i)
    (hlr : l ≤ r) : ∀ᶠ i in F, cnt w (u i) (v i) = cnt w l r := by
  filter_upwards [below_left w hu hul, below_left w hv hvr, huv] with i h1 h2 h3
  have h4 := below_add (w := w) h3
  have h5 := below_add (w := w) hlr
  omega

/-- Full bins stay full. -/
theorem full_left {u v : ι → ℝ} (hu : Tendsto u F (𝓝 l)) (hv : Tendsto v F (𝓝 r))
    (hul : ∀ᶠ i in F, u i ≤ l) (hvr : ∀ᶠ i in F, v i ≤ r) (huv : ∀ᶠ i in F, u i ≤ v i)
    (hlr : l ≤ r) (h : Full w l r) : ∀ᶠ i in F, Full w (u i) (v i) := by
  have h0 := cnt_left w hu hv hul hvr huv hlr
  set N := cnt w l r with hN
  have h1 : ∀ᶠ i in F, ∀ k ∈ Finset.range N, 1 ≤ k →
      cnt w (u i) (u i + k * ((v i - u i)/N)) ≠ k := by
    refine (Finset.eventually_all _).mpr fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases h1 : 1 ≤ k
    swap
    · exact Eventually.of_forall fun i h' => (h1 h').elim
    have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hkN : (k:ℝ)/N ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hk.le)
    have hk0 : (0:ℝ) ≤ (k:ℝ)/N := by positivity
    have e1 (x y : ℝ) : x + k*((y-x)/N) = (1 - k/N)*x + k/N*y := by ring
    have h2 : Tendsto (fun i => u i + k*((v i - u i)/N)) F (𝓝 (l + k*((r-l)/N))) :=
      hu.add (((hv.sub hu).div_const _).const_mul _)
    have h3 : ∀ᶠ i in F, u i + k*((v i - u i)/N) ≤ l + k*((r-l)/N) := by
      filter_upwards [hul, hvr] with i h4 h5
      rw [e1, e1]
      nlinarith
    have h4 : ∀ᶠ i in F, u i ≤ u i + k*((v i - u i)/N) := by
      filter_upwards [huv] with i h4
      have := sub_nonneg.mpr h4
      linarith [show 0 ≤ k*((v i - u i)/N) by positivity]
    have h5 : l ≤ l + k*((r-l)/N) := by
      have := sub_nonneg.mpr hlr
      linarith [show 0 ≤ k*((r-l)/N) by positivity]
    filter_upwards [cnt_left w hu h2 hul h3 h4 h5] with i h6 _
    rw [h6]; exact h k h1 hk
  filter_upwards [h0, h1] with i h2 h3 k hk1 hk2
  rw [h2] at hk2 ⊢
  exact h3 k (Finset.mem_range.mpr hk2) hk1

/-- The squared distance to a constant is continuous in the interval and in the constant. -/
theorem sq_tendsto (hf : Continuous f) {u v c : ι → ℝ} {c₀ : ℝ} (hu : Tendsto u F (𝓝 l))
    (hv : Tendsto v F (𝓝 r)) (hc : Tendsto c F (𝓝 c₀)) :
    Tendsto (fun i => ∫ x in u i..v i, (f x - c i)^2) F (𝓝 (∫ x in l..r, (f x - c₀)^2)) := by
  have hf2 : Continuous fun x => f x ^ 2 := hf.pow 2
  have h1 : Tendsto (fun i => prim f (u i)) F (𝓝 (prim f l)) := ((prim_cont hf).tendsto l).comp hu
  have h2 : Tendsto (fun i => prim f (v i)) F (𝓝 (prim f r)) := ((prim_cont hf).tendsto r).comp hv
  have h3 : Tendsto (fun i => prim (fun x => f x ^ 2) (u i)) F (𝓝 (prim (fun x => f x ^ 2) l)) :=
    ((prim_cont hf2).tendsto l).comp hu
  have h4 : Tendsto (fun i => prim (fun x => f x ^ 2) (v i)) F (𝓝 (prim (fun x => f x ^ 2) r)) :=
    ((prim_cont hf2).tendsto r).comp hv
  simp only [sq_expand hf, ← prim_sub hf2]
  exact ((h4.sub h3).sub ((hc.const_mul 2).mul (h2.sub h1))).add ((hv.sub hu).mul (hc.pow 2))

theorem freeCost_tendsto (hf : Continuous f) (n : ℕ) {u v : ι → ℝ} (hu : Tendsto u F (𝓝 l))
    (hv : Tendsto v F (𝓝 r)) (hlr : l < r) :
    Tendsto (fun i => freeCost f n (u i) (v i)) F (𝓝 (freeCost f n l r)) := by
  have h1 : Tendsto (fun i => prim f (u i)) F (𝓝 (prim f l)) := ((prim_cont hf).tendsto l).comp hu
  have h2 : Tendsto (fun i => prim f (v i)) F (𝓝 (prim f r)) := ((prim_cont hf).tendsto r).comp hv
  exact (sq_tendsto hf hu hv ((h2.sub h1).div (hv.sub hu) (sub_pos.mpr hlr).ne')).const_mul _

theorem binCost_tendsto (hf : Continuous f) (hn : 0 < n) (w : Batch) {u v : ι → ℝ}
    (hu : Tendsto u F (𝓝 l)) (hv : Tendsto v F (𝓝 r)) (hul : ∀ᶠ i in F, u i ≤ l)
    (hvr : ∀ᶠ i in F, v i ≤ r) (huv : ∀ᶠ i in F, u i ≤ v i) (hlr : l < r) :
    Tendsto (fun i => binCost f n w (u i, v i)) F (𝓝 (binCost f n w (l,r))) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine (sq_tendsto hf hu hv ?_).const_mul _
  refine Tendsto.div (tendsto_const_nhds.congr' ?_) ((hv.sub hu).const_mul _)
    (mul_ne_zero hn' (sub_pos.mpr hlr).ne')
  filter_upwards [cnt_left w hu hv hul hvr huv hlr.le] with i hi
  simp only [hi]

/-! ### Moving a partition -/

/-- The knots of a set of bins. -/
def knotSet (P : Bins) : Finset ℝ := P.image Prod.fst ∪ P.image Prod.snd

theorem fst_mem {e : ℝ × ℝ} (he : e ∈ P) : e.1 ∈ knotSet P :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

theorem snd_mem {e : ℝ × ℝ} (he : e ∈ P) : e.2 ∈ knotSet P :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

theorem move_inj {σ : ℝ → ℝ} (h : StrictMonoOn σ (knotSet P)) :
    InjOn (fun e : ℝ × ℝ => (σ e.1, σ e.2)) P := by
  intro e he d hd hed
  simp only [Prod.mk.injEq] at hed
  exact Prod.ext (h.injOn (fst_mem he) (fst_mem hd) hed.1) (h.injOn (snd_mem he) (snd_mem hd) hed.2)

/-- A map that is increasing on the knots moves partitions to partitions. -/
theorem PartOn.move {σ : ℝ → ℝ} (hP : PartOn l r P) (hlr : l ≤ r) {S : Set ℝ}
    (h : StrictMonoOn σ S) (ml : l ∈ S) (mr : r ∈ S) (hS : ∀ x ∈ knotSet P, x ∈ S) :
    PartOn (σ l) (σ r) (move σ P) := by
  classical
  have m1 {e : ℝ × ℝ} (he : e ∈ P) : e.1 ∈ S := hS _ (fst_mem he)
  have m2 {e : ℝ × ℝ} (he : e ∈ P) : e.2 ∈ S := hS _ (snd_mem he)
  have hmono := h.monotoneOn
  refine ⟨fun e he => ?_, fun e he d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hp := hP.proper d hd
    exact ⟨hmono ml (m1 hd) hp.1, h (m1 hd) (m2 hd) hp.2.1, hmono (m2 hd) mr hp.2.2⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rcases hP.sep e' he' d' hd' with h1 | h1 | h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (Or.inl (hmono (m2 he') (m1 hd') h1))
    · exact Or.inr (Or.inr (hmono (m2 hd') (m1 he') h1))
  · have hlr' : l < r := hlr.lt_of_ne fun h' => by subst h'; exact ht.1.not_gt ht.2
    obtain ⟨e₀, he₀, h0⟩ := hP.covers l ⟨le_rfl, hlr'⟩
    have h0' : e₀.1 = l := le_antisymm h0.1 (hP.proper _ he₀).1
    obtain ⟨e, he, hmax⟩ := (P.filter fun e => σ e.1 ≤ t).exists_max_image Prod.fst
      ⟨e₀, Finset.mem_filter.mpr ⟨he₀, by rw [h0']; exact ht.1⟩⟩
    obtain ⟨he, h1⟩ := Finset.mem_filter.mp he
    refine ⟨(σ e.1, σ e.2), Finset.mem_image_of_mem _ he, h1, ?_⟩
    by_contra! h2
    simp only at h2
    have hp := hP.proper e he
    rcases hp.2.2.eq_or_lt with h3 | h3
    · rw [h3] at h2; exact h2.not_gt ht.2
    obtain ⟨d, hd, h4⟩ := hP.covers e.2 ⟨hp.1.trans hp.2.1.le, h3⟩
    have h5 : d.1 = e.2 := by
      rcases hP.sep d hd e he with h6 | h6 | h6
      · subst h6; exact (h4.2.false).elim
      · exact (h4.2.not_ge (h6.trans hp.2.1.le)).elim
      · exact le_antisymm h4.1 h6
    have h6 := hmax d (Finset.mem_filter.mpr ⟨hd, by rw [h5]; exact h2⟩)
    simp only [h5] at h6
    exact h6.not_gt hp.2.1

/-! ### Moving a state -/

/-- Maps that keep a and b and tend to the identity from the left. -/
structure LeftShift (a b : ℝ) (F : Filter ι) (σ : ι → ℝ → ℝ) : Prop where
  left : ∀ i, σ i a = a
  right : ∀ i, σ i b = b
  le : ∀ᶠ i in F, ∀ x, σ i x ≤ x
  lim : ∀ x, Tendsto (fun i => σ i x) F (𝓝 x)

theorem LeftShift.mono_on {σ : ι → ℝ → ℝ} (h : LeftShift a b F σ) (S : Finset ℝ) :
    ∀ᶠ i in F, StrictMonoOn (σ i) S := by
  have : ∀ᶠ i in F, ∀ x ∈ S, ∀ y ∈ S, x < y → σ i x < σ i y :=
    (Finset.eventually_all _).mpr fun x _ => (Finset.eventually_all _).mpr fun y _ => by
      by_cases hxy : x < y
      · filter_upwards [(h.lim x).eventually_lt (h.lim y) hxy] with i hi _ using hi
      · exact Eventually.of_forall fun i h' => (hxy h').elim
  filter_upwards [this] with i hi x hx y hy using hi x hx y hy

def moveCells (σ : ℝ → ℝ) (s : Cells) : Cells := ⟨σ s.left, σ s.right, move σ s.bins⟩

/-- The occupied bins move with the partition. -/
theorem occ_move {σ : ℝ → ℝ} (h : ∀ e ∈ P, cnt w (σ e.1) (σ e.2) = cnt w e.1 e.2) :
    occ w (move σ P) = move σ (occ w P) := by
  ext d
  simp only [occ, move, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, h1⟩
    exact ⟨e, ⟨he, by rw [← h e he]; exact h1⟩, rfl⟩
  · rintro ⟨e, ⟨he, h1⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, by rw [h e he]; exact h1⟩

/-- **A state can be moved to the left.** Its value changes little. -/
theorem IsState.shift {A : Batch → Bins → ℝ} (hA : IsCount a b A) (hf : Continuous f)
    (hn : 0 < n) (hs : IsState w a b L R s) {σ : ι → ℝ → ℝ} (h : LeftShift a b F σ) {y : ℝ}
    (hy : stateVal f n t A w a b s < y) :
    ∀ᶠ i in F, IsState w a b L R (moveCells (σ i) s) ∧
      stateVal f n t A w a b (moveCells (σ i) s) < y := by
  classical
  obtain ⟨l, r, P⟩ := s
  have hs' := hs
  obtain ⟨c1, c2, c3, c4, c5, hP, hF⟩ := hs'
  simp only at c1 c2 c3 c4 c5 hP hF
  have hle (x : ℝ) : ∀ᶠ i in F, σ i x ≤ x := h.le.mono fun i hi => hi x
  let S : Finset ℝ := insert a (insert b (insert l (insert r (knotSet P))))
  have hmono := h.mono_on S
  have ma : a ∈ (S : Set ℝ) := by simp [S]
  have mb : b ∈ (S : Set ℝ) := by simp [S]
  have ml : l ∈ (S : Set ℝ) := by simp [S]
  have mr : r ∈ (S : Set ℝ) := by simp [S]
  have mk : ∀ x ∈ knotSet P, x ∈ (S : Set ℝ) := fun x hx => by simp [S, hx]
  have bin (e : ℝ × ℝ) (he : e ∈ P) : e.1 < e.2 := (hP.proper e he).2.1
  have hlt (e : ℝ × ℝ) (he : e ∈ P) : ∀ᶠ i in F, σ i e.1 ≤ σ i e.2 := by
    filter_upwards [(h.lim e.1).eventually_lt (h.lim e.2) (bin e he)] with i hi using hi.le
  have hcnt : ∀ᶠ i in F, ∀ e ∈ P, cnt w (σ i e.1) (σ i e.2) = cnt w e.1 e.2 :=
    (Finset.eventually_all _).mpr fun e he =>
      cnt_left w (h.lim _) (h.lim _) (hle _) (hle _) (hlt e he) (bin e he).le
  have hfull : ∀ᶠ i in F, ∀ e ∈ P, Full w (σ i e.1) (σ i e.2) :=
    (Finset.eventually_all _).mpr fun e he =>
      full_left (h.lim _) (h.lim _) (hle _) (hle _) (hlt e he) (bin e he).le (hF e he)
  -- the count does not change
  have hcount : ∀ᶠ i in F, A w (move (σ i) (occ w P)) = A w (occ w P) := by
    obtain ⟨δ, hδ, h1⟩ := hA.shift w _ hs.good
    have h2 : ∀ᶠ i in F, ∀ x ∈ S, x - δ < σ i x :=
      (Finset.eventually_all _).mpr fun x _ => (h.lim x).eventually_const_lt (by linarith)
    filter_upwards [h2, h.le, hmono] with i h3 h4 h5
    refine h1 (σ i) fun e he => ?_
    have he' : e ∈ P := (Finset.mem_filter.mp he).1
    have m1 := mk _ (fst_mem he')
    have m2 := mk _ (snd_mem he')
    refine ⟨⟨(h3 _ m1).le, h4 _, ?_⟩, (h3 _ m2).le, h4 _⟩
    have := h5.monotoneOn ma m1 (c1.trans (hP.proper e he').1)
    rwa [h.left] at this
  -- the cost is continuous
  have hfree : ∀ u v, u ≤ v →
      Tendsto (fun i => freeCost f n (σ i u) (σ i v)) F (𝓝 (freeCost f n u v)) := by
    intro u v huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [freeCost_self]; exact tendsto_const_nhds
    · exact freeCost_tendsto hf n (h.lim _) (h.lim _) hlt
  have hcost : Tendsto (fun i => freeCost f n a (σ i l) + freeCost f n (σ i r) b +
      ∑ e ∈ P, binCost f n w (σ i e.1, σ i e.2)) F (𝓝 (stateCost f n w a b ⟨l, r, P⟩)) := by
    refine Tendsto.add (Tendsto.add ?_ ?_) (tendsto_finsetSum _ fun e he =>
      binCost_tendsto hf hn w (h.lim _) (h.lim _) (hle _) (hle _) (hlt e he) (bin e he))
    · simpa only [h.left] using hfree a l c1
    · simpa only [h.right] using hfree r b c3
  have hval := (hcost.sub_const (t * A w (occ w P))).eventually_lt_const hy
  filter_upwards [hmono, hcnt, hfull, hcount, hval, h.le] with i k1 k2 k3 k4 k5 k6
  have kk := k1.monotoneOn
  refine ⟨⟨?_, kk ml mr c2, ?_, fun h' => ?_, fun h' => ?_, hP.move c2 k1 ml mr mk, ?_⟩, ?_⟩
  · have := kk ma ml c1; rwa [h.left] at this
  · exact (k6 r).trans c3
  · have := c4 h'; subst this; exact h.left i
  · have := c5 h'; subst this; exact h.right i
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact k3 e he
  · have hinj : InjOn (fun e : ℝ × ℝ => (σ i e.1, σ i e.2)) P := move_inj (k1.mono mk)
    simp only [stateVal, stateCost, moveCells]
    rw [occ_move k2, k4, move, Finset.sum_image hinj]
    exact k5

end OracleCount.AlmostSure
