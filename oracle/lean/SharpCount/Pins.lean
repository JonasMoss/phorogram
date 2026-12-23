module

public import SharpCount.Flat

/-! # Pins

Lemma 12 of the note. `flat_prob`: the flatness condition of the pinning lemma at c, for the mesh
points at distance at most Λ cells, has probability at least p > 0. Here p depends on γ only, not on
the mesh and not on Λ. `no_pin`: among N disjoint neighbourhoods at least one is flat, except with
probability (1-p)^N. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Flatness on one side, for the partial sums of a sequence of increments. -/
def Side (δ γ : ℝ) (Λ : ℕ) : Set (ℕ → ℝ) := {g | ∀ d, d ≤ Λ →
  (d*δ ≤ 2 → |psum δ g d| ≤ γ) ∧ (2 ≤ d*δ → |psum δ g d| ≤ (d*δ)^2/32)}

/-- Linear growth for the partial sums. -/
def Lin (δ y : ℝ) (Λ : ℕ) : Set (ℕ → ℝ) := {g | ∀ d, d ≤ Λ → |psum δ g d| ≤ y*(1+d*δ)}

theorem psum_univ (δ : ℝ) (d : ℕ) : Measurable[sig univ] fun g => psum δ g d :=
  psum_sig δ fun _ _ => mem_univ _

theorem lin_measurable (δ y : ℝ) (Λ : ℕ) : MeasurableSet (Lin δ y Λ) :=
  sig_le univ _ (sig_forall (D := (· ≤ Λ)) (A := fun d => {g | |psum δ g d| ≤ y*(1+d*δ)})
    fun d _ => sig_abs_le (psum_univ δ d) _)

theorem sig_imp {S : Set ℕ} {c : Prop} {A : Set (ℕ → ℝ)} (h : MeasurableSet[sig S] A) :
    MeasurableSet[sig S] {g | c → g ∈ A} := by
  by_cases hc : c
  · simpa [hc] using h
  · simp [hc]

theorem side_measurable' (δ γ : ℝ) (Λ : ℕ) : MeasurableSet (Side δ γ Λ) :=
  sig_le univ _ (sig_forall (D := (· ≤ Λ)) (A := fun d => {g |
    (d*δ ≤ 2 → |psum δ g d| ≤ γ) ∧ (2 ≤ d*δ → |psum δ g d| ≤ (d*δ)^2/32)})
    fun d _ => MeasurableSet.inter (sig_imp (sig_abs_le (psum_univ δ d) _))
      (sig_imp (sig_abs_le (psum_univ δ d) _)))

/-- One side of a flat point: near zero for a long time, then a bound by linear growth. -/
theorem side_prob {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) : ∃ p δ₀ : ℝ, 0 < p ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Λ : ℕ, p ≤ gaussLaw.real (Side δ γ Λ) := by
  obtain ⟨C, hC, htail⟩ := growth_tail
  have hf := fourth_nonneg
  set t := γ/2 with ht
  have ht0 : 0 < t := by positivity
  set ι := min 1 (t^4/(680*fourth+1)) with hι
  have hι0 : 0 < ι := lt_min one_pos (by positivity)
  have hι1 : ι ≤ 1 := min_le_left _ _
  have hι2 : 170*fourth*ι^2/t^4 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ι*(680*fourth+1) ≤ t^4 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ι^2 ≤ ι := by nlinarith
    nlinarith
  set y := 2*C+1 with hy
  have hy1 : 1 ≤ y := by linarith
  set L := 64*(y+1) with hL
  set k := ⌈2*L/ι⌉₊ with hk
  refine ⟨(3/8)^k*(1/2), ι, by positivity, hι0, hι1, fun δ hδ hδι Λ => ?_⟩
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (show 1 ≤ ι/δ by rwa [le_div_iff₀ hδ, one_mul])
    (one_lt_two : (1:ℝ) < 2)
  rw [le_div_iff₀ hδ] at hJ1
  rw [div_lt_iff₀ hδ] at hJ2
  have hstay := stay_prob hδ (J := J) ht0 (le_trans (by gcongr) hι2) k
  set D := k*2^J with hD
  have hDL : L ≤ D*δ := by
    have h1 : 2*L/ι ≤ k := Nat.le_ceil _
    rw [div_le_iff₀ hι0] at h1
    have h2 : (D:ℝ)*δ = k*(2^J*δ) := by rw [hD]; push_cast; ring
    rw [h2]
    rw [pow_succ] at hJ2
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hlin : 1/2 ≤ gaussLaw.real (Lin δ y Λ) := by
    have h1 := htail δ hδ (hδι.trans hι1) 0 Λ y (by linarith)
    have h2 : C/y^4 ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      have : y ≤ y^4 := le_self_pow₀ hy1 (by norm_num)
      linarith
    have h3 : (Lin δ y Λ)ᶜ ⊆ {g | ¬ Grow δ (path δ g) Λ 0 y} := by
      intro g hg h
      refine hg fun d hd => ?_
      have := h d hd
      rwa [← psum_eq, Nat.cast_zero, sub_zero,
        abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)] at this
    have h4 := measureReal_mono (μ := gaussLaw) h3
    rw [probReal_compl_eq_one_sub (lin_measurable δ y Λ)] at h4
    linarith
  have hi := sig_indep (Iio_disjoint_Ici (le_refl D)) (stay_sig δ t (2^J) k)
    (shift_sig D (lin_measurable δ y Λ))
  rw [comp_prob (add_right_injective D) (lin_measurable δ y Λ)] at hi
  refine le_trans ?_ (measureReal_mono (μ := gaussLaw) (s₁ := Stay δ t (2^J) k ∩
    {g | (fun l => g (D+l)) ∈ Lin δ y Λ}) fun g hg d hd => ?_)
  · rw [hi]; gcongr
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    have h2t : 2*t = γ := by rw [ht]; ring
    rw [h2t] at h1
    rcases le_total d D with h4 | h4
    · exact ⟨fun _ => h1 d h4, fun h5 => (h1 d h4).trans (by nlinarith)⟩
    · have hu : L ≤ d*δ := hDL.trans (by gcongr)
      refine ⟨fun h5 => by linarith, fun _ => ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h4
      rw [psum_add]
      have h5 : |psum δ (fun l => g (D+l)) r| ≤ y*(1+r*δ) := h3 r (by omega)
      have h6 : (r:ℝ)*δ ≤ ((D+r : ℕ):ℝ)*δ := by gcongr; omega
      set u := ((D+r : ℕ):ℝ)*δ
      have h7 : y*(1+r*δ) ≤ y*(1+u) := by gcongr
      have h8 : L*u ≤ u*u := by gcongr
      linarith [abs_add_le (psum δ g D) (psum δ (fun l => g (D+l)) r),
        mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ u - 1)]

/-! ### Both sides -/

/-- The path is flat around c, up to the distance Λ. -/
def FlatAt (δ γ : ℝ) (Λ c : ℕ) : Set (ℕ → ℝ) :=
  {g | ∀ x, c ≤ x+Λ ∧ x ≤ c+Λ → Flat δ (path δ g) γ c x}

theorem flat_sig (δ γ : ℝ) {S : Set ℕ} {c x : ℕ}
    (h : ∀ l, min c x ≤ l → l < max c x → l ∈ S) :
    MeasurableSet[sig S] {g | Flat δ (path δ g) γ c x} := by
  have hm : ∀ u : ℝ, MeasurableSet[sig S] {g | |path δ g x - path δ g c| ≤ u} := by
    intro u
    rcases le_total c x with h1 | h1
    · exact sig_abs_le (sig_path δ h1 fun l h2 h3 => h l (by omega) (by omega)) u
    · simp only [abs_sub_comm (path δ _ x)]
      exact sig_abs_le (sig_path δ h1 fun l h2 h3 => h l (by omega) (by omega)) u
  exact MeasurableSet.inter (sig_imp (hm _)) (sig_imp (hm _))

theorem flatAt_sig (δ γ : ℝ) (Λ c : ℕ) :
    MeasurableSet[sig (Ico (c-Λ) (c+Λ))] (FlatAt δ γ Λ c) :=
  sig_forall (D := fun x => c ≤ x+Λ ∧ x ≤ c+Λ) (A := fun x => {g | Flat δ (path δ g) γ c x})
    fun x hx => flat_sig δ γ fun l h1 h2 => ⟨by omega, by omega⟩

/-- **Flat points have positive probability** (Lemma 12). -/
theorem flat_prob {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) : ∃ p δ₀ : ℝ, 0 < p ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Λ c : ℕ, Λ ≤ c → p ≤ gaussLaw.real (FlatAt δ γ Λ c) := by
  obtain ⟨p, δ₀, hp, hδ₀, hδ₁, h⟩ := side_prob hγ hγ1
  refine ⟨p*p, δ₀, by positivity, hδ₀, hδ₁, fun δ hδ hδ1 Λ c hc => ?_⟩
  let R : Set (ℕ → ℝ) := {g | ∀ x, c ≤ x ∧ x ≤ c+Λ → Flat δ (path δ g) γ c x}
  let L : Set (ℕ → ℝ) := {g | ∀ x, c ≤ x+Λ ∧ x ≤ c → Flat δ (path δ g) γ c x}
  have hR : MeasurableSet[sig (Ici c)] R :=
    sig_forall (D := fun x => c ≤ x ∧ x ≤ c+Λ) (A := fun x => {g | Flat δ (path δ g) γ c x})
      fun x hx => flat_sig δ γ fun l h1 _ => Set.mem_Ici.2 (by omega)
  have hL : MeasurableSet[sig (Iio c)] L :=
    sig_forall (D := fun x => c ≤ x+Λ ∧ x ≤ c) (A := fun x => {g | Flat δ (path δ g) γ c x})
      fun x hx => flat_sig δ γ fun l _ h1 => Set.mem_Iio.2 (by omega)
  have eR : R = {g | (fun l => g (c+l)) ∈ Side δ γ Λ} := by
    ext g
    have key (x : ℕ) (hx : c ≤ x) : Flat δ (path δ g) γ c x ↔
        ((((x-c : ℕ):ℝ)*δ ≤ 2 → |psum δ (fun l => g (c+l)) (x-c)| ≤ γ) ∧
          (2 ≤ ((x-c : ℕ):ℝ)*δ → |psum δ (fun l => g (c+l)) (x-c)| ≤ (((x-c : ℕ):ℝ)*δ)^2/32)) := by
      rw [Flat, path_right δ g hx, Nat.cast_sub hx, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]
      rfl
    constructor
    · intro h1 d hd
      have := (key (c+d) (by omega)).1 (h1 (c+d) ⟨by omega, by omega⟩)
      rwa [Nat.add_sub_cancel_left] at this
    · intro h1 x hx
      exact (key x hx.1).2 (h1 (x-c) (by omega))
  have eL : L = {g | (fun l => g (refl c l)) ∈ Side δ γ Λ} := by
    ext g
    have key (x : ℕ) (hx : x ≤ c) : Flat δ (path δ g) γ c x ↔
        ((((c-x : ℕ):ℝ)*δ ≤ 2 → |psum δ (fun l => g (refl c l)) (c-x)| ≤ γ) ∧ (2 ≤ ((c-x : ℕ):ℝ)*δ →
          |psum δ (fun l => g (refl c l)) (c-x)| ≤ (((c-x : ℕ):ℝ)*δ)^2/32)) := by
      rw [Flat, abs_sub_comm (path δ g x), path_left δ g hx, Nat.cast_sub hx, abs_sub_comm (x:ℝ),
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]
      rfl
    constructor
    · intro h1 d hd
      have := (key (c-d) (by omega)).1 (h1 (c-d) ⟨by omega, by omega⟩)
      rwa [show c-(c-d) = d by omega] at this
    · intro h1 x hx
      exact (key x hx.2).2 (h1 (c-x) (by omega))
  have h1 := sig_indep (Iio_disjoint_Ici (le_refl c)) hL hR
  have h2 : gaussLaw.real L = gaussLaw.real (Side δ γ Λ) := by
    rw [eL]; exact comp_prob (refl_injective c) (side_measurable' δ γ Λ)
  have h3 : gaussLaw.real R = gaussLaw.real (Side δ γ Λ) := by
    rw [eR]; exact comp_prob (add_right_injective c) (side_measurable' δ γ Λ)
  have h4 := h δ hδ hδ1 Λ
  refine le_trans ?_ (measureReal_mono (μ := gaussLaw) (s₁ := L ∩ R) fun g hg x hx => ?_)
  · rw [h1, h2, h3]; gcongr
  · rcases le_total x c with h5 | h5
    · exact hg.1 x ⟨hx.1, h5⟩
    · exact hg.2 x ⟨h5, hx.2⟩

/-- Candidate k for a pin, in a row of disjoint neighbourhoods that starts at b. -/
def cand (b Λ k : ℕ) : ℕ := b + (2*k+1)*Λ

/-- All N candidates fail with probability at most (1-p)^N. -/
theorem no_pin {δ γ p : ℝ} {Λ : ℕ} (h : ∀ c, Λ ≤ c → p ≤ gaussLaw.real (FlatAt δ γ Λ c))
    (hp : p ≤ 1) (b N : ℕ) :
    gaussLaw.real {g | ∀ k, k < N → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ} ≤ (1-p)^N := by
  have hs (k : ℕ) : MeasurableSet[sig (Ico (b+2*k*Λ) (b+2*(k+1)*Λ))]
      (FlatAt δ γ Λ (cand b Λ k))ᶜ := by
    have h1 : cand b Λ k - Λ = b+2*k*Λ := by
      have : cand b Λ k = b+2*k*Λ+Λ := by unfold cand; ring
      omega
    have h2 : cand b Λ k + Λ = b+2*(k+1)*Λ := by unfold cand; ring
    rw [← h1, ← h2]
    exact MeasurableSet.compl (flatAt_sig δ γ Λ _)
  induction N with
  | zero => simp
  | succ N ih =>
    have e : {g | ∀ k, k < N+1 → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ} =
        {g | ∀ k, k < N → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ} ∩ (FlatAt δ γ Λ (cand b Λ N))ᶜ := by
      ext g
      constructor
      · exact fun h1 => ⟨fun k hk => h1 k (by omega), h1 N (by omega)⟩
      · intro h1 k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
        · exact h1.1 k h2
        · exact h1.2
    have h1 : MeasurableSet[sig (Iio (b+2*N*Λ))]
        {g | ∀ k, k < N → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ} :=
      sig_forall (D := (· < N)) fun k hk => sig_mono (S := Ico (b+2*k*Λ) (b+2*(k+1)*Λ))
        (fun l hl => Set.mem_Iio.2 (hl.2.trans_le (by gcongr; omega))) _ (hs k)
    have h2 := sig_mono (S := Ico (b+2*N*Λ) (b+2*(N+1)*Λ)) (T := Ici (b+2*N*Λ))
      (fun l hl => hl.1) _ (hs N)
    rw [e, sig_indep (Iio_disjoint_Ici le_rfl) h1 h2, pow_succ]
    have h3 : gaussLaw.real (FlatAt δ γ Λ (cand b Λ N))ᶜ ≤ 1-p := by
      rw [probReal_compl_eq_one_sub (sig_le _ _ (flatAt_sig δ γ Λ _))]
      linarith [h (cand b Λ N) (by unfold cand; nlinarith)]
    have : 0 ≤ (1-p)^N := pow_nonneg (by linarith) N
    gcongr

end OracleCount.SharpCount.Mesh
