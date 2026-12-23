module

public import PhiFinite.TwinRare
public import PhiFinite.ClusterSign
import Mathlib.Tactic

/-! # A path on one side of a line from the start on

The walk for (5.6) of `oracle/notes/phi-law-finite.md`. `StartEv` says that after the first 4m steps
the path is below a line through one of its points among these steps, at J points with distance m.
Its probability is at most K/√J (`start_prob`). `start_det` and `finish_det` find this event at a
long bin that begins near 0 or ends near M: by `one_side` the path keeps a distance from the chord,
and small steps do not cross the gap. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-- From 4m on the path is below a line through one of its first points. -/
def StartEv (m J : ℕ) (a : ℝ) : Set (ℕ → ℝ) :=
  {g | ∃ p ≤ 4*m, ∀ x ∈ Finset.Icc 1 J, psum g (4*m+m*x) - psum g p ≤ a*((4*m+m*x : ℕ):ℝ)}

theorem StartEv_meas (m J : ℕ) (a : ℝ) : MeasurableSet (StartEv m J a) := by
  have e : StartEv m J a = ⋃ p, ⋃ _ : p ≤ 4*m, ⋂ x ∈ Finset.Icc 1 J,
      {g | psum g (4*m+m*x) - psum g p ≤ a*((4*m+m*x : ℕ):ℝ)} := by
    ext g; simp only [StartEv, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    Finset.measurableSet_biInter _ fun x _ =>
      measurableSet_le ((MeshExcess.psum_measurable _).sub (MeshExcess.psum_measurable p))
        measurable_const

/-- **The probability.** -/
theorem start_prob : ∃ K : ℝ, 0 < K ∧ ∀ (m J : ℕ) (a : ℝ), 0 < m → 1 ≤ J → 0 ≤ a →
    a*√m*√J ≤ 1 → gaussLaw.real (StartEv m J a) ≤ K/√J := by
  obtain ⟨C, hC, hsum⟩ := cell_sum
  obtain ⟨K, hK, hside⟩ := stay_side
  refine ⟨C*(2*K), by positivity, fun m J a hm hJ ha hμ => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
  have hrm : √(m:ℝ)*√m = m := Real.mul_self_sqrt hm'.le
  set μ := a*√m with hμd
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 :=
    (le_mul_of_one_le_right hμ0 (Real.one_le_sqrt.mpr (by exact_mod_cast hJ))).trans hμ
  have ham : a*m = μ*√m := by rw [hμd]; linear_combination (-a)*hrm
  let u := m*J
  have h1 : gaussLaw.real {g | (fun l => g (u+l)) ∈ StartEv m J a} =
      gaussLaw.real (StartEv m J a) := comp_prob (add_right_injective u) (StartEv_meas m J a)
  have hs (g : ℕ → ℝ) (k : ℕ) : psum (fun l => g (u+l)) k = psum g (u+k) - psum g u := by
    have h := drift_add 0 g u k
    simp only [drift, zero_mul, zero_add] at h
    linarith
  rw [← h1]
  refine (hsum m u J 1 (-1) 0 1 (2*K/√J) (fun _ => univ) (fun r => Up μ (r+5) J) _ hm le_rfl
    (.inl rfl) (.inr rfl) le_rfl zero_le_one (by positivity) (fun _ => MeasurableSet.univ)
    (fun r => Up_sig μ _ fun _ hl => hl) (fun g _ => cellOsc_nonneg m u g) ?_ ?_ ?_).trans_eq ?_
  · rintro r g ⟨p, hp, hg⟩ - h2
    refine ⟨mem_univ _, mem_Up.mpr fun x h3 h4 => ?_⟩
    have h5 := hg x (Finset.mem_Icc.mpr ⟨h3, h4⟩)
    rw [hs, hs] at h5
    have h6 := (abs_le.mp (cellOsc_le (g := g) (m := m) (u := u) (l := u+p) (l' := u+4*m)
      (by omega) (by omega) (by omega) le_rfl hm)).2
    have h7 : rightW m u g x ≤ cellOsc m u g + 4*μ + μ*x := by
      rw [rightW, div_le_iff₀ hr, show u+4*m+m*x = u+(4*m+m*x) by omega]
      have e : a*((4*m+m*x : ℕ):ℝ) = (4*μ+μ*x)*√m := by
        push_cast; linear_combination (4+(x:ℝ))*ham
      rw [e] at h5
      linarith
    rw [drift_right]
    linarith
  · intro r _ _ _
    refine measureReal_le_one.trans ?_
    linarith [r.cast_nonneg (α := ℝ)]
  · intro r _ _ _
    refine (hside J μ (r+5) hJ (by rwa [abs_of_nonneg hμ0]) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg hK.le (r.cast_nonneg (α := ℝ))]
  · ring

/-- An event for a permuted path. -/
theorem perm_event_le {σ : ℕ → ℕ} (hσ : Function.Injective σ) (E : Set (ℕ → ℝ)) :
    gaussLaw {g | (fun l => g (σ l)) ∈ E} ≤ gaussLaw E := by
  have h1 : MeasurableSet (toMeasurable gaussLaw E) := measurableSet_toMeasurable _ _
  have h2 := comp_prob hσ h1
  have h3 : {g : ℕ → ℝ | (fun l => g (σ l)) ∈ E} ⊆
      {g | (fun l => g (σ l)) ∈ toMeasurable gaussLaw E} :=
    fun g hg => subset_toMeasurable gaussLaw E hg
  refine (measure_mono h3).trans_eq ?_
  rw [← measure_toMeasurable E, ← ofReal_measureReal, h2, ofReal_measureReal]

/-! ### The path at a long bin -/

/-- Two small steps against the chord. -/
theorem two_steps {δ τ Y s : ℝ} (hδ : 0 < δ) {g : ℕ → ℝ} {z : ℕ} (hs : |s| ≤ Y*√δ)
    (h1 : √δ*|g z| ≤ τ) (h2 : √δ*|g (z+1)| ≤ τ) :
    |√δ*(g z + g (z+1) - 2*s)| ≤ 2*τ + 2*(Y*δ) := by
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have k3 : √δ*|s| ≤ Y*δ := by
    calc _ ≤ √δ*(Y*√δ) := by gcongr
      _ = Y*(√δ*√δ) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hδ.le]
  rw [← abs_of_pos hs0, ← abs_mul] at h1 h2 k3
  have e : √δ*(g z + g (z+1) - 2*s) = √δ*g z + √δ*g (z+1) - 2*(√δ*s) := by ring
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp k3
  rw [e, abs_le]
  constructor <;> linarith

/-- The sizes. m is the length of a cell, J the number of cells. -/
structure EndSize (δ e ρ Y τ : ℝ) (m J : ℕ) : Prop where
  hδ : 0 < δ
  he : 0 < e
  he1 : e ≤ 1
  hρ : 0 < ρ
  hm : 0 < m
  even : Even m
  fit : δ*((m*(J+4) : ℕ):ℝ) ≤ ρ/2
  one : 32*√(e*δ) ≤ ρ*(δ*m)
  small : 2*τ + 2*(Y*δ) < 2*(ρ*(δ*m)/6)

variable {δ e ρ Y τ : ℝ} {m J M : ℕ} {b g : ℕ → ℝ}

/-- A long bin that begins among the first m points. -/
theorem start_det (F : EndSize δ e ρ Y τ m J) (hb : Site b) {p j : ℕ}
    (h : Next (pts (finCost δ e b g) M) p j) (hp : p ≤ m) (hL : ρ ≤ δ*((j:ℝ)-p))
    (hs : |MeshExcess.slope g p j| ≤ Y*√δ) (hg : ∀ l < m*(J+4), √δ*|g l| ≤ τ) :
    g ∈ StartEv m J (Y*√δ) ∨ (fun l => -g l) ∈ StartEv m J (Y*√δ) := by
  have hδ := F.hδ
  have hρ := F.hρ
  have hη : 0 < √δ := Real.sqrt_pos.2 hδ
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hfit : 2*((m*(J+4) : ℕ):ℝ) ≤ (j:ℝ)-p := by
    refine le_of_mul_le_mul_left ?_ hδ
    linarith [F.fit]
  have hZ : p + 2*(m*(J+4)) ≤ j := by
    have : ((p + 2*(m*(J+4)) : ℕ):ℝ) ≤ j := by push_cast at hfit ⊢; linarith
    exact_mod_cast this
  have hm1 := F.hm
  have key := one_sign (f := dR δ g p j) (z₀ := 2*m) (Z := m*(J+4)) (a := ρ*(δ*m)/6)
    (by positivity) (fun z h1 h2 h3 => ?_) fun z h1 h2 => ?_
  · have hx (x : ℕ) (hx : x ∈ Finset.Icc 1 J) : Even (4*m+m*x) ∧ 2*m ≤ 4*m+m*x ∧
        4*m+m*x ≤ m*(J+4) ∧ p ≤ 4*m+m*x := by
      have h1 : m*x ≤ m*J := Nat.mul_le_mul_left m (Finset.mem_Icc.mp hx).2
      refine ⟨(F.even.mul_left _).add (F.even.mul_right _), by omega, ?_, by omega⟩
      rw [mul_add]; omega
    have hsl := abs_le.mp hs
    refine key.symm.imp (fun h1 => ⟨p, by omega, fun x hx' => ?_⟩)
      fun h1 => ⟨p, by omega, fun x hx' => ?_⟩
    all_goals
      obtain ⟨a1, a2, a3, a4⟩ := hx x hx'
      have h2 := h1 _ a1 a2 a3
      have a5 : (p:ℝ) ≤ ((4*m+m*x : ℕ):ℝ) := Nat.cast_le.2 a4
      have a6 : 0 ≤ Y*√δ := (abs_nonneg _).trans hs
      have a7 : (0:ℝ) ≤ Y*√δ*p := by positivity
      rw [dR] at h2
    · have h3 := neg_of_mul_neg_right h2 hη.le
      have h4 := mul_le_mul_of_nonneg_left hsl.2 (sub_nonneg.2 a5)
      linarith
    · have h3 := pos_of_mul_pos_right h2 hη.le
      have h4 := mul_le_mul_of_nonneg_left hsl.1 (sub_nonneg.2 a5)
      have e (k : ℕ) : psum (fun l => -g l) k = -psum g k := by simp [psum]
      rw [e, e]
      linarith
  · have r1 : (m:ℝ) ≤ (z:ℝ) - p := by
      have : ((p + m : ℕ):ℝ) ≤ z := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have r2 : (z:ℝ) - p ≤ (j:ℝ) - z := by
      have : ((z + z : ℕ):ℝ) ≤ ((j + p : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have hu : δ*m ≤ δ*((z:ℝ)-p) := by gcongr
    have h4 := one_side hδ F.he F.he1 hρ hb g (next_prev h) (by omega) (by omega) h1 hL
      (u := δ*((z:ℝ)-p)) (by rw [min_eq_left r2]) (F.one.trans (by gcongr))
    rw [dR, abs_mul, abs_of_pos hη]
    refine le_trans ?_ h4
    gcongr
  · have e : dR δ g p j (z+2) - dR δ g p j z =
        √δ*(g z + g (z+1) - 2*MeshExcess.slope g p j) := by
      unfold dR
      rw [show z+2 = z+1+1 from rfl, psum_succ, psum_succ]; push_cast; ring
    rw [e]
    exact (two_steps hδ hs (hg z (by omega)) (hg (z+1) (by omega))).trans_lt F.small

/-- A long bin that ends among the last m points before the even point N. The path is seen
backwards from N. -/
theorem finish_det (F : EndSize δ e ρ Y τ m J) (hb : Site b) {i p N : ℕ}
    (h : Next (pts (finCost δ e b g) M) i p) (hN : Even N) (hpN : p ≤ N) (hp : N ≤ p + m)
    (hL : ρ ≤ δ*((p:ℝ)-i)) (hs : |MeshExcess.slope g i p| ≤ Y*√δ)
    (hg : ∀ l, N ≤ l + m*(J+4) → l < N → √δ*|g l| ≤ τ) :
    (fun l => g (SharpCount.Mesh.refl N l)) ∈ StartEv m J (Y*√δ) ∨
      (fun l => -g (SharpCount.Mesh.refl N l)) ∈ StartEv m J (Y*√δ) := by
  have hδ := F.hδ
  have hρ := F.hρ
  have hη : 0 < √δ := Real.sqrt_pos.2 hδ
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hfit : 2*((m*(J+4) : ℕ):ℝ) ≤ (p:ℝ)-i := by
    refine le_of_mul_le_mul_left ?_ hδ
    linarith [F.fit]
  have hZ : i + 2*(m*(J+4)) ≤ p := by
    have : ((i + 2*(m*(J+4)) : ℕ):ℝ) ≤ p := by push_cast at hfit ⊢; linarith
    exact_mod_cast this
  have hm1 := F.hm
  have hm4 : 4*m ≤ m*(J+4) := by rw [mul_add]; omega
  have hback (k : ℕ) (hk : k ≤ N) :
      psum (fun l => g (SharpCount.Mesh.refl N l)) k = psum g N - psum g (N-k) := by
    have h1 := drift_back 0 g hk
    simp only [drift, zero_mul, zero_add] at h1
    exact h1.symm
  have key := one_sign (f := dL δ g i p) (z₀ := N - m*(J+4)) (Z := N - 2*m) (a := ρ*(δ*m)/6)
    (by positivity) (fun z h1 h2 h3 => ?_) fun z h1 h2 => ?_
  · have hx (x : ℕ) (hx : x ∈ Finset.Icc 1 J) : 4*m+m*x ≤ N ∧ Even (N-(4*m+m*x)) ∧
        N-m*(J+4) ≤ N-(4*m+m*x) ∧ N-(4*m+m*x) ≤ N-2*m ∧ N-(4*m+m*x) ≤ p ∧
        p ≤ N-(4*m+m*x) + (4*m+m*x) := by
      have h1 : m*x ≤ m*J := Nat.mul_le_mul_left m (Finset.mem_Icc.mp hx).2
      have h2 : m*(J+4) = m*J+m*4 := mul_add m J 4
      exact ⟨by omega, hN.tsub ((F.even.mul_left _).add (F.even.mul_right _)), by omega,
        by omega, by omega, by omega⟩
    have hsl := abs_le.mp hs
    refine key.imp (fun h1 => ⟨N-p, by omega, fun x hx' => ?_⟩)
      fun h1 => ⟨N-p, by omega, fun x hx' => ?_⟩
    all_goals
      obtain ⟨a0, a1, a2, a3, a4, a4'⟩ := hx x hx'
      have h2 := h1 _ a1 a2 a3
      have a5 : ((N-(4*m+m*x) : ℕ):ℝ) ≤ p := Nat.cast_le.2 a4
      have a5' : (p:ℝ) - ((N-(4*m+m*x) : ℕ):ℝ) ≤ ((4*m+m*x : ℕ):ℝ) := by
        have : (p:ℝ) ≤ ((N-(4*m+m*x) + (4*m+m*x) : ℕ):ℝ) := Nat.cast_le.2 a4'
        rw [Nat.cast_add] at this; linarith
      have a6 : 0 ≤ Y*√δ := (abs_nonneg _).trans hs
      have a7 := mul_le_mul_of_nonneg_left a5' a6
      rw [dL] at h2
    · have h3 := pos_of_mul_pos_right h2 hη.le
      have h4 := mul_le_mul_of_nonneg_left hsl.2 (sub_nonneg.2 a5)
      rw [hback _ a0, hback _ (Nat.sub_le _ _), Nat.sub_sub_self hpN]
      linarith
    · have h3 := neg_of_mul_neg_right h2 hη.le
      have h4 := mul_le_mul_of_nonneg_left hsl.1 (sub_nonneg.2 a5)
      have e (k : ℕ) : psum (fun l => -g (SharpCount.Mesh.refl N l)) k =
          -psum (fun l => g (SharpCount.Mesh.refl N l)) k := by simp [psum]
      rw [e, e, hback _ a0, hback _ (Nat.sub_le _ _), Nat.sub_sub_self hpN]
      linarith
  · have r1 : (m:ℝ) ≤ (p:ℝ) - z := by
      have : ((z + m : ℕ):ℝ) ≤ p := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have r2 : (p:ℝ) - z ≤ (z:ℝ) - i := by
      have : ((p + i : ℕ):ℝ) ≤ ((z + z : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have hu : δ*m ≤ δ*((p:ℝ)-z) := by gcongr
    have h4 := one_side hδ F.he F.he1 hρ hb g (next_prev h) (by omega : i < z) (by omega) h1 hL
      (u := δ*((p:ℝ)-z)) (by rw [min_eq_right r2]) (F.one.trans (by gcongr))
    have e1 : dL δ g i p z = √δ*(psum g z - psum g i - ((z:ℝ)-i)*MeshExcess.slope g i p) := by
      have hL := len_pos h.2.2.1
      have : psum g p - psum g i = ((p:ℝ)-i)*MeshExcess.slope g i p := by
        rw [MeshExcess.slope]; field_simp
      unfold dL; linear_combination -√δ*this
    rw [e1, abs_mul, abs_of_pos hη]
    refine le_trans ?_ h4
    gcongr
  · have e : dL δ g i p (z+2) - dL δ g i p z =
        √δ*(g z + g (z+1) - 2*MeshExcess.slope g i p) := by
      unfold dL
      rw [show z+2 = z+1+1 from rfl, psum_succ, psum_succ]; push_cast; ring
    rw [e]
    exact (two_steps hδ hs (hg z (by omega) (by omega))
      (hg (z+1) (by omega) (by omega))).trans_lt F.small

end OracleCount.PhiFinite
