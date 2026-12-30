module
public import GridCounts.StableBridgeMatch
public import GridCounts.StableFarCriterion
import Mathlib.Tactic

/-! # Two independent pinned bridges characterize (J)

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A positive chance suffices. The lower bound on the prices and cutoff
can depend on the length and tolerance, but is fixed before the mesh.
The failure bound uses outer measure, so no selection is required.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def StableBridge : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∀ a > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧ ((m*k:ℕ):ℝ)*u ≤ R ∧
        (lineLaw.prod lineLaw).real {p | ¬ bridgeMatch (m*k) u a d ε p} ≤ 1-q

theorem StableBridge.noJump (hs : StableBridge) : NoJump := by
  intro v hv
  have hε : 0 < v/5 := by positivity
  obtain ⟨q,hq,hf⟩ := hs _ hε
  obtain ⟨m,⟨R,hR,ha⟩,hm,hp⟩ := (hf.and_eventually ((eventually_gt_atTop (0:ℕ)).and
    (stable_bridge_pair hε (half_pos hq)))).exists
  obtain ⟨a,ha',hc⟩ := hp R hR
  obtain ⟨d,hd,hw⟩ := ha a ha'
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hd)] with h hh
  obtain ⟨hh₁,hhd⟩ := lt_min_iff.mp hh.2
  filter_upwards [hr.eventually hc,hr.eventually hw,self_mem_nhdsWithin] with θ hc hw hθ
  let u := θ^((1:ℝ)/3)
  change 0 < θ at hθ
  have hu : 0 < u := rpow_pos_of_pos hθ _
  have heq : u^3 = θ := by
    unfold u
    rw [← rpow_mul_natCast hθ.le]
    norm_num
  obtain ⟨k,hk,hR,hb⟩ := hw
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm).trans_le hk) hu.le)
  obtain ⟨E,hE,he⟩ := hc h (by rw [abs_of_pos hh.1]; exact hh₁.le) k hk hR
  have hex : ∃ p ∉ E, bridgeMatch (m*k) u a d (v/5) p := by
    by_contra! hn
    have hsub : Set.univ ⊆ E ∪ {p | ¬ bridgeMatch (m*k) u a d (v/5) p} :=
      fun p _ => or_iff_not_imp_left.mpr (hn p)
    have h₁ := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hE hb))
    rw [probReal_univ] at h₁
    linarith only [h₁,hq]
  obtain ⟨p,hpe,hpm⟩ := hex
  have hg := hpm.rate (Nat.mul_pos hm hk') hu hh.1 hhd le_rfl (he p hpe).1 (he p hpe).2
  unfold bridgeRate at hg
  rw [heq,← mul_sub] at hg
  exact hg.trans_eq (by ring)

theorem NoJump.stableBridge (hj : NoJump) : StableBridge := by
  intro v hv
  have hε : 0 < v/5 := by positivity
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [stable_bridge_pair hε (show (0:ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with m hp hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := (m:ℝ)*(2*m)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  obtain ⟨b,hb,hc⟩ := hp R hR
  refine ⟨R,hR,?_⟩
  intro a ha
  let z := min a b
  have hz : 0 < z := lt_min ha hb
  obtain ⟨h,hj,hh⟩ := ((hj _ hε).and (Ioo_mem_nhdsGT (lt_min one_pos hz))).exists
  obtain ⟨hh₁,hhz⟩ := lt_min_iff.mp hh.2
  refine ⟨h,hh.1,?_⟩
  filter_upwards [hc,bridgeCube.eventually hj,Ioo_mem_nhdsGT one_pos] with u hc hj hu
  obtain ⟨k,hk,hl,_,hr⟩ := stable_block_window hm hu.1 hu.2.le
  obtain ⟨E,hE,he⟩ := hc h (by rw [abs_of_pos hh.1]; exact hh₁.le) k hl hr
  refine ⟨k,hl,hr,(measureReal_mono ?_).trans (hE.trans_eq (by norm_num))⟩
  intro p hpm
  by_contra hpe
  have hg : bridgeRate u (-h) - bridgeRate u h ≤ v/5 := by
    unfold bridgeRate
    rw [← mul_sub]
    exact hj
  have hmatch := bridgeMatch_of_rate (Nat.mul_pos hm hk) hu.1 hh.1 hhz.le
    (min_le_right a b) hg (he p hpe).1 (he p hpe).2
  rw [show 5*(v/5) = v by ring] at hmatch
  obtain ⟨x,hx,y,hy,D,hD,hw⟩ := hmatch
  exact hpm ⟨x,⟨hx.1,hx.2.trans (min_le_left _ _)⟩,
    y,⟨hy.1,hy.2.trans (min_le_left _ _)⟩,D,⟨hD.1,hD.2.trans (min_le_left _ _)⟩,hw⟩

theorem noJump_iff_stableBridge : NoJump ↔ StableBridge :=
  ⟨NoJump.stableBridge,StableBridge.noJump⟩

end OracleCount.GridCone
