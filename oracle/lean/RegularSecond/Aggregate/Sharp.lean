module

public import RegularSecond.Aggregate.Curvature

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

def marginLoss (f f' : ℝ → ℝ) (η : ℝ) (d : Draw) (m k : ℕ) :=
  lossAt f m d.X - lossAt f k d.X - η * (gap f' d.n m + gap f' d.n k)

/-- A lower bound r on the mass allows arbitrary zero-weight screened terms. -/
def Sharp (f f' : ℝ → ℝ) (η : ℝ) (Q : Term) (r : Draw → ℝ) : Prop :=
  ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
    let d := Draw.mk n X
    ∃ a : ℝ, 0 ≤ a ∧ r d ≤ a ∧ ∀ m k : ℕ, m ∈ menu n → k ∈ menu n →
      a * marginLoss f f' η d m k ≤ (Q d m - Q d k) + (W d + a)*Y d

variable {η : ℝ}

theorem Sharp.add {P Q : Term} {r s : Draw → ℝ}
    (hp : Sharp f f' η P r) (hq : Sharp f f' η Q s) :
    Sharp f f' η (fun d m => P d m + Q d m) (fun d => r d + s d) := by
  obtain ⟨Y, hy, h1⟩ := hp
  obtain ⟨Z, hz, h2⟩ := hq
  refine ⟨_, hy.add hz, ?_⟩
  filter_upwards [h1,h2] with n h1 h2
  filter_upwards [h1,h2] with X h1 h2
  obtain ⟨a, ha, hla, hA⟩ := h1
  obtain ⟨b, hb, hlb, hB⟩ := h2
  refine ⟨a+b, add_nonneg ha hb, add_le_add hla hlb, fun m k hm hk => ?_⟩
  linarith only [hA m k hm hk, hB m k hm hk, mul_nonneg ha (hz.1 ⟨n,X⟩),
    mul_nonneg hb (hy.1 ⟨n,X⟩)]

theorem sharp_sum {ι : Type} (s : Finset ι) (Q : ι → Term) (r : ι → Draw → ℝ)
    (h : ∀ i ∈ s, Sharp f f' η (Q i) (r i)) :
    Sharp f f' η (fun d m => ∑ i ∈ s, Q i d m) (fun d => ∑ i ∈ s, r i d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, Remainder.zero, .of_forall fun n => .of_forall fun X => ⟨0, le_rfl, by simp, ?_⟩⟩
    intros; simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


theorem tracks_of_sharp (hf : UnitDensity f f')
    (h : ∀ η, 0 < η → Sharp f f' η (fun d m => empiricalUnit d.n m d.X) W) :
    Tracks f f' := by
  intro η he
  obtain ⟨Y,hy,hl⟩ := h η he
  refine ⟨_,hy.scale (by norm_num : (0:ℝ) ≤ 2),?_⟩
  filter_upwards [hl, ceil_facts hf.nonuniform, near_menu hf.nonuniform] with n hn hc hm
  filter_upwards [hn] with X hX m hw
  obtain ⟨a,_,ha,hb⟩ := hX
  have hk := hm _ hc.1
  have h1 := hb m _ hw.1 hk
  have h2 := hw.2 _ hk
  have h3 := mul_le_mul_of_nonneg_right ha (hy.1 ⟨n,X⟩)
  apply le_of_mul_le_mul_left _ ((wpos _).trans_le ha)
  dsimp only [marginLoss] at h1
  linarith only [h1,h2,h3]

end OracleCount.RegularSecond.Aggregate
