module
public import GridCounts.StableVisitOrderedWindow
public import GridCounts.StableBridgeUniform
import Mathlib.Tactic

/-! # Reading the normalized rate difference on separated blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Subtract the two estimates with the same zero-price reference. The
reference count cancels. The signed prices can require different
shifts or scales, even with the same prescribed subdivisions.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitReadout (u B A c d η Z : ℝ) (N : ℕ) (F : ℕ → ℕ) (M r i : ℕ)
    (p : Path × Path) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  let t := (1/u)^((1:ℝ)/5)
  let n := visitStage N F i
  visitOrderedSum (B/t^2) n (F i) r (d*√((↑(n*F i):ℝ)*B)) A c η
    (linePath p) (Z/t^4) M x j y m

theorem stable_visit_jump {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R →
    ∃ B > (0:ℝ), ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ d > (0:ℝ),
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ H > (0:ℝ),
      ∀ η : ℝ, 0 < η → ∀ D : ℕ, H < D*η →
      ∀ N : ℕ, N₀ ≤ N → ∀ F : ℕ → ℕ, (∀ i, 0 < F i) →
      ∀ M : ℕ, 0 < M → ∀ Z : ℝ, 0 < Z →
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∀ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        let n := m*k
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let G := (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y z : ℕ → ℝ⦄ ⦃j l v : ℕ⦄,
            BridgeOpt n u 0 p x j → BridgeOpt n u (-h) p y l → BridgeOpt n u h p z v →
            ∃ r < N, ∃ i < D, ∃ s < N, ∃ o < D,
              |G*L*t - (visitReadout u B A c d η Z N F M r i p x j y l -
                visitReadout u B A c d η Z N F M s o p x j z v)| ≤ ε*L*t := by
  have he : 0 < ε/4 := by positivity
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_bridge_uniform he hq',eventually_gt_atTop (0:ℕ)] with m hu hm R hR
  obtain ⟨B,hB,A,hA,c,hc,d,hd,N₀,hN₀,H,hH,hord⟩ := stable_visit_ordered hR he hq'
  refine ⟨B,hB,A,hA,c,hc,d,hd,N₀,hN₀,H,hH,?_⟩
  intro η hη D hD N hN F hF M hM Z hZ
  obtain ⟨a,ha,ho⟩ := hord η hη D hD N hN F hF M hM Z hZ
  refine ⟨min a (1/2),lt_min ha (by norm_num),?_⟩
  filter_upwards [hu,ho,self_mem_nhdsWithin] with u hu ho hu' k hk hr h hh hh' n L t G
  change 0 < u at hu'
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hk' := Nat.cast_pos.mp (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hk) hu'.le)
  have hL : 1 ≤ L := by
    unfold L n
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hk)
  have ha' : |h| ≤ a := (abs_of_pos hh).le.trans (le_min_iff.mp hh').1
  have hh₁ : |h| < 1 := (abs_of_pos hh).le.trans_lt ((le_min_iff.mp hh').2.trans_lt (by norm_num))
  obtain ⟨E,hE,he'⟩ := hu k hk
  obtain ⟨U,hU,h₁⟩ := ho n (Nat.mul_pos hm hk') hL hr (-h) (by rwa [abs_neg])
  obtain ⟨V,hV,h₂⟩ := ho n (Nat.mul_pos hm hk') hL hr h ha'
  refine ⟨E ∪ (U ∪ V),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hU hV))).trans_eq (by ring)),?_⟩
  intro p hp x y z j l v hx hy hz
  obtain ⟨r,hr,i,hi,h₃⟩ := h₁ p (fun h => hp (.inr (.inl h))) hx hy
  obtain ⟨s,hs,o,ho,h₄⟩ := h₂ p (fun h => hp (.inr (.inr h))) hx hz
  refine ⟨r,hr,i,hi,s,hs,o,ho,?_⟩
  have h₅ := he' p (fun h => hp (.inl h)) hy (by rwa [abs_neg])
  have h₆ := he' p (fun h => hp (.inl h)) hz hh₁
  change |(l:ℝ)-j-visitReadout u B A c d η Z N F M r i p x j y l| ≤ ε/4*t at h₃
  change |(v:ℝ)-j-visitReadout u B A c d η Z N F M s o p x j z v| ≤ ε/4*t at h₄
  rw [show G = bridgeRate u (-h)-bridgeRate u h by unfold G bridgeRate; ring]
  have hle := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hL) ht.le
  rw [abs_le]
  constructor <;> linarith only [hle,abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅,abs_le.mp h₆]

end OracleCount.GridCone
