module

public import PseudoRegular.ScoreControl
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)
open AlmostSure
variable {b K : ℕ} {d δ A B τ t : ℝ} {Z : (ℕ → ℝ) → ℝ → ℝ}

def GridControl (Z : (ℕ → ℝ) → ℝ → ℝ) (d A δ τ t : ℝ) (b K : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ u, Curve d 5 (K*b) u →
    (∑ k ∈ Finset.range K, √τ * exp (-|(path d g (k*b) - u (k*b))/√τ|)) ≤ A*(K*τ) ∧
    ∃ (G : Finset ℕ) (v : ℕ → ℝ), G ⊆ Finset.range K ∧
      ((Finset.range K \ G).card : ℝ) ≤ 5*(K*τ)/δ^2 ∧
      (∀ k ∈ G, |u (k*b) - v k| ≤ 2*δ*√τ) ∧
      |∑ k ∈ G, (Z (shft (k*b) g) (path d g (k*b) - v k) -
        ∫ g', Z g' (path d g (k*b) - v k) ∂gaussLaw)| ≤ t*(K*τ)

def GridLocal (d A : ℝ) (b m : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ u, Curve d 5 m u → ∀ i : ℕ, 4^i*b*d < 1 →
    locT d (4^i*b) m (fun x => path d g x - u x) ≤ A*(m*d)

theorem gridLocal_sum (hd : 0 < d) (hb : 0 < b) (hlen : (b:ℝ)*d = τ) (hτ1 : τ < 1)
    {g : ℕ → ℝ} {u : ℕ → ℝ} (hl : GridLocal d A b (K*b) g) (hu : Curve d 5 (K*b) u) :
    (∑ k ∈ Finset.range K, √τ * exp (-|(path d g (k*b) - u (k*b))/√τ|)) ≤ 25*A*(K*τ) := by

  have hx := exp_sum_le (m := K*b) (e := fun i => path d g i - u i) hd hb
    (A := A) fun y => by
      simpa only [pow_zero,one_mul,sub_add_eq_sub_sub] using
        hl _ (hu.add y) 0 (by simpa [hlen] using hτ1)
  rw [Nat.mul_div_cancel _ hb,Nat.cast_mul,mul_assoc (K:ℝ),hlen] at hx
  simp only [abs_div,abs_of_nonneg (sqrt_nonneg _),← Finset.mul_sum]
  rw [mul_comm]
  exact (le_div_iff₀ (sqrt_pos.mpr (show 0 < τ from hlen ▸ by positivity))).mp hx

theorem sure_grid (hd : 0 < d) (hb : 0 < b) (hlen : (b:ℝ)*d = τ) (hτ1 : τ < 1)
    (hτδ : τ ≤ δ) (hδ : δ ≤ 1/2) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hi : 5*5*lgt τ^3*τ^(1/6:ℝ)*δ^(-(2/3):ℝ) ≤ 1)
    (ht : PriceLimit.rate 5 A B τ δ ≤ t) (hl : Local d b B Z) :
    Sure fun m g => GridLocal d A b m g → GridControl Z d (25*A) δ τ t b (m/b) g := by
  have hτ : 0 < τ := by rw [← hlen]; positivity
  obtain ⟨I,hI,hI'⟩ := exists_top hτ hτ1
  rw [← hlen, ← mul_assoc] at hI hI'
  have hev (M : ℕ) (hM : 0 < M) : ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussLaw.real E ≤ failP d τ ((M*(4^I*b):ℕ):ℝ) ∧ ∀ g, g ∉ E →
      GridLocal d A b (M*(4^I*b)) g → GridControl Z d (25*A) δ τ t b ((M*(4^I*b))/b) g := by

    obtain ⟨G,v,hG,hX⟩ := lemB (Λ := 5) (by norm_num) d δ b I M hd hb hM
      hI hI' (by rwa [hlen]) hδ (by rwa [hlen])
    obtain ⟨E,hm,hp,he⟩ := hX A B Z hA hB hl
    rw [hlen] at hp he
    simp only [hlen] at hG
    rw [← mul_assoc M,Nat.mul_div_cancel _ hb]
    refine ⟨E,hm,hp,fun g hg hT u hu => ⟨gridLocal_sum hd hb hlen hτ1 hT hu,?_⟩⟩
    obtain ⟨h1,h2,h3⟩ := hG (path d g) u hu
    have h4 := he g hg (fun u hu i h => hT _ hu i (lt_of_le_of_lt (by
      gcongr; norm_num) hI')) u hu
    have heq : ((M*4^I*b:ℕ):ℝ)*d = ((M*4^I:ℕ):ℝ)*τ := by rw [Nat.cast_mul,mul_assoc,hlen]
    rw [heq] at h2 h4
    refine ⟨_,_,h1,h2,fun k hk => h3 k hk _ le_rfl (by gcongr; omega),?_⟩
    exact h4.trans (by gcongr)
  choose! E hE using hev
  exact sure_of (k := 4^I*b) (by positivity) (B := E)
    (failP_tendsto hd hτ hτ1.le (k := 4^I*b) (by positivity)) hE


/-- A single bound for all block scores. The observation mesh can depend
on the statistic and on the chosen physical block length. -/
theorem grid_uniform :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B δ t : ℝ, 1 ≤ B → 0 < δ → δ ≤ 1/2 → 0 < t →
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (b : ℕ) (d : ℝ) (Z : (ℕ → ℝ) → ℝ → ℝ),
        0 < b → 0 < d → b*d = τ → Local d b B Z →
        Sure fun m g => GridControl Z d A δ τ t b (m/b) g := by
  obtain ⟨τ₀,A₀,_,hτ₀,_,_,hC,_⟩ := lemC (Λ := 5) (by norm_num) (lemB (by norm_num))
  let A := max 1 A₀
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨25*A,by linarith,fun B δ t hb hd hd' ht => ?_⟩
  obtain ⟨σ,hσ,hsm⟩ := small_price (Λ := 5) (N := 1) (R := 1) (A₀ := A) (B := B) (c := 1)
    one_pos one_pos hd hτ₀ ht one_pos
  filter_upwards [Ioc_mem_nhdsGT hσ] with τ hτ b d Z hb' hd'' hl hz
  have hs := hsm τ hτ.1 hτ.2
  simp only [Nat.cast_one,one_mul] at hs
  obtain ⟨hτ1,hτδ,hτ₁,hiii,hr,-⟩ := hs
  have h1 := sure_grid hd'' hb' hl hτ1 hτδ hd' ha hb hiii hr hz
  have h2 := hC d b hd'' hb' (hl.le.trans hτ₁)
  exact (h1.and h2).mono (Eventually.of_forall fun m g hg =>
    hg.1 fun u hu i hi => (hg.2 _ hu i hi).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end OracleCount.PseudoRegular
