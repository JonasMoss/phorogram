module
public import GridCounts.StableTollRunShort
public import GridCounts.JumpMono
import Mathlib.Tactic

/-! # A jump forces many expensive stretches below any fixed fraction of t

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Select a larger price from a bounded list before sampling. Monotonicity
retains the rate gap. The horizon is still at least of inverse price order.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def tollMiddle (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ)
    (v C D ρ M Z : ℝ) :=
  ∃ I : Finset ℕ, M < (I.card:ℝ) ∧ ∀ i ∈ I, ∃ b,
    tollRun S W x j K i b v C D ρ ∧ (↑(b-i):ℝ)+K < Z

theorem stable_toll_middle_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ ρ > (0:ℝ), ∃ A₀ > (0:ℝ), ∀ A ≥ A₀,
      ∃ a > (0:ℝ), ∃ D > (0:ℝ), ∀ η > (0:ℝ), ∃ N : ℕ, ∃ d > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → 2*(((m*k:ℕ):ℝ)*u) ≤ R →
        ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ d →
        16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h₀)-latticePsi (u^3) h₀) →
        ∃ h : ℝ, h₀ ≤ h ∧ h ≤ 2^N*h₀ ∧
        let t := (1/u)^((1:ℝ)/5)
        let n := m*k
        let L := (n:ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        let K := ⌈a/h⌉₊
        a ≤ (K:ℝ)*h ∧ (K:ℝ)*h ≤ 2*a ∧ 64 ≤ A*(K:ℝ) ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(n+n:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            tollMiddle S (linePath p) x j K w (A*v) (D/t^2) ρ (ε*L*t/(80*A)) (η*t) := by
  have hq' := half_pos hq
  filter_upwards [stable_toll_run_rate hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨ρ,hρ,A₀,hA₀,hf⟩ := hm R hR
  refine ⟨ρ,hρ,A₀,hA₀,?_⟩
  intro A hA'
  have hA := hA₀.trans_le hA'
  obtain ⟨a,ha,D,hD,hf⟩ := hf A hA'
  refine ⟨a,ha,D,hD,?_⟩
  intro η hη
  obtain ⟨N,_,hg⟩ := stable_toll_run_short hR hA hρ hη hq'
  let d := min a (min (A*a/64) (1/8)) / 2^N
  refine ⟨N,d,by unfold d; positivity,?_⟩
  have hc : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from
        tendsto_id).pow 3).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _
  filter_upwards [hf,hg,hc.eventually latticePsi_regular,self_mem_nhdsWithin]
    with u hf hg hmono hu k hl hr h₀ hh₀ hh' hd
  let n := m*k
  let L := (n:ℝ)*u
  change 0 < u at hu
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  have hn : 0 < n := Nat.mul_pos hm' hk
  have hL : 1 ≤ L := by
    have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
    unfold L n
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hl)
  have he : ((n+n:ℕ):ℝ)*u = 2*L := by rw [Nat.cast_add,add_mul,two_mul]
  have hn' := Nat.add_pos_left hn n
  have hl' : 1 ≤ ((n+n:ℕ):ℝ)*u := by rw [he]; linarith
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [he]; exact hr
  let H := 2^N*h₀
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨h₁,h₂,h₃⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp
    ((le_div_iff₀' (by positivity : (0:ℝ) < 2^N)).mp hh')
  obtain ⟨f,hf',he'⟩ := hg (n+n) hn' hl' hr' H hH h₃
  let h := H/2^f
  have hlh : h₀ ≤ h := by
    apply (le_div_iff₀' (by positivity : (0:ℝ) < 2^f)).mpr
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hf'.le) hh₀.le
  have hrh : h ≤ H := div_le_self hH.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hh := hh₀.trans_le hlh
  have hsmall : h ≤ 1/8 := hrh.trans h₃
  have hgap : 16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) := by
    refine hd.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (by positivity))
    · exact hmono.1 (by constructor <;> linarith only [hh,hsmall])
        (by constructor <;> linarith only [hh₀,hlh,hsmall]) (neg_le_neg hlh)
    · exact hmono.1 (by constructor <;> linarith only [hh₀,hlh,hsmall])
        (by constructor <;> linarith only [hh,hsmall]) hlh
  obtain ⟨hlo,hhi,E,hE,h₄⟩ := hf k hl hr h hh
    (le_min (hrh.trans h₁) (by linarith only [hsmall])) hgap
  obtain ⟨F,hF,h₅⟩ := he'
  refine ⟨h,hlh,hrh,?_⟩
  intro t n' L' S v K
  refine ⟨hlo,hhi,?_,E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  · apply le_of_mul_le_mul_right _ hh
    have hh'' : h ≤ A*a/64 := hrh.trans h₂
    change a ≤ (K:ℝ)*h at hlo
    linarith only [hh'',mul_le_mul_of_nonneg_left hlo hA.le]
  intro p hp x j hx ox
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  obtain ⟨w,hw,I,hI,hi⟩ := h₄ p hpE hx ox
  refine ⟨w,hw,I,hI,?_⟩
  intro i hi'
  obtain ⟨b,hb⟩ := hi i hi'
  exact ⟨b,hb,h₅ p hpF hx ox hw hb⟩

end OracleCount.GridCone
