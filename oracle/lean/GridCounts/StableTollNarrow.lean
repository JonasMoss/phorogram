module
public import GridCounts.StableTollPeakHeight
public import GridCounts.StableTollOrder
import Mathlib.Tactic

/-! # A product bound on every bin of an expensive stretch

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The lower height bound and the whole-prefix upper bound apply to the
same maximizing endpoint and the same signed optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

def tollNarrow (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v C M : ℝ) :=
  ∀ ⦃K i b : ℕ⦄ ⦃D ρ : ℝ⦄, 0 < ρ → tollRun S W x j K i b v C D ρ →
    v ≤ C/64*(↑(b-i)+K) → ∀ ⦃a : ℕ⦄, i ≤ a → (↑(a+1-i):ℝ) ≤ ρ*(↑(b-i)+K) →
      ((↑(b-i):ℝ)+K)*(x (a+1)-x a) < M

theorem Route.toll_narrow {S : Set ℝ} {r v C H M : ℝ} {W : ℝ → ℝ}
    (hx : Route S 0 r x j) (ox : BestPath S (fee W id 0) x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hH : 0 ≤ H) (hm : 512*H ≤ C*M)
    (hg : ∀ ⦃i b : ℕ⦄, tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b →
      ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 (x b) y m → BestPath S (fee W id v) y m →
        ∀ z ∈ Icc 0 (x b), (rampHeight W x j z - rampHeight W y m z)^2 ≤ H) :
    tollNarrow S W x j v C M := by
  intro K i b D ρ hρ h hv a hia hspan
  have hb := h.peak.2.1
  have h₀ : 0 < x b := hx.left ▸ hx.mono (Nat.zero_le _) hb (h.start.trans h.next)
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc (le_refl 0) (hx.site hb).2.2))
  obtain ⟨y,m,hl,hr,oy⟩ := finite_best_path (fee W id v) (hx.left ▸ hx.mem 0 (Nat.zero_le j))
    (hx.mem _ hb) h₀ hf
  have hy := oy.route hl hr
  by_contra! hn
  have hh : 16*√H^2 ≤ C/32*(↑(b-i)+K)*(x (a+1)-x a) := by
    rw [sq_sqrt hH]
    linarith only [hm,mul_le_mul_of_nonneg_left hn hC.le]
  obtain ⟨z,hz,hz'⟩ := h.height hx ox hs hC hρ hia hspan hy oy hv hh
  have hlt : a+1-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
  have hab : a+1 ≤ b := by omega
  have hz₀ : z ∈ Icc 0 (x b) :=
    ⟨(hx.site (show a ≤ j by omega)).2.1.trans hz.1,
      hz.2.trans (hx.mono.monotoneOn (hab.trans hb) hb hab)⟩
  exact hz'.not_ge (Real.abs_le_sqrt (hg h.peak hy oy z hz₀))

theorem stable_toll_narrow (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollNarrow S (linePath p) x j w (A*v) (ε*t) := by
  obtain ⟨n,hn,h⟩ := stable_toll_peak_height hR hA (by positivity : 0 < A*ε/256) hq
  refine ⟨n,hn,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr a ha ha'
  change 0 < u at hu
  obtain ⟨f,hf,hf'⟩ := h k hk hl hr a ha ha'
  refine ⟨f,hf,?_⟩
  intro h' t S v
  obtain ⟨E,hE,he⟩ := hf'
  refine ⟨E,hE,?_⟩
  intro p hp x j hx ox w hw
  have hh : 0 < h' := by unfold h'; positivity
  have hv : 0 < v := by unfold v linePrice; positivity
  refine hx.toll_narrow ox (sampleSites_finite 0 0 (u*k) hu) (mul_pos hA hv)
    (H:=A*ε/256*h'*u) (by positivity) ?_ (he p hp hx ox hw)
  have ht : t*v = 2*h'*u := by
    unfold v linePrice
    rw [mul_left_comm,(jump_units hu (show t = _ from rfl)).2.1]
  exact le_of_eq (by linarith only [congrArg (A*ε*·) ht])

end OracleCount.GridCone
