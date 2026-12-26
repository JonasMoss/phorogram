module

public import PseudoRegular.PhaseSelect
public import PseudoRegular.PhaseDistance
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

def phaseNetSize (B L : ℝ) := 100*B*L*(110*B*L)^4

/-- A mesh-independent sequence of nets with geometrically decreasing
squared distances and actual admissible runs at every level. -/
theorem phase_net {δ L B : ℝ} (hd : 0 < δ) (hl : 1 ≤ L) (hb : 1 ≤ B)
    (hv : binRate ≤ B) (S : ScanRun m j → Prop)
    (hS : ∀ r, S r → r.len δ ≤ 2*L ∧ r.freq δ ≤ B) (k : ℕ) :
    ∃ (T : Finset (ScanRun m j)) (p : ScanRun m j → ScanRun m j),
      (T.card:ℝ) ≤ phaseNetSize B L * (16^4:ℝ)^k ∧ (∀ r ∈ T, S r) ∧
      ∀ r, S r → p r ∈ T ∧ r.distance (p r) δ ≤ 1/(16:ℝ)^k := by
  have hB := zero_lt_one.trans_le hb
  have hL := zero_lt_one.trans_le hl
  let h := 1/(110*B*L*(16:ℝ)^k)
  have hh : 0 < h := by unfold h; positivity
  have h1 : h ≤ 1 := by
    unfold h
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hb) hl)
      (one_le_pow₀ (by norm_num))
  obtain ⟨N,f,hN,hf⟩ := phase_fine hl hh h1 hb hd m j
  obtain ⟨T,p,ht,hs,hp⟩ := phase_select S f
  refine ⟨T,p,?_,hs,?_⟩
  · refine (Nat.cast_le.mpr ht).trans (hN.trans_eq ?_)
    unfold phaseNetSize h
    rw [one_div,inv_pow,div_inv_eq_mul,mul_pow,← pow_mul, Nat.mul_comm k 4,pow_mul]
    ring
  intro r hr
  obtain ⟨hpr,he⟩ := hp r hr
  obtain ⟨hrl,hrf⟩ := hS r hr
  obtain ⟨hpl,hpf⟩ := hS (p r) (hs _ hpr)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf r (p r) hrl hpl hrf hpf he
  refine ⟨hpr,(phase_distance r (p r) hd hl hb hv hh hrl hpl hrf hpf h₁ h₂ h₃ h₄).trans_eq ?_⟩
  unfold h
  field_simp

end OracleCount.PseudoRegular
