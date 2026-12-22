module

public import Count.Guards
public import Count.ReturnTube
public import Count.CoreTube

/-! Five adjacent intervals give a buffered crossing block. Its success
probability is uniform in the lengths of the two truncated guards. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {T A L p d γ η β R : ℝ}

def ZoneSuccess (n : ℕ) (T a b q : ℝ) (P : Batch → Prop) : Prop :=
  ∃ E : Set Batch, MeasurableSet[regionField (zone T a b)] E ∧
    q ≤ (batchLaw n).real E ∧ ∀ w ∈ E, P w

theorem ZoneSuccess.append {a b c q r : ℝ} {P Q : Batch → Prop}
    (h : ZoneSuccess n T a b q P) (g : ZoneSuccess n T b c r Q)
    (ht : 0 < T) (hab : a ≤ b) (hbc : b ≤ c) (hq : 0 ≤ q) :
    ZoneSuccess n T a c (q*r) (fun w => P w ∧ Q w) := by
  obtain ⟨E,he,hm,hE⟩ := h
  obtain ⟨F,hf,hn,hF⟩ := g
  have h₁ : zone T a b ⊆ zone T a c :=
    Ioc_subset_Ioc le_rfl (div_le_div_of_nonneg_right hbc ht.le)
  have h₂ : zone T b c ⊆ zone T a c :=
    Ioc_subset_Ioc (div_le_div_of_nonneg_right hab ht.le) le_rfl
  have hh := region_mono measurableSet_Ioc measurableSet_Ioc h₁ _ he
  have hh' := region_mono measurableSet_Ioc measurableSet_Ioc h₂ _ hf
  refine ⟨E ∩ F,hh.inter hh',?_,fun w hw => ⟨hE w hw.1,hF w hw.2⟩⟩
  rw [batchLaw,region_pair n measurableSet_Ioc measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl) he hf]
  exact (mul_le_mul_of_nonneg_left hn hq).trans (mul_le_mul_of_nonneg_right hm measureReal_nonneg)

/-- Each guard is tested only to distance R. A single global oscillation
bound will extend all guards at once. -/
structure LocalBlock (n : ℕ) (T A L d γ η β R p : ℝ) (w : Batch) : Prop where
  left : 0 ≤ p-4*L
  right : p+2*d+4*L ≤ T
  before : LinearTube (batchZ n T w) (p-4*L) (4*L) 0 (γ/8)
  center : CoreEvent n T p d η β w
  back : LinearTube (batchZ n T w) (p+d) d (batchZ n T w p - batchZ n T w (p+d)) (γ/4)
  after : LinearTube (batchZ n T w) (p+2*d) (4*L) 0 (γ/4)
  guardL : ∀ t ∈ Icc (p-4*L-R) (p-4*L),
    |batchZ n T w t - batchZ n T w (p-4*L)| ≤ A + |t-(p-4*L)|
  guardR : ∀ t ∈ Icc (p+2*d+4*L) (p+2*d+4*L+R),
    |batchZ n T w t - batchZ n T w (p+2*d+4*L)| ≤ A + |t-(p+2*d+4*L)|

def BlockLaw (A L d γ η β : ℝ) : Prop :=
  ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ)=T^3 →
    0 < R → 0 ≤ p-4*L-R → p+2*d+4*L+R ≤ T →
    ZoneSuccess n T (p-4*L-R) (p+2*d+4*L+R) q (LocalBlock n T A L d γ η β R p)

theorem block_law :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L d γ η β : ℝ, 0 < L → 0 < d → 0 < γ →
      CoreLaw η β d → BlockLaw A L d γ η β := by
  obtain ⟨A,hA,hguard⟩ := zone_guard
  refine ⟨A,hA,?_⟩
  rintro L d γ η β hL hd hγ ⟨N₁,hcore⟩
  obtain ⟨r,N₂,hr,hret⟩ := return_tube hd (by positivity : 0 < γ/4)
    (by norm_num : (0:ℝ) < 129) (by norm_num : (0:ℝ) < 1/512)
  obtain ⟨s,N₃,hs,hbefore⟩ := linear_tube (by positivity : 0 < 4*L)
    (by positivity : 0 < γ/8) zero_lt_one
  obtain ⟨u,N₄,hu,hafter⟩ := linear_tube (by positivity : 0 < 4*L)
    (by positivity : 0 < γ/4) zero_lt_one
  refine ⟨1/2*s*r*u*(1/2),max (max N₁ N₂) (max N₃ N₄),by positivity,?_⟩
  intro n T R p hT1 hN hn hR hl hh
  simp only [max_le_iff] at hN
  have ht : 0 < T := by linarith
  have h₁ : ZoneSuccess n T (p-4*L-R) (p-4*L) (1/2) (fun w =>
      ∀ t ∈ Icc (p-4*L-R) (p-4*L), |batchZ n T w t - batchZ n T w (p-4*L)| ≤
        A + |t-(p-4*L)|) :=
    hguard n T _ _ _ hT1 hn hl (by linarith) (by linarith) ⟨by linarith,le_rfl⟩
  have h₂ : ZoneSuccess n T (p-4*L) p s (fun w =>
      LinearTube (batchZ n T w) (p-4*L) (4*L) 0 (γ/8)) := by
    have h := hbefore n T (p-4*L) 0 hT1 hN.2.1 hn (by linarith) (by linarith) (by norm_num)
    rw [sub_add_cancel] at h
    exact h
  obtain ⟨E,hm,hp,hE⟩ := hcore n T p hT1 hN.1.1 hn (by linarith) (by linarith)
  have h₃ : ZoneSuccess n T p (p+2*d) r (fun w => w ∈ E ∧
      LinearTube (batchZ n T w) (p+d) d (batchZ n T w p - batchZ n T w (p+d)) (γ/4)) :=
    hret n T p hT1 hN.1.2 hn (by linarith) (by linarith) E hm hp (fun w hw => (hE w hw).2)
  have h₄ : ZoneSuccess n T (p+2*d) (p+2*d+4*L) u (fun w =>
      LinearTube (batchZ n T w) (p+2*d) (4*L) 0 (γ/4)) :=
    hafter n T _ _ hT1 hN.2.2 hn (by linarith) (by linarith) (by norm_num)
  have h₅ : ZoneSuccess n T (p+2*d+4*L) (p+2*d+4*L+R) (1/2) (fun w =>
      ∀ t ∈ Icc (p+2*d+4*L) (p+2*d+4*L+R),
        |batchZ n T w t - batchZ n T w (p+2*d+4*L)| ≤ A + |t-(p+2*d+4*L)|) :=
    hguard n T _ _ _ hT1 hn (by linarith) (by linarith) hh ⟨le_rfl,by linarith⟩
  have b₂ := h₁.append h₂ ht (by linarith) (by linarith) (by norm_num)
  have b₃ := b₂.append h₃ ht (by linarith) (by linarith) (by positivity)
  have b₄ := b₃.append h₄ ht (by linarith) (by linarith) (by positivity)
  obtain ⟨F,hF,hq,hB⟩ := b₄.append h₅ ht (by linarith) (by linarith) (by positivity)
  refine ⟨F,hF,hq,?_⟩
  intro w hw
  obtain ⟨⟨⟨⟨g₁,b⟩,e,z⟩,a⟩,g₂⟩ := hB w hw
  exact ⟨by linarith,by linarith,b,(hE w e).1,z,a,g₁,g₂⟩

end OracleCount
