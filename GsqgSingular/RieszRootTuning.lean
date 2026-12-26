/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootLength

@[expose] public section

/-!
# An explicit two-parameter tuning formula
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density kc m tauSq edgeSlope Response Y)

variable {α R ε a b c C k μ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

def tuneLeading (ν : Measure ℝ) [IsProbabilityMeasure ν] (α b : ℝ) (v : Space ν) :=
  leadingShift ν (α-1) b v * scaleWeight (α+1) b

def tunePrice (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R c C : ℝ) (v : Space ν) :=
  let b := kc ν (α-1) 0
  jointBound ν α a R v/lineSlope ν (α-1) b v * (1+scaleWeight (α+3) R) +
    leadingShift ν (α-1) b v * (slopeWeight (α+1) R * (2*C+1/c))

private theorem tuning_algebra {x t s z v u E e p P H : ℝ}
    (hs : 0 < s) (_hz : 0 < z) (hv : 0 < v/s)
    (hp : 0 < p)
    (hj : |s*(k-b)+t*z-v*x| ≤ p*E)
    (he : E ≤ (1+P)*e)
    (hx : |x-u| ≤ H*e) :
    |k-(b-t/(s/z)+v/s*u)| ≤ (p/s*(1+P)+v/s*H)*e := by
  have ht : k-(b-t/(s/z)+v/s*u) = (s*(k-b)+t*z-v*x)/s + v/s*(x-u) := by
    field_simp
    ring
  rw [ht,add_mul (p/s*(1+P)),mul_assoc (v/s)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hs,mul_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (hj.trans (mul_le_mul_of_nonneg_left he hp.le)) hs.le
  rw [abs_mul,abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left hx hv.le

theorem precise_tuning (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a ≤ kc (density φ) (α-1) 0)
    {v z : Space (density φ)} (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v)
    (hz : Response (density φ) (α-1) (kc (density φ) (α-1) 0) 0 v z)
    (hC : 0 < C) (hd : HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c)
      (Iic (kc (density φ) (α-1) 0)) (kc (density φ) (α-1) 0)) :
    let ν := density φ
    let b := kc ν (α-1) 0
    0 < tuneLeading ν α b v ∧ 0 < tunePrice ν α a R c C v ∧
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc a R, ∀ μ : ℝ,
    AtRate ν (periodicWeak ν α (movingLength n k) k) μ →
    |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) →
    |k-(b-μ^2/c+tuneLeading ν α b v*(n:ℝ)^(-(α+1)))| ≤
      tunePrice ν α a R c C v*(μ^4+(n:ℝ)^(-(α+3))) := by
  intro ν b
  have hb' := ha'.trans_le hb
  obtain ⟨hr,hc',hd'⟩ := hv.reduced_slope s p.profile hz
  have he : c = edgeSlope ν (α-1) b v z :=
    neg_injective ((hd.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      (hd'.derivWithin (uniqueDiffWithinAt_Iic _)))
  have hc : 0 < c := he.symm ▸ hc'
  have ht := hv.leading_pos s p.profile
  have hs := (hv.slope s p.profile).1
  have hj := jointBound_pos ha hu s ha' v
  have hP := scaleWeight_pos s.Rpos (α+3)
  have hH := slopeWeight_pos s.Rpos (show 0 < α+1 by linarith)
  refine ⟨mul_pos ht (scaleWeight_pos hb' _),?_,?_⟩
  · unfold tunePrice
    dsimp only
    positivity
  filter_upwards [joint_expansion ha hu s p ha' hb hv hz,eventually_gt_atTop (0:ℕ)]
    with n hn hn'
  intro k hk μ hat hm
  have h₀ := hn k hk μ hat
  have h₁ := length_change ha ha' hk ⟨hb,(Band.kc_lt s p.profile le_rfl).le⟩
    hn' hC hc hm
  have h₂ := moving_power_le (ha'.trans_le hk.1) hk.2 (by linarith : 0 ≤ α+3) n
  have h₃ : μ^4+(movingLength n k)^(-(α+3)) ≤
      (1+scaleWeight (α+3) R)*(μ^4+(n:ℝ)^(-(α+3))) := by
    linarith only [h₂,mul_nonneg hP.le (by positivity : 0 ≤ μ^4),
      show 0 ≤ (n:ℝ)^(-(α+3)) by positivity]
  have hder := (hv.slope s p.profile).2.deriv
  change deriv (fun k => m ν (α-1) k 0) b = _ at hder
  have hq : c = lineSlope ν (α-1) b v/⟪v,z⟫ := he
  have hs' : 0 < shearLead ν (α-1)*Y ν v / lineSlope ν (α-1) b v := by
    rw [← hder]
    exact ht
  unfold tuneLeading tunePrice
  dsimp only
  rw [leadingShift,hder,mul_assoc (_ / _) (scaleWeight _ _)]
  rw [hq] at h₁ ⊢
  exact tuning_algebra hs hr hs' hj h₀ h₃ h₁

end GsqgSingular.Riesz
