/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Distribution
public import GsqgSingular.WienerCharge
public import GsqgSingular.SharpTrainEffective

@[expose] public section

/-!
# Statements for an independent comparison

These are unconditional assertions of local theory, conservation,
kinetic growth and an obstruction to continuation. The premise of
`finite_cost` is a finite lifespan for the specified datum. A solution
of the existence problem must still produce such a datum.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal ContDiff
namespace GsqgSingular

variable {α T : ℝ} {f : Field}

theorem finite_cost (ha : 1 < α) (hu : α < 2) (hf : Datum f)
    (hT : lifetime α f = ENNReal.ofReal T) :
    0 < T ∧ ¬ ExistsThrough α f T ∧ BlowupAt α T f ∧
    ∀ (θ : Path) (u : Velocity), Maximal α f θ u →
      Diverges α θ T ∧
      (¬∃ ψ : Path,
        ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 T ×ˢ (univ : Set Point)) ∧ EqOn ψ θ (Ico 0 T)) ∧
      (∀ t ∈ Ico 0 T, wiener α (θ t) ≠ ⊤) ∧
      (∀ p : ℝ, p < 2/(1+α) → ∀ s ∈ Ico 0 T,
        ∃ t ∈ Ioo s T, p < (T-t)*(wiener α (θ t)).toReal) ∧
      ∃ C : ℝ, ∀ t ∈ Ioo 0 T,
        IntervalIntegrable (fun r => (wiener α (θ r)).toReal) volume 0 t ∧
        log (1/(T-t)) ≤ C + ((1+α)/2)*∫ r in (0:ℝ)..t, (wiener α (θ r)).toReal := by
  obtain ⟨ψ,v,h,hd⟩ := localTheory ha hu.le f hf.regular
  have ht : 0 < T := ENNReal.ofReal_pos.mp (h.positive.trans_eq hT)
  refine ⟨ht,fun he => (ne_of_lt (h.extendible T he)) hT.symm,
    ⟨hf,ht,hT,ψ,v,h,hd T hT⟩,?_⟩
  intro θ u hm
  have he (t : ℝ) (hmem : t ∈ Ico 0 T) : ENNReal.ofReal t < lifetime α f :=
    ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hmem.2).trans_eq hT.symm
  have hd' : Diverges α θ T := by
    refine Eq.trans ?_ (hd T hT)
    apply setLIntegral_congr_fun measurableSet_Ico
    intro t hmem
    exact congrArg (wiener α) (Lifetime.maximal_unique hm h hmem.1 (he t hmem)).1
  refine ⟨hd',?_,?_,?_,log ((1+α) * SharpTrain.cost α (SharpTrain.scalarSq f) / 2 *
    sqrt (SharpTrain.lifted α f)),?_⟩
  · rintro ⟨χ,hχ,heq⟩
    refine Wiener.no_regular_extension ha hu.le hd' ⟨χ,⟨ht,hχ,?_⟩,heq⟩
    intro t hmem x k
    have hc (z : Point) : ContinuousOn (fun t => χ t z) (Icc 0 T) :=
      hχ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr,mem_univ _⟩)
    have hp : EqOn (fun t => χ t (x + lattice k)) (fun t => χ t x) (Ico 0 T) := by
      intro r hr
      obtain ⟨S,hrS,hb⟩ := Lifetime.lt_lifetime_iff.mp (he r hr)
      dsimp only
      rw [heq hr]
      exact (hm.solves S (hr.1.trans_lt hrS) (hm.extendible S hb)).periodic r ⟨hr.1,hrS.le⟩ x k
    exact hp.of_subset_closure (hc _) (hc _) Ico_subset_Icc_self
      (by rw [closure_Ico ht.ne]) hmem
  · intro t hmem
    obtain ⟨S,htS,hb⟩ := Lifetime.lt_lifetime_iff.mp (he t hmem)
    exact Wiener.finite ha hu.le (Lifetime.slice
      (hm.solves S (hmem.1.trans_lt htS) (hm.extendible S hb)) ⟨hmem.1,htS.le⟩)
  · intro p hp s hs
    obtain ⟨r,hr,hb⟩ := SharpTrain.effective_peak ha hu hm hT hp hs
    obtain ⟨t,hrt,htT⟩ := exists_between hr.2
    have hr' := hs.1.trans_lt hr.1
    have hk := SharpTrain.log_charge ha hu hm hT
      (show t ∈ Ioo 0 T from ⟨hr'.trans hrt,htT⟩)
    exact ⟨r,hr,hb.trans_le (mul_le_mul_of_nonneg_left
      (hk.2.1 r ⟨hr'.le,hrt.le⟩).2.2.2 (sub_nonneg.mpr hr.2.le))⟩
  · intro t hmem
    have hk := SharpTrain.log_charge ha hu hm hT hmem
    have hI := (Wiener.log_charge ha hu hm hT hd' hmem).2.2.1
    refine ⟨hI,hk.2.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (by linarith : 0 ≤ (1+α)/2)))⟩
    exact intervalIntegral.integral_mono_on hmem.1.le hk.2.2.1 hI fun r hr =>
      (hk.2.1 r hr).2.2.2

end GsqgSingular
