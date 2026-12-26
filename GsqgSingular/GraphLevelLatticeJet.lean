/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeEvolution
public import GsqgSingular.GraphLevelResponseJet
public import GsqgSingular.GraphLevelResponseMean
public import GsqgSingular.Horizontal.LatticeMean

@[expose] public section

/-!
# Recovering the common vertical jets and the zero frequency

The derivative relation on the values at all labels determines the
derivative in the lower-order vertical jet space. The mean is conserved
in the full working order for equations driven by a horizontal derivative.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet ErrorMode
open WeightedStep (extend extend_on)

variable {a ε : ℝ} {m n : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {u F : Space G K W (domain ε) m} {v : Space G K W (domain ε) n}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

theorem Evolves.jet (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hn : n ≤ m) (h : Evolves u v) (i : ℤ) (t : Window a) :
    HasDerivWithinAt (fun r => derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
      (extend (coeff u i) r)) (coeff v i t) (Window a) t := by
  let L := derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
  let U : Time.Curves (-a) ε n :=
    ⟨fun q => L (coeff u i (back a q)),
      L.continuous.comp ((coeff u i).continuous.comp (back a).continuous)⟩
  have hd := Capped.ae_iff.mp (h.follows ha) i
  rw [rebase_coeff,rebase_coeff] at hd
  have hU : Time.Derivative (neg_nonneg.mpr ha) U ((coeff v i).comp (back a)) := by
    intro s y
    refine (hd s y).congr_of_mem (fun r hr => ?_) s.property
    let q : Time.J (-a) := ⟨r,hr⟩
    rw [Time.read,Time.read,projIcc_of_mem _ hr]
    change coord _ n 0 (derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
      (coeff u i (back a q))) y = _
    rw [coord_derivativeCLM]
    rfl
  have h₀ : HasDerivWithinAt (fun r => r + -a) 1 (Window a) t :=
    ((hasDerivAt_id' t.val).add_const (-a)).hasDerivWithinAt
  have ht := (hU.jet he he' (instant t)).scomp (h := fun r : ℝ => r + -a) t.val h₀
    (fun r hr => (instant (⟨r,hr⟩ : Window a)).property)
  rw [one_smul,ContinuousMap.comp_apply,back_instant] at ht
  refine ht.congr_of_mem (fun r hr => ?_) t.property
  let p : Window a := ⟨r,hr⟩
  change L (extend (coeff u i) r) = U (projIcc 0 (-a) (neg_nonneg.mpr ha) (instant p))
  rw [extend_on _ hr,projIcc_of_mem _ (instant p).property]
  change L (coeff u i p) = L (coeff u i (back a (instant p)))
  rw [back_instant]

theorem evolves_iff_jet (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10) (hn : n ≤ m) :
    Evolves u v ↔ ∀ i (t : Window a),
      HasDerivWithinAt (fun r => derivativeCLM (domain ε) m (by omega : 0+n ≤ m)
        (extend (coeff u i) r)) (coeff v i t) (Window a) t := by
  refine ⟨fun h => h.jet ha he he' hn,?_⟩
  intro h i t y
  let L := (coordCLM (domain ε) n 0 y).restrictScalars ℝ
  have hl := L.hasFDerivAt.comp_hasDerivWithinAt _ (h i t)
  refine hl.congr_of_mem (fun r _ => ?_) t.property
  change _ = coord (domain ε) n 0
    (derivativeCLM (domain ε) m (by omega : 0+n ≤ m) (extend (coeff u i) r)) y
  rw [coord_derivativeCLM]
  rfl

theorem Evolves.zero_constant (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {hn : n+1 ≤ m} (h : Evolves u (dx hn F)) (t : Window a) :
    coeff u 0 t = coeff u 0 ⟨a,left_mem_Icc.mpr ha⟩ := by
  have hd := h.follows ha
  rw [rebase_dx] at hd
  have hz := Capped.ae_iff.mp (hd.zero_constant he he') 0 G.freq_zero (instant t)
  rw [rebase_coeff,ContinuousMap.comp_apply,ContinuousMap.comp_apply,back_instant] at hz
  exact hz.trans (congrArg (coeff u 0) (Subtype.ext (zero_add a)))

theorem Evolves.zero_mean (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    {hn : n+1 ≤ m} (h : Evolves u (dx hn F))
    (h₀ : coeff u 0 ⟨a,left_mem_Icc.mpr ha⟩ = 0) :
    removeMean G K W (domain ε) m u = u := by
  have hz : coeff u 0 = 0 := ContinuousMap.ext fun s => (h.zero_constant ha he he' s).trans h₀
  refine Capped.ext fun i => ?_
  by_cases hi : i = 0
  · rw [hi,removeMean_zero,hz]
  · rw [removeMean,Capped.project_coeff,indicator_of_mem (show i ∈ {j : ℤ | j ≠ 0} from hi)]

end GsqgSingular.GraphLevel.Lattice
