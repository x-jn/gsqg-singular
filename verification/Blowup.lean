/- Jianuo Xu. CC BY 4.0. The comparison specification is not imported. -/
module

public import Solution

public section

open GsqgSingular Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section
namespace BlowupTests

/-- One actual solution at exponent 3/2 and maximal time one, including the
equation on every regular closed subinterval and a quantitative obstruction. -/
theorem unit_time :
    ∃ (f : Field) (θ : Path) (u : Velocity) (E : ℝ),
      SmoothPeriodic f ∧ mean f = 0 ∧ θ 0 = f ∧
      lifetime (3/2) f = 1 ∧ Maximal (3/2) f θ u ∧
      (∀ S ∈ Ioo (0:ℝ) 1,
        ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
        ContDiffOn ℝ ∞ u.uncurry (Icc 0 S ×ˢ (univ : Set Point)) ∧
        ∀ t ∈ Icc 0 S,
          Periodic (θ t) ∧ Periodic (u t) ∧
          VelocityLaw (3/2) (θ t) (u t) ∧
          ∀ x, HasDerivWithinAt (fun r => θ r x)
            (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t) ∧
      (∀ S ψ v, Solves (3/2) f S ψ v → S < 1 ∧
        EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)) ∧
      (¬ ∃ ψ : Path, ContDiffOn ℝ ∞ ψ.uncurry (Icc 0 1 ×ˢ (univ : Set Point)) ∧
        EqOn ψ θ (Ico 0 1)) ∧
      ¬ ExistsThrough (3/2) f 1 ∧
      BddAbove ((fun t => speedSqMean (u t)) '' Ico 0 1) ∧
      (∫⁻ t in Ico 0 1, wiener (3/2) (θ t)) = ⊤ ∧
      (∀ s ∈ Ico (0:ℝ) 1, ∃ t ∈ Ioo s 1, wiener (3/2) (θ t) ≠ ⊤ ∧
        79/100 < (1-t)*(wiener (3/2) (θ t)).toReal) ∧
      ∀ t ∈ Ico (0:ℝ) 1, FiniteEnergy θ u t ∧ mean (θ t) = 0 ∧
        mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
        Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) ∧
        HasSum (fun k => 1/2 * (symbol (3/2) k * ‖fourier (θ t) k‖ ^ 2)) E := by
  have ha : (1:ℝ) < 3/2 := by norm_num
  have hu : (3/2:ℝ) < 2 := by norm_num
  obtain ⟨f,θ,u,E,_,hf,_,h0,_,hl,hm,hno,hd,he,hs,_,huniq,hb,_,hall⟩ :=
    witnesses _ ha hu 1 zero_lt_one
  obtain ⟨_,_,_,hcost⟩ := finite_cost ha hu hf hl
  obtain ⟨_,_,hfin,hpeak,_⟩ := hcost θ u hm
  refine ⟨f,θ,u,E,hf.regular,hf.mean_zero,h0,by simpa using hl,hm,?_,huniq,he,
    hno,hb,hd,?_,?_⟩
  · intro S hS
    have h := hs S hS
    exact ⟨h.smooth,h.velocitySmooth,fun t ht =>
      ⟨h.periodic t ht,h.velocityPeriodic t ht,h.law t ht,h.transport t ht⟩⟩
  · intro s hs'
    obtain ⟨t,ht,hgt⟩ := hpeak (79/100) (by norm_num) s hs'
    exact ⟨t,ht,hfin t ⟨hs'.1.trans ht.1.le,ht.2⟩,hgt⟩
  intro t ht
  obtain ⟨_,_,_,_,h1,h2,h3,h4,_,_,h5⟩ := hall t ht
  exact ⟨h1,h2,h3,h4,h5⟩

/-- No uniform distance to either open endpoint is assumed. -/
theorem close_to_right (r : ℝ) (hr : 0 < r) (hu : r < 1) (T : ℝ) (ht : 0 < T) :
    WitnessAt (2-r) T :=
  witnesses _ (by linarith) (by linarith) T ht

theorem close_to_left (r : ℝ) (hr : 0 < r) (hu : r < 1) (T : ℝ) (ht : 0 < T) :
    WitnessAt (1+r) T :=
  witnesses _ (by linarith) (by linarith) T ht

example : ¬ AtExponent 2 := no_blowup_two
example : ∀ T : ℝ, 0 < T → ∃ f, BlowupAt (3/2) T f :=
  prescribed _ (by norm_num) (by norm_num)

/-- Unpack a single pointwise witness for the actual equation, without
identifying the data of two independently obtained witnesses. -/
theorem one_origin :
    ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field),
      SmoothPeriodic f ∧ mean f = 0 ∧ θ 0 = f ∧
      lifetime (3/2) f = 1 ∧ Maximal (3/2) f θ u ∧
      ¬ ExistsThrough (3/2) f 1 ∧
      (∀ s ∈ Ioo (0:ℝ) 1, Solves (3/2) f s θ u) ∧
      VelocityLaw (3/2) z (u 1) ∧
      (∀ x ∉ range lattice, ContDiffAt ℝ ∞ z x ∧ ContDiffAt ℝ ∞ (u 1) x) ∧
      (∀ W ∈ 𝓝 (0 : Point), ∀ L : NNReal, ¬ LipschitzOnWith L (u 1) W) ∧
      Tendsto (fun t => (1-t) *
        ((fderiv ℝ (u t) 0 (0,1)).1 - (fderiv ℝ (u t) 0 (1,0)).2)) (𝓝[<] 1) atTop ∧
      (IntegrableOn (fun t => |curlAtPeak u t| ^ (1/2:ℝ)) (Ico 0 1) ∧
        ¬ IntegrableOn (fun t => |curlAtPeak u t| ^ (16/25:ℝ)) (Ico 0 1)) := by
  obtain ⟨f,θ,u,z,E,M,hh,hsp,_⟩ :=
    spatial_breakdown (3/2) (by norm_num) (by norm_num) 1 zero_lt_one
  obtain ⟨hc,hr,hf,_,hi,_,hl,hm,he,_,_,hs,_⟩ := hh
  obtain ⟨_,_,_,_,_,law,_,_,_,_,_,_,_,hn⟩ := hc
  obtain ⟨ht,_,_,_,hL,_⟩ := hr
  refine ⟨f,θ,u,z,hf.regular,hf.mean_zero,hi,by simpa using hl,hm,he,hs,law,?_,hn,ht,
    (hL _ (by norm_num : (0:ℝ) < 1/2)).1.mpr (by norm_num),?_⟩
  · intro x hx
    simpa only [lt_self_iff_false,ite_false] using
      hsp 1 (right_mem_Icc.mpr zero_le_one) x hx
  · intro h
    exact (lt_irrefl (16/25 : ℝ)) ((hL (16/25) (by norm_num)).1.mp h)



/-- Sobolev convergence and the failure of differentiability occur together.
The gradient of the scalar has a quarter-Hölder continuous path in space. -/
theorem at_the_last_time :
    ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field),
      Maximal (3/2) f θ u ∧ lifetime (3/2) f = 1 ∧
      ClosedTrace.SobolevPath 1 2 u ∧ ClosedTrace.Holder 1 (3/4) u ∧
      ClosedTrace.Holder 1 (1/4) (fun t x =>
        let g := if t < 1 then θ t else z
        (fderiv ℝ g x (1,0),fderiv ℝ g x (0,1))) ∧
      (¬ DifferentiableAt ℝ (u 1) 0) ∧
      ∀ x, (ContDiffAt ℝ ∞ z x ↔ x ∉ range lattice) ∧
        (ContDiffAt ℝ ∞ (u 1) x ↔ x ∉ range lattice) := by
  obtain ⟨f,θ,u,z,_,_,h,_,_,hg,hu,hs,hx,_,hd,_⟩ :=
    regular_breakdown (3/2) (by norm_num) (by norm_num) 1 zero_lt_one
  obtain ⟨_,_,_,_,_,_,hl,hm,_⟩ := h
  exact ⟨f,θ,u,z,hm,by simpa using hl,hs _ (by norm_num),hu _ (by constructor <;> norm_num),
    hg _ (by constructor <;> norm_num),hd,hx⟩


/-- Classical competitors can reach time one, but none that reach it
can have a spatial derivative of the velocity at the origin there. -/
theorem terminal_comparison :
    ∃ (f : Field) (F : Path) (u : Velocity) (H : ℝ),
      Datum f ∧ lifetime (3/2) f = 1 ∧ ClassicalSolution (3/2) f 1 F u ∧
      (∀ ψ v, ClassicalSolution (3/2) f 1 ψ v →
        EqOn ψ F (Icc 0 1) ∧ EqOn v u (Icc 0 1) ∧ ¬ DifferentiableAt ℝ (v 1) 0) ∧
      HasSum (fun k => 1/2 * (symbol (3/2) k * ‖fourier f k‖ ^ 2)) H ∧
      HasSum (fun k => 1/2 * (symbol (3/2) k * ‖fourier (F 1) k‖ ^ 2)) H ∧
      (Measure.map (F 1) (volume.restrict cell) = Measure.map f (volume.restrict cell)) ∧
      CurlEnvelopes 1 u ∧
      liminf (fun r => Real.log (sSup (slopes {1} u r)) /
        (Real.log (-Real.log r))^2) (𝓝[>] (0:ℝ)) = 25/9 := by
  obtain ⟨f,θ,u,z,E,M,h,hd,ht,hi,hcl,hun,hend⟩ :=
    quantitative_breakdown (3/2) (by norm_num) (by norm_num) 1 zero_lt_one
  obtain ⟨_,_,hf,_,_,_,hl,_,_,_,_,_,_,_,_,hH,_⟩ := h
  obtain ⟨_,_,hm,_,hE⟩ := hend 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨f,_,u,E,hf,by simpa using hl,hcl,?_,hH,hE,hm,ht,?_⟩
  · intro ψ v k
    have hu := hun 1 ψ v k
    rw [min_self] at hu
    refine ⟨hu.1,hu.2,?_⟩
    rw [hu.2 (right_mem_Icc.mpr zero_le_one)]
    exact hd.2.2.2.2.2.2.2.1
  · exact (hi.2.2 {1} rfl (singleton_subset_iff.mpr
      (right_mem_Icc.mpr zero_le_one))).2.1

end BlowupTests

#print axioms BlowupTests.terminal_comparison
#print axioms GsqgSingular.quantitative_breakdown
#print axioms GsqgSingular.classical_breakdown
#print axioms GsqgSingular.classical_uniqueness

#print axioms GsqgSingular.regular_breakdown
#print axioms BlowupTests.at_the_last_time

#print axioms GsqgSingular.spatial_breakdown
#print axioms GsqgSingular.point_breakdown
#print axioms BlowupTests.one_origin

#print axioms BlowupTests.unit_time
#print axioms BlowupTests.close_to_right
#print axioms BlowupTests.close_to_left
#print axioms GsqgSingular.main
#print axioms GsqgSingular.prescribed
#print axioms GsqgSingular.witnesses
#print axioms GsqgSingular.three_halves
#print axioms GsqgSingular.first_exponent
#print axioms GsqgSingular.localTheory
#print axioms GsqgSingular.through_iff
#print axioms GsqgSingular.finite_iff
#print axioms GsqgSingular.smooth_dynamics
#print axioms GsqgSingular.speed_gain
#print axioms GsqgSingular.finite_cost
#print axioms GsqgSingular.BlowupAt.rescale
#print axioms GsqgSingular.prescribed_iff_main
#print axioms GsqgSingular.no_blowup_two
