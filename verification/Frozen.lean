/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothResult

public section

open Set MeasureTheory GsqgSingular.Band
open scoped ContDiff

/-- A real exponent, a common smooth compact profile, an interval of growth
rates, and the second wave inverse at vertical order five. -/
theorem smooth_sample :
    ∃ (ε : ℝ) (φ : ℝ → ℝ), Bump ε φ ∧ ContDiff ℝ ∞ (b φ) ∧
      ∃ μ₀ > 0, ∃ C > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ k > 0, ∃ f : ℝ → ℂ,
        SmoothWave ε φ ((3:ℝ)/2-1) k μ f ∧ 0 < centerMass φ ((3:ℝ)/2-1) k f ∧
        JetBound ε (imaginary f) 5 (μ*C) ∧
        JetInverse ε φ ((3:ℝ)/2-1) (k*2) (2*(k*μ)) 5 (C * (2*(k*μ)+2)⁻¹) ∧
        ContDiff ℝ ∞ (scalarWave φ f) ∧ HasCompactSupport (scalarWave φ f) ∧
        ScalarEvolution ((3:ℝ)/2-1) k 0 (b φ) (scalarFlow k μ (scalarWave φ f)) := by
  obtain ⟨R,ε,φ,_,hb,hd,_,μ₀,hμ₀,c,_,C,hC,hw⟩ :=
    smooth_linear_result (α := (3:ℝ)/2) (by norm_num [Set.mem_Ioo])
  refine ⟨ε,φ,hb,hd,μ₀,hμ₀,C 5,hC 5,?_⟩
  intro μ hμ
  obtain ⟨k,hk,f,hf,_,hp,_,hj,hd',hs,_,he,_⟩ := hw μ hμ
  refine ⟨k,hk,f,hf,hp,(hj 5).2.1,?_,hd',hs,he⟩
  have hi := (hj 5).2.2 2 2 (Or.inr (by norm_num))
  norm_num [GsqgSingular.Hyperplane.resolventWeight] at hi ⊢
  exact hi

#print axioms GsqgSingular.Band.graph_regular
#print axioms GsqgSingular.Band.smooth_high_wave
#print axioms GsqgSingular.Band.smooth_center_wave
#print axioms GsqgSingular.Band.smooth_negative_line
#print axioms GsqgSingular.Band.forced_regular
#print axioms GsqgSingular.Band.smooth_phase_pair
#print axioms GsqgSingular.Band.smooth_phase_graph
#print axioms GsqgSingular.Band.smooth_high_pointwise
#print axioms GsqgSingular.Band.smooth_resolvent
#print axioms GsqgSingular.Band.smooth_wave_inverse
#print axioms GsqgSingular.Band.GraphMode.classical
#print axioms GsqgSingular.Band.smooth_tuned_wave
#print axioms GsqgSingular.Band.smooth_linear_result
#print axioms smooth_sample


/-- Two graph potentials suffice for a continuous representative at
α=3/2, even if either or both frequencies vanish. -/
theorem sharp_sample :
    ∃ (ε : ℝ) (φ : ℝ → ℝ), Bump ε φ ∧ ∃ D > 0, ∀ k : ℕ → ℝ, (∀ i < 2, 0 ≤ k i) →
      ∀ f : GsqgSingular.Hyperplane.FullGraph (density φ), ∃ g : ℝ → ℂ,
        (graphChain φ (fun (_ : ℝ) _ => 1) ((3:ℝ)/2-1) (fun _ => 0) k f 2
          =ᵐ[both (density φ)] g) ∧ Continuous g ∧ JetBound ε g 0 (D*‖f‖) := by
  obtain ⟨R,ε,φ,s,h,_⟩ := smooth_linear_result (α := (3:ℝ)/2)
    (by norm_num [Set.mem_Ioo])
  obtain ⟨D,hD,hd⟩ := sharp_graph_potential s h (m := 0) (n := 2) (by norm_num)
  refine ⟨ε,φ,h,D,hD,?_⟩
  intro k hk f
  obtain ⟨g,hg,hg',hb⟩ := hd k hk f
  exact ⟨g,hg,hg'.continuous,hb⟩

#print axioms GsqgSingular.Band.Smooth.transform_eq_L2
#print axioms GsqgSingular.Band.Smooth.Family.sharp_gain
#print axioms GsqgSingular.Band.sharp_graph_gain
#print axioms GsqgSingular.Band.sharp_graph_gain_local
#print axioms GsqgSingular.Band.sharp_graph_potential
#print axioms sharp_sample

#print axioms GsqgSingular.Band.graph_jet_uniform
#print axioms GsqgSingular.Band.sharp_signed_gain
#print axioms GsqgSingular.Band.sharp_T_gain
#print axioms GsqgSingular.Band.T_jet_uniform
#print axioms GsqgSingular.Band.smooth_phase_continuous

/-- The first real branch of the right eigenvector has both a
strictly positive real component and imaginary component comparable
to the tuning parameter. This uses an actual family of tuned modes. -/
theorem phase_sample :
    ∃ (ε : ℝ) (φ : ℝ → ℝ), Bump ε φ ∧
      ∃ μ₀ > 0, ∃ c > 0, ∃ d > 0, ∃ C > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ k > 0, ∃ f : ℝ → ℂ,
        SmoothWave ε φ (1/2) k μ f ∧
          ∀ z ∈ I ε, c ≤ (f z).re ∧ (f z).im ∈ Icc (d*μ) (C*μ) := by
  obtain ⟨R,ε,hε,hs⟩ := scales_exist (q := (1:ℝ)/2) (by norm_num [Set.mem_Ioo])
  obtain ⟨φ,h⟩ := bump_exists hε
  have hp := h.probability
  have s := hs ε hε le_rfl
  obtain ⟨μ₀,hμ₀,hw⟩ := GsqgSingular.Hyperplane.tuned_wave s h.profile
  obtain ⟨c,hc,d,hd,C,hC,_,hg⟩ := smooth_phase_graph s h
  refine ⟨ε,φ,h,μ₀,hμ₀,c,hc,d,hd,C,hC,?_⟩
  intro μ hμ
  obtain ⟨k,v,_,_,x,y,hx,hm⟩ := hw μ hμ
  obtain ⟨f,_,_,_,hf,hf',_⟩ := hg k μ x y v.lower hμ.1 hx hm
  exact ⟨k,v.pos s h.profile,f,hf,hf'⟩

/-- The sharp count also applies to the iterated difference and sum
kernel with the singular frequency-zero block. -/
theorem signed_sample {R ε : ℝ} {φ : ℝ → ℝ} (s : Scales (1/2) R ε) (h : Bump ε φ) :
    ∃ D > 0, ∀ f : Lp ℂ 2 (density φ), ∃ g : ℝ → ℂ,
      (signedChain (density φ) (fun (_ : ℝ) _ => 1) (1/2)
        (fun _ => 0) (fun _ => 0) (fun i => (-1)^i) f 2
        =ᵐ[density φ] g) ∧ Continuous g ∧ JetBound ε g 0 (D*‖f‖) := by
  obtain ⟨D,hD,hd⟩ := sharp_T_gain s h (m := 0) (n := 2) (by norm_num)
  refine ⟨D,hD,?_⟩
  intro f
  obtain ⟨g,hg,hg',hb⟩ := hd (fun _ => 0) (fun i => (-1)^i)
    (fun _ _ => le_rfl) (by simp [abs_pow]) f
  exact ⟨g,hg,hg'.continuous,hb⟩

#print axioms phase_sample
#print axioms signed_sample

#print axioms GsqgSingular.Band.sharp_graph_jets
#print axioms GsqgSingular.Band.sharp_T_jets
#print axioms GsqgSingular.Band.sharp_graph_matrix
#print axioms GsqgSingular.Band.sharp_T_matrix

/-- A two-by-two product with arbitrary nonnegative frequencies and
arbitrary signs at all sixteen entries. Four factors gain one full
derivative for the exponent three halves. -/
theorem upper_matrix_sample {R ε : ℝ} {φ : ℝ → ℝ} (s : Scales (1/2) R ε) (h : Bump ε φ) :
    ∃ D > 0, ∀ (k δ : ℕ → Fin 2 → Fin 2 → ℝ),
      (∀ l < 4, ∀ i j, 0 ≤ k l i j ∧ |δ l i j| = 1) →
      ∀ f : Fin 2 → Lp ℂ 2 (density φ), ∀ i, ∃ v : UpperJet ε 1, ‖v‖ ≤ D * ‖f‖ ∧
        upperProduct (density φ) (1/2) (fun l i j => (k l i j,δ l i j,fun _ => 1))
          (fun j => f j) 4 i =ᵐ[density φ] GsqgSingular.Horizontal.value 0 v := by
  choose A _ ha using Smooth.mask_family.jet isCompact_singleton s
  have hu : UniformUpper ε A (fun _ => 1) := by
    intro j
    obtain ⟨v,hv,he⟩ := ha j 0 rfl
    refine ⟨Smooth.restrictJet v,(Smooth.restrictJet_norm _).trans hv,fun z hz => ?_⟩
    have hs : Smooth.mask z = 1 := Smooth.mask.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact s.domain_abs (Or.inr hz))
    simp only [Smooth.restrictJet_zero _ hz,he (Or.inr hz),hs,Complex.ofReal_one]
  obtain ⟨D,hD,hd⟩ := sharp_T_matrix s h A 2 (m := 1) (n := 4) (by norm_num)
  exact ⟨D,hD,fun k δ hk f => (hd (fun l i j => (k l i j,δ l i j,fun _ => 1))
    (fun l e i j => ⟨(hk l e i j).1,(hk l e i j).2,hu⟩) f).2⟩

#print axioms upper_matrix_sample
