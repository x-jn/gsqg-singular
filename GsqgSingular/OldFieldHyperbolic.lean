/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldCarrierCell

@[expose] public section

/-!
# Hyperbolic central Jacobians of the smooth graph profiles

The sign at a fixed instant survives both the nonlinear level change and
the passage to a finite torus. The estimate is uniform for the whole
near-threshold branch whenever the coefficient and jet bounds are uniform.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.OldField
open FirstProfile MovingFrame Stretch GraphLevel

variable {α e f μ K D Y J r : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℂ}

theorem cell_expansion (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {f μ r R : ℝ} {u : ℝ → ℂ}, 0 < f →
      Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
      0 < r → r*(2+4*K) ≤ 1/16 → 0 < R →
      ∃ δ ∈ Ioc 0 R, ∃ g : Field, SmoothPeriodic g ∧ Function.Even g ∧
        (∀ z, g z ∈ Icc 0 1) ∧ (∀ z : Point, |z.2| ≤ δ/2 → g z = 1) ∧
        Tested e φ u f r 0 (sheet φ f u r) 1 ∧
        (∀ z : Point, ‖z‖ ≤ 1 → g (δ • z) = sheet φ f u r z) ∧
        ‖jac α (δ^α • g) - (fderiv ℝ (safe α (strip φ)) 0 +
          r • fderiv ℝ (safe α (harmonic f (signedDensity φ) u)) 0)‖ ≤ D*r^2 := by
  obtain ⟨C,hC,h₀⟩ := sheet_expansion ha hp K
  obtain ⟨M,_,h₁⟩ := central_error ha hu zero_le_one
  refine ⟨1+C,by positivity,?_⟩
  intro f μ r R u hf hw hj hr hR hδ
  have hsmall : r*(8*K) ≤ 1/2 := by linarith only [hr,hR]
  have A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) (carrier (fun _ => r) u) :=
    carrier_admissible he he' hp hw hj contDiffOn_const (by
      intro _ _
      rwa [abs_of_pos hr])
  have hsheet := h₀ A hw hj hr.le hsmall
  obtain ⟨hu',hf',_⟩ := sheet_bounds A hp f
  obtain ⟨N,P,δ,hP,hpos,_,hs,hN,hcost,hsize⟩ :=
    large_cell ha hf (pow_pos hr 2) (Real.rpow_pos_of_pos hδ (α-1)) M 1
  rw [mul_one] at hsize
  have hδ' := (Real.rpow_le_rpow_iff hpos.le hδ.le (sub_pos.mpr ha)).mp hsize
  obtain ⟨g,hg,heven,hg₀,heq,hcore⟩ := carrier_cell hP hpos hs hN hp hw A
  have hnorm (z) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (hg₀ z).1]
    exact (hg₀ z).2
  have hcell := (h₁ hP hpos hg hnorm hu' hf' heq).trans hcost
  refine ⟨δ,⟨hpos,hδ'⟩,g,hg,heven,hg₀,hcore,carrier_test A f 1,
    fun z hz => heq z (hz.trans (by linarith only [hP])),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hcell hsheet).trans_eq (by ring))

theorem central_sign {A F G : Mat} (hr : 0 < r) (hr' : r ≤ 1) (hD : 0 ≤ D)
    (hF : (entries F).c = 0) (hG : ‖G‖ ≤ J)
    (hu : r*(D+J) ≤ (entries F).b/2) (hl : r*D ≤ (entries G).c/2)
    (ha : ‖A - (F + r • G)‖ ≤ D*r^2) :
    (entries F).b/2 ≤ (entries A).b ∧ r*(entries G).c/2 ≤ (entries A).c := by
  have h₀ := (abs_le.mp (EarlyStretch.box_of_norm ha).b).1
  have h₁ := (abs_le.mp (EarlyStretch.box_of_norm ha).c).1
  have h₂ := (abs_le.mp (EarlyStretch.box_of_norm hG).b).1
  change -(D*r^2) ≤ (entries A).b - ((entries F).b + r*(entries G).b) at h₀
  change -(D*r^2) ≤ (entries A).c - ((entries F).c + r*(entries G).c) at h₁
  constructor
  · linarith only [h₀,hu,mul_le_mul_of_nonneg_left h₂ hr.le,
      mul_le_mul_of_nonneg_left hr' (mul_nonneg hD hr.le)]
  · rw [hF] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left hl hr.le]

theorem signed_cell (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (K : ℝ) (hY : 0 < Y) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f μ r R : ℝ} {u : ℝ → ℂ}, 0 < f →
      Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
      Y ≤ β₁ α (harmonic f (signedDensity φ) u) → r ∈ Ioc 0 η → 0 < R →
      ∃ δ ∈ Ioc 0 R, ∃ g : Field, SmoothPeriodic g ∧ Function.Even g ∧
        (∀ z, g z ∈ Icc 0 1) ∧ (∀ z : Point, |z.2| ≤ δ/2 → g z = 1) ∧
        (∀ z : Point, ‖z‖ ≤ 1 → g (δ • z) = sheet φ f u r z) ∧
        β₀ α (strip φ)/2 ≤ (entries (jac α (δ^α • g))).b ∧
        r*β₁ α (harmonic f (signedDensity φ) u)/2 ≤ (entries (jac α (δ^α • g))).c := by
  obtain ⟨D,hD,h⟩ := cell_expansion ha hu hp he he' K
  obtain ⟨C,hC⟩ := control ha
  obtain ⟨B,hB,hb⟩ := density_bounds hp he'
  have hC' := hC.pos
  let J := C*(B*4)
  have hJ : 0 < J := by unfold J; positivity
  have hβ := shear_positive ha hu hp he' he
  let η := min (min 1 ((1/16)/(2+4*|K|)))
    (min ((β₀ α (strip φ)/2)/(D+J)) ((Y/2)/D))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro f μ r R u hf hw hj h₁ hr hR
  obtain ⟨hr',hl⟩ := le_min_iff.mp hr.2
  obtain ⟨hr₁,hrK⟩ := le_min_iff.mp hr'
  obtain ⟨hrD,hrY⟩ := le_min_iff.mp hl
  have hK := hj.nonneg
  rw [abs_of_nonneg hK] at hrK
  obtain ⟨δ,hδ,g,hg,heven,hg₀,hcore,_,heq,hM⟩ :=
    h hf hw hj hr.1 ((le_div_iff₀ (by positivity)).mp hrK) hR
  have A : Admissible e univ (signedDensity φ) 0 :=
    admissible_of_bump hp he he' contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  have hG := hC.gradient (eigen_harmonic A hw hb).toUniform 0
  have hF : (entries (fderiv ℝ (safe α (strip φ)) 0)).c = 0 :=
    congrArg Prod.snd ((strip_shear hp he').first_zero ha 0)
  exact ⟨δ,hδ,g,hg,heven,hg₀,hcore,heq,central_sign hr.1 hr₁ hD.le hF hG
    ((le_div_iff₀ (by positivity : 0 < D+J)).mp hrD)
    (((le_div_iff₀ hD).mp hrY).trans (div_le_div_of_nonneg_right h₁ zero_le_two)) hM⟩

/-- The negative determinant is bounded away from zero at order r,
uniformly in the physical cell size and on the selected branch. -/
theorem hyperbolic_cell (ha : 1 < α) (hu : α < 2) :
    ∃ (e μ₀ η c : ℝ) (φ : ℝ → ℝ), 0 < e ∧ 0 < μ₀ ∧ 0 < η ∧ 0 < c ∧ Band.Bump e φ ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ (f : ℝ) (u : ℝ → ℂ), 0 < f ∧ Band.SmoothWave e φ (α-1) f μ u ∧
      ∀ r ∈ Ioc 0 η, ∀ R : ℝ, 0 < R →
      ∃ δ ∈ Ioc 0 R, ∃ g : Field, SmoothPeriodic g ∧ Function.Even g ∧
        (∀ z, g z ∈ Icc 0 1) ∧ (∀ z : Point, |z.2| ≤ δ/2 → g z = 1) ∧
        (∀ z : Point, ‖z‖ ≤ 1 → g (δ • z) = sheet φ f u r z) ∧
        let A := entries (jac α (δ^α • g))
        0 < A.b ∧ 0 < A.c ∧ c*r ≤ A.b*A.c ∧ A.a*A.d - A.b*A.c ≤ -(c*r) := by
  obtain ⟨_,e,φ,s,hp,μ₀,K,D,hμ,hK,hs⟩ := exists_selected ha hu
  let β := β₀ α (strip φ)
  have hβ : 0 < β := shear_positive ha hu hp s.thin s.pos
  have hK' := zero_lt_one.trans_le hK
  let Y := β/K^2
  have hY : 0 < Y := by unfold Y; positivity
  obtain ⟨η,hη,h⟩ := signed_cell ha hu hp s.pos s.thin (D 1) hY
  refine ⟨e,μ₀,η,β*Y/4,φ,s.pos,hμ,hη,by positivity,hp,?_⟩
  intro μ hμ'
  obtain ⟨f,u,hf,hw,hj,hc⟩ := hs μ hμ'
  let γ := β₁ α (harmonic f (signedDensity φ) u)
  have hγ : Y ≤ γ := by
    have hh := hc K le_rfl
    refine (div_le_iff₀ (by positivity : 0 < K^2)).mpr ?_
    have hq := one_le_pow₀ hh.lower (n := 2)
    change β ≤ β₁ α (harmonic f (signedDensity φ) u) * K^2
    rw [hh.relation]
    rw [mul_pow] at hq
    exact (le_mul_of_one_le_right hβ.le hq).trans_eq (by unfold β; ring)
  refine ⟨f,u,hf,hw,?_⟩
  intro r hr R hR
  obtain ⟨δ,hδ,g,hg,he,hb,hcore,heq,hb',hc'⟩ := h hf hw (hj 1) hγ hr hR
  have htrace := (solenoidal_velocity ha hu (GlobalEnergy.smul_reg hg (δ^α))
    (fun x => congrArg (δ^α * ·) (he x))).trace 0
  let A := entries (jac α (δ^α • g))
  have hz : A.a+A.d = 0 := htrace
  have hc'' : r*Y/2 ≤ A.c :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ hr.1.le) zero_le_two).trans hc'
  have hb₀ : 0 < A.b := (half_pos hβ).trans_le hb'
  have ht := mul_le_mul hb' hc'' (half_pos (mul_pos hr.1 hY)).le hb₀.le
  change β/2*(r*Y/2) ≤ A.b*A.c at ht
  refine ⟨δ,hδ,g,hg,he,hb,hcore,heq,hb₀,(half_pos (mul_pos hr.1 hY)).trans_le hc'',?_,?_⟩
  · exact (by ring : β*Y/4*r = β/2*(r*Y/2)).le.trans ht
  change A.a*A.d - A.b*A.c ≤ -(β*Y/4*r)
  rw [show A.d = -A.a by linarith only [hz]]
  linarith only [ht,sq_nonneg A.a]

end GsqgSingular.OldField
end
