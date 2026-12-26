/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentUniform
public import GsqgSingular.BareTangentWind
public import GsqgSingular.OldFieldChords

@[expose] public section

/-!
# The finite bare profile for an actual row of a trial

The differentiated bounds and chord comparisons use the real kernels and
the observed history. The remaining old-flow inputs are amplification
for the matrix samples and confinement of the central copy of the initial
support. There are no assumptions on the nonlinear profiles.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.BareTangent

open TorusFlow MovingFrame Scales FrameChain LayerScale
open OldFlow (samples CommonGrowth)
open OldField (rowVelocity PlateauPrefix tube)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {α e b first c C c' C' S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}

theorem probe_radius {q h r w g : ℝ}
    (hq : 4 ≤ q) (hw : 0 < w) (h₀ : 0 ≤ h) (hg : 1 ≤ 2*g)
    (hh : h*q^5 ≤ r) (hs : w*r ≤ 1) :
    w/g*h ≤ 1 := by
  have hg' : 0 < g := by linarith
  have hq' := (show 2 ≤ q by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ q) (by decide : 5 ≠ 0))
  have hh' := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hq' h₀).trans hh) hw.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hg']
  linarith only [hh',hs,hg]

theorem eventually_trial (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m)
    (hc : 0 < c) (C C' floor : ℝ) (M : ℕ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ first : ℝ, 0 < first → L b 0 ^ (-floor) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : TrialUpdate.Trials W α b first c C)
        (B : ℝ) (n : ℕ) (y : ℕ → Stage b) {c' R S : ℝ},
        Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first (lengths y) j) →
        ∀ (h₀ : 0 < S) (hS : S ≤ T b), 1 ≤ R → ∀ i (hi : i ≤ n),
        PlateauPrefix ha hu B n z y i R S →
        let F := (y i).F
        let q := Q b (i+1)
        let D := exp (α/100 * √(L b i))
        let r := D*q^1000
        let f := seed φ (w b i) r
        let core := Metric.closedBall (0:Point) (w b i*r)
        let U := rowVelocity ha hu B n z y i
        let u := wind_regular ha hu B n z y hi h₀ hS
        ∀ (P : ℝ → Set Point) (V : Velocity),
          CommonGrowth (samples U V P) F.g 0 S (q^5) →
          (∀ t ∈ Icc 0 S, Convex ℝ (P t) ∧ P t ⊆ tube first R y M i t) →
          (∀ t : Icc 0 S, transported u core t ⊆ P t ∧
            transported u core t ⊆ Metric.closedBall 0 1) →
          let a := LayerScale.amplitude α b first (lengths y) (i+1)
          let K := moving F α (w b i) (Causal.Observed.cutoff α b i) a
          bareEstimate K u a q m f (copies core) (profile K u f ⌈q^m⌉₊) := by
  obtain ⟨K',_,hrow⟩ := OldField.row_control ha hu hc C C' floor M
  filter_upwards [eventually_bare ha hu hφ he hgev hm,eventually_size ha hu,
    OldField.eventually_probe ha hu m,hrow] with b hbare hsize hprobe hcontrol
  intro first hf hfloor W z B n y c' R S hg heq h₀ hS hR i hi hp F q D r f core U u P V hG ht hx a K
  have hj := hcontrol first hf hfloor W z B n y hg heq hS hR i hi hp
  let h := exp ((L b i)^(1/3:ℝ))
  let ρ := exp (-(α/200)*√(L b i))
  let N := 41 + ⌈q^m⌉₊
  have hj' (t : Icc 0 S) (x : Point) (hxt : x ∈ P t) :
      ScaledJets (U t) x (w b i/F.g t) (q^6) ρ N :=
    scaledJets_exp ((hj t t.property).2 x ((ht t t.property).2 hxt)).2
  have hd (t : Icc 0 S) (x : Point) (hxt : x ∈ P t) :
      fderiv ℝ (U t) x ∈ samples U V P t ∧ traceless (fderiv ℝ (U t) x) :=
    ⟨Or.inl ⟨x,hxt,rfl⟩,(hj t t.property).1.trace x⟩
  have hsmall (t : Icc 0 S) : (w b i / F.g t) * h ≤ 1 := by
    have hgt : 1 ≤ 2*F.g t := by
      rw [← F.g_zero]
      exact hg.ratio i hi 0 t le_rfl t.property.1 (t.property.2.trans hS)
    exact probe_radius (hsize i).1 (w_pos b i) (exp_pos _).le hgt
      (hprobe i).2.2.1 (hsize i).2.2.1
  obtain ⟨hc',hj''⟩ := OldField.probe_chords (S := core) u
    (show 2 ≤ N by unfold N; omega) hsmall (fun t => (ht t t.property).1)
    (fun t => (hx t).1) (fun t x hxt => by
      simpa [Metric.mem_closedBall] using (hx t).2 hxt) hd hj'
  exact hbare i F hS u (wind_family ha hu B n z y hi hS)
    (fun t ht' => (hj t ht').1.odd)
    (fun t ht' => hg.ratio i hi t (T b) ht'.1 (ht'.2.trans hS) le_rfl) hG hc' hj''

end GsqgSingular.BareTangent
