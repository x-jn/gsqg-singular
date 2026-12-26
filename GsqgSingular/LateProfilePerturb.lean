/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileMoving
public import GsqgSingular.GlobalEnergyTransport
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Replacing the prepared exterior wind by its measured value

Only the difference of the old fields is estimated. The young
velocity is the same on both sides and may be large. Derivatives
of the old-field error outside the vertical strip are not needed.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates
open BareGlue (JetBound PlaneBound advect advect_regular)

variable {n : ℕ} {A B R M H α d ν : ℝ} {g p : Field}
    {U V O Y : Point → Point}

theorem perturbation (hu : ContDiff ℝ n U)
    (hg : ContDiff ℝ (n+1:ℕ) g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ k ≤ n, ∀ x : Point, |x.1| ≤ R → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ k U x‖ ≤ A)
    (hf : PlaneBound (n+1) g B)
    (hz : ∀ x : Point, 2 < |x.2| → g x = 0) :
    JetBound R n (advect U g) (2^n*B*A) := by
  intro w hw x hx
  by_cases hy : |x.2| ≤ 2
  · have hx' : |x.1| ≤ R := (norm_fst_le x).trans hx
    have hd := hg.fderiv_right (m := n) (by simp)
    have hw' : (w.length : ℕ∞ω) ≤ n := by exact_mod_cast hw
    refine (jet_estimate w ((advect_regular hu hg).of_le hw') x).trans
      ((norm_iteratedFDeriv_clm_apply hd hu x hw').trans ?_)
    calc
      _ ≤ ∑ i ∈ Finset.range (w.length+1), (w.length.choose i : ℝ) * B * A := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (hf (i+1) (Nat.succ_le_succ (hi'.trans hw)) x) (Nat.cast_nonneg _))
          (hc _ ((Nat.sub_le _ _).trans hw) _ hx' hy) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,
          Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw) hB) hA
  · have he : g =ᶠ[𝓝 x] (0 : Field) := by
      filter_upwards [(continuous_snd.abs.continuousAt (x := x)).eventually
        (lt_mem_nhds (lt_of_not_ge hy))] with y hy'
      exact hz y hy'
    have hu' : advect U g =ᶠ[𝓝 x] (0 : Field) := by
      filter_upwards [he.eventuallyEq_nhds] with y hy'
      simp [advect,hy'.fderiv_eq]
    rw [GlobalEnergy.jet_local hu',GlobalEnergy.jet_zero,Pi.zero_apply,abs_zero]
    positivity

theorem wind_identity (α d ν : ℝ) (V U O Y : Point → Point) (g p : Field) :
    BareGlue.material α d ν (O+V+Y) g p =
      BareGlue.material α d ν (O+U+Y) g p - advect (U-V) g := by
  funext x
  simp only [BareGlue.material,advect,Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  abel

theorem wind_cost (hM : 1 ≤ M) (hB : 64*B ≤ M) :
    exp (-2000*M) + 2^6*B*exp (-50000*M) ≤ exp (-240*M) := by
  have hC : 2^6*B ≤ exp M := by
    refine le_trans ?_ (add_one_le_exp _)
    norm_num
    linarith
  have h₁ := mul_le_mul_of_nonneg_right hC (exp_pos (-50000*M)).le
  rw [← exp_add] at h₁
  have h₂ := h₁.trans (exp_le_exp.mpr (by linarith : M + -50000*M ≤ -2000*M))
  have h₃ : 2 ≤ exp M := (show 2 ≤ M+1 by linarith).trans (add_one_le_exp _)
  calc
    _ ≤ 2*exp (-2000*M) := by linarith only [h₂]
    _ ≤ exp M * exp (-2000*M) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem measured (hM : 1 ≤ M) (hB : 0 ≤ B) (hcost : 64*B ≤ M)
    (hR : 2*R ≤ H)
    (hu : ContDiff ℝ (6:ℕ) U) (hv : ContDiff ℝ (6:ℕ) V)
    (hg : ContDiff ℝ (7:ℕ) g)
    (hc : ∀ k ≤ 8, ∀ x : Point, |x.1| ≤ H → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ k U x - iteratedFDeriv ℝ k V x‖ ≤ exp (-50000*M))
    (hf : PlaneBound 7 g B)
    (hz : ∀ x : Point, 2 < |x.2| → g x = 0)
    (hr : ContDiff ℝ (6:ℕ) (BareGlue.material α d ν (O+U+Y) g p))
    (herr : GlobalEnergy.SupBound 1 6 (BareGlue.material α d ν (O+U+Y) g p) (exp (-2000*M))) :
    ContDiff ℝ (6:ℕ) (BareGlue.material α d ν (O+V+Y) g p) ∧
      JetBound (2*R) 6 (BareGlue.material α d ν (O+V+Y) g p) (exp (-240*M)) := by
  have hh : JetBound (2*R) 6 (BareGlue.material α d ν (O+U+Y) g p) (exp (-2000*M)) :=
    fun w hw x _ => herr w hw x
  have hb : JetBound (2*R) 6 (advect (U-V) g) (2^6*B*exp (-50000*M)) := by
    refine perturbation (hu.sub hv) hg (exp_pos _).le hB ?_ hf hz
    intro k hk x hx hy
    have hk' : (k : ℕ∞ω) ≤ (↑(6:ℕ) : ℕ∞ω) := by exact_mod_cast hk
    rw [iteratedFDeriv_sub_apply (hu.of_le hk').contDiffAt (hv.of_le hk').contDiffAt]
    exact hc k (by omega) x (hx.trans hR) hy
  rw [wind_identity α d ν V U O Y g p]
  have hd := advect_regular (hu.sub hv) hg
  exact ⟨hr.sub hd,(hh.sub hb hr hd).mono (wind_cost hM hcost)⟩

/-- The constants in the wind replacement only depend on the fixed
graph bound, density and exponents. In particular there is no cost
depending on the size of the young velocity. -/
theorem measured_profile {C e : ℝ} {φ : ℝ → ℝ}
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) (hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∀ {I : Set ℝ} {Z : Event → ℝ} {lam : ℝ → ℝ}
      {t α d ν : ℝ} {U V O Y : Point → Point},
      let H := PacketBudget.boxSize α l
      let M := PacketBudget.mass C l
      let W := scalarPath (signedDensity φ) lam Z
      let p := fun z => derivWithin (fun s => W s z) I t
      let err := defect I ν (O+U+Y) (EarlyKernel.Kd α d (W t)) W t
      Admissible e I (signedDensity φ) Z → t ∈ I → Thin e Z t →
      Bounded (domain e) 7 B (rescale Z t (lam t)) →
      ContDiff ℝ (6:ℕ) U → ContDiff ℝ (6:ℕ) V →
      (∀ k ≤ 8, ∀ x : Point, |x.1| ≤ H → |x.2| ≤ 2 →
        ‖iteratedFDeriv ℝ k U x - iteratedFDeriv ℝ k V x‖ ≤ exp (-50000*M)) →
      ContDiff ℝ (6:ℕ) err → GlobalEnergy.SupBound 1 6 err (exp (-2000*M)) →
      let s := BareGlue.material α d ν (O+V+Y) (W t) p
      ContDiff ℝ (6:ℕ) s ∧ JetBound (2*StripTimes.width α l) 6 s (exp (-240*M)) := by
  obtain ⟨D,hD,hf⟩ := spatial_estimate h he he' 6 hB
  filter_upwards [(PacketBudget.tendsto_mass hC).eventually_ge_atTop (64*D),
    StripTimes.tendsto_q.eventually_ge_atTop 2] with l hcost hq
  intro I Z lam t α d ν U V O Y H M W p err A ht hz hreg hu hv hc hr herr s
  obtain ⟨hg,hb⟩ := hf I Z lam t A ht hreg
  have hR : 2 * StripTimes.width α l ≤ H := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hq.trans
      (Real.self_le_rpow_of_one_le (StripTimes.q_ge_one l) (by norm_num : (1:ℝ) ≤ 1000)))
      (StripTimes.width_pos _ _).le
  exact measured (O := O) (Y := Y) (p := p) (α := α) (d := d) (ν := ν)
    (PacketBudget.mass_ge hC.le l) hD hcost hR hu hv hg hc hb
    (fun x hx => exterior (lam := lam) A hz x (by linarith)) hr herr

end GsqgSingular.LateProfile.Plane
