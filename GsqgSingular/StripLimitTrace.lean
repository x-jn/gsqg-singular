/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimit
public import GsqgSingular.Rescale

@[expose] public section

/-!
# Velocity traces from finite strip majorants

The velocity is identified by its periodic Fourier law. The resulting
uniform estimates hold on the entire lift and pass to one maximal solution.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α T c R : ℝ} {a : Amplitude} {q : Profile} {δ : ℕ → ℝ}
variable {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
variable {J : Set ℝ} {B : ℕ → ℝ} {D : ℝ → ℕ → ℝ}

private theorem law_add {f h : Field} {v w : Point → Point}
    (hf : Continuous f) (hh : Continuous h) (hv : Continuous v) (hw : Continuous w)
    (hl : VelocityLaw α f v) (hk : VelocityLaw α h w) :
    VelocityLaw α (fun x => f x + h x) (fun x => v x + w x) := by
  intro k
  simp only [Prod.fst_add, Prod.snd_add, FourierDeriv.fourier_add hf hh,
    FourierDeriv.fourier_add hv.fst hw.fst, FourierDeriv.fourier_add hv.snd hw.snd,
    (hl k).1, (hl k).2, (hk k).1, (hk k).2, mul_add, and_self]

/-- The linear combination of strip velocities satisfies the exact constitutive law,
including the zero frequency. -/
theorem velocity_sum_law (hu : α ≤ 2) (s : Finset ℕ) (b : ℕ → ℝ) (v : ℕ → Field)
    (hv : ∀ i ∈ s, SmoothPeriodic (v i)) :
    Continuous (fun x => ∑ i ∈ s, b i * v i x) ∧
    Continuous (fun x => ∑ i ∈ s, b i • Synthesis.velocity α (v i) x) ∧
    Periodic (fun x => ∑ i ∈ s, b i • Synthesis.velocity α (v i) x) ∧
    VelocityLaw α (fun x => ∑ i ∈ s, b i * v i x)
      (fun x => ∑ i ∈ s, b i • Synthesis.velocity α (v i) x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, continuous_const, fun _ _ => rfl, fun k => by simp [fourier]⟩
  | @insert i s hi ih =>
    have h := hv i (Finset.mem_insert_self _ _)
    obtain ⟨hc, hC, hp, hl⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    have h₁ : Continuous (b i • v i) := h.1.continuous.const_smul _
    have h₂ : Continuous (b i • Synthesis.velocity α (v i)) :=
      (Synthesis.velocity_smooth hu h).continuous.const_smul _
    simp only [Finset.sum_insert hi]
    refine ⟨h₁.add hc, h₂.add hC, fun x k => ?_,
      law_add h₁ hc h₂ hC (Rescale.velocity_smul (b i) (Synthesis.velocity_law hu h)) hl⟩
    exact congrArg₂ (· + ·) (congrArg (fun z : Point => b i • z)
      (Synthesis.velocity_periodic α (v i) x k)) (hp x k)

theorem Expansion.velocity (he : Expansion T a q θ) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Point) :
    u n t x = ∑ i ∈ Finset.range (n+1), a n i • Synthesis.velocity α (q n i t) x := by
  obtain ⟨_, hc, hp, hl⟩ := velocity_sum_law hu (Finset.range (n+1)) (a n)
    (fun i => q n i t) (fun i hi =>
      he.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht)
  rw [← funext (he.2 n t ht)] at hl
  exact congrFun (FourierUnique.velocity_unique (EnergyUnique.velocity_slice (hs n) ht).continuous
    hc ((hs n).velocityPeriodic t ht) hp ((hs n).law t ht) hl) x

theorem VelocitySeries.uniform (hv : VelocitySeries α T a q J B D)
    (hu : α ≤ 2) (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    ∀ n, ∀ t ∈ Ico 0 T, ∀ x, ‖u n t x‖ ≤ ∑' i, |B i| := by
  intro n t ht x
  rw [he.velocity hu hs n (Ico_subset_Icc_self ht)]
  refine norm_sum_le_series _ hv.1.1 _ fun i hi => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact hv.1.2 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht x

theorem VelocitySeries.holder (hv : VelocitySeries α T a q J B D)
    (hu : α ≤ 2) (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ) :
    ∀ β ∈ J, ∀ n, ∀ t ∈ Ico 0 T, ∀ x y,
      dist (u n t x) (u n t y) ≤ (∑' i, |D β i|) * dist x y ^ β := by
  intro β hβ n t ht x y
  rw [he.velocity hu hs n (Ico_subset_Icc_self ht),
    he.velocity hu hs n (Ico_subset_Icc_self ht), dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hn : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hv.2 β hβ).1.abs.sum_le_tsum (Finset.range (n+1)) (fun _ _ => abs_nonneg _)) hn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact ((hv.2 β hβ).2 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t ht x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) hn)

/-- A centered datum with exact lifetime T and continuous terminal velocity,
including convergence in all strictly weaker Hölder seminorms. -/
theorem extract_velocity_trace (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hR : 0 < R)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n)) (he : Expansion T a q θ)
    (hi : InitialJets a q) (hp : PrefixJets T a q) (hd : LastDrop α T c R a q δ)
    (hj : ∃ β ∈ J, 0 < β) (hv : VelocitySeries α T a q J B D) :
    ∃ f : Smooth, BlowupAt α T (center f.val) ∧
      ∃ ψ w, Maximal α (center f.val) ψ w ∧ Diverges α ψ T ∧
        ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Point)) ∧
        (∀ t ∈ Icc 0 T, Periodic (w t)) ∧
        (∀ t ∈ Icc 0 T, speedSqMean (w t) ≤ 2 * (∑' i, |B i|) ^ 2) ∧
        Tendsto (fun t => speedSqMean (w t)) (𝓝[<] T) (𝓝 (speedSqMean (w T))) ∧
        (∀ t ∈ Icc 0 T, ∀ x, ‖w t x‖ ≤ ∑' i, |B i|) ∧
        (∀ β ∈ J, ∀ t ∈ Icc 0 T, ∀ x y,
          dist (w t x) (w t y) ≤ (∑' i, |D β i|) * dist x y ^ β) ∧
        TendstoUniformly w (w T) (𝓝[<] T) ∧
        ∀ β ∈ J, ∀ γ : ℝ, 0 ≤ γ → γ < β → SmoothTrace.SeminormLimit T γ w (w T) :=
  SmoothTrace.extract_velocity_trace hα hu.le (hi.bounded hs he) hs (hp.bounded hs he)
    (hd.terminal_energy hα hu hc hR hs he) (hv.uniform hu.le hs he)
    (A := fun β => ∑' i, |D β i|) hj (hv.holder hu.le hs he)

end GsqgSingular.StripLimit
