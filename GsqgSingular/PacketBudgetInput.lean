/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTensorSum

@[expose] public section

/-!
# The actual product of masked input differences

For a fixed tuple of horizontal modes the spatial cutoff is inserted
before taking the graph differences. This constructs the Fourier
expansion of the integrand at every displacement, using the phases at
both ends of each difference. No cutoff is inserted in the profile.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple phased delta modeDensity)
variable {ι : Type*} [Fintype ι] {G : Grid} {C : ℤ → ℂ} {a m : ℕ} {K ρ ε : ℝ}

def slot (η : ℝ → ℂ) (j : ℕ) (k : ℝ) (u : Jet (domain ε) m) (x y : ℝ) :=
  GraphKernel.phase (k*x) * η x^j * value 0 u y

def slotMode (G : Grid) (C : ℤ → ℂ) (j : ℕ) (ω k : ℝ) (u : Jet (domain ε) m)
    (x y : ℝ) (z : Point) (n : ℤ) :=
  maskPower C j n * phased ω x y 0 (fun _ => u) (k+G.freq n) z

theorem phase_split (k q x : ℝ) :
    GraphKernel.phase ((k+q)*x) = GraphKernel.phase (k*x) * GraphKernel.phase (q*x) := by
  simp only [GraphKernel.phase,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem slot_series (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (j : ℕ)
    (ω k : ℝ) (u : Jet (domain ε) m) (x y : ℝ) (z : Point) :
    let U := slotMode G C j ω k u x y z
    let f := slot (expansion G C) j k u
    Summable (fun n => ‖U n‖) ∧ HasSum U (f x y - f (x-ω*z.1) (y-z.2)) := by
  intro U f
  have h (X Y : ℝ) := ((maskPower_series hK hρ hc (fun _ => rfl) j X).mul_left
    (GraphKernel.phase (k*X))).mul_right (value 0 u Y)
  have hh := maskPower_cost hK hρ hc le_rfl j
  have hn : Summable fun n => ‖maskPower C j n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      le_mul_of_one_le_left (norm_nonneg _) (gridWeight_one G a hK hρ n)) hh.1
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hn.mul_right (‖value 0 u y‖ + ‖value 0 u (y-z.2)‖)),?_⟩
  · intro n
    unfold U slotMode phased
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
    simp only [norm_mul,GraphKernel.norm_phase,one_mul]
  · refine ((h x y).sub (h (x-ω*z.1) (y-z.2))).congr_fun fun n => ?_
    simp only [U,slotMode,phased,phase_split]
    ring

def maskedDensity (T : Tuple ι m) (η : ℝ → ℂ) (j : ι → ℕ) (x y : ℝ) (z : Point) :=
  GraphKernel.coefficient (Fintype.card ι - 1) T.α T.c T.χ T.q y z *
    ∏ i, (slot η (j i) (T.k i) (T.u i) x y -
      slot η (j i) (T.k i) (T.u i) (x-T.ω*z.1) (y-z.2))

def modalDensity (T : Tuple ι m) (G : Grid) (C : ℤ → ℂ) (j : ι → ℕ)
    (x y : ℝ) (v : ι → ℤ) (z : Point) :=
  let k := T.k + jointShift G v
  (GraphKernel.phase ((∑ i, k i)*x) * jointCoefficient C j v) *
    modeDensity T.α T.c T.χ T.q T.ω k (fun i => value 0 (T.u i)) y z

theorem masked_density_series (T : Tuple ι m)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hc : Summable (windowCost G a K ρ C))
    (j : ι → ℕ) (x y : ℝ) (z : Point) :
    HasSum (fun v => modalDensity T G C j x y v z)
      (maskedDensity T (expansion G C) j x y z) := by
  have h (i) := slot_series hK hρ hc (j i) T.ω (T.k i) (T.u i) x y z
  have hs := (tensor_series (fun i => (h i).1) (fun i => (h i).2)).2
  refine (hs.mul_left (GraphKernel.coefficient (Fintype.card ι - 1) T.α T.c T.χ T.q y z)
    ).congr_fun fun v => ?_
  simp only [slotMode,GraphKernel.phased_eq,Finset.prod_mul_distrib,modalDensity,
    GraphKernel.phase_sum,modeDensity,jointCoefficient,jointShift,Pi.add_apply]
  ring

end GsqgSingular.PacketBudget
