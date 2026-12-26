/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepInitial
public import GsqgSingular.Horizontal.LatticeSelect

@[expose] public section

/-!
# Projected lattice response

Only the response is truncated. The potentials used for the input
bound may have unrestricted support. This is the lattice operator in
the moving correction, on both the active and the common intervals.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid height below_cap)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s u L P f Q S H C D : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}

def labels (G : Grid) (K : ℝ) : Set ℤ := {j | j ≠ 0 ∧ |G.freq j| ≤ K}

theorem label_height (G : Grid) {K : ℝ} (hK : 0 ≤ K) (j : ℤ) (hj : j ∈ labels G K) :
    height (ENNReal.ofReal K) (G.freq j) = |G.freq j| := below_cap G hK j hj

theorem label_neg (G : Grid) (K : ℝ) (j : ℤ) :
    -j ∈ labels G K ↔ j ∈ labels G K := by simp [labels]

theorem label_freq {G : Grid} {K : ℝ} {j : ℤ} (hj : j ∈ labels G K) : G.freq j ≠ 0 := by
  intro h
  exact hj.1 (G.freq_injective (h.trans G.freq_zero.symm))

abbrev Family (ε : ℝ) (M : ℕ) (s : ℝ) := ℝ → Course ε M s → Course ε M s

theorem labels_finite (G : Grid) (K : ℝ) : (labels G K).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K * G.N)
  refine (Set.finite_Icc (-(n:ℤ)) n).subset ?_
  intro j hj
  have h : |(j:ℝ) / G.N| ≤ K := hj.2
  have hG : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  rw [abs_div,abs_of_pos hG] at h
  have hh := ((div_le_iff₀ hG).mp h).trans hn.le
  exact abs_le.mp (by exact_mod_cast hh : |j| ≤ (n:ℤ))

variable (G : Grid) (K : ℝ) (F : Family ε M s) (N N' : ℤ → Course ε M s)

def projected (j : ℤ) : Course ε M s :=
  (labels G K).indicator (fun i => F (G.freq i) (N i)) j

def latticePath (u : ℝ) (j : ℤ) : Course ε M u :=
  common u (projected G K F N j)

theorem projected_in {j : ℤ} (hj : j ∈ labels G K) :
    projected G K F N j = F (G.freq j) (N j) := indicator_of_mem hj _

theorem projected_out {j : ℤ} (hj : j ∉ labels G K) :
    projected G K F N j = 0 := indicator_of_notMem hj _

theorem lattice_in {j : ℤ} (hj : j ∈ labels G K) (u : ℝ) :
    latticePath G K F N u j = common u (F (G.freq j) (N j)) := by
  rw [latticePath,projected_in _ _ _ _ hj]

theorem lattice_out {j : ℤ} (hj : j ∉ labels G K) (u : ℝ) :
    latticePath G K F N u j = 0 := by
  rw [latticePath,projected_out _ _ _ _ hj,common_zero]

theorem projected_eq (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y) (j : ℤ) :
    projected G K F N j = F (G.freq j) ((labels G K).indicator N j) := by
  by_cases hj : j ∈ labels G K
  · rw [projected_in _ _ _ _ hj,indicator_of_mem hj]
  · rw [projected_out _ _ _ _ hj,indicator_of_notMem hj]
    simpa only [sub_self] using (hsub (G.freq j) 0 0).symm

theorem lattice_sub (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y) (u : ℝ) (j : ℤ) :
    latticePath G K F (N-N') u j = latticePath G K F N u j - latticePath G K F N' u j := by
  by_cases hj : j ∈ labels G K
  · rw [lattice_in _ _ _ _ hj,lattice_in _ _ _ _ hj,lattice_in _ _ _ _ hj,
      Pi.sub_apply,hsub,common_sub]
  · rw [lattice_out _ _ _ _ hj,lattice_out _ _ _ _ hj,lattice_out _ _ _ _ hj,sub_zero]

theorem lattice_response {w : StripProfile α ε φ} {δ : ℝ} {T : Schedule s 0 δ}
    (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y)
    (he : ∀ k N, IsResponse w T k N (F k N)) (j : ℤ) :
    IsResponse w T (G.freq j) ((labels G K).indicator N j) (projected G K F N j) := by
  rw [projected_eq G K F N hsub]
  exact he _ _

theorem lattice_real (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (hne : ∀ j, N (-j) = barPath (N j)) (u : ℝ) (j : ℤ) :
    latticePath G K F N u (-j) = barPath (latticePath G K F N u j) := by
  by_cases hj : j ∈ labels G K
  · have hn := (label_neg G K j).mpr hj
    rw [lattice_in _ _ _ _ hn,lattice_in _ _ _ _ hj,G.freq_neg,hne j,hb,common_bar]
  · have hn := mt (label_neg G K j).mp hj
    rw [lattice_out _ _ _ _ hn,lattice_out _ _ _ _ hj,barPath_zero]

theorem lattice_odd (hs : s ≤ 0)
    (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (ho : ∀ k X, EvenPotential X → OddCoefficient (F k X))
    (hne : ∀ j, N (-j) = barPath (N j)) (hev : ∀ j, EvenPotential (N j))
    (u : ℝ) (j : ℤ) (t : Icc u 0) (y : ℝ) (hy : y ∈ domain ε) :
    Horizontal.value 0 (latticePath G K F N u (-j) t) (-y) =
      -Horizontal.value 0 (latticePath G K F N u j t) y := by
  rw [lattice_real G K F N hb hne,barPath_apply,value_bar]
  by_cases hj : j ∈ labels G K
  · rw [lattice_in _ _ _ _ hj,common_odd hs u (ho _ _ (hev j)) t y hy]
    simp
  · rw [lattice_out _ _ _ _ hj]
    simp [Horizontal.value,rep_zero]

theorem lattice_high (hz : ∀ k X, 7/2 < |k| → extend (F k X) s = 0)
    (j : ℤ) (hj : 7/2 < |G.freq j|) : extend (projected G K F N j) s = 0 := by
  by_cases hi : j ∈ labels G K
  · rw [projected_in _ _ _ _ hi,hz _ _ hj]
  · rw [projected_out _ _ _ _ hi,extend_zero,Pi.zero_apply]

variable (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {V : ℝ} {a i : ℤ → ℝ} {A : ℤ → ℕ → ℝ}

def movingMass (L P f Q S H : ℝ) (b c : ℕ) (k : ℝ) (X : Course ε M (-(Q^2))) :=
  graphIntegrand (energyMap w σ M) L (movingRadius f P Q S)
    (movingV L Q H S b) (movingJ α L Q H S c) k X

theorem moving_sum (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hS : S ≤ V*L^41) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : ∀ j, 0 ≤ a j ∧ 0 ≤ i j ∧ ∀ r ≤ M, 0 ≤ A j r)
    (hin : Summable (fun j => price M L P D (G.freq j) (a j) (i j) (A j)))
    (h : ∀ j ∈ labels G K,
      MovingEstimates w σ L P f Q S H b c C D (G.freq j) (a j) (i j) (A j)
        (F (G.freq j) (N j))) :
    let X := latticePath G K F N (-(Q^2))
    Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X j)) ∧
      (∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j)) ≤
        cost M C V * ∑' j, price M L P D (G.freq j) (a j) (i j) (A j) := by
  intro X
  refine lattice_step (u := -(Q^2)) (s := labels G K) (ξ := G.freq)
    (S := S) (U := V) (C := C) (P := P) (D := D)
    (g := a) (A := A) (b := i) (F := X) (ι := energyMap w σ M)
    (ρ := movingRadius f P Q S) (v := movingV L Q H S b) (w := movingJ α L Q H S c)
    (neg_nonpos.mpr (sq_nonneg _)) hL hM hp hS hC hD hn hin ?_ ?_
  · exact fun j hj => lattice_out G K F N hj _
  · intro j hj
    have hx : X j = common (-(Q^2)) (F (G.freq j) (N j)) := lattice_in G K F N hj _
    rw [hx]
    exact h j hj

theorem moving_sum_difference (hL : 2 ≤ L) (hM : (M:ℝ)+1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hS : S ≤ V*L^41) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsub : ∀ k X Y, F k (X-Y) = F k X - F k Y)
    (hn : ∀ j, 0 ≤ a j ∧ 0 ≤ i j ∧ ∀ r ≤ M, 0 ≤ A j r)
    (hin : Summable (fun j => price M L P D (G.freq j) (a j) (i j) (A j)))
    (h : ∀ j ∈ labels G K,
      MovingEstimates w σ L P f Q S H b c C D (G.freq j) (a j) (i j) (A j)
        (F (G.freq j) (N j-N' j))) :
    let X := latticePath G K F N (-(Q^2))
    let X' := latticePath G K F N' (-(Q^2))
    Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (X j-X' j)) ∧
      (∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j-X' j)) ≤
        cost M C V * ∑' j, price M L P D (G.freq j) (a j) (i j) (A j) := by
  have hc := moving_sum G K F (N-N') w σ hL hM hp hS hC hD hn hin h
  dsimp only at hc ⊢
  simpa only [lattice_sub G K F N N' hsub] using hc

end GsqgSingular.WeightedStep
