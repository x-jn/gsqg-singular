/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxisChain
public import GsqgSingular.CausalObservedClose

@[expose] public section

/-!
# A common direction of strain

The estimate on a recovered profile must be relative to the current
speed. The absolute projection tolerance can be too large at the
beginning of a strip. Retaining the width factor in the comparison
gives the relative error uniformly in the truncation.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open Scales MovingFrame PV PV.Convolution FrameChain FiniteHistory

variable {α b m a δ A c C ε D : ℝ} {M : Mat} {q : Field} {e z : Point}

theorem upper_entry_bound (M : Mat) : |(M (0,1)).1| ≤ ‖M‖ := by
  have he : ‖((0,1) : Point)‖ = 1 := by simp [Prod.norm_def]
  exact (norm_fst_le _).trans ((M.le_opNorm _).trans_eq (by rw [he,mul_one]))

theorem rotated_upper (he : dot e e = 1) (hv : |e.2| ≤ ε) (hn : ‖M‖ ≤ D) :
    (M (0,1)).1 - 4*ε*D ≤ (rotation e (M (transpose e (0,1)))).1 := by
  have he₁ : |e.1| ≤ 1 := (norm_fst_le _).trans (FirstStretch.unit_norm he)
  have he₂ : |e.2| ≤ 1 := (norm_snd_le _).trans (FirstStretch.unit_norm he)
  have h₁ : ‖M (1,0)‖ ≤ D := (M.le_opNorm _).trans (by simpa [Prod.norm_def] using hn)
  have h₂ : ‖M (0,1)‖ ≤ D := (M.le_opNorm _).trans (by simpa [Prod.norm_def] using hn)
  have hb {w x : ℝ} (hw : |w| ≤ 1) (hx : |x| ≤ D) : |w*e.2*x| ≤ ε*D := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hw).trans hv) hx
      (abs_nonneg _) ((abs_nonneg _).trans hv)
  have h₀ : transpose e (0,1) = (e.2,e.1) := by simp [transpose_apply,dot,J_apply]
  rw [h₀,rotation_apply,FlowJacobian.vector_components M (e.2,e.1)]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold dot at he
  linarith only [congrArg (fun r : ℝ => r*(M (0,1)).1) he,
    (abs_le.mp (hb he₂ ((norm_fst_le _).trans h₂))).2,
    (abs_le.mp (hb he₁ ((norm_fst_le _).trans h₁))).1,
    (abs_le.mp (hb he₂ ((norm_snd_le _).trans h₁))).2,
    (abs_le.mp (hb he₁ ((norm_snd_le _).trans h₂))).2]

theorem relative_budget (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ i, C * (accuracy m b i + comparison α b i ^ (-α)) ≤ ε := by
  filter_upwards [projection_budget ha hu hm (div_pos hC he)] with b hb i
  have hH : 1 ≤ 4 * H b (i+1) := by linarith only [one_le_H b (i+1)]
  have hT : tolerance b (i+1) ≤ 1 := by
    have hL := L_pos b (i+1)
    unfold tolerance FirstStretch.error
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Real.rpow_nonneg hL.le (1/10:ℝ)))]
  have hε := accuracy_pos m b i
  have hR := comparison_pos α b i
  have h := le_trans (le_mul_of_one_le_left (by positivity) hH) ((hb i).trans hT)
  rw [div_mul_eq_mul_div,div_le_iff₀ he,one_mul] at h
  exact h

theorem relative_gain (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ {δ a A : ℝ} {q : Field} {G : Mat} {i : ℕ},
      0 < δ → 0 ≤ a → SmoothPeriodic q → (∀ y, q y ∈ Icc 0 1) →
      (∀ y, radius y ≤ δ/2 → q y = 1) → Compares α b m A δ i q a G →
      ‖a • fderiv ℝ (Synthesis.velocity α q) 0 - G‖ ≤ ε * (a * δ^(-α)) := by
  obtain ⟨K,hK,hg⟩ := profile_gain ha hu
  filter_upwards [relative_budget ha hu hm hK he] with b hb
  intro δ a A q G i hδ h₀ hq hqb hqz hcomp
  obtain ⟨f,O,hO,hf,hfb,hfz,_,heq,rfl⟩ := hcomp
  have h := hg hδ (comparison_pos α b i) (comparison_le ha hu b i) (accuracy_pos m b i).le
    hO hq hf.continuous hqb hfb hqz hfz heq
  have hs (V W : Mat) : a • V - a • W = a • (V-W) := (_root_.smul_sub a V W).symm
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (hb i) (by positivity))) h₀).trans_eq
      (mul_left_comm _ _ _)

/-- Oscillation of the horizontal shear in a small Euclidean ball.
No positive order derivative of the scalar appears. -/
theorem near_upper (ha : 1 < α) (hu : α < 2) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧
      ∀ {δ : ℝ} {q : Field}, 0 < δ → SmoothPeriodic q →
      (∀ y, q y ∈ Icc 0 1) → (∀ y, radius y ≤ δ/2 → q y = 1) →
      ∀ z, radius z ≤ r * δ →
      |(fderiv ℝ (Synthesis.velocity α q) z (0,1)).1 -
        (fderiv ℝ (Synthesis.velocity α q) 0 (0,1)).1| ≤ ε * δ^(-α) := by
  obtain ⟨B,hB,h⟩ := plateau_scaled ha hu 2
  let C := 2*B*(1/2:ℝ)^(-α)
  have hC : 0 < C := by unfold C; positivity
  let r := min (1/8) (ε/C)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/8 := min_le_left _ _
  have hr'' : C*r ≤ ε := (le_div_iff₀' hC).mp (min_le_right _ _)
  refine ⟨r,hr,hr',?_⟩
  intro δ q hδ hq hb hp z hz
  have hh : 0 < δ/2 := by positivity
  have hv (y : Point) : |q y| ≤ (δ/2)^(-α) * (δ/2)^α := by
    rw [← Real.rpow_add hh,neg_add_cancel,Real.rpow_zero,abs_of_nonneg (hb y).1]
    exact (hb y).2
  have hlocal (y) (hy : y ∈ closedBall (0 : Point) (δ/8)) (w) (hw : radius (w-y) ≤ δ/2/4) :
      q w = q y := by
    rw [mem_closedBall_zero_iff] at hy
    rw [hp w (by linarith only [radius_le_twice w, norm_le_radius (w-y),
        norm_sub_norm_le w y, hy, hw]),hp y (by linarith only [radius_le_twice y,hy,hδ])]
  let V := Synthesis.velocity α q
  let g := fun y => (V y).1
  have hV : ContDiff ℝ ∞ V := Synthesis.velocity_smooth hu.le hq
  have hg : ContDiff ℝ ∞ g := hV.fst
  have hd (y) : fderiv ℝ g y (0,1) = (fderiv ℝ V y (0,1)).1 :=
    congrArg (fun D : Point →L[ℝ] ℝ => D (0,1))
      (hV.differentiable (by simp) y).hasFDerivAt.fst.fderiv
  have hD (y) (hy : y ∈ closedBall (0 : Point) (δ/8)) :
      ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B*(δ/2)^(-α)/(δ/2) := by
    have heq : ‖fderiv ℝ (fderiv ℝ g) y‖ = ‖iteratedFDeriv ℝ 2 g y‖ :=
      ((norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one _)).symm
    rw [heq,le_div_iff₀' hh]
    have h' := h _ hh q hq _ hv y (hlocal y hy) false
    rw [show (↑(2:ℕ):ℝ)-1 = 1 by norm_num, Real.rpow_one] at h'
    exact h'
  have hzr : z ∈ closedBall (0 : Point) (δ/8) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius _).trans (hz.trans
      ((mul_le_mul_of_nonneg_right hr' hδ.le).trans_eq (by ring)))
  have hdiff := (convex_closedBall (0 : Point) (δ/8)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
    hD (mem_closedBall_self (by positivity)) hzr
  rw [sub_zero] at hdiff
  have hi := (fderiv ℝ g z - fderiv ℝ g 0).le_opNorm ((0,1) : Point)
  rw [show ‖((0,1) : Point)‖ = 1 by simp [Prod.norm_def],mul_one,Real.norm_eq_abs] at hi
  change |fderiv ℝ g z (0,1) - fderiv ℝ g 0 (0,1)| ≤ _ at hi
  rw [hd,hd] at hi
  refine (hi.trans hdiff).trans ?_
  calc
    _ ≤ B*(δ/2)^(-α)/(δ/2)*(r*δ) :=
      mul_le_mul_of_nonneg_left ((norm_le_radius _).trans hz) (by positivity)
    _ = C*r * δ^(-α) := by
      rw [show δ/2 = (1/2)*δ by ring,Real.mul_rpow (by norm_num) hδ.le]
      unfold C
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hr'' (by positivity)

theorem upper_sub {M N : Mat} {r : ℝ} (h : ‖M - N‖ ≤ r) :
    (N (0,1)).1 - r ≤ (M (0,1)).1 := by
  have h' : |(M (0,1)).1 - (N (0,1)).1| ≤ r := (upper_entry_bound _).trans h
  linarith only [(abs_le.mp h').1]

theorem gain_positive (hD : 0 < D) (he : dot e e = 1)
    (hv : |e.2| ≤ c/(32*D)) (hM : c/2 ≤ (M (0,1)).1) (hn : ‖M‖ ≤ D) :
    c/4 + c/8 ≤ (rotation e (M (transpose e (0,1)))).1 := by
  apply le_trans _ (rotated_upper he hv hn)
  rw [show 4*(c/(32*D))*D = c/8 by field_simp; ring]
  linarith

theorem upper_sum (A : ℕ → Mat) (n : ℕ) :
    ((∑ i ∈ Finset.range n, A i) (0,1)).1 = ∑ i ∈ Finset.range n, (A i (0,1)).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact congrArg (fun x : ℝ => x + (A n (0,1)).1) ih

open TrialUpdate (Trials Entry agrees phased rowLengths)

set_option maxHeartbeats 1400000 in
/-- Common direction on all the recovered balls. The sum at zero is
for the measured physical velocity, with a numerical lower constant
depending only on the range of the strip data. -/
theorem common_direction (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m)
    {d : WaveBounds} (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    {τ c₀ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window}
      {first S β D A : ℝ} {n : ℕ} (B : ℝ) (x : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → SmoothStability.Smooth → Prop}
      {v : ℕ → Trials Ω α b first c C → Stage b → Wave → SmoothStability.Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → phased Ω s v d α c C τ c₀ n o → agrees n o x →
      S ≤ T b → FiniteHistory.physical ha hu n B x S →
      let y := fun i => (o i).y x
      let q := strip ha hu.le B (T_pos b) n x
      let ν := LayerScale.rate α b (rowLengths o x)
      let δ := fun i t => RecoveryEnergy.span y first t i
      ∀ (W₁ P₁ : Path) (W : ℕ → Path), RecoveryEnergy.Seed ha hu B S β n x W₁ P₁ →
      RecoveryEnergy.Bounds ha hu B S D m n x y W →
      EqOn ((o 0).wave x).A (fun t =>
        fderiv ℝ (Synthesis.velocity α (first^α • W₁ t)) 0) (Icc 0 S) →
      (∀ i < n, ∀ t ∈ Icc 0 S, LaterProfile α b A i (((o (i+1)).wave x).A t) (W i t)) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 S, ∀ z, radius z ≤ δ i t / 2 → q i t z = 1) →
      ∀ t ∈ Icc 0 S,
        (∀ i ≤ n, ∀ z, radius z ≤ r * δ i t →
          d.lower/8 * ν i t ≤ (fderiv ℝ (Synthesis.velocity α
            (Schauder.amplitude x i • q i t)) z (0,1)).1) ∧
        d.lower/8 * (∑ i ∈ Finset.range (n+1), ν i t) ≤
          (fderiv ℝ (Clock.physicalVelocity ha hu.le B (datum n x) t) 0 (0,1)).1 := by
  let U := 2*(d.upper+2+d.shear)
  have hd₁ := hd.1
  have hU : 0 < U := by
    have := hd.2.1
    have := hd.2.2.2.2
    unfold U
    positivity
  have hε : 0 < d.lower/8 := by positivity
  obtain ⟨r,hr,hr',hnear⟩ := near_upper ha hu hε
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [relative_gain ha hu hm hε,Axis.vertical_eventually hd hc hC
    (zero_lt_one.trans ha) hu hτ hτ' hc₀ hc₀' (show 0 < d.lower/(32*U) by positivity)]
    with b hcomp hvert
  intro Ω first S β D A n B x s v o hf ho hx hS hp y q ν δ W₁ P₁ W hseed hbounds hA₁ hW hflat t ht
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.trans hS⟩
  have hpos (i : ℕ) (s) (hs : s ∈ Icc 0 (T b)) : 0 < rowLengths o x i s :=
    ((o i).y x).F.positive _ hs
  have hδ (i : ℕ) : 0 < δ i t := LayerScale.width_pos (b := b) (g := rowLengths o x) (i := i) hf (fun j _ => hpos j t ht')
  have h₀ (i) (hi : i ≤ n) : 0 < Schauder.amplitude x i := by
    rw [(hx _ hi).2]
    exact LayerScale.amplitude_pos hf (fun j _ => hpos j _ (right_mem_Icc.mpr (T_pos b).le))
  have hr₀ (i) (hi : i ≤ n) : Schauder.amplitude x i * δ i t ^ (-α) = ν i t := by
    rw [(hx _ hi).2]
    exact LayerScale.clock (b := b) (g := rowLengths o x) (i := i) α hf (fun j _ => hpos j _ (right_mem_Icc.mpr (T_pos b).le))
      (fun j _ => hpos j t ht')
  have hq (i : ℕ) : SmoothPeriodic (q i t) := strip_regular ha hu.le B (T_pos b) n x i ht'
  have hb (i : ℕ) : ∀ z, q i t z ∈ Icc 0 1 := strip_value ha hu.le B (T_pos b) n x i ht'
  let Dv := fun (i : ℕ) (z : Point) =>
    Schauder.amplitude x i • fderiv ℝ (Synthesis.velocity α (q i t)) z
  have hν (i) (hi : i ≤ n) : 0 < ν i t := by
    rw [← hr₀ i hi]
    exact mul_pos (h₀ i hi) (Real.rpow_pos_of_pos (hδ i) _)
  have he (i) (hi : i ≤ n) := hvert ho x i hi t ht'
  have hcenter (i) (hi : i ≤ n) : d.lower/4 * ν i t ≤ (Dv i 0 (0,1)).1 := by
    cases i with
    | zero =>
      have ha₀ : Schauder.amplitude x 0 = first ^ α :=
        (hx 0 hi).2.trans LayerScale.amplitude_zero
      have h₁ := (hA₁.trans (seed_eq ha hu.le B n x hS ha₀ (hseed.exact hp hf hS))) ht
      rw [matrix_sum ha hu.le B (T_pos b) n x 0 ht',Finset.sum_range_one] at h₁
      have h₁' : ((o 0).wave x).A t = Dv 0 0 := h₁
      rw [← h₁']
      change d.lower / 4 * 1 ≤ _
      linarith only [hd₁,(he 0 hi).2.1]
    | succ i =>
      have hi' := Nat.le_of_succ_le hi
      have hspeed : (y i).speed α i t = Schauder.amplitude x (i+1) * δ (i+1) t ^ (-α) :=
        speed_eq hf ht' hx hi
      obtain ⟨hw,hv,hz,hg,hmatrix⟩ := hW i hi t ht
      have hcompare := compares_of_moving ha hu (hδ (i+1)) ht' (y i) ((o (i+1)).wave x)
        (hq (i+1)).1.continuous hw hv hz hg (hbounds.2 i hi t ht) hmatrix hspeed
      have hgain := hcomp (hδ (i+1)) (h₀ (i+1) hi).le (hq (i+1)) (hb (i+1))
        (hflat (i+1) hi t ht) hcompare
      rw [hr₀ (i+1) hi] at hgain hspeed
      have hrot := gain_positive hU ((y i).F.unit _ ht') (he i hi').1
        (he (i+1) hi).2.1 (he (i+1) hi).2.2
      refine le_trans ?_ (upper_sub hgain)
      rw [increment,hspeed]
      change _ ≤ ν (i+1) t *
        (rotation ((y i).F.e t) (((o (i+1)).wave x).A t (transpose ((y i).F.e t) (0,1)))).1 - _
      linarith only [mul_le_mul_of_nonneg_left hrot (hν _ hi).le]
  constructor
  · intro i hi z hz
    rw [GlobalEnergy.velocity_smul hu.le (hq i),
      fderiv_const_smul ((Synthesis.velocity_smooth hu.le (hq i)).differentiable (by simp) z)]
    have hdiff := (abs_le.mp (hnear (hδ i) (hq i) (hb i) (hflat i hi t ht) z hz)).1
    have hleft := mul_le_mul_of_nonneg_left hdiff (h₀ i hi).le
    have hright : d.lower/4 * ν i t ≤ Schauder.amplitude x i *
        (fderiv ℝ (Synthesis.velocity α (q i t)) 0 (0,1)).1 := hcenter i hi
    change _ ≤ Schauder.amplitude x i * (fderiv ℝ (Synthesis.velocity α (q i t)) z (0,1)).1
    rw [← hr₀ i hi] at hright ⊢
    linarith only [hleft,hright]
  rw [total ha hu.le B (T_pos b) n x ht',← matrix_speed ha hu.le B (T_pos b) n x n ht',
    matrix_sum ha hu.le B (T_pos b) n x n ht',upper_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_right (show d.lower/8 ≤ d.lower/4 by linarith only [hd₁]) (hν _ hi').le).trans
    (hcenter i hi')

end GsqgSingular.Causal.Observed
