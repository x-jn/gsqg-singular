/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCurvature

@[expose] public section

/-!
# Passing the derivative modulus to the physical solution
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales LayerScale SmoothStability SmoothLimit StripLimit MovingFrame TorusFlow

variable {α b first c C r A D t P S : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

theorem Curvature.scale {a : ℝ} (ha : 0 < a) (he : a*P = S) (h : Curvature S v) :
    Curvature P (fun t => a • v (a*t)) := by
  intro x hx
  obtain ⟨r,hr,K,hK,h⟩ := h x hx
  refine ⟨r,hr,a*K,mul_pos ha hK,?_⟩
  intro t ht y hy z hz
  have h' := h (a*t) ⟨mul_nonneg ha.le ht.1,(mul_lt_mul_of_pos_left ht.2 ha).trans_eq he⟩
    y hy z hz
  have hm (M N : Mat) : a • (M-N) = a • M - a • N := _root_.smul_sub a _ _
  rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply,← hm,
    norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' ha.le

theorem derivative_sum (hu : α ≤ 2) (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    {a : Amplitude} (he : Expansion (T b) a q θ) (n : ℕ)
    (ht : t ∈ Icc 0 (T b)) (x : Point) :
    fderiv ℝ (u n t) x = ∑ i ∈ Finset.range (n+1), a n i •
      fderiv ℝ (Synthesis.velocity α (q n i t)) x := by
  let v := fun i => Synthesis.velocity α (q n i t)
  have hd (i) (hi : i ∈ Finset.range (n+1)) : DifferentiableAt ℝ (v i) x :=
    (Synthesis.velocity_smooth hu (he.1 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      t ht)).differentiable (by simp) _
  have hf : ∀ i ∈ Finset.range (n+1), DifferentiableAt ℝ (a n i • v i) x :=
    fun i hi => (hd i hi).const_smul _
  have hu' : u n t = fun x => ∑ i ∈ Finset.range (n+1), (a n i • v i) x :=
    funext fun x => he.velocity hu hs n ht x
  rw [hu',fderiv_fun_sum hf]
  exact Finset.sum_congr rfl fun i hi => fderiv_const_smul (hd i hi) (a n i)

theorem amplitudes_le (ha : 0 < α) (hf : 0 < first)
    (hg : ∀ n, Growth b c C n (g n)) :
    ∃ U : ℕ → ℝ, ∀ n i, i ≤ n → |amplitudes α b first g n i| ≤ U i := by
  refine ⟨fun i => match i with
    | 0 => first ^ α
    | j+1 => H b (j+1) * Real.exp (-(α*c) * L b j),?_⟩
  intro n i hi
  have hp : 0 < amplitudes α b first g n i :=
    amplitude_pos hf fun _ h => (hg n).pos (h.le.trans hi) (right_mem_Icc.mpr (T_pos _).le)
  rw [abs_of_pos hp]
  cases i with
  | zero => exact amplitude_zero.le
  | succ i => exact LayerScale.amplitude_le ha ((hg n).terminal i (Nat.le_of_succ_le hi)).1

theorem finite_curvature (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hj₄ : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) (hcl : Cluster (T b) q)
    (x : Point) (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ K > 0, ∀ n t, t ∈ Ico 0 (T b) → ∀ y ∈ closedBall x r,
      ∀ z ∈ closedBall x r, ‖fderiv ℝ (u n t) y - fderiv ℝ (u n t) z‖ ≤ K * dist y z := by
  obtain ⟨D,hD,hd⟩ := common_scale hj
  obtain ⟨J,_,hl⟩ := far_curvature ha hu
  obtain ⟨r,hr,k,hk⟩ := hcl x hx
  obtain ⟨B,hB⟩ := fixed_layer hf hg hj₄
  obtain ⟨U,hU⟩ := amplitudes_le (zero_lt_one.trans ha) hf hg
  have hv := (scalar_series ha hu hb hf he hg hD hd).1
  let G := holderMajorant α b first D (α-1)
  let F := fun i => if k ≤ i then J * (G i / r^α) / r
    else U i * |4 * pvConstant α * B i|
  have hF : Summable F := by
    rw [← summable_nat_add_iff k]
    have hg' : Summable (fun i => G (i+k)) := (summable_nat_add_iff _).mpr hv.1
    exact (((hg'.div_const (r^α)).mul_left J).div_const r).congr fun i =>
      (ite_eq_left (show k ≤ i+k by omega)).symm
  let K := ∑' i, |F i|
  have hK : 0 ≤ K := tsum_nonneg fun i => abs_nonneg _
  refine ⟨r,hr,K+1,by positivity,?_⟩
  intro n t ht y hy z hz
  have ht' := Ico_subset_Icc_self ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) dist_nonneg)
  rw [derivative_sum hu.le hs he n ht',derivative_sum hu.le hs he n ht',← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hF.abs.sum_le_tsum (Finset.range (n+1)) (fun _ _ => abs_nonneg _)) dist_nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hq := he.1 n i hi' t ht'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self (F i)) dist_nonneg)
  unfold F
  split_ifs with hki
  · exact hl hr hq (hv.2 n i hi' t ht [] (by simp)) (hk n i hki hi' t ht') y hy z hz
  have hm (a : ℝ) (M N : Mat) : a • (M-N) = a • M - a • N := _root_.smul_sub a _ _
  rw [← hm,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (hU n i hi') ((fixed_curvature ha hu hq (hB n i hi' t ht') y z).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)) (norm_nonneg _)
      ((abs_nonneg _).trans (hU n i hi'))

theorem gradient_limit (ha : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b))
    (ht : t ∈ Ico 0 (T b)) (x : Point) :
    Tendsto (fun n => fderiv ℝ (u (φ n) t) x) atTop (𝓝 (fderiv ℝ (v t) x)) := by
  obtain ⟨S,hts,hst⟩ := exists_between ht.2
  have hp := ht.1.trans_lt hts
  have hsol := hm.solves S hp
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hl.symm)
  have h' := Shift.solves_sub_const hsol (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext x; simp [center]] at h'
  let z : Icc 0 S := ⟨t,ht.1,hts.le⟩
  let p' : domain α S := ⟨p,_,v,h'⟩
  have hs' (n : ℕ) := Lifetime.restrict (hs (φ n)) hp hst.le
  let g' : ℕ → domain α S := fun n => ⟨f (φ n),θ (φ n),u (φ n),hs' n⟩
  have hg' : Tendsto g' atTop (𝓝 p') := tendsto_subtype_rng.mpr hc
  have he : SmoothStability.velocity p' t = v t :=
    (Stability.unique_closed ha hu (solves p') h').2 z.property
  have hcx : Continuous (fun f : domain α S => fderiv ℝ (SmoothStability.velocity f t) x) :=
    (active_family ha hu S).deriv.continuous.comp
      ((continuous_id.prodMk (continuous_const (y := z))).prodMk (continuous_const (y := x)))
  rw [← he]
  refine (hcx.continuousAt.tendsto.comp hg').congr fun n => ?_
  exact congrArg (fun W : Point → Point => fderiv ℝ W x)
    ((Stability.unique_closed ha hu (solves (g' n)) (hs' n)).2 z.property)

theorem curvature (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n)) (hj₄ : ScaledJets b first g q (Icc 0 (T b)) 4)
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m) (hcl : Cluster (T b) q)
    (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) : Curvature (T b) v := by
  intro x hx
  obtain ⟨r,hr,K,hK,h⟩ := finite_curvature ha hu hb hf hs he hg hj₄ hj hcl x hx
  refine ⟨r,hr,K,hK,?_⟩
  intro t ht y hy z hz
  have hlim := gradient_limit ha hu.le hs hc hm hl ht
  exact le_of_tendsto ((hlim y).sub (hlim z)).norm
    (Eventually.of_forall fun n => h (φ n) t ht y hy z hz)

end GsqgSingular.Causal.Observed.EndMap
