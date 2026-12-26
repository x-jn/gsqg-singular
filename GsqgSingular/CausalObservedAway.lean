/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCluster

@[expose] public section

/-!
# Uniform spatial Lipschitz control away from the period lattice

Inside a fixed ball away from the lattice the young source vanishes
and has a summable amplitude bound. The unbounded velocity multiplier
then acts by a smooth kernel away from its diagonal. The finitely many
older profiles only require two scaled derivatives.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C r A D t : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ}

def Away (P : ℝ) (v : Velocity) : Prop :=
  ∀ x ∉ range lattice, ∃ r > 0, ∃ K > 0, ∀ t ∈ Ico 0 P, ∀ y ∈ closedBall x r,
    ∀ z ∈ closedBall x r, dist (v t y) (v t z) ≤ K * dist y z

theorem Away.scale {P S : ℝ} (ha : 0 < A) (he : A*P = S) (h : Away S v) :
    Away P (fun t => A • v (A*t)) := by
  intro x hx
  obtain ⟨r,hr,K,hK,h⟩ := h x hx
  refine ⟨r,hr,A*K,mul_pos ha hK,?_⟩
  intro t ht y hy z hz
  have h' := h (A*t) ⟨mul_nonneg ha.le ht.1,(mul_lt_mul_of_pos_left ht.2 ha).trans_eq he⟩ y hy z hz
  change dist (A • v (A*t) y) (A • v (A*t) z) ≤ _
  rw [dist_eq_norm,← _root_.smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    ← dist_eq_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' ha.le

theorem far_lipschitz (ha : 1 < α) (hu : α < 2) :
    ∃ C > 0, ∀ {r A : ℝ} {f : Field} {x : Point}, 0 < r → SmoothPeriodic f →
    (∀ y, |f y| ≤ A) → (∀ y ∈ closedBall x (2*r), f y = 0) →
    ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      dist (Synthesis.velocity α f y) (Synthesis.velocity α f z) ≤
        C * (A / r^α) * dist y z := by
  obtain ⟨C,hC,h⟩ := PV.Convolution.plateau_scaled ha hu 1
  refine ⟨C,hC,?_⟩
  intro r A f x hr hf hb he y hy z hz
  let V := Synthesis.velocity α f
  have hb' (w : Point) : |f w| ≤ (A / r^α) * r^α := by
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr α).ne']
    exact hb w
  have hV : Differentiable ℝ V := (Synthesis.velocity_smooth hu.le hf).differentiable (by simp)
  have hlocal (w) (hw : w ∈ closedBall x r) (u : Point) (hu : PV.radius (u-w) ≤ r/4) :
      f u = f w := by
    rw [he _ (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hw)]
    refine he u ((dist_triangle _ w _).trans ?_)
    rw [dist_eq_norm u w]
    linarith only [((PV.norm_le_radius _).trans hu),mem_closedBall.mp hw,hr]
  have hv (i : Bool) :
      ‖PV.Convolution.component i (V y) - PV.Convolution.component i (V z)‖ ≤
        C * (A / r^α) * dist y z := by
    have hi : Differentiable ℝ (fun u => PV.Convolution.component i (V u)) := by
      cases i
      · exact hV.fst
      · exact hV.snd
    rw [dist_eq_norm]
    refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (fun u _ => hi u) ?_ hz hy
    intro u hmem
    have hu := h _ hr f hf _ hb' u (hlocal u hmem) i
    rw [Nat.cast_one,sub_self,Real.rpow_zero,one_mul,norm_iteratedFDeriv_one] at hu
    exact hu
  rw [dist_eq_norm,Prod.norm_def]
  exact max_le (hv false) (hv true)

theorem layer_lipschitz (ha : 1 < α) (hu : α < 2) (hf : 0 < first)
    (hD : 0 < D) {n i : ℕ} (hg : Growth b c C n (g n)) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) {q : Field} (hq : SmoothPeriodic q)
    (hj : ScaledC2 q (width b first (g n) i t) (D * Q b i ^ D)) (x y : Point) :
    dist (amplitudes α b first g n i • Synthesis.velocity α q x)
      (amplitudes α b first g n i • Synthesis.velocity α q y) ≤
        (2 * pvConstant α * (4 * H b i) * (D * Q b i ^ D)) * dist x y := by
  let δ := width b first (g n) i t
  have hd : 0 < δ := hg.width hf hi ht
  have hp := pvConstant_pos ha
  have hv := hj.velocity_holder hq hd ha hu zero_le_one le_rfl x y
  let a := amplitudes α b first g n i
  let Z := D * Q b i ^ D
  have hc : |a| * (Z * δ ^ (1 - α) / δ ^ (1:ℝ)) ≤ 4 * H b i * Z := by
    rw [← velocity_cost α 1 a Z hd,sub_self,cost,Real.rpow_zero,mul_one]
    have hpos (j : ℕ) (hj : j < i) := hg.pos (hj.le.trans hi) (right_mem_Icc.mpr (T_pos b).le)
    have hap : 0 < a := amplitude_pos hf hpos
    rw [abs_of_pos hap]
    change amplitude α b first (g n) i * width b first (g n) i t ^ (-α) * Z ≤ _
    rw [LayerScale.clock α hf hpos (fun _ hj => hg.pos (hj.le.trans hi) ht)]
    exact mul_le_mul_of_nonneg_right
      (TrialWidths.rate_le (zero_lt_one.trans ha) hu.le hg (hi.trans (Nat.le_succ _)) ht)
      (mul_nonneg hD.le (Real.rpow_nonneg (Q_pos _ _).le _))
  rw [dist_eq_norm,← _root_.smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  have h := mul_le_mul_of_nonneg_left hv (abs_nonneg a)
  rw [Real.rpow_one (dist x y)] at h
  refine h.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * pvConstant α by positivity)) dist_nonneg |>.trans_eq
      (show 2 * pvConstant α * (4 * H b i * Z) * dist x y =
        2 * pvConstant α * (4 * H b i) * (D * Q b i ^ D) * dist x y by unfold Z; ring))
  dsimp only [δ,Z]
  exact le_of_eq (by ring)

theorem far_layer (ha : 1 < α) (hu : α < 2) :
    ∃ L > 0, ∀ {r A a : ℝ} {f : Field} {x : Point}, 0 < r → SmoothPeriodic f →
      (∀ y, |a| * ‖f y‖ ≤ A) → (∀ y ∈ closedBall x (2*r), f y = 0) →
      ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        dist (a • Synthesis.velocity α f y) (a • Synthesis.velocity α f z) ≤
          L * (A / r^α) * dist y z := by
  obtain ⟨L,hL,h⟩ := far_lipschitz ha hu
  refine ⟨L,hL,?_⟩
  intro r A a f x hr hf hb he y hy z hz
  have hb' (p : Point) : |(a • f) p| ≤ A := by
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,Real.norm_eq_abs] using hb p
  have h' := h hr (GlobalEnergy.smul_reg hf a) hb'
    (fun p hp => by rw [Pi.smul_apply,he p hp,smul_zero]) y hy z hz
  rwa [GlobalEnergy.velocity_smul hu.le hf,Pi.smul_apply,Pi.smul_apply] at h'

theorem finite_away (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Cluster (T b) q)
    (x : Point) (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ K > 0, ∀ n t, t ∈ Ico 0 (T b) →
      ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist (u n t y) (u n t z) ≤ K * dist y z := by
  obtain ⟨D,hD,hd⟩ := common_scale hj
  obtain ⟨L,hL,hl⟩ := far_layer ha hu
  obtain ⟨r,hr,k,hk⟩ := hcl x hx
  have hv := (scalar_series ha hu hb hf he hg hD hd).1
  let G := holderMajorant α b first D (α-1)
  let F := fun i => if k ≤ i then L * (G i / r^α)
    else 2 * pvConstant α * (4 * H b i) * (D * Q b i ^ D)
  have hF : Summable F := by
    rw [← summable_nat_add_iff k]
    have hg' : Summable (fun i => G (i+k)) := (summable_nat_add_iff _).mpr hv.1
    exact ((hg'.div_const (r^α)).mul_left L).congr fun i =>
      (ite_eq_left (show k ≤ i+k by omega)).symm
  let K := ∑' i, |F i|
  have hK : 0 ≤ K := tsum_nonneg fun i => abs_nonneg _
  refine ⟨r,hr,K+1,by positivity,?_⟩
  intro n t ht y hy z hz
  have ht' := Ico_subset_Icc_self ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) dist_nonneg)
  rw [he.velocity hu.le hs n ht',he.velocity hu.le hs n ht',dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hF.abs.sum_le_tsum (Finset.range (n+1)) (fun _ _ => abs_nonneg _)) dist_nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← dist_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self (F i)) dist_nonneg)
  unfold F
  split_ifs with hki
  · exact hl hr (he.1 n i hi' t ht') (hv.2 n i hi' t ht [] (by simp))
      (hk n i hki hi' t ht') y hy z hz
  exact layer_lipschitz ha hu hf hD (hg n) hi' ht' (he.1 n i hi' t ht') (hd n i hi' t ht') y z

theorem away (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hcl : Cluster (T b) q) (hc : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b)) : Away (T b) v := by
  intro x hx
  obtain ⟨r,hr,K,hK,h⟩ := finite_away ha hu hb hf hs he hg hj hcl x hx
  refine ⟨r,hr,K,hK,?_⟩
  intro t ht y hy z hz
  obtain ⟨s,hts,hst⟩ := exists_between ht.2
  have hp := ht.1.trans_lt hts
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have hsol := hm.solves s hp
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hl.symm)
  have h' := Shift.solves_sub_const hsol (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext x; simp [center]] at h'
  have hlim := SmoothLimit.velocity_limit ha hu.le hc
    (fun n => Lifetime.restrict (hs (φ n)) hp hst.le) h' ht'
  exact le_of_tendsto ((hlim y).dist (hlim z))
    (Eventually.of_forall fun n => h (φ n) t ht y hy z hz)

end GsqgSingular.Causal.Observed.EndMap
