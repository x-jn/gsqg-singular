/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedActiveStretch
public import GsqgSingular.BareTangentFlow
public import GsqgSingular.CausalObservedOrderChain

@[expose] public section

/-!
# The second column of a unimodular flow differential

Use the ratio of the two Gram entries to remove the large parallel
part before estimating the derivative.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame FlowJacobian FrameExistence

variable {p q x y : Point} {M A : Mat} {P Q : ℝ → Point} {t : ℝ}

def tilt (p q : Point) := dot p q / dot p p

theorem split_column (h : FlowJacobian.wedge p q = 1) :
    dot p p • q = dot p q • p + J p := by
  have h₁ := congrArg (fun z : ℝ => z * p.1) h
  have h₂ := congrArg (fun z : ℝ => z * p.2) h
  dsimp only [FlowJacobian.wedge] at h₁ h₂
  ext <;> simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,J_apply,Prod.fst_add,Prod.snd_add]
    <;> linarith only [h₁,h₂]

theorem wedge_ne (h : FlowJacobian.wedge p q = 1) : p ≠ 0 := by
  intro h₀
  simp [FlowJacobian.wedge,h₀] at h

theorem split_axis (h : FlowJacobian.wedge p q = 1) :
    (FrameExistence.length p)⁻¹ • q =
      tilt p q • axis p + (dot p p)⁻¹ • J (axis p) := by
  have hp := FrameExistence.dot_pos (wedge_ne h)
  have ht : q = tilt p q • p + (dot p p)⁻¹ • J p := by
    have h₁ := congrArg (fun v : Point => (dot p p)⁻¹ • v) (split_column h)
    rw [inv_smul_smul₀ hp.ne',smul_add,← mul_smul,← div_eq_inv_mul] at h₁
    exact h₁
  conv_lhs => rw [ht]
  rw [axis,smul_add,map_smul]
  congr 1 <;> exact smul_comm _ _ _

theorem dot_rate (hP : HasDerivAt P x t) (hQ : HasDerivAt Q y t) :
    HasDerivAt (fun r => dot (P r) (Q r)) (dot x (Q t) + dot (P t) y) t := by
  have h₁ : HasDerivAt (fun r => (P r).1) x.1 t := by
    simpa using hP.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun r => (P r).2) x.2 t := by
    simpa using hP.hasFDerivAt.snd.hasDerivAt
  have h₃ : HasDerivAt (fun r => (Q r).1) y.1 t := by
    simpa using hQ.hasFDerivAt.fst.hasDerivAt
  have h₄ : HasDerivAt (fun r => (Q r).2) y.2 t := by
    simpa using hQ.hasFDerivAt.snd.hasDerivAt
  exact ((h₁.mul h₃).add (h₂.mul h₄)).congr_deriv (by simp [dot]; ring)

theorem dot_mul_right (p q : Point) (a : ℝ) : dot p (a • q) = a * dot p q := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem dot_add_right (p q r : Point) : dot p (q+r) = dot p q + dot p r := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring

theorem numerator (h : FlowJacobian.wedge p q = 1) (A : Mat) :
    (dot (A p) q + dot p (A q))*dot p p -
      dot p q*(dot (A p) p + dot p (A p)) =
        dot (A p) (J p) + dot p (A (J p)) := by
  have h₁ := congrArg (dot (A p)) (split_column h)
  have h₂ := congrArg (fun z => dot p (A z)) (split_column h)
  simp only [map_smul,map_add,dot_mul_right,dot_add_right] at h₁ h₂
  linarith only [h₁,h₂]

def tiltRate (A : Mat) (p : Point) :=
  (dot (A p) (J p) + dot p (A (J p))) / (dot p p)^2

theorem tilt_rate (h : FlowJacobian.wedge (P t) (Q t) = 1)
    (hP : HasDerivAt P (A (P t)) t) (hQ : HasDerivAt Q (A (Q t)) t) :
    HasDerivAt (fun r => tilt (P r) (Q r)) (tiltRate A (P t)) t := by
  have hp := FrameExistence.dot_pos (wedge_ne h)
  refine ((dot_rate hP hQ).div (dot_rate hP hP) hp.ne').congr_deriv ?_
  exact congrArg (fun z : ℝ => z / (dot (P t) (P t))^2) (numerator h A)

theorem tilt_bound (hp : p ≠ 0) (hA : ‖A‖ ≤ (FrameExistence.length p)^2) :
    ‖tiltRate A p‖ ≤ 4 := by
  have hd := FrameExistence.dot_pos hp
  have he : (FrameExistence.length p)^2 = dot p p := Real.sq_sqrt hd.le
  have hu : ‖p‖ ≤ FrameExistence.length p := by
    rw [← length_axis hp,norm_smul,Real.norm_eq_abs,abs_of_pos (length_pos hp),length_axis hp]
    exact mul_le_of_le_one_right (length_pos hp).le (FirstStretch.unit_norm (axis_unit hp))
  have h₁ : |dot (A p) (J p)| ≤ 2*‖A‖*‖p‖*‖p‖ := by
    rw [show dot (A p) (J p) = dot (J p) (A p) by unfold dot; ring]
    exact (FirstStretch.dot_matrix _ _ _).trans_eq (by rw [FirstStretch.J_norm])
  have h₂ : |dot p (A (J p))| ≤ 2*‖A‖*‖p‖*‖p‖ :=
    (FirstStretch.dot_matrix _ _ _).trans_eq (by rw [FirstStretch.J_norm])
  have h₃ := sq_le_sq₀ (norm_nonneg p) (length_pos hp).le |>.mpr hu
  rw [he] at hA h₃
  rw [tiltRate,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hd),
    div_le_iff₀ (sq_pos_of_pos hd)]
  apply (abs_add_le _ _).trans
  linarith only [h₁,h₂,mul_le_mul hA h₃ (sq_nonneg _) hd.le]

/-- The rank one matrix with columns q and d q. -/
def rankOne (q : Point) (d : ℝ) : Mat :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight q +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d • q)

theorem rankOne_apply (q : Point) (d : ℝ) (z : Point) :
    rankOne q d z = (z.1+d*z.2) • q := by
  change z.1 • q + z.2 • (d • q) = _
  rw [← mul_smul,mul_comm z.2,add_smul]

theorem norm_columns (M : Mat) : ‖M‖ ≤ ‖M (1,0)‖ + ‖M (0,1)‖ := by
  refine M.opNorm_le_bound (by positivity) fun z => ?_
  rw [vector_components M z]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,add_mul,mul_comm ‖z.1‖,mul_comm ‖z.2‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))

theorem matrix_tendsto {ι : Type*} {l : Filter ι} {F : ι → Mat}
    (h₁ : Tendsto (fun i => F i (1,0)) l (𝓝 (M (1,0))))
    (h₂ : Tendsto (fun i => F i (0,1)) l (𝓝 (M (0,1)))) :
    Tendsto F l (𝓝 M) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with i hi hj
  simp only [dist_eq_norm] at hi hj ⊢
  have h := norm_columns (F i-M)
  change ‖F i-M‖ ≤ ‖F i (1,0) - M (1,0)‖ + ‖F i (0,1) - M (0,1)‖ at h
  linarith only [hi,hj,h]

theorem bounded_limit {T : ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ 4) :
    ∃ d : ℝ, Tendsto f (𝓝[<] T) (𝓝 d) := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  have hd (t) (ht : t ∈ Ico a T) : HasDerivWithinAt f (deriv f t) (Ico a T) t ∧
      ‖deriv f t‖ ≤ 4 := by
    obtain ⟨d,hd,hb⟩ := (show ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ 4 from hs ht)
    rw [hd.deriv]
    exact ⟨hd.hasDerivWithinAt,hb⟩
  have hc : Cauchy (map f (𝓝[<] T)) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance,?_⟩
    intro ε hε
    let u := max a (T-ε/4)
    have hu : u < T := max_lt ha (sub_lt_self _ (by positivity))
    refine ⟨f '' Ioo u T,mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT hu)
      (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hxy := (convex_Ico a T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
      (show y ∈ Ico a T from ⟨(le_max_left _ _).trans hy.1.le,hy.2⟩)
      (show x ∈ Ico a T from ⟨(le_max_left _ _).trans hx.1.le,hx.2⟩)
    rw [dist_eq_norm]
    refine hxy.trans_lt ?_
    rw [Real.norm_eq_abs]
    have hx' := (le_max_right _ _).trans_lt hx.1
    have hy' := (le_max_right _ _).trans_lt hy.1
    have he : |x-y| < ε/4 := abs_lt.mpr ⟨by linarith [hy.2],by linarith [hx.2]⟩
    linarith
  exact CompleteSpace.complete hc

theorem rank_one_limit {T : ℝ} {F A : ℝ → Mat} {q : Point}
    (hd : ∀ᶠ t in 𝓝[<] T, (F t).det = 1)
    (hP : ∀ᶠ t in 𝓝[<] T, ∀ x, HasDerivAt (fun r => F r x) (A t (F t x)) t)
    (hA : ∀ᶠ t in 𝓝[<] T, ‖A t‖ ≤ (FrameExistence.length (F t (1,0)))^2)
    (hg : Tendsto (fun t => FrameExistence.length (F t (1,0))) (𝓝[<] T) atTop)
    (he : Tendsto (fun t => axis (F t (1,0))) (𝓝[<] T) (𝓝 q)) :
    ∃ d : ℝ, Tendsto (fun t => (FrameExistence.length (F t (1,0)))⁻¹ • F t)
      (𝓝[<] T) (𝓝 (rankOne q d)) ∧
      Tendsto (fun t => tilt (F t (1,0)) (F t (0,1))) (𝓝[<] T) (𝓝 d) := by
  let p := fun t => F t (1,0)
  let r := fun t => F t (0,1)
  have hw : ∀ᶠ t in 𝓝[<] T, FlowJacobian.wedge (p t) (r t) = 1 :=
    hd.mono fun t h => (FlowJacobian.det_eq _).symm.trans h
  have ht : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt (fun s => tilt (p s) (r s)) d t ∧ ‖d‖ ≤ 4 := by
    filter_upwards [hw,hP,hA] with t h hp ha
    exact ⟨_,tilt_rate h (hp _) (hp _),tilt_bound (wedge_ne h) ha⟩
  obtain ⟨d,hb⟩ := bounded_limit ht
  refine ⟨d,matrix_tendsto ?_ ?_,hb⟩
  · rw [rankOne_apply,mul_zero,add_zero,one_smul]
    exact he
  have h₀ : Tendsto (fun t => (dot (p t) (p t))⁻¹) (𝓝[<] T) (𝓝 0) := by
    have hs := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hg)
    refine hs.congr' ?_
    filter_upwards [hw] with t h
    change (FrameExistence.length (p t)^2)⁻¹ = _
    rw [FrameExistence.length,Real.sq_sqrt (FrameExistence.dot_pos (wedge_ne h)).le]
  have ht := (hb.smul he).add (h₀.smul (J.continuous.continuousAt.tendsto.comp he))
  rw [zero_smul,add_zero] at ht
  rw [rankOne_apply,zero_add,mul_one]
  exact ht.congr' (hw.mono fun _ h => (split_axis h).symm)

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Differentiating the true flow at the fixed origin

At a smooth time all nearby derivatives may be taken in a single
shorter lifespan. This follows directly from uniqueness of lifted
trajectories on intersecting slabs.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open TorusFlow MovingFrame Scales SmoothStability
open BareTangent (track track_variational)

variable {α b S R t : ℝ} {u v : Velocity} {f : Smooth}
  {χ : Path} {h : ∀ S, 0 < S → S < T b → Regular S v}

theorem track_eq (hS : Regular S v) (hR : Regular R v)
    (ht : t ∈ Icc 0 S) (ht' : t ∈ Icc 0 R) :
    track hS (TorusFlow.start hS) t = track hR (TorusFlow.start hR) t := by
  suffices he : ∀ {S R : ℝ} (hs : Regular S v) (hr : Regular R v),
      S ≤ R → t ∈ Icc 0 S → track hs (TorusFlow.start hs) t = track hr (TorusFlow.start hr) t by
    rcases le_total S R with h₁ | h₁
    · exact he hS hR h₁ ht
    exact (he hR hS h₁ ht').symm
  intro S R hs hr hl ht
  funext x
  have hsub : Icc 0 S ⊆ Icc 0 R := Icc_subset_Icc_right hl
  have hX : Trajectory S v (tracePath hr (TorusFlow.start hr) x) :=
    fun _ h₁ => (trace_solves hr _ _ _ (hsub h₁)).mono hsub
  have he : tracePath hs (TorusFlow.start hs) x 0 = tracePath hr (TorusFlow.start hr) x 0 :=
    (trace_start hs (TorusFlow.start hs) x).trans (trace_start hr (TorusFlow.start hr) x).symm
  exact trajectory_unique hs (left_mem_Icc.mpr hs.positive.le)
    (trace_solves hs (TorusFlow.start hs) x) hX he ht

theorem matrix_track (hs : Regular S v) (ht : t ∈ Ico 0 (T b)) (ht' : t ≤ S) :
    flowMatrix v h t = fderiv ℝ (track hs (TorusFlow.start hs) t) 0 := by
  let R := (t+T b)/2
  have h₁ : t < R := by unfold R; linarith [ht.2]
  have h₂ : R < T b := by unfold R; linarith [ht.2]
  have he := track_eq (h R (ht.1.trans_lt h₁) h₂) hs ⟨ht.1,h₁.le⟩ ⟨ht.1,ht'⟩
  rw [flowMatrix,dite_eq_left ht]
  exact congrArg (fun F : Point → Point => fderiv ℝ F 0) he

theorem family_solution (ha : 1 < α) (hu : α ≤ 2) (hs : Solves α f.val S χ v) :
    TorusFlow.Family (fun s : Icc 0 S => v s) := by
  let p : domain α S := ⟨f,χ,v,hs⟩
  have he : (fun s : Icc 0 S => v s) = fun s : Icc 0 S => SmoothStability.velocity p s :=
    funext fun s : Icc 0 S => ((Stability.unique_closed ha hu (solves p) hs).2 s.property).symm
  rw [he]
  exact TorusFlow.Family.reindex (active_family ha hu S)
    (a := fun s : Icc 0 S => (p,s)) (continuous_const.prodMk continuous_id)

theorem matrix_det (h : ∀ S, 0 < S → S < T b → Regular S v)
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (ht : t ∈ Ico 0 (T b)) : (flowMatrix v h t).det = 1 := by
  let S := (t+T b)/2
  have h₁ : t < S := by unfold S; linarith [ht.2]
  have h₂ : S < T b := by unfold S; linarith [ht.2]
  have hs := hf S (ht.1.trans_lt h₁) h₂
  rw [flowMatrix,dite_eq_left ht]
  exact (FlowJacobian.flow_jacobian hs (TorusFlow.start (of_solves hs)) ⟨t,ht.1,h₁.le⟩).det 0

theorem matrix_derivative (ha : 1 < α) (hu : α ≤ 2)
    (h : ∀ S, 0 < S → S < T b → Regular S v)
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (h₀ : ∀ r ∈ Ico 0 (T b), v r 0 = 0) (ht : t ∈ Ioo 0 (T b)) (x : Point) :
    HasDerivAt (fun r => flowMatrix v h r x) (fderiv ℝ (v t) 0 (flowMatrix v h t x)) t := by
  obtain ⟨S,hS,hS'⟩ := exists_between ht.2
  have hp := ht.1.trans hS
  have hs := hf S hp hS'
  let hv := of_solves hs
  let a := TorusFlow.start hv
  have hX : Trajectory S v (fun _ => 0) := by
    intro r hr
    rw [h₀ _ ⟨hr.1,hr.2.trans_lt hS'⟩]
    exact hasDerivWithinAt_const _ _ _
  have he : track hv a t 0 = 0 := trajectory_unique hv a.property
    (trace_solves hv a 0) hX (trace_start hv a 0) ⟨ht.1.le,hS.le⟩
  have hd := track_variational hv (family_solution ha hu hs) a 0 x ⟨ht.1,hS⟩
  rw [he] at hd
  rw [matrix_track hv ⟨ht.1.le,ht.2⟩ hS.le]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 hS] with r hr
  exact congrArg (fun M : Mat => M x)
    (matrix_track (h := h) hv ⟨hr.1.le,hr.2.trans hS'⟩ hr.2.le)

theorem velocity_fixed (ha : 1 < α) (hu : α ≤ 2)
    {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (hg : Tendsto g atTop (𝓝 f)) (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (t : ℝ) (ht : t ∈ Ico 0 (T b)) : v t 0 = 0 := by
  obtain ⟨S,hs,hS⟩ := exists_between ht.2
  have hp := ht.1.trans_lt hs
  let z : Icc 0 S := ⟨t,ht.1,hs.le⟩
  let f' : domain α S := ⟨f,χ,v,hf S hp hS⟩
  have h' (n : ℕ) := Lifetime.restrict (h n) hp hS.le
  let g' : ℕ → domain α S := fun n => ⟨g n,θ n,u n,h' n⟩
  have hg' : Tendsto g' atTop (𝓝 f') := tendsto_subtype_rng.mpr hg
  have he : SmoothStability.velocity f' t = v t :=
    (Stability.unique_closed ha hu (solves f') (hf S hp hS)).2 z.property
  rw [← he]
  have hc : Continuous (fun p : domain α S => SmoothStability.velocity p t 0) :=
    (active_family ha hu S).continuous.comp ((continuous_id.prodMk
      (continuous_const (y := z))).prodMk (continuous_const (y := (0:Point))))
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hg')
  refine tendsto_const_nhds.congr fun n => ?_
  have hh : SmoothStability.velocity (g' n) t = u n t :=
    (Stability.unique_closed ha hu (solves (g' n)) (h' n)).2 z.property
  exact ((congrFun hh 0).trans (h₀ n t ⟨ht.1,ht.2.le⟩)).symm

end GsqgSingular.Causal.Observed.Turn

end

/-!
# Convergence to a rank one matrix at the origin

On the interval between successive lower windows the absolute velocity
derivative is controlled by the height two levels up. This is smaller
in every fixed positive power than the horizontal stretch there.
Thus the tilt has bounded derivative near the terminal face.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain LayerScale TorusFlow SmoothStability

variable {α b c C D a τ B c₀ : ℝ} {d : WaveBounds} {L : ℝ → ℝ} {M : ℝ → Mat}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {f : Smooth} {g : ℕ → Smooth}
  {θ : ℕ → Path} {u : ℕ → Velocity} {χ : Path} {v : Velocity}

/-- Every fixed power of the velocity gradient is smaller than the
first column length. This estimate will control the exceptional line. -/
def Fast (b : ℝ) (M : ℝ → Mat) (g : ℝ → ℝ) : Prop :=
  (∀ t s, 0 ≤ t → t ≤ s → s < T b → g t ≤ 2 * g s) ∧
  (∀ m : ℕ, ∀ᶠ t in 𝓝[<] (T b), (1+‖M t‖)^m ≤ g t)

theorem LengthWindows.gradient {k K : ℝ} (hl : LengthWindows b k K L)
    (hb : 42 ≤ b) (hk : 0 < k)
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hD : 0 < D)
    (hG : ∀ n, Growth b c B (N n) (lengths (Y n)))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hi : ∀ n, ∀ t ∈ Icc 0 (T b), Shear.Increments b α a D (N n) (Y n) t)
    (hM : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (M t)))
    (hp : ∀ t ∈ Ico 0 (T b), 0 < L t) :
    ∀ m : ℕ, ∀ᶠ t in 𝓝[<] (T b), (1+‖M t‖)^m ≤ L t := by
  intro m
  have hb₀ : 0 < b := by linarith
  let U := Shear.upper b α c C D τ
  have hu : 0 < U := Shear.upper_pos α hC hD
  have hsub := ((Subexponential.const hb₀ zero_lt_one
    (show 0 < 1+U by positivity)).mul (Subexponential.scale_H hb₀ zero_lt_one 2)).pow m
  have hs := (hsub.summable_exp hb₀ hk).tendsto_atTop_zero
  have hg : ∀ᶠ i in atTop, ((1+U)*H b (i+2))^m ≤ Real.exp (k*Scales.L b i) := by
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have hi' : ((1+U)*H b (i+2))^m * Real.exp (-k*Scales.L b i) < 1 := hi
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hi'
    exact hi'.le
  obtain ⟨m₀,hm'⟩ := eventually_atTop.mp (hg.and hl)
  filter_upwards [Ioo_mem_nhdsLT (T_pos b),Ioo_mem_nhdsLT
    (sub_lt_self (T b) (window_pos b 39 m₀))] with t ht hw
  let s := T b-t
  have hs' : s ∈ Ioc 0 (T b) := ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1.le⟩
  have hw' : s < window b 39 m₀ := by unfold s; linarith only [hw.1]
  obtain ⟨i,hidx,h₁,h₂⟩ := window_crossing (tendsto_window hb₀ 39) hs'.1 hw'
  obtain ⟨h₃,h₄⟩ := hm' i hidx
  have ht' : t ∈ Ico 0 (T b) := ⟨ht.1.le,ht.2⟩
  have ht₀ : t ∈ Icc 0 (T b) := ⟨ht.1.le,ht.2.le⟩
  have he : T b-s = t := sub_sub_cancel _ _
  have h₅ := (h₄ s hs').1 h₂
  rw [he] at h₅
  have h₆ : τ*window b 40 (i+2) ≤ s := by
    have hw₀ : window b 40 (i+2) ≤ window b 42 (i+2) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_lt_L hb₀ _).le
        (by norm_num)) (H_pos _ _).le
    exact (mul_le_of_le_one_left (window_pos _ _ _).le hτ').trans
      (hw₀.trans ((interlace hb (i+1)).trans h₁))
  have h₇ : ‖M t‖ ≤ U * H b (i+2) := by
    refine le_of_tendsto (hM _ ht').norm (Eventually.of_forall fun n => ?_)
    have hu' := hi n t ht₀
    rw [← he] at hu'
    have h₈ := (hu'.off (by linarith) hα hc hC hτ hD (hG n) (hm n) ⟨hs'.1.le,hs'.2⟩ h₆).1
    rw [he] at h₈
    exact h₈
  refine (pow_le_pow_left₀ (by positivity) ?_ m).trans (h₃.trans
    ((Real.exp_le_exp.mpr h₅).trans_eq (Real.exp_log (hp _ ht'))))
  rw [add_mul,one_mul]
  exact add_le_add (one_le_H _ _) h₇

def RankLimit (b : ℝ) (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) : Prop :=
  ∃ (q : Point) (d : ℝ), dot q q = 1 ∧
    Tendsto (Shear.direction v h) (𝓝[<] (T b)) (𝓝 q) ∧
    Tendsto (fun t => Shear.normalized (fderiv ℝ (v t) 0)) (𝓝[<] (T b)) (𝓝 (Shear.model q)) ∧
    Tendsto (fun t => (length v h t)⁻¹ • flowMatrix v h t) (𝓝[<] (T b)) (𝓝 (rankOne q d)) ∧
    Tendsto (fun t => tilt (flowMatrix v h t (1,0)) (flowMatrix v h t (0,1))) (𝓝[<] (T b)) (𝓝 d)

theorem rank_limit (hα : 1 < α) (hu : α ≤ 2)
    (h : ∀ S, 0 < S → S < T b → Regular S v)
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (h₀ : ∀ r ∈ Ico 0 (T b), v r 0 = 0)
    (hs : Shear.Terminal b (Shear.direction v h) v)
    (hg : StretchOrders b (length v h))
    (hM : ∀ᶠ t in 𝓝[<] (T b), ‖fderiv ℝ (v t) 0‖ ≤ (length v h t)^2) :
    RankLimit b v h := by
  obtain ⟨q,hq,he,hm,_⟩ := hs
  have he' : Tendsto (fun t => FrameExistence.axis (flowMatrix v h t (1,0)))
      (𝓝[<] (T b)) (𝓝 q) := he.congr (direction_eq _ _)
  have hd : ∀ᶠ t in 𝓝[<] (T b), t ∈ Ioo 0 (T b) := Ioo_mem_nhdsLT (T_pos b)
  obtain ⟨d,hd'⟩ := rank_one_limit (F := flowMatrix v h) (A := fun t => fderiv ℝ (v t) 0)
    (hd.mono fun _ ht => matrix_det h hf ⟨ht.1.le,ht.2⟩)
    (hd.mono fun _ ht => matrix_derivative hα hu h hf h₀ ht) hM hg.1 he'
  exact ⟨q,d,hq,he,hm,hd'⟩

theorem recovered_rank (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      laws d α b c C τ c₀ → Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        let hv := Shear.regular_of_lifetime hm hl
        RankLimit b v hv ∧ StretchOrders b (length v hv) ∧
          Shear.Terminal b (Shear.direction v hv) v ∧ StripLimit.PhysicalOrders (T b) v ∧
          Fast b (fun t => fderiv ℝ (v t) 0) (length v hv) := by
  have ha := zero_lt_one.trans hα
  have hτ₁ : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨K,κ,_,_,hsteps⟩ := steps hd hc hC ha hu hτ hτ' hc₀ hc₀'
  filter_upwards [hsteps,eventually_ge_atTop 42,
    Shear.increments hd hc hC ha hu hτ hτ' hc₀ hc₀',
    Shear.recovered hα hu hd hc hC hτ hτ' hc₀ hc₀',
    Shear.recovered_orders hα hu hd hc hC hτ hτ' hc₀ hc₀']
    with b hs hb hi hdir hord X inst E init step N o x g θ u f χ v hlaws hN ho h hg h₀ hM hm hl
  let Y := fun n i => (o n i).y (x n)
  let hv := Shear.regular_of_lifetime hm hl
  have hreg := Shear.remove_mean hm hl
  have hcol := length_tendsto (y := fun n => Y n (N n)) hα hu.le hreg hg h h₀ hM hv
  have hpos := zero_lt_one.trans_le hC
  have hw := stretch_windows (Y := Y) hb hc hpos hτ hN
    (fun n => hs (ho n) (x n)) (fun n i hij => ((ho n).2.1 i hij).2 (x n))
    (fun n => half_steps hd hτ.le hτ₁ hc₀ hlaws (ho n) (x n))
    (fun t ht => (hcol t ht).1) (fun t ht => (hcol t ht).2)
  have hstretch := hw.physical (by linarith) (by positivity) (by positivity)
    (fun t ht => (hcol t ht).2)
  have hgrad (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
      Tendsto (fun n => (Y n (N n)).M t) atTop (𝓝 (fderiv ℝ (v t) 0)) :=
    (Shear.gradient_tendsto hα hu.le h hg hreg t ht).congr (fun n => (hM n _ ⟨ht.1,ht.2.le⟩).symm)
  have hsmall := hw.gradient (Y := Y) hb (half_pos hc) ha hc hpos hτ hτ₁
    (Shear.bound_pos hd) (fun n => (ho n).growth_at hlaws (x n))
    (fun n i hij => ((ho n).2.1 i hij).2 (x n))
    (fun n => hi (ho n) (x n)) hgrad (fun t ht => (hcol t ht).2)
  have hfast : Fast b (fun t => fderiv ℝ (v t) 0) (length v hv) := by
    refine ⟨?_,hsmall⟩
    intro t s ht hts hT
    refine le_of_tendsto_of_tendsto (hcol t ⟨ht,hts.trans_lt hT⟩).1
      ((hcol s ⟨ht.trans hts,hT⟩).1.const_mul 2) (Eventually.of_forall fun n => ?_)
    exact ((ho n).growth_at hlaws (x n)).ratio (N n) le_rfl t s ht hts hT.le
  have hbound : ∀ᶠ t in 𝓝[<] (T b), ‖fderiv ℝ (v t) 0‖ ≤ (length v hv t)^2 := by
    filter_upwards [hsmall 1] with t ht
    rw [pow_one] at ht
    nlinarith only [ht,norm_nonneg (fderiv ℝ (v t) 0),sq_nonneg (length v hv t - 1)]
  have haxis := hdir (x := x) hN ho h hg h₀ hM hm hl
  have horders := (hord (x := x) hlaws hN ho h hg hM hm hl).2
  exact ⟨rank_limit hα hu.le hv hreg (velocity_fixed hα hu.le hreg hg h h₀) haxis hstretch hbound,
    hstretch,haxis,horders,hfast⟩

end GsqgSingular.Causal.Observed.Turn
