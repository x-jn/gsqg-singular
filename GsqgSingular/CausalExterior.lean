/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/StripProjection.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.CausalJets
public import GsqgSingular.PVKernel

@[expose] public section

/-!
# Actual exterior fields and the (H3) projection

Coordinate derivatives are taken within the square, so that the same
physical admissibility statement applies to the input and to the
projected field, including at the boundary. Continuity of the input
values suffices for continuity of all the derivatives of the output.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff
namespace GsqgSingular.Causal.Exterior

abbrev Vec := Vector

def encode : Point →L[ℝ] Vec :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

def decode : Vec →L[ℝ] Point :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] theorem encode_zero (x : Point) : encode x 0 = x.1 := by
  simp [encode,EuclideanSpace.single]

@[simp] theorem encode_one (x : Point) : encode x 1 = x.2 := by
  simp [encode,EuclideanSpace.single]

@[simp] theorem decode_encode (x : Point) : decode (encode x) = x :=
  Prod.ext (encode_zero x) (encode_one x)

@[simp] theorem encode_decode (v : Vec) : encode (decode v) = v := by
  ext i
  fin_cases i
  · exact encode_zero (decode v)
  · exact encode_one (decode v)

@[simp] theorem norm_encode (x : Point) : ‖encode x‖ = PV.radius x := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,encode_zero,encode_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rfl

@[simp] theorem radius_decode (x : Vec) : PV.radius (decode x) = ‖x‖ := by
  rw [← norm_encode,encode_decode]

variable {α D C d R : ℝ} {X : Type*} [TopologicalSpace X] {f : Point → Point}

def direction : Bool → Point
  | false => (1, 0)
  | true => (0, 1)

/-- Ordered partial derivatives on the closed box, with the leftmost
letter of a word denoting the last differentiation. -/
def within (R : ℝ) : List Bool → (Point → Point) → (Point → Point)
  | [], f => f
  | i :: w, f => fun z => fderivWithin ℝ (within R w f) (box R) z (direction i)

theorem within_smooth (hr : 0 < R) (hf : ContDiffOn ℝ ∞ f (box R)) (w : List Bool) :
    ContDiffOn ℝ ∞ (within R w f) (box R) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact ((contDiffOn_infty_iff_fderivWithin (unique_box hr)).mp ih).2.clm_apply contDiffOn_const

/-- The time-slice conditions of (H3). Lengths are Euclidean. -/
structure Admissible (α D C d R : ℝ) (f : Point → Point) : Prop where
  smooth : ContDiffOn ℝ ∞ f (box R)
  bound : ∀ w : List Bool, ∀ z ∈ box R, PV.radius (within R w f z) ≤ fieldBounds α D C d w.length
  odd : ∀ z ∈ box R, f (-z) = -f z
  div : ∀ z ∈ box R, (fderivWithin ℝ f (box R) z (1,0)).1 +
    (fderivWithin ℝ f (box R) z (0,1)).2 = 0

theorem mem_box_iff {z : Point} : z ∈ box R ↔ |z.1| ≤ 2 * R ∧ |z.2| ≤ 2 * R := by
  simp only [box, mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff]

/-- For a trial field smooth in a neighbourhood of each point, one can
check (H3) directly using the usual ambient derivatives. -/
def ambient : List Bool → (Point → Point) → (Point → Point)
  | [], f => f
  | i :: w, f => fun z => fderiv ℝ (ambient w f) z (direction i)

theorem ambient_smooth {z : Point} (hf : ContDiffAt ℝ ∞ f z) (w : List Bool) :
    ContDiffAt ℝ ∞ (ambient w f) z := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem within_eq_ambient (hr : 0 < R) (hf : ∀ z ∈ box R, ContDiffAt ℝ ∞ f z)
    (w : List Bool) : EqOn (within R w f) (ambient w f) (box R) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro z hz
    have hd := (ambient_smooth (hf z hz) w).differentiableAt (by simp)
    simp only [within, ambient, fderivWithin_congr ih (ih hz),
      hd.fderivWithin (unique_box hr z hz)]

theorem Admissible.of_ambient (hr : 0 < R) (hf : ∀ z ∈ box R, ContDiffAt ℝ ∞ f z)
    (hb : ∀ w : List Bool, ∀ z ∈ box R, PV.radius (ambient w f z) ≤ fieldBounds α D C d w.length)
    (ho : ∀ z ∈ box R, f (-z) = -f z)
    (hd : ∀ z ∈ box R, (fderiv ℝ f z (1,0)).1 + (fderiv ℝ f z (0,1)).2 = 0) :
    Admissible α D C d R f := by
  refine ⟨fun z hz => (hf z hz).contDiffWithinAt, ?_, ho, ?_⟩
  · intro w z hz
    rw [within_eq_ambient hr hf w hz]
    exact hb w z hz
  · intro z hz
    rw [((hf z hz).differentiableAt (by simp)).fderivWithin (unique_box hr z hz)]
    exact hd z hz

/-- A time slice is recorded by the actual iterated spatial derivatives. -/
def record (hr : 0 < R) (hf : ContDiffOn ℝ ∞ f (box R)) : PlaneJet (box R) Vec :=
  fun w => ⟨fun z => encode (within R w f z),
    encode.continuous.comp (within_smooth hr hf w).continuousOn.domRestrict⟩

private theorem frame_expansion (L : Point →L[ℝ] Vec) (u : Point) :
    L u = u.1 • L (1,0) + u.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem record_hasFDeriv (hr : 0 < R) (hf : ContDiffOn ℝ ∞ f (box R)) (w : List Bool)
    (z : Point) (hz : z ∈ box R) :
    HasFDerivWithinAt (rep (record hr hf w)) (rep (grad w (record hr hf)) z) (box R) z := by
  have hs := (within_smooth hr hf w).differentiableOn (by simp) z hz
  have hd := encode.hasFDerivAt.comp_hasFDerivWithinAt z hs.hasFDerivWithinAt
  have he : rep (grad w (record hr hf)) z =
      encode.comp (fderivWithin ℝ (within R w f) (box R) z) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [rep_of_mem _ hz, grad_apply, frame_expansion (encode.comp _) u]
    simp [record, within, direction]
  rw [he]
  apply hd.congr
  · intro y hy
    rw [rep_of_mem _ hy]
    rfl
  · rw [rep_of_mem _ hz]
    rfl

theorem record_mem (hr : 0 < R) (ha : Admissible α D C d R f) :
    record hr ha.smooth ∈ fieldClass (box R) (fieldBounds α D C d) := by
  refine ⟨⟨?_, record_hasFDeriv hr ha.smooth⟩, ?_, ?_⟩
  · intro w z
    change ‖encode (within R w f z)‖ ≤ _
    rw [norm_encode]
    exact ha.bound w z z.property
  · intro x y hy
    change encode (f y) = -encode (f x)
    rw [hy, ha.odd x x.property, map_neg]
  · intro z
    simpa [record, within, direction] using ha.div z z.property

def bundle (hr : 0 < R) (ha : Admissible α D C d R f) : Class α D C d R :=
  ⟨record hr ha.smooth, record_mem hr ha⟩

/-- Full smoothness of each coordinate on the closed box. -/
def coord (q : Class α D C d R) (w : List Bool) (x : Point) : Point :=
  decode (rep (q.val w) x)

theorem coord_smooth (hr : 0 < R) (q : Class α D C d R) (w : List Bool) :
    ContDiffOn ℝ ∞ (coord q w) (box R) :=
  decode.contDiff.comp_contDiffOn (smooth_planeClass (unique_box hr) q.property.1 w)

theorem coord_bound (q : Class α D C d R) (w : List Bool) (x : Point) (hx : x ∈ box R) :
    PV.radius (coord q w x) ≤ fieldBounds α D C d w.length := by
  rw [coord,radius_decode,rep_of_mem _ hx]
  exact q.property.1.1 w ⟨x,hx⟩

theorem coord_odd (q : Class α D C d R) (x : Point) (hx : x ∈ box R) :
    coord q [] (-x) = -coord q [] x := by
  have hn : -x ∈ box R := by
    rw [mem_closedBall_zero_iff,norm_neg]
    exact mem_closedBall_zero_iff.mp hx
  rw [coord,coord,rep_of_mem _ hn,rep_of_mem _ hx,
    q.property.2.1 ⟨x,hx⟩ ⟨-x,hn⟩ rfl,map_neg]

theorem coord_derivative (hr : 0 < R) (q : Class α D C d R) (w : List Bool)
    (x : Point) (hx : x ∈ box R) (v : Point) :
    fderivWithin ℝ (coord q w) (box R) x v =
      v.1 • coord q (false :: w) x + v.2 • coord q (true :: w) x := by
  have hd := decode.hasFDerivAt.comp_hasFDerivWithinAt x (q.property.1.2 w x hx)
  change fderivWithin ℝ (decode ∘ rep (q.val w)) (box R) x v = _
  rw [hd.fderivWithin (unique_box hr x hx),ContinuousLinearMap.comp_apply,
    rep_of_mem _ hx,grad_apply,map_add,map_smul,map_smul,coord,coord,rep_of_mem _ hx,
    rep_of_mem _ hx]

theorem coord_div (hr : 0 < R) (q : Class α D C d R) (x : Point) (hx : x ∈ box R) :
    (fderivWithin ℝ (coord q []) (box R) x (1,0)).1 +
    (fderivWithin ℝ (coord q []) (box R) x (0,1)).2 = 0 := by
  rw [coord_derivative hr q _ _ hx,coord_derivative hr q _ _ hx]
  simp only [zero_smul,one_smul,add_zero,zero_add,coord,rep_of_mem _ hx]
  exact q.property.2.2 ⟨x,hx⟩

theorem within_eq (hr : 0 < R) (q : Class α D C d R) (w : List Bool) :
    EqOn (within R w (coord q [])) (coord q w) (box R) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro x hx
    simp only [within, fderivWithin_congr ih (ih hx), coord_derivative hr q _ x hx]
    cases i <;> simp [direction]

theorem admissible (hr : 0 < R) (q : Class α D C d R) :
    Admissible α D C d R (coord q []) := by
  refine ⟨coord_smooth hr q [], ?_, coord_odd q, coord_div hr q⟩
  intro w z hz
  rw [within_eq hr q w hz]
  exact coord_bound q w z hz

theorem bundle_coord (hr : 0 < R) (ha : Admissible α D C d R f) (w : List Bool) :
    EqOn (coord (bundle hr ha) w) (within R w f) (box R) := by
  intro x hx
  rw [coord, rep_of_mem _ hx]
  exact decode_encode _

theorem coord_continuous (V : C(X, Class α D C d R)) (w : List Bool) :
    Continuous fun z : X × box R => coord (V z.1) w z.2 := by
  have hq : Continuous (fun x : X => (V x).val w) :=
    (continuous_apply w).comp V.continuous.subtypeVal
  apply (decode.continuous.comp ((hq.comp continuous_fst).eval continuous_snd)).congr
  intro q
  rw [coord, rep_of_mem _ q.2.property]
  rfl

theorem within_continuous (hr : 0 < R) (V : C(X, Class α D C d R)) (w : List Bool) :
    Continuous fun z : X × box R => within R w (coord (V z.1) []) z.2 :=
  (coord_continuous V w).congr fun z => (within_eq hr _ w z.2.property).symm

/-- Uniform convergence in both time and space for each spatial derivative. -/
def path {T : ℝ} (hr : 0 < R) (V : C(X × Time T, Class α D C d R)) (w : List Bool) :
    C(X, C(Time T, C(box R, Point))) :=
  (⟨_, within_continuous hr V w⟩ : C((X × Time T) × box R, Point)).curry.curry

theorem path_apply {T : ℝ} (hr : 0 < R) (V : C(X × Time T, Class α D C d R)) (w : List Bool)
    (x : X) (t : Time T) (z : box R) :
    path hr V w x t z = within R w (coord (V (x, t)) []) z := rfl

/-! ## Exterior projection in space and along a time family

The objective is written directly as an integral on the physical box.
The minimizer is unique there as a function with all its derivatives.
The family can be parametrized by any topological space, including a
product with the closed time interval.
-/

variable {g : Point → Point}

/-- Squared spatial discrepancy, with the Euclidean length of a velocity. -/
def sqError (R : ℝ) (f g : Point → Point) : ℝ :=
  ∫ z : box R, PV.radius (f z - g z) ^ 2 ∂boxMeasure R

theorem sqError_setIntegral (R : ℝ) (f g : Point → Point) :
    sqError R f g = ∫ z in box R, PV.radius (f z - g z) ^ 2 :=
  integral_subtype_comap (μ := volume) (s := box R) isClosed_closedBall.measurableSet
    (fun z => PV.radius (f z - g z) ^ 2)

theorem sqError_integrable (hf : ContinuousOn f (box R)) (hg : ContinuousOn g (box R)) :
    Integrable (fun z : box R => PV.radius (f z - g z) ^ 2) (boxMeasure R) := by
  rw [← integrableOn_univ]
  have hc : Continuous (fun z : box R => PV.radius (f z - g z) ^ 2) :=
    (PV.radius_continuous.comp (hf.domRestrict.sub hg.domRestrict)).pow 2
  exact hc.continuousOn.integrableOn_compact isCompact_univ

def spatial (hf : ContinuousOn f (box R)) : C(box R, Vec) :=
  ⟨fun z => encode (f z), encode.continuous.comp hf.domRestrict⟩

def realize (hf : ContinuousOn f (box R)) : Hilbert R :=
  ContinuousMap.toLp 2 (boxMeasure R) ℝ (spatial hf)

theorem sqError_eq (hf : ContinuousOn f (box R)) (hg : ContinuousOn g (box R)) :
    sqError R f g = ‖realize hf - realize hg‖ ^ 2 := by
  unfold sqError realize
  rw [← map_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (boxMeasure R)
    (spatial hf - spatial hg)] with z hz
  rw [real_inner_self_eq_norm_sq, hz]
  change _ = ‖encode (f z) - encode (g z)‖ ^ 2
  rw [← map_sub, norm_encode]

theorem realize_bundle (hr : 0 < R) (ha : Admissible α D C d R f) :
    realize ha.smooth.continuousOn = inclusion (bundle hr ha) := rfl

theorem realize_coord (hr : 0 < R) (q : Class α D C d R) :
    realize (coord_smooth hr q []).continuousOn = inclusion q := by
  unfold realize inclusion
  congr 1
  apply ContinuousMap.ext
  intro z
  change encode (coord q [] z) = q.val [] z
  rw [coord, rep_of_mem _ z.property, encode_decode]

theorem slice_continuous {F : X → Point → Point}
    (hc : Continuous fun z : X × box R => F z.1 z.2) (x : X) : ContinuousOn (F x) (box R) :=
  continuousOn_iff_continuous_domRestrict.mpr (hc.comp (continuous_const.prodMk continuous_id))

theorem realize_continuous {F : X → Point → Point}
    (hc : Continuous fun z : X × box R => F z.1 z.2) :
    Continuous (fun x => realize (slice_continuous hc x)) :=
  (ContinuousMap.toLp 2 (boxMeasure R) ℝ).continuous.comp
    (⟨_, encode.continuous.comp hc⟩ : C(X × box R, Vec)).curry.continuous

/-- Projection after equation `gc:exterior`. Joint continuity of the
observed values already gives continuity into the smooth topology.
Equalities of admissible inputs are recovered on the entire closed
square, including all ordered partial derivatives. -/
theorem project_exterior (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hr : 0 < R) (hC : 0 ≤ C)
    (F : X → Point → Point) (hc : Continuous fun z : X × box R => F z.1 z.2) :
    ∃ V : C(X, Class α D C d R),
      (∀ x, Admissible α D C d R (coord (V x) [])) ∧
      (∀ w, Continuous (fun z : X × box R => within R w (coord (V z.1) []) z.2)) ∧
      (∀ x y, sqError R (coord (V x) []) (coord (V y) []) ≤ sqError R (F x) (F y)) ∧
      (∀ x g, Admissible α D C d R g → sqError R (F x) (coord (V x) []) ≤ sqError R (F x) g) ∧
      (∀ x g, Admissible α D C d R g → sqError R (F x) g ≤ sqError R (F x) (coord (V x) []) →
        ∀ w, EqOn (within R w (coord (V x) [])) (within R w g) (box R)) ∧
      (∀ x, Admissible α D C d R (F x) →
        ∀ w, EqOn (within R w (coord (V x) [])) (within R w (F x)) (box R)) := by
  obtain ⟨P, hp, hfix, hmin, huniq⟩ := project_box α hD hd hr hC
  let J : X → Hilbert R := fun x => realize (slice_continuous hc x)
  let V : C(X, Class α D C d R) := ⟨fun x => P (J x), P.continuous.comp (realize_continuous hc)⟩
  have cv (x : X) := (coord_smooth hr (V x) []).continuousOn
  refine ⟨V, fun x => admissible hr (V x), within_continuous hr V, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [sqError_eq (cv x) (cv y), sqError_eq (slice_continuous hc x) (slice_continuous hc y),
      realize_coord hr, realize_coord hr]
    have hxy := hp.dist_le_mul (J x) (J y)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hxy
    exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
  · intro x g hg
    rw [sqError_eq (slice_continuous hc x) (cv x), sqError_eq (slice_continuous hc x)
      hg.smooth.continuousOn, realize_coord hr, realize_bundle hr hg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin (J x) (bundle hr hg)) 2
  · intro x g hg h w
    rw [sqError_eq (slice_continuous hc x) (cv x), sqError_eq (slice_continuous hc x)
      hg.smooth.continuousOn, realize_coord hr, realize_bundle hr hg] at h
    have he : V x = bundle hr hg :=
      huniq (J x) (bundle hr hg) (le_of_sq_le_sq h (norm_nonneg _))
    rw [he]
    exact (within_eq hr _ w).trans (bundle_coord hr hg w)
  · intro x hx w
    have he : V x = bundle hr hx := hfix (bundle hr hx)
    rw [he]
    exact (within_eq hr _ w).trans (bundle_coord hr hx w)

/-- An unconstrained trial field on a cylinder can be repaired by one
spatial projection at each time. Every admissible prefix is recovered.
For each derivative, dependence on the parameter is uniform in time
and space. -/
theorem project_time {T : ℝ} (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hr : 0 < R) (hC : 0 ≤ C)
    (F : X → ℝ → Point → Point)
    (hc : Continuous fun z : (X × Time T) × box R => F z.1.1 z.1.2 z.2) :
    ∃ W : X → ℝ → Point → Point,
      (∀ x t, t ∈ Icc 0 T → Admissible α D C d R (W x t)) ∧
      (∀ w, ∃ J : C(X, C(Time T, C(box R, Point))),
        ∀ x t z, J x t z = within R w (W x t) z) ∧
      (∀ x y t, t ∈ Icc 0 T → sqError R (W x t) (W y t) ≤ sqError R (F x t) (F y t)) ∧
      (∀ x t, t ∈ Icc 0 T → ∀ g, Admissible α D C d R g →
        sqError R (F x t) (W x t) ≤ sqError R (F x t) g) ∧
      (∀ x t, t ∈ Icc 0 T → ∀ g, Admissible α D C d R g →
        sqError R (F x t) g ≤ sqError R (F x t) (W x t) → EqOn (W x t) g (box R)) ∧
      (∀ x b, b ∈ Icc 0 T → (∀ t ∈ Icc 0 b, Admissible α D C d R (F x t)) →
        ∀ t ∈ Icc 0 b, ∀ w, EqOn (within R w (W x t)) (within R w (F x t)) (box R)) := by
  classical
  obtain ⟨V, hv, _, hlip, hmin, huniq, hfix⟩ := project_exterior α hD hd hr hC
    (fun p : X × Time T => F p.1 p.2) hc
  let W : X → ℝ → Point → Point := fun x t =>
    if ht : t ∈ Icc 0 T then coord (V (x, ⟨t, ht⟩)) [] else 0
  have he (x : X) (t : ℝ) (ht : t ∈ Icc 0 T) : W x t = coord (V (x, ⟨t, ht⟩)) [] :=
    dite_eq_left ht
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    rw [he x t ht]
    exact hv _
  · intro w
    refine ⟨path hr V w, fun x t z => ?_⟩
    rw [he x t t.property]
    rfl
  · intro x y t ht
    rw [he x t ht, he y t ht]
    exact hlip (x, ⟨t, ht⟩) (y, ⟨t, ht⟩)
  · intro x t ht g hg
    rw [he x t ht]
    exact hmin (x, ⟨t, ht⟩) g hg
  · intro x t ht g hg
    rw [he x t ht]
    exact fun h => huniq (x, ⟨t, ht⟩) g hg h []
  · intro x b hb hp t ht w
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hb.2⟩
    rw [he x t ht']
    exact hfix (x, ⟨t, ht'⟩) (hp t ht) w

end GsqgSingular.Causal.Exterior
