/- The moving hyperplane construction adapts Jianuo Xu, x-jn/gsqg-blowup,
   Gsqg/Indefinite.lean and Gsqg/Forced.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The real formulation permits arbitrary terminal values and continuous
   decreasing forms. -/
module

public import GsqgSingular.HyperplaneBound
public import GsqgSingular.Propagator

@[expose] public section

/-!
# The terminal hyperplane of `ev:hyper`

The evolution is the actual two-time propagator of the moving operator.
The homogeneous path `auxiliary` starts at the final time. The driven path
`selected` starts at the left endpoint with the minimum-norm initial value.
Both paths are defined for the full interval, including integrable sources.
-/

noncomputable section
namespace GsqgSingular.Hyperplane.Evolution

open Set MeasureTheory Filter GsqgSingular.Propagator
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a t b N s u z : ℝ} {S : Evolution E a t b}
variable {X Y F : ℝ → E} {x y : E}

theorem flow_orbit (S : Evolution E a t b) (hs : s ∈ Icc a t) (x : E) :
    S.Orbit 0 (fun r => flow S.contA s r x) := by
  have h := flow_solves S.contA hs x
  exact ⟨h.1, h.2.2⟩

theorem Orbit.flow (hX : S.Orbit 0 X) (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) :
    Propagator.flow S.contA s u (X s) = X u :=
  solves_unique S.contA (F := (fun _ => 0)) intervalIntegrable_const hs
    (flow_solves S.contA hs (X s)) ⟨hX.1, rfl, hX.2⟩ hu

theorem Orbit.nonzero (hY : S.Orbit 0 Y) (hy : Y t ≠ 0) (hs : s ∈ Icc a t) :
    Y s ≠ 0 := by
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  exact (hY.flow ht hs) ▸ flow_ne_zero S.contA ht hs hy

/-- Forward energy monotonicity for every initial vector. -/
theorem flow_energy (S : Evolution E a t b) (hb : 0 ≤ b)
    (hs : s ∈ Icc a t) (hu : u ∈ Icc s t) (x : E) :
    energy (S.H u) (flow S.contA s u x) ≤ energy (S.H s) x := by
  have h := energy_antitone hb (S.flow_orbit hs x) hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1
  simpa only [flow_self S.contA hs] using h

/-- The ratio estimate for coercive high frequencies. Only the endpoint
constants are needed. -/
theorem flow_coercive (hb : 0 ≤ b) {m M : ℝ}
    (hs : s ∈ Icc a t) (hu : u ∈ Icc s t) (hm : 0 < m)
    (hl : ∀ x, m * ‖x‖ ^ 2 ≤ energy (S.H u) x)
    (hh : ∀ x, energy (S.H s) x ≤ M * ‖x‖ ^ 2) :
    ‖flow S.contA s u‖ ≤ Real.sqrt (M / m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have h := (hl _).trans ((S.flow_energy hb hs hu x).trans (hh x))
  have h' : ‖flow S.contA s u x‖ ^ 2 ≤ M / m * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ m]
    exact h
  refine (Real.le_sqrt_of_sq_le h').trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The symplectic bracket transports every vector to its final hyperplane. -/
theorem flow_bracket (hY : S.Orbit 0 Y) (hs : s ∈ Icc a t) (hu : u ∈ Icc a t)
    (x : E) : bracket S.J (Y u) (flow S.contA s u x) = bracket S.J (Y s) x := by
  have h := bracket_constant hY (S.flow_orbit hs x) hs hu
  simpa only [flow_self S.contA hs] using h

/-- Nonnegativity on the plane at final time implies the same at every
earlier time. -/
theorem nonneg_earlier (hb : 0 ≤ b) (hY : S.Orbit 0 Y)
    (hterminal : S.NonnegOnPlane t (Y t)) (hs : s ∈ Icc a t) :
    S.NonnegOnPlane s (Y s) := by
  intro x hx
  have ht := right_mem_Icc.mpr (hs.1.trans hs.2)
  exact (hterminal _ ((flow_bracket hY hs ht x).trans hx)).trans
    (S.flow_energy hb hs (right_mem_Icc.mpr hs.2) x)

theorem flow_bound (hB : S.Bounds N) (hY : S.Orbit 0 Y)
    (hterminal : S.NonnegOnPlane t (Y t))
    (hs : s ∈ Icc a t) (hu : u ∈ Icc s t) (hx : bracket S.J (Y s) x = 0) :
    ‖flow S.contA s u x‖ ≤ Real.sqrt (factor b N) * ‖x‖ := by
  have h := forward_plane hB hY (S.flow_orbit hs x) hterminal hs
    ⟨hs.1.trans hu.1, hu.2⟩ hu.1 (by simpa only [flow_self S.contA hs] using hx)
  simpa only [flow_self S.contA hs] using h

/-- The backward path denoted by `Y` in `ev:hyper`. -/
def auxiliary (S : Evolution E a t b) (y : E) (r : ℝ) : E := flow S.contA t r y

theorem auxiliary_orbit (S : Evolution E a t b) (hat : a ≤ t) (y : E) :
    S.Orbit 0 (S.auxiliary y) :=
  S.flow_orbit (right_mem_Icc.mpr hat) y

theorem auxiliary_final (S : Evolution E a t b) (hat : a ≤ t) (y : E) :
    S.auxiliary y t = y :=
  flow_self S.contA (right_mem_Icc.mpr hat) y

theorem auxiliary_nonzero (S : Evolution E a t b) (hy : y ≠ 0) (hs : s ∈ Icc a t) :
    S.auxiliary y s ≠ 0 :=
  flow_ne_zero S.contA (right_mem_Icc.mpr (hs.1.trans hs.2)) hs hy

/-- The homogeneous conclusions in `ev:hyper` with just the terminal data given. -/
theorem hyperplane (hB : S.Bounds N) (hterminal : S.NonnegOnPlane t y)
    (hs : s ∈ Icc a t) :
    S.NonnegOnPlane s (S.auxiliary y s) ∧
    ∀ u ∈ Icc s t,
      (∀ x, bracket S.J (S.auxiliary y s) x = 0 →
        ‖flow S.contA s u x‖ ≤ Real.sqrt (factor b N) * ‖x‖) ∧
      ‖S.auxiliary y u‖ ≤ Real.sqrt (factor b N) * ‖S.auxiliary y s‖ := by
  have hat := hs.1.trans hs.2
  have hY := S.auxiliary_orbit hat y
  have hterm : S.NonnegOnPlane t (S.auxiliary y t) := by
    rwa [S.auxiliary_final hat]
  refine ⟨nonneg_earlier hB.pos.le hY hterm hs, fun u hu => ⟨?_, ?_⟩⟩
  · exact fun _ hx => flow_bound hB hY hterm hs hu hx
  · exact forward_normal hB hY hterm hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1

/-- The prescribed initial vector `ev:init`. -/
def initial (S : Evolution E a t b) (y : E) (z : ℝ) (F : ℝ → E) :=
  normal S.J (S.auxiliary y a) (target S.J (S.auxiliary y) F t z a)

/-- The driven selection computed from an arbitrary terminal scalar. -/
def selected (S : Evolution E a t b) (y : E) (z : ℝ)
    (hF : IntervalIntegrable F volume a t) : ℝ → E :=
  solveInt S.contA hF a (S.initial y z F)

theorem selected_orbit (S : Evolution E a t b) (hat : a ≤ t)
    (y : E) (z : ℝ) (hF : IntervalIntegrable F volume a t) :
    S.Orbit F (S.selected y z hF) := by
  have h := solveInt_solves S.contA hF (left_mem_Icc.mpr hat) (S.initial y z F)
  exact ⟨h.1, h.2.2⟩

theorem selected_initial (S : Evolution E a t b) (hat : a ≤ t)
    (y : E) (z : ℝ) (hF : IntervalIntegrable F volume a t) :
    S.selected y z hF a = S.initial y z F :=
  solveInt_self S.contA hF (left_mem_Icc.mpr hat) _

theorem selected_line (S : Evolution E a t b) (hat : a ≤ t)
    (y : E) (z : ℝ) (hF : IntervalIntegrable F volume a t) :
    ∃ c : ℝ, S.selected y z hF a = c • S.J.op (S.auxiliary y a) := by
  rw [S.selected_initial hat]
  exact ⟨_, rfl⟩

theorem selected_terminal (S : Evolution E a t b) (hat : a ≤ t) (hy : y ≠ 0)
    (z : ℝ) (hF : IntervalIntegrable F volume a t) :
    bracket S.J y (S.selected y z hF t) = z := by
  have ha := left_mem_Icc.mpr hat
  have h := bracket_integral (S.auxiliary_orbit hat y) (S.selected_orbit hat y z hF)
    ha (right_mem_Icc.mpr hat)
  rw [S.auxiliary_final hat, S.selected_initial hat, initial,
    normal_bracket _ (S.auxiliary_nonzero hy ha), target] at h
  linarith only [h]

omit [CompleteSpace E] in
theorem orbit_target (hY : S.Orbit 0 Y) (hX : S.Orbit F X)
    (htarget : bracket S.J (Y t) (X t) = z) (hs : s ∈ Icc a t) :
    bracket S.J (Y s) (X s) = target S.J Y F t z s := by
  have h := bracket_integral hY hX hs (right_mem_Icc.mpr (hs.1.trans hs.2))
  unfold target
  linarith only [htarget, h]

theorem selected_target (S : Evolution E a t b) (hy : y ≠ 0)
    (z : ℝ) (hF : IntervalIntegrable F volume a t) (hs : s ∈ Icc a t) :
    bracket S.J (S.auxiliary y s) (S.selected y z hF s) =
      target S.J (S.auxiliary y) F t z s := by
  have hat := hs.1.trans hs.2
  exact orbit_target (S.auxiliary_orbit hat y) (S.selected_orbit hat y z hF)
    (by rw [S.auxiliary_final hat, S.selected_terminal hat hy]) hs

theorem initial_minimum (hat : a ≤ t) (hy : y ≠ 0)
    (hX : S.Orbit F X) (hterm : bracket S.J y (X t) = z) :
    ‖S.initial y z F‖ ≤ ‖X a‖ := by
  have ha := left_mem_Icc.mpr hat
  exact normal_min _ (S.auxiliary_nonzero hy ha)
    (orbit_target (S.auxiliary_orbit hat y) hX (by rwa [S.auxiliary_final hat]) ha)

theorem initial_unique (hat : a ≤ t) (hy : y ≠ 0)
    (hX : S.Orbit F X) (hterm : bracket S.J y (X t) = z)
    (hmin : ‖X a‖ ≤ ‖S.initial y z F‖) :
    X a = S.initial y z F := by
  have ha := left_mem_Icc.mpr hat
  exact normal_unique _ (S.auxiliary_nonzero hy ha)
    (orbit_target (S.auxiliary_orbit hat y) hX (by rwa [S.auxiliary_final hat]) ha) hmin

/-- For the principal wave, the normal-line condition and the prescribed
final value already give uniqueness without any growth assumptions. -/
theorem selected_unique (hat : a ≤ t) (hy : y ≠ 0)
    (hF : IntervalIntegrable F volume a t) (hX : S.Orbit F X)
    (hterm : bracket S.J y (X t) = z)
    (hline : ∃ c : ℝ, X a = c • S.J.op (S.auxiliary y a)) :
    EqOn X (S.selected y z hF) (Icc a t) := by
  have ha := left_mem_Icc.mpr hat
  have hx : X a = S.initial y z F :=
    normal_of_line _ (S.auxiliary_nonzero hy ha)
      (orbit_target (S.auxiliary_orbit hat y) hX (by rwa [S.auxiliary_final hat]) ha) hline
  exact solves_unique S.contA hF ha ⟨hX.1, hx, hX.2⟩
    (solveInt_solves S.contA hF ha (S.initial y z F))

/-- The bound depends on the terminal scalar and on the L¹ norm of the
forcing. It holds for every solution starting in the normal line. -/
theorem orbit_bound (hB : S.Bounds N) (hY : S.Orbit 0 Y)
    (hy : Y t ≠ 0) (hterminal : S.NonnegOnPlane t (Y t)) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (hz : bracket S.J (Y t) (X t) = z)
    (hline : ∃ c : ℝ, X a = c • S.J.op (Y a)) (hu : u ∈ Icc a t) :
    ‖X u‖ ≤ 6 * factor b N * Real.sqrt (factor b N) * dataSize a t (Y t) z F := by
  have hat := hu.1.trans hu.2
  have ha := left_mem_Icc.mpr hat
  let p := Real.sqrt (factor b N) * dataSize a t (Y t) z F
  have hne : ∀ r ∈ Icc a t, Y r ≠ 0 := fun _ hr => hY.nonzero hy hr
  have hprop : ∀ r ∈ Icc a t, ∀ v ∈ Icc a t, r ≤ v →
      ‖Y v‖ ≤ Real.sqrt (factor b N) * ‖Y r‖ := fun _ hr _ hv =>
    forward_normal hB hY hterminal hr hv
  have hn (r : ℝ) (hr : r ∈ Icc a t) : |bracket S.J (Y r) (X r)| / ‖Y r‖ ≤ p := by
    rw [orbit_target hY hX hz hr]
    exact target_bound _ (Real.sqrt_nonneg _) hY.1.continuousOn hne hprop hF z hr
  have hinit : ‖X a‖ ≤ p := by
    have hx := normal_of_line S.J (hne _ ha) (show bracket S.J (Y a) (X a) =
      bracket S.J (Y a) (X a) from rfl) hline
    exact (congrArg norm hx).trans_le ((normal_norm _ (hne _ ha) _).trans_le (hn _ ha))
  have hint : (∫ r in a..t, ‖F r‖) ≤ p :=
    (le_add_of_nonneg_left (div_nonneg (abs_nonneg z) (norm_nonneg (Y t)))).trans
      (le_mul_of_one_le_left (dataSize_nonneg hat (Y t) z F) (sqrt_factor_one hB.pos N))
  have hlower (r : ℝ) (hr : r ∈ Icc a t) :
      -(3 * N * ‖X r‖ * p) ≤ energy (S.H r) (X r) :=
    energy_lower S.J (hB.normH _ hr) (hne _ hr) (nonneg_earlier hB.pos.le hY hterminal hr)
      (X r) (hn _ hr)
  rw [mul_assoc (6 * factor b N)]
  exact forced_bound hat hB hX hF hinit hint hlower hu

/-- The inhomogeneous conclusion of `ev:hyper`, with `R_*^(3/2)` written
as `R_* * √R_*`. No norm of a time derivative of the operators occurs. -/
theorem selected_bound (hB : S.Bounds N) (hy : y ≠ 0) (hterminal : S.NonnegOnPlane t y)
    (z : ℝ) (hF : IntervalIntegrable F volume a t) (hu : u ∈ Icc a t) :
    ‖S.selected y z hF u‖ ≤
      6 * factor b N * Real.sqrt (factor b N) * dataSize a t y z F := by
  have hat := hu.1.trans hu.2
  have hY := S.auxiliary_orbit hat y
  have hfin := S.auxiliary_final hat y
  have h := orbit_bound hB hY (by rwa [hfin]) (by rwa [hfin])
    (S.selected_orbit hat y z hF) hF (z := z)
    (by rw [hfin, S.selected_terminal hat hy]) (S.selected_line hat y z hF) hu
  rwa [hfin] at h

end GsqgSingular.Hyperplane.Evolution
