/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldJets

@[expose] public section

/-!
# Recovering the exterior projection on an old plateau

Three scalar inequalities suffice for the full hierarchy of derivative
bounds. The first derivative at the centre is subtracted exactly.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Synthesis PV Causal.Exterior
open PV.Convolution (exteriorVelocity)

variable {α δ d ν ρ H D C R t B : ℝ} {e x : Point} {U V : Point → Point}
  {S : Finset ℕ} {g : ℕ → Field} {f : Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {M : Mat}

theorem second_of_iterated (U : Point → Point) (z : Point) :
    ‖fderiv ℝ (fderiv ℝ U) z‖ = ‖iteratedFDeriv ℝ 2 U z‖ :=
  ((norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one _)).symm

theorem taylor_box (hc : ContDiff ℝ ∞ U) (hr : 0 < R) (hB : 0 ≤ B)
    (h₀ : U 0 = 0) (h₁ : fderiv ℝ U 0 = 0)
    (h₂ : ∀ z ∈ box R, ‖iteratedFDeriv ℝ 2 U z‖ ≤ B) :
    ∀ z ∈ box R, ‖U z‖ ≤ 4 * B * R^2 ∧ ‖fderiv ℝ U z‖ ≤ 2 * B * R := by
  have hcv : Convex ℝ (box R) := convex_closedBall _ _
  have h0 : (0 : Point) ∈ box R := Metric.mem_closedBall_self (by positivity)
  have hD (z) (hz : z ∈ box R) : ‖fderiv ℝ U z‖ ≤ 2 * B * R := by
    have hh := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
      (fun y hy => (second_of_iterated U y).le.trans (h₂ y hy)) h0 hz
    rw [h₁,sub_zero,sub_zero] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
      hB).trans_eq (by ring))
  intro z hz
  refine ⟨?_,hD z hz⟩
  have hh := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hc.differentiable (by simp) y) hD h0 hz
  rw [h₀,sub_zero,sub_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
    (by positivity)).trans_eq (by ring))

private theorem old_powers (hd : 0 < d) (hdr : d ≤ R) (ht : 0 ≤ t)
    (hH : 0 ≤ H) (hr : d*t ≤ 1) (hs : H*R^2*t ≤ B) (m : ℕ) :
    H * t^(m+1) * d^(m+2) ≤ B := by
  have hk : (d*t)^m ≤ 1 := pow_le_one₀ (mul_nonneg hd.le ht) hr
  calc
    H * t^(m+1) * d^(m+2) = H * d^2 * t * (d*t)^m := by
      rw [pow_succ,pow_add d m 2,mul_pow]
      ring
    _ ≤ H * d^2 * t := mul_le_of_le_one_right (by positivity) hk
    _ ≤ H * R^2 * t := by gcongr
    _ ≤ B := hs

/-- Low orders are recovered from the second derivative. The high
orders use only the geometric ratio of successive widths. -/
theorem fit_old (hc : ContDiff ℝ ∞ U) (h₀ : U 0 = 0) (h₁ : fderiv ℝ U 0 = 0)
    (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) (hdr : d ≤ R)
    (ht : 0 < t) (hH : 0 ≤ H) (hr : d*t ≤ 1)
    (hs : H*R^2*t ≤ D ^ (-(α-1)/2))
    (h : ∀ n : ℕ, 2 ≤ n → ∀ z ∈ box R, ‖iteratedFDeriv ℝ n U z‖ ≤
      C^(n+1) * (n.factorial:ℝ)^2 * (H * t^((n:ℝ)-1))) :
    ∀ n : ℕ, ∀ z ∈ box R,
      ‖iteratedFDeriv ℝ n U z‖ ≤ fieldBounds α D (1+C+16*C^3) d n := by
  let A := 1+C+16*C^3
  let E := D ^ (-(α-1)/2)
  have hE : 0 < E := by unfold E; positivity
  have hR := hd.trans_le hdr
  have hA : 1 ≤ A := by unfold A; nlinarith [show 0 < C^3 by positivity]
  have h₃ : 16*C^3 ≤ A := by unfold A; linarith
  have h₂ (z) (hz : z ∈ box R) : ‖iteratedFDeriv ℝ 2 U z‖ ≤ 4*C^3*(H*t) := by
    refine (h 2 le_rfl z hz).trans_eq ?_
    rw [show (((2:ℕ).factorial : ℝ)^2) = 4 by norm_num [Nat.factorial],
      show t^(((2:ℕ):ℝ)-1) = t by norm_num]
    ring
  have hh := taylor_box hc hR (by positivity) h₀ h₁ h₂
  intro n z hz
  unfold fieldBounds
  change _ ≤ E * A^(n+1) * _ / _
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    norm_num
    refine (hh z hz).1.trans ?_
    calc
      4 * (4 * C^3 * (H * t)) * R^2 = H * R^2 * t * (16*C^3) := by ring
      _ ≤ E * A := mul_le_mul hs h₃ (by positivity) hE.le
  | 1 =>
    rw [norm_iteratedFDeriv_one]
    norm_num
    rw [le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_right (hh z hz).2 hd.le).trans ?_
    calc
      2 * (4 * C^3 * (H * t)) * R * d ≤ 2 * (4 * C^3 * (H * t)) * R * R := by gcongr
      _ = H * R^2 * t * (8*C^3) := by ring
      _ ≤ E * A^2 := mul_le_mul hs (by nlinarith [show 0 < C^3 by positivity]) (by positivity) hE.le
  | m+2 =>
    rw [le_div_iff₀ (pow_pos hd _)]
    refine (mul_le_mul_of_nonneg_right (h (m+2) (by omega) z hz) (pow_nonneg hd.le _)).trans ?_
    rw [show t^(((m+2:ℕ):ℝ)-1) = t^(m+1) by
      rw [show ((m+2:ℕ):ℝ)-1 = ↑(m+1:ℕ) by push_cast; ring,Real.rpow_natCast]]
    have hp := old_powers hd hdr ht.le hH hr hs m
    have hCA : C ≤ A := by unfold A; linarith [show 0 < C^3 by positivity]
    calc
      _ = H * t^(m+1) * d^(m+2) * C^(m+2+1) * ((m+2).factorial:ℝ)^2 := by ring
      _ ≤ E * A^(m+2+1) * ((m+2).factorial:ℝ)^2 := by gcongr

theorem fit_far (hC : 0 < C) (hd : 0 < d)
    (hs : ν*d^(1-α) ≤ D^(-(α-1)/2))
    (h : ∀ n : ℕ, ∀ z : Point, ‖iteratedFDeriv ℝ n V z‖ ≤
      C^(n+1) * (n.factorial:ℝ)^2 * ν * d^(1-α-n)) :
    ∀ n : ℕ, ∀ z : Point, ‖iteratedFDeriv ℝ n V z‖ ≤ fieldBounds α D C d n := by
  intro n z
  refine (h n z).trans ?_
  rw [Real.rpow_sub_natCast hd.ne',fieldBounds]
  calc
    _ = ν * d^(1-α) * C^(n+1) * (n.factorial:ℝ)^2 / d^n := by ring
    _ ≤ _ := by gcongr

private theorem boost_bounds (hD : 0 < D) (hd : 0 < d) (hC : 0 < C) (hCB : C ≤ B)
    (α : ℝ) (n : ℕ) : 4 * fieldBounds α D C d n ≤ fieldBounds α D (4*B) d n := by
  have hB := hC.trans_le hCB
  have h4 : (4:ℝ) ≤ 4^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num)
      (show 1 ≤ n+1 by omega)
  unfold fieldBounds
  rw [mul_pow,← mul_div_assoc]
  calc
    _ = D ^ (-(α-1)/2) * (4 * C^(n+1)) * (n.factorial:ℝ)^2 / d^n := by ring
    _ ≤ _ := by gcongr

theorem admissible_add (hu : Solenoidal U) (hv : Solenoidal V)
    (hD : 0 < D) (hd : 0 < d) (hR : 0 < R) (hB : 0 < B) (hC : 0 < C)
    (hu' : ∀ n : ℕ, ∀ z ∈ box R, ‖iteratedFDeriv ℝ n U z‖ ≤ fieldBounds α D B d n)
    (hv' : ∀ n : ℕ, ∀ z : Point, ‖iteratedFDeriv ℝ n V z‖ ≤ fieldBounds α D C d n) :
    Admissible α D (4*(B+C)) d R (U+V) := by
  have hh := hu.add hv
  refine Admissible.of_ambient hR (fun _ _ => hh.smooth.contDiffAt) ?_
    (fun z _ => hh.odd z) (fun z _ => hh.trace z)
  intro w z hz
  refine (ambient_bound hh.smooth w z).trans ?_
  rw [iteratedFDeriv_add_apply (hu.smooth.of_le (show (w.length : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
    (hv.smooth.of_le (show (w.length : ℕ∞ω) ≤ ∞ by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hu' _ z hz) (hv' _ z))) zero_le_two).trans ?_
  linarith only [boost_bounds hD hd hB (le_add_of_nonneg_right hC.le) α w.length,
    boost_bounds hD hd hC (le_add_of_nonneg_left hB.le) α w.length]

/-- The actual old fields, the exterior of the remaining scalar, and
the linear part in the frame. -/
def trial (α δ d : ℝ) (e : Point) (M : Mat) (S : Finset ℕ) (g : ℕ → Field) (f : Field) :
    Point → Point :=
  scaled δ e M (old α S g + exteriorVelocity α (δ*d) (transpose e) f)

/-- This is the (H3) estimate for actual velocities. Its constant is
chosen before all layer parameters, including the number of layers and
the radius of the box. -/
theorem admissible (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D d R δ ν ρ H : ℝ} {e : Point} {M : Mat}
      {S : Finset ℕ} {g : ℕ → Field} {r b l : ℕ → ℝ} {u : ℕ → Point} {f : Field},
      Layers α ρ H S g r b l u → 0 < D → 0 < d → d ≤ R → 0 < δ →
      dot e e = 1 → Measurable f → (∀ y, |f y| ≤ ν*δ^α) → (∀ y, f (-y) = f y) →
      4*δ*R ≤ ρ/4 → H*R^2*(δ/ρ) ≤ D^(-(α-1)/2) → ν*d^(1-α) ≤ D^(-(α-1)/2) →
      fderiv ℝ (old α S g) 0 = M →
      Admissible α D C d R (trial α δ d e M S g f) := by
  obtain ⟨A,hA,hg⟩ := old_gevrey ha hb
  obtain ⟨B,hB,hv⟩ := far_gevrey ha hb
  refine ⟨4*((1+2*A+16*(2*A)^3) + 2*B),by positivity,?_⟩
  intro D d R δ ν ρ H e M S g r b l u f h hD hd hdr hδ he hf hν ho hbox hs ht hM
  have hρ := h.positive
  have hR := hd.trans_le hdr
  have hratio : d*(δ/ρ) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hρ]
    nlinarith
  have hold := h.solenoidal ha hb
  have hm : traceless M := by rw [← hM]; exact hold.trace 0
  have hU := hold.residual hm hδ e
  have h₁ : fderiv ℝ (scaled δ e M (old α S g)) 0 = 0 := by
    rw [scaled_fderiv hδ hold.smooth,map_zero,hM,sub_self]
    simp
  have hfar := solenoidal_exterior ha (mul_pos hδ hd) he hf hν ho
  have hV := hfar.residual (M := 0) (by simp [traceless]) hδ e
  rw [trial,scaled_split]
  refine admissible_add hU hV hD hd hR (by positivity) (by positivity)
    (fit_old hU.smooth hU.zero_at_origin h₁ (by positivity) hD hd hdr
      (div_pos hδ hρ) h.rate hratio hs ?_) (fit_far (by positivity) hd ht ?_)
  · intro n hn z hz
    have hz' := h.small (rectangle_scaled_small he hδ hbox hz)
    refine (scaled_iterated hδ he hold.smooth (.inl hn) z).trans ?_
    refine (mul_le_mul_of_nonneg_left (hg h hz' n (by omega) δ hδ) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  · intro n z
    refine (scaled_iterated hδ he hfar.smooth (.inr rfl) z).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (hv hδ hd he hf hν n ((δ • rotation e) z)) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring

/-- A description of a slice by scalar and geometric data only. The
identity at the origin records the recovered physical frame. -/
def Realized (α D d R : ℝ) (V : Point → Point) : Prop :=
  ∃ (δ ν ρ H : ℝ) (e : Point) (M : Mat) (S : Finset ℕ) (g : ℕ → Field)
      (r b l : ℕ → ℝ) (u : ℕ → Point) (f : Field),
    Layers α ρ H S g r b l u ∧ 0 < δ ∧ dot e e = 1 ∧ Measurable f ∧
    (∀ y, |f y| ≤ ν*δ^α) ∧ (∀ y, f (-y) = f y) ∧
    4*δ*R ≤ ρ/4 ∧ H*R^2*(δ/ρ) ≤ D^(-(α-1)/2) ∧ ν*d^(1-α) ≤ D^(-(α-1)/2) ∧
    fderiv ℝ (old α S g) 0 = M ∧ V = trial α δ d e M S g f

/-- The causal projection fixes the actual field on every prefix
satisfying the scalar and geometric hypotheses, simultaneously in all
derivatives and on the boundary. Continuity of the input is required
only for the field itself. -/
theorem recover_projection (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D d R T : ℝ}, 0 < D → 0 < d → d ≤ R →
      ∀ {X : Type} [TopologicalSpace X] (F : X → ℝ → Point → Point),
      (Continuous fun z : (X × Causal.Time T) × box R => F z.1.1 z.1.2 z.2) →
      ∃ W : X → ℝ → Point → Point,
        (∀ x t, t ∈ Icc 0 T → Admissible α D C d R (W x t)) ∧
        (∀ w, ∃ J : C(X, C(Causal.Time T, C(box R, Point))),
          ∀ x t z, J x t z = within R w (W x t) z) ∧
        (∀ x y t, t ∈ Icc 0 T → sqError R (W x t) (W y t) ≤ sqError R (F x t) (F y t)) ∧
        (∀ x b, b ∈ Icc 0 T → (∀ t ∈ Icc 0 b, Realized α D d R (F x t)) →
          ∀ t ∈ Icc 0 b, ∀ w, EqOn (within R w (W x t)) (within R w (F x t)) (box R)) := by
  obtain ⟨C,hC,h⟩ := admissible ha hb
  refine ⟨C,hC,?_⟩
  intro D d R T hD hd hdr X hX F hc
  obtain ⟨W,hW,hj,hl,_,_,hfix⟩ := project_time (T := T) α hD hd (hd.trans_le hdr) hC.le F hc
  refine ⟨W,hW,hj,hl,fun x t ht hprefix => hfix x t ht (fun s hst => ?_)⟩
  obtain ⟨δ,ν,ρ,H,e,M,S,g,r,b,l,u,f,hg,hδ,he,hf,hν,ho,hbox,hs,ht',hm,hv⟩ := hprefix s hst
  rw [hv]
  exact h hg hD hd hdr hδ he hf hν ho hbox hs ht' hm

end GsqgSingular.OldField
end
