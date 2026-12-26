/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueCoordinate
public import GsqgSingular.BareGlueTransfer

@[expose] public section

/-!
# Locality on the physical torus and the central square

The central copy of a small profile does not meet a different
translate even after enlarging the kernel support. The exterior
argument controls germs of the residual, so that it transfers all
derivative orders for which the residual exists.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open MovingFrame
open EarlyKernel (Kd Kd_agree)
open PV.Convolution (squareVelocity)

variable {R D d δ α ν S t w : ℝ} {e x z : Point} {M : ℝ → Mat} {n : ℕ}
variable {f g v p q θ : Field} {U V : Point → Point}

def NearFrame (δ : ℝ) (e : Point) (R : ℝ) (f : Field) : Prop :=
  ∀ x ∈ cell, f x ≠ 0 → ‖toPlane δ e x‖ ≤ R

def Vacant (δ : ℝ) (e : Point) (R d : ℝ) (x : Point) : Prop :=
  ‖x‖ + 2*δ*d < π+1 ∧ R+d < ‖toPlane δ e x‖

theorem Confined.near (h : Confined R v) (hδ : 0 < δ) (he : dot e e = 1)
    (hR : 2*δ*R < 1) : NearFrame δ e R (place δ e v) := by
  intro y hy hn
  rw [(h.center hδ he hR hy).eq_of_nhds] at hn
  exact h _ hn

theorem NearFrame.extended (h : NearFrame δ e R f)
    (hδ : 0 < δ) (he : dot e e = 1) (hR : 2*δ*R < 1) (hf : Periodic f)
    (hx : ‖x‖ < π+1) (hn : f x ≠ 0) : ‖toPlane δ e x‖ ≤ R := by
  obtain ⟨y,hy,k,hk⟩ := Quotient.exists_cell x
  have hny : f y ≠ 0 := by rw [hk,hf] at hn; exact hn
  have hr := h y hy hny
  have hs : ‖y‖ < 1 := by
    have hh := physical_norm hδ he (toPlane δ e y)
    rw [toPhysical_plane hδ he] at hh
    exact hh.trans_lt ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_lt hR)
  have ht : ‖lattice k‖ < 2*π := by
    have hn' := norm_sub_le x y
    rw [hk,add_sub_cancel_left] at hn'
    exact hn'.trans_lt (by rw [← hk]; linarith [Real.pi_gt_three])
  rw [hk,BareTangent.norm_lattice_small ht,add_zero]
  exact hr

theorem Vacant.neighbor (h : Vacant δ e R d x) :
    ∀ᶠ y in 𝓝 x, Vacant δ e R d y :=
  ((continuous_norm.add continuous_const).continuousAt.eventually (gt_mem_nhds h.1)).and
    ((toPlane δ e).continuous.norm.continuousAt.eventually (lt_mem_nhds h.2))

theorem Vacant.germ (h : Vacant δ e R d x)
    (hδ : 0 < δ) (he : dot e e = 1) (hR : 2*δ*R < 1) (hd : 0 < d)
    (hper : Periodic (f-g)) (hfg : NearFrame δ e R (f-g)) : f =ᶠ[𝓝 x] g := by
  filter_upwards [h.neighbor] with y hy
  by_contra hne
  have h₁ : ‖y‖ < π+1 :=
    (lt_add_of_pos_right _ (by positivity : 0 < 2*δ*d)).trans hy.1
  exact not_le.mpr ((lt_add_of_pos_right _ hd).trans hy.2)
    (hfg.extended hδ he hR hper h₁ (sub_ne_zero.mpr hne))

/-- Every argument of the normalized short convolution still lies
in a valid chart, and misses the support of the lifted difference. -/
theorem Vacant.zero (h : Vacant δ e R d x)
    (hδ : 0 < δ) (he : dot e e = 1) (hR : 2*δ*R < 1)
    (hper : Periodic f) (hf : NearFrame δ e R f)
    (hz : ‖toPlane δ e x - z‖ ≤ d) : f (toPhysical δ e z) = 0 := by
  have hl := physical_norm hδ he (toPlane δ e x - z)
  rw [map_sub,toPhysical_plane hδ he] at hl
  have hn : ‖toPhysical δ e z‖ < π+1 := by
    have hp := norm_sub_le x (x-toPhysical δ e z)
    rw [sub_sub_cancel] at hp
    exact hp.trans_lt ((add_le_add le_rfl (hl.trans
      (mul_le_mul_of_nonneg_left hz (by positivity)))).trans_lt h.1)
  by_contra hne
  have hzn := hf.extended hδ he hR hper hn hne
  rw [toPlane_physical hδ he] at hzn
  exact not_le.mpr h.2
    ((norm_le_norm_sub_add _ _).trans ((add_le_add hz hzn).trans_eq (add_comm _ _)))

theorem square_same (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hw : 0 < w)
    (ht : t ∈ Icc 0 S) (hd : 0 < d) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper : Periodic (f-g)) (hfg : NearFrame (F.δ w t) (F.e t) R (f-g))
    (h : Vacant (F.δ w t) (F.e t) R d x) :
    squareVelocity α (F.δ w t*d) (transpose (F.e t)) f x =
    squareVelocity α (F.δ w t*d) (transpose (F.e t)) g x := by
  have heq : Kd α d (f ∘ F.A w t) (F.B w t x) =
      Kd α d (g ∘ F.A w t) (F.B w t x) :=
    Kd_agree ha hb hd (c := 0) (fun _ hz =>
      h.zero (F.δ_pos hw ht) (F.unit _ ht) hR hper hfg hz)
  rw [square_recover F ha hb hd hw ht hf,square_recover F ha hb hd hw ht hg]
  simp only [Function.comp_apply,Pi.smul_apply,heq]

theorem square_off (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hw : 0 < w)
    (ht : t ∈ Icc 0 S) (hd : 0 < d) (hR : 2*F.δ w t*R < 1)
    (hf : ContDiff ℝ 1 f) (hper : Periodic f)
    (hfg : NearFrame (F.δ w t) (F.e t) R f)
    (h : Vacant (F.δ w t) (F.e t) R d x) :
    squareVelocity α (F.δ w t*d) (transpose (F.e t)) f x = 0 := by
  rw [square_same F ha hb hw ht hd hR hf (g := 0) contDiff_const
    (by simpa using hper) (by simpa using hfg) h]
  simp [squareVelocity,PV.Convolution.action]

theorem actual_exterior (F : Frame S M) (ha : 1 < α) (hb : α < 2) (hw : 0 < w)
    (ht : t ∈ Icc 0 S) (hd : 0 < d) (hR : 2*F.δ w t*R < 1) (hdr : d ≤ R)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hθ : ContDiff ℝ 1 θ)
    (hp : Periodic (f-g)) (hq : Periodic (p-q)) (hy : Periodic θ)
    (hfg : NearFrame (F.δ w t) (F.e t) R (f-g))
    (hpq : NearFrame (F.δ w t) (F.e t) R (p-q))
    (hyoung : NearFrame (F.δ w t) (F.e t) R θ)
    (hx : x ∈ cell) (hx' : R+d < ‖F.B w t x‖) (a : ℝ) (U : Point → Point) :
    actual α (F.δ w t*d) a (F.e t) U
      (squareVelocity α (F.δ w t*d) (transpose (F.e t)) θ) f p =ᶠ[𝓝 x]
    actual α (F.δ w t*d) a (F.e t) U 0 g q := by
  have hδ := F.δ_pos hw ht
  have he := F.unit _ ht
  have h : Vacant (F.δ w t) (F.e t) R d x :=
    ⟨add_lt_add_of_le_of_lt (BareTangent.cell_norm hx)
      ((mul_le_mul_of_nonneg_left hdr (by positivity)).trans_lt hR),hx'⟩
  filter_upwards [h.neighbor] with y hy'
  have h1 := hy'.germ hδ he hR hd hp hfg
  have h2 := (hy'.germ hδ he hR hd hq hpq).eq_of_nhds
  have h3 := square_same F ha hb hw ht hd hR hf hg hp hfg hy'
  have h4 := square_off F ha hb hw ht hd hR hθ hy hyoung hy'
  simp only [actual,advect,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,h1.fderiv_eq,h2,h3,h4]

/-- Agreement of the two representatives up to radius D is enough
to identify all the jets of their material residuals up to radius R. -/
theorem material_germ (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hD : R+d < D) (hx : ‖x‖ ≤ R)
    (hfg : ∀ z, ‖z‖ ≤ D → f z = g z)
    (hpq : ∀ z, ‖z‖ ≤ D → p z = q z)
    (hUV : ∀ z, ‖z‖ ≤ D → U z = V z) (ν : ℝ) :
    material α d ν U f p =ᶠ[𝓝 x] material α d ν V g q := by
  have h : ‖x‖ < D-d := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  have hny : ‖y‖ < D := by linarith
  have he : f =ᶠ[𝓝 y] g := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hny)] with z hz
    exact hfg _ hz.le
  have he' : Kd α d f y = Kd α d g y := by
    apply Kd_agree ha hb hd (c := 0)
    intro z hz
    rw [sub_eq_zero]
    apply hfg
    have h₁ := norm_sub_le y (y-z)
    rw [sub_sub_cancel] at h₁
    exact h₁.trans ((add_le_add le_rfl hz).trans (by linarith))
  simp only [material,advect,Pi.add_apply,Pi.smul_apply,he.fderiv_eq,he',
    hpq y hny.le,hUV y hny.le]

end GsqgSingular.BareGlue
