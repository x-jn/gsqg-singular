/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartMargins
public import GsqgSingular.LateStartBudget
public import GsqgSingular.LateStartKernelBudget

@[expose] public section

/-!
# Bounds for the true localized graph and its replacements
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K ε Δ B b A R J e δ θ L : ℝ} {m p : ℕ}
    (hK : 0 ≤ K) (ℓ prim : P.Paths G K (domain ε) m)
    (Z Pr : ℕ → P.Paths G K (domain ε) m)

structure ShellSizes (P : Moving) (p : ℕ) (A R J : ℝ)
    (Z Pr : ℕ → P.Paths G K (domain ε) m) : Prop where
  first : shellMass P.I p A Z ≤ R
  last : shellMass P.J p A Z ≤ J
  early : tailMass P.I p A Z ≤ P.re * R
  late : tailMass P.J p A Z ≤ P.r₀ * J^2
  cutoff : cutoffMass p A Pr ≤ R

structure PrincipalSizes (P : Moving) (A R J δ : ℝ)
    (ℓ prim first : P.Paths G K (domain ε) m) : Prop where
  ell : ‖ℓ‖ ≤ R
  primitive : ‖prim‖ ≤ R
  early : A * P.sliceMass P.I ℓ ≤ R/4
  late : A * P.sliceMass P.J ℓ ≤ J/4
  difference : A * P.sliceMass P.J (ℓ - first) ≤ J*δ

/-- A single pair of bounds suffices before and after inserting
the derivative of the horizontal cutoff. -/
structure InputSize (P : Moving) (R J : ℝ)
    (u : P.Paths G K (domain ε) m) : Prop where
  whole : ‖u‖ ≤ R
  late : P.sliceMass P.J u ≤ J

theorem InputSize.early {u : P.Paths G K (domain ε) m} (h : InputSize P R J u) :
    P.sliceMass P.I u ≤ R := (P.sliceMass_le ..).trans h.whole

theorem input_of_halves {u : P.Paths G K (domain ε) m}
    (h : Margins P R J e δ θ) (hi : P.sliceMass P.I u ≤ R/2)
    (hj : P.sliceMass P.J u ≤ J/2) : InputSize P R J u := by
  refine ⟨(P.workMass_compare u).1.trans ((add_le_add hi hj).trans ?_),
    hj.trans (half_le_self h.late.pos.le)⟩
  linarith only [h.nested]

theorem InputSize.ordinary (S : P.Stretch) {u : P.Paths G K (domain ε) m}
    (hu : InputSize P R J u) (h : Margins P R J e δ θ)
    (hc : S.maxScale^m ≤ R) (hl : inScale S P.J L) (hl' : L^m ≤ J) :
    ‖S.toPlain u‖ ≤ 1/256 :=
  (plain_size S hl.1 hl.2.1 hu.early hu.late).trans (h.small_plain
    (pow_nonneg S.nonneg _) (pow_nonneg (zero_le_one.trans hl.1) _)
    hc hl' le_rfl le_rfl)

variable (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B) (ha : B * log 2 ≤ A)
    (h : Margins P R J e δ θ) (hs : ShellSizes P p A R J Z Pr)
    (hp : PrincipalSizes P A R J δ ℓ prim (Z 1))

include hb hB ha h hs hp in
theorem input_sizes (hB' : B/Δ ≤ R*e) :
    let a := P.admissible hK
    let v := initial a Δ p ℓ prim Z Pr
    let z := leading hK ℓ Z Δ p
    InputSize P R J z ∧ InputSize P R J v ∧ ‖v-z‖ ≤ 2*R^2*e := by
  intro a v z
  have hr := h.early.pos
  have he := h.early.2.1
  have hr₂ := h.two.trans h.nested
  have hv : ‖v-z‖ ≤ 2*R^2*e := by
    unfold v z a
    rw [initial_split hK, add_sub_cancel_left]
    refine (correction_size hK prim Pr hb hB ha p).trans ?_
    have hA : 0 ≤ A := (by positivity : 0 ≤ B * log 2).trans ha
    have h₁ := hp.primitive
    have h₂ := hs.cutoff
    have hc₀ : 0 ≤ cutoffMass p A Pr := Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ R*e * (R+R) := by gcongr
      _ = _ := by ring
  have hv' : ‖v-z‖ ≤ 1/256 := hv.trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((h.scale 2 (by decide)).trans h.last)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have hi : P.sliceMass P.I z ≤ R/4 + 1/512 := by
    have ht : P.re * R ≤ 1/512 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left h.earlyRadius hr.le).trans (h.tiny.trans h.last)
    exact (leading_size hK ℓ Z (Clip.early P) hb hB ha p).trans
      (add_le_add hp.early (hs.early.trans ht))
  have hj : P.sliceMass P.J z ≤ J/4 + 1/512 := by
    have ht : P.r₀ * J^2 ≤ 1/512 := by rw [mul_comm]; exact h.lateRadius
    exact (leading_size hK ℓ Z (Clip.late P) hb hB ha p).trans
      (add_le_add hp.late (hs.late.trans ht))
  have add_residue {x : ℝ} {U : Set ℝ} (c : Clip P U)
      (hx : 2 ≤ x) (hx' : P.sliceMass U z ≤ x/4 + 1/512) :
      P.sliceMass U v ≤ x/2 := by
    have hh := c.slice_add (v-z) z
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add ((P.sliceMass_le ..).trans hv') hx').trans
      (by linarith only [hx]))
  exact ⟨input_of_halves h (hi.trans (by linarith only [hr₂]))
    (hj.trans (by linarith only [h.two])),
    input_of_halves h (add_residue (Clip.early P) hr₂ hi)
      (add_residue (Clip.late P) h.two hj),hv⟩

include hb hB ha h hs in
theorem shell_plain (S : P.Stretch) (hA : 1 ≤ A)
    (hc : S.maxScale^m ≤ R) (hl : inScale S P.J L) (hl' : L^m ≤ J) :
    let a := P.admissible hK
    P.sliceMass P.I (localized a Δ p Z) ≤ R ∧
    P.sliceMass P.J (localized a Δ p Z) ≤ J ∧
    ‖S.toPlain (localized a Δ p Z)‖ ≤ 1/32 ∧
    ∀ x, ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Z)‖ ≤ 1/32 :=
  ⟨(localized_size hK Z (Clip.early P) hb hB ha p).trans hs.first,
    (localized_size hK Z (Clip.late P) hb hB ha p).trans hs.last,
    waves_small S hK Z hb hB ha hA hl.1 hl.2.1
      ((h.small_plain (pow_nonneg S.nonneg _) (pow_nonneg (zero_le_one.trans hl.1) _)
        hc hl' hs.first hs.last).trans (by norm_num))⟩

include h hs in
theorem shell_converges (S : P.Stretch) (hA : 0 ≤ A)
    (hc : S.maxScale^m ≤ R) (hl : inScale S P.J L) (hl' : L^m ≤ J) :
    8 * (S.maxScale^m * P.re * shellMass P.I p A Z) ≤ 1/2 ∧
    32 * (L^m * P.r₀ * shellMass P.J p A Z) ≤ 1/2 := by
  have h₁ := h.small_plain (pow_nonneg S.nonneg _) (pow_nonneg (zero_le_one.trans hl.1) _)
    hc hl' hs.first hs.last
  have hi := mul_nonneg (mul_nonneg (pow_nonneg S.nonneg m) P.re_pos.le)
    (shellMass_nonneg Z hA P.I p)
  have hj := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hl.1) m) P.rpos.le)
    (shellMass_nonneg Z hA P.J p)
  constructor <;> linarith only [h₁,hi,hj]

end GsqgSingular.LateStart
