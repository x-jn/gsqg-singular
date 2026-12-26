/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandPencil

@[expose] public section

/-!
# A variational criterion for prescribing the growth exponent

A lower bound of the shifted energy can be varied without selecting
an eigenvector, including at parameters with no unstable direction.
The two norms in the inverse comparison are handled by testing at
the two distinct inverse images.
-/

noncomputable section
open Set Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band.Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {e : X} {A B K J : Bilin X} {c g d r s t : ℝ}

def rayValues (A : Bilin X) : Set ℝ := {u | ∀ x, u * ‖x‖^2 ≤ A x x}
def ray (A : Bilin X) : ℝ := sSup (rayValues A)

theorem rayValues_nonempty (A : Bilin X) : (rayValues A).Nonempty := by
  refine ⟨-‖A‖,fun x => ?_⟩
  rw [neg_mul]
  exact (abs_le.mp (diag_bound A x)).1

theorem ray_test (A : Bilin X) (x : X) : ray A * ‖x‖^2 ≤ A x x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  exact csSup_le (rayValues_nonempty A) fun u hu =>
    (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (hu x)

theorem le_ray (he : e ≠ 0) (h : ∀ x, c * ‖x‖^2 ≤ A x x) : c ≤ ray A :=
  le_csSup (s := rayValues A)
    ⟨A e e/‖e‖^2, fun _ hu =>
      (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr he))).mpr (hu e)⟩ h

theorem ray_comparison (he : e ≠ 0) (h : ∀ x, A x x - B x x ≤ r * ‖x‖^2) :
    ray A - ray B ≤ r := by
  rw [sub_le_comm]
  exact le_ray he fun x => by linarith only [h x,ray_test A x]

theorem ray_abs (he : e ≠ 0) (h : ∀ x, |A x x - B x x| ≤ r * ‖x‖^2) :
    |ray A - ray B| ≤ r := by
  rw [abs_sub_le_iff]
  exact ⟨ray_comparison he fun x => (le_abs_self _).trans (h x),
    ray_comparison he fun x => (le_abs_self _).trans (by rw [abs_sub_comm]; exact h x)⟩

variable [CompleteSpace X]

theorem ray_null (he : e ≠ 0) (ha : Symm A) (hr : ray A = 0)
    (hg : 0 < g) (hd : 0 < d)
    (hgap : ∀ x, d * ‖x‖^2 ≤ A x x + g * ⟪e,x⟫_ℝ^2) :
    ∃ v : X, ⟪e,v⟫_ℝ = 1 ∧ (∀ y, A v y = 0) ∧
      ∀ x, A x x = 0 ↔ x = ⟪e,x⟫_ℝ • v := by
  refine rank_one_minimum ha (fun x => ?_) (fun _ h => (le_ray he h).trans_eq hr) hg hd hgap
  simpa only [hr,zero_mul] using ray_test A x

theorem inverse_comparison (hK : IsCoercive K) (hJ : IsCoercive J) (hs : Symm J)
    (hc : 0 < c) (hl : ∀ x, c * ‖x‖^2 ≤ K x x)
    (hr : 0 ≤ r) (h : ∀ x, J x x - K x x ≤ r * ‖x‖^2) (x : X) :
    invForm hK x x - invForm hJ x x ≤ r/c^2 * ‖x‖^2 := by
  let v := invVec hK x
  let w := invVec hJ x
  have hv : K v v = invForm hK x x := (invForm_eq hK x x).symm
  have hw : J w w = invForm hJ x x := (invForm_eq hJ x x).symm
  have he : J w v = invForm hK x x := by
    rw [← hv]
    exact (invVec_spec hJ x v).trans (invVec_spec hK x v).symm
  have hd := coercive_nonneg hJ (v - (1:ℝ) • w)
  rw [Band.Hilbert.sub_sq J hs,he,hw] at hd
  have hu : c^2*‖v‖^2 ≤ ‖x‖^2 := by
    have ht := mul_le_mul_of_nonneg_left ((hl v).trans_eq hv) hc.le
    linarith only [ht,invForm_upper hK hc hl x]
  refine le_trans (b:=r*‖v‖^2) (by linarith only [hd,hv,h v]) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  linarith only [mul_le_mul_of_nonneg_left hu hr]

theorem inverse_abs (hK : IsCoercive K) (hJ : IsCoercive J) (hs : Symm K) (hs' : Symm J)
    (hc : 0 < c) (hl : ∀ x, c * ‖x‖^2 ≤ K x x) (hl' : ∀ x, c * ‖x‖^2 ≤ J x x)
    (hr : 0 ≤ r) (h : ∀ x, |K x x - J x x| ≤ r * ‖x‖^2) (x : X) :
    |invForm hK x x - invForm hJ x x| ≤ r/c^2 * ‖x‖^2 := by
  rw [abs_sub_le_iff]
  exact ⟨inverse_comparison hK hJ hs' hc hl hr (fun y => (abs_sub_le_iff.mp (h y)).2) x,
    inverse_comparison hJ hK hs hc hl' hr (fun y => (abs_sub_le_iff.mp (h y)).1) x⟩

theorem shift_abs (hK : IsCoercive K) (hJ : IsCoercive J) (hs : Symm K) (hs' : Symm J)
    (hc : 0 < c) (hl : ∀ x, c * ‖x‖^2 ≤ K x x) (hl' : ∀ x, c * ‖x‖^2 ≤ J x x)
    (hr : 0 ≤ r) (h : ∀ x, |K x x - J x x| ≤ r * ‖x‖^2)
    (hd : ∀ x, |A x x - B x x| ≤ s * ‖x‖^2) (ht : 0 ≤ t) (x : X) :
    |shift A (invForm hK) t x x - shift B (invForm hJ) t x x| ≤
      (s + t * (r/c^2)) * ‖x‖^2 := by
  rw [shift_apply,shift_apply,add_sub_add_comm,← mul_sub,add_mul, mul_assoc t]
  refine (abs_add_le _ _).trans (add_le_add (hd x) ?_)
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (inverse_abs hK hJ hs hs' hc hl hl' hr h x) ht

end GsqgSingular.Riesz
