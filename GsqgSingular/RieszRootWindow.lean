/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootOrder

@[expose] public section

/-!
# A common window for existence and monotonicity at every large integer
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density d m kc derivativeLow floorK)
open Band.Hilbert (invForm)

variable {α ε R a k l c μ τ r g : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

def RateOrder (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R T u v : ℝ) (n : ℕ) : Prop :=
  ∀ {k l μ τ : ℝ}, k ∈ Icc a R → l ∈ Icc a R → k ≤ l → μ^2 ≤ T →
    AtRate ν (periodicWeak ν α (movingLength n k) k) μ →
    AtRate ν (periodicWeak ν α (movingLength n l) l) τ →
    u*(l-k) ≤ μ^2-τ^2 ∧ μ^2-τ^2 ≤ v*(l-k)

theorem uniform_rate_order (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] (ha' : 0 < a) :
    ∃ T u v : ℝ, 0 < T ∧ 0 < u ∧ 0 < v ∧
      ∀ᶠ n : ℕ in atTop, RateOrder (density φ) α a R T u v n := by
  let q := α-1
  let c := floorK q R a/2
  let η := derivativeLow q R/4
  have hc : 0 < c := half_pos (Band.floorK_pos s ha')
  have hd := Band.derivativeLow_pos s
  have hη : 0 < η := div_pos hd (by norm_num)
  have hP := slowPrice_pos s hc hη
  have hv := evenVariation_pos s ha'
  obtain ⟨r,hr,h⟩ := line_response_lower s p.profile
  let T := η/slowPrice q R c η
  let u := c*(derivativeLow q R/2)
  let v := (evenVariation q a + derivativeLow q R/2)/(r/2)
  refine ⟨T,u,v,div_pos hη hP,mul_pos hc (half_pos hd),
    div_pos (add_pos hv (half_pos hd)) (half_pos hr),?_⟩
  have hp := ((fixedCost_limit ha).const_mul 2).div_const (c^2)
  have hK := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at hK
  rw [mul_zero,zero_div] at hp
  have hi := on_moving_period s.Rpos ((fixed_images ha hu ha' s.Rpos).and
    (hp.eventually (gt_mem_nhds (half_pos hr))))
  filter_upwards [hi,hK.eventually (gt_mem_nhds hc),slow_motion ha hu s p ha' hη,
    hK.eventually (gt_mem_nhds (Band.d_pos s.exponent)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hl hsmall hslow hcost hn
  intro k l μ τ hk hl' hkl ht hm hn'
  have ht' : η + μ^2*slowPrice q R c η ≤ derivativeLow q R/2 := by
    have h₁ : μ^2*slowPrice q R c η ≤ η := (le_div_iff₀ hP).mp ht
    exact (add_le_add le_rfl h₁).trans_eq (by unfold η; ring)
  obtain ⟨M⟩ := movingBlock_exists ha hu s p ha' hn (le_of_lt hsmall) hk
  obtain ⟨N⟩ := movingBlock_exists ha hu s p ha' hn (le_of_lt hsmall) hl'
  have h₀ := ha'.trans_le hl'.1
  obtain ⟨H,hf⟩ := hl l ⟨h₀,hl'.2⟩
  have hL := (movingLength_facts h₀ (by linarith [hl'.2] : 5*l < n)).2.2.2.1
  have hlow := H.inv_floor ha hu s p hL ha' hl' N
    (fun {x y} => @h l ⟨h₀.le,hl'.2⟩ x y) hf.le
  exact moving_rate_order ha hu s p hn hcost ha' hk hl' hkl hη hslow M N
    (half_pos hr) hlow ht' hm hn'

theorem MovingBlock.zero_rate (M : MovingBlock ν α c n k)
    (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ x, r*‖x‖^2 ≤ M.A x x + g*⟪Band.e ν,x⟫^2)
    (hz : ray (M.pencil 0) = 0) :
    AtRate ν (periodicWeak ν α (movingLength n k) k) 0 := by
  have he : M.pencil 0 = M.A := by
    ext x y
    rw [MovingBlock.pencil,Band.Hilbert.shift_apply,zero_mul,add_zero]
  rw [he] at hz
  obtain ⟨x,hx,hh,_⟩ := ray_null (basis_nonzero ν) M.A_symm hz hg hr hgap
  refine ⟨x,0,hx,(M.level _ _ _).mpr ?_,fun t u v ht hu hm => ?_⟩
  · rw [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),he]
    exact ⟨rfl,hh⟩
  exact False.elim ((M.negative_of_growth ⟨t,u,v,ht,hu,hm⟩).ne hz)

theorem rate_window (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a < kc (density φ) (α-1) 0) :
    ∃ T > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∃ k ∈ Ioo a R,
      AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) (√t) := by
  let c := floorK (α-1) R a/2
  let b := -m (density φ) (α-1) a 0/4
  have hc : 0 < c := half_pos (Band.floorK_pos s ha')
  have hm := Band.m_below s p.profile (le_refl 0) ha'.le hb
  have hb' : 0 < b := div_pos (neg_pos.mpr hm) (by norm_num)
  have ht := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at ht
  refine ⟨b*c,mul_pos hb' hc,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hc),ht.eventually (gt_mem_nhds hb'),
    ht.eventually (gt_mem_nhds (Band.d_pos s.exponent)),
    ht.eventually (gt_mem_nhds (Band.m_high_pos s p.profile (le_refl R) (le_refl 0))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hK h₁ hd h₂ hn
  intro t ht'
  have h₀ : t/c ≤ b := (div_le_iff₀ hc).mpr ht'.2
  have hl : m (density φ) (α-1) a 0 + 2*movingPrice α R n + t/c < 0 := by
    change 2*movingPrice α R n < b at h₁
    unfold b at h₀ h₁
    linarith only [h₀,h₁,hm]
  obtain ⟨k,hk,M,hz⟩ := moving_root ha hu s p ha' (hb.trans (Band.kc_lt s p.profile le_rfl))
    hn (le_of_lt hK) hl h₂ ht'.1
  have hk' : k ∈ Ioc 0 R := ⟨ha'.trans hk.1,hk.2.le⟩
  refine ⟨k,hk,?_⟩
  rcases ht'.1.eq_or_lt with he|he
  · subst t
    rw [sqrt_zero]
    exact M.zero_rate s.gap_pos (sub_pos.mpr hd) (moving_gap ha hu s p hn hk' M) hz
  exact M.simple ha hu s p hn hk' hd (sqrt_pos.mpr he) (by rw [sq_sqrt he.le,hz])

end GsqgSingular.Riesz
