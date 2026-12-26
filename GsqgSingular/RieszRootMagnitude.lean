/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootTaylor

@[expose] public section

/-!
# Size of the newly unstable mode at exact line resonance

The inverse odd form is bounded below even though the even form
has a null direction. This gives an upper bound without assuming
that the growing eigenvalue has already been shown to be small.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales density kc floorK D Response)
open Band.Hilbert (invForm)

variable {α R ε a b r μ : ℝ} {φ : ℝ → ℝ} {n : ℕ}

theorem FixedImages.root_size (H : FixedImages α a R (movingLength n b))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (p : Bump ε φ)
    [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n b) (ha' : 0 < a) (hb : b ∈ Icc a R)
    (hb' : b = kc (density φ) (α-1) 0)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n b)
    (hr : 0 < r) (hl : ∀ {x y : Space (density φ)}, Response (density φ) (α-1) b 0 x y →
      r*‖x‖^2 ≤ ⟪x,y⟫)
    (hsmall : 2*fixedCost α (movingLength n b)/(floorK (α-1) R a/2)^2 ≤ r/2)
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n b) b) μ) :
    μ^2 ≤ (4*fixedPrice α/r)*(movingLength n b)^(-(α+1)) := by
  obtain ⟨x,y,hx,hxy,_⟩ := hat
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  have he := ((M.level _ _ _).mp hxy).2 x
  rw [MovingBlock.pencil,Band.Hilbert.shift_apply] at he
  have hb₀ := ha'.trans_le hb.1
  obtain ⟨w,hw⟩ := Band.response_exists s p.profile hb₀ hb.2 (le_refl 0) x
  have hi := H.inverse ha hu s p hL ha' hb hb M hw
  rw [sub_self,abs_zero,mul_zero,add_zero] at hi
  have hi' : r/2*‖x‖^2 ≤ invForm M.coercive x x := by
    linarith only [hl hw,(abs_le.mp hi).1,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x‖)]
  have ht := Band.m_test s p.profile hb₀.le (le_refl 0) (Lp.memLp x)
  have hz : Band.m (density φ) (α-1) b 0 = 0 := by
    rw [hb',Band.kc_root s p.profile ⟨le_rfl,(Band.Bstar_pos s p.profile).le⟩]
  rw [hz,zero_mul,D] at ht
  have hd := periodicForm_diff s p.profile (H.small ha hu s p hL hb.1) x
  rw [← M.operators.A_eq] at hd
  change |M.A x x - _| ≤ _ at hd
  unfold fixedCost at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  linarith only [he,ht,(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hi' (sq_nonneg μ)]

theorem resonant_size (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hb : 0 < b) (hb' : b = kc (density φ) (α-1) 0) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ,
    AtRate (density φ) (periodicWeak (density φ) α (movingLength n b) b) μ →
    μ^2 ≤ W*(movingLength n b)^(-(α+1)) := by
  have hR : b ≤ R := hb'.trans_le (Band.kc_lt s p.profile le_rfl).le
  have hc := half_pos (Band.floorK_pos s hb)
  obtain ⟨r,hr,h⟩ := line_response_lower s p.profile
  have ht := fun {x y} => @h b ⟨hb.le,hR⟩ x y
  have hp := ((fixedCost_limit ha).const_mul 2).div_const ((floorK (α-1) R b/2)^2)
  have hK := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at hK
  rw [mul_zero,zero_div] at hp
  have hi := on_moving_period s.Rpos ((fixed_images ha hu hb s.Rpos).and
    (hp.eventually (gt_mem_nhds (half_pos hr))))
  refine ⟨4*fixedPrice α/r,div_pos (mul_pos (by norm_num) (fixedPrice_pos ha hu)) hr,?_⟩
  filter_upwards [hi,hK.eventually (gt_mem_nhds hc),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hl hsmall hn
  obtain ⟨H,hf⟩ := hl b ⟨hb,hR⟩
  obtain ⟨M⟩ := movingBlock_exists ha hu s p hb hn (le_of_lt hsmall) ⟨le_rfl,hR⟩
  have hL := (movingLength_facts hb (by linarith : 5*b < n)).2.2.2.1
  exact fun _ hat => H.root_size ha hu s p hL hb ⟨le_rfl,hR⟩ hb' M hr
    (fun {x y} => @ht x y) hf.le hat

end GsqgSingular.Riesz
