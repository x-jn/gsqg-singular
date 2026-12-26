/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationLimit

@[expose] public section

/-!
# Continuity in the complete moving moment

Differences are taken between the actual coefficient paths. Supremum in
time precedes the sum over frequencies. For a fixed grid and scale the
exponential tail dominates both choices of moving polynomial weight.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 920000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {T ε r R b L : ℝ} {G : Grid} {m p : ℕ}
    {C : Z → Clock T} {u : ∀ z, (C z).Paths G (domain ε) m}

theorem factor_compare {w v : ℝ} (hw : 0 ≤ w) (_hv : 0 ≤ v) (hL : 1 ≤ L)
    (h : w ≤ L*v) (hb : b ≤ p) (k : ℝ) :
    P w k ^ b ≤ L^p * P v k ^ p := by
  have hd : P w k ≤ L * P v k := by
    unfold P
    rw [mul_add,mul_one, ← mul_assoc]
    exact add_le_add hL (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have he := Real.rpow_le_rpow_of_exponent_le (one_le_P hw k) hb
  rw [Real.rpow_natCast] at he
  rw [← mul_pow]
  exact he.trans (pow_le_pow_left₀ (P_nonneg hw k) hd _)

def gapAt (C : Z → Clock T) (u : ∀ z, (C z).Paths G (domain ε) m)
    (R b : ℝ) (j : ℤ) (z : Z × Z) :=
  (C z.1).realMoment R b (G.freq j) (coeff (u z.1) j - coeff (u z.2) j)

def gap (C : Z → Clock T) (u : ∀ z, (C z).Paths G (domain ε) m)
    (R b : ℝ) (z : Z × Z) :=
  ∑' j, gapAt C u R b j z

theorem gapAt_continuous (hc : Continuous (fun z => (C z).scale)) (hu : Varies u)
    (R b : ℝ) (j : ℤ) : Continuous (gapAt C u R b j) := by
  let f := fun z : Z × Z => fun t : Time T =>
    Real.exp (R*|G.freq j|) * P ((C z.1).scale t) (G.freq j)^b *
      ‖(coeff (u z.1) j - coeff (u z.2) j) t‖
  have hc' : Continuous (Function.uncurry f) := by
    have hw : Continuous (fun v : (Z × Z) × Time T =>
        P ((C v.1.1).scale v.2) (G.freq j)) :=
      continuous_const.add (((hc.comp continuous_fst.fst).eval continuous_snd).mul
        continuous_const)

    have hx := hw.rpow_const (p := b) (fun v => Or.inl
      (zero_lt_one.trans_le (one_le_P ((C v.1.1).pos v.2).le (G.freq j))).ne')
    have ha := ((hu j).comp (continuous_fst :
      Continuous (@Prod.fst (Z × Z) (Time T))).fst).sub ((hu j).comp continuous_fst.snd)
    exact (continuous_const.mul hx).mul (ha.eval continuous_snd).norm
  let F (z : Z × Z) : C(Time T,ℝ) :=
    ⟨f z,hc'.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F hc'
  refine hF.norm.congr fun z => ?_
  rw [ContinuousMap.norm_eq_iSup_norm]
  unfold gapAt Clock.realMoment
  exact iSup_congr fun t => Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (P_nonneg ((C z.1).pos t).le _) _)) (norm_nonneg _))

omit [TopologicalSpace Z] in
theorem factor_tail (hR : ∀ z, (C z).Reserve (R+1) p)
    (hu : ∀ z, ‖u z‖ ≤ r) (hb : b ≤ p)
    (hL : 1 ≤ L) (h : ∀ z z' t, (C z).scale t ≤ L*(C z').scale t)
    (z z' : Z) (j : ℤ) (t : Time T) :
    Real.exp (R*|G.freq j|) * P ((C z).scale t) (G.freq j) ^ b * ‖coeff (u z') j t‖ ≤
      L^p * tail G r j := by
  have hx := mul_le_mul_of_nonneg_left (factor_compare ((C z).pos t).le ((C z').pos t).le
    hL (h z z' t) hb (G.freq j)) (Real.exp_pos (R*|G.freq j|)).le
  refine (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans ?_
  have hl := zero_lt_one.trans_le hL
  rw [mul_left_comm, mul_assoc (L^p)]
  exact mul_le_mul_of_nonneg_left (weighted_tail (hR z') (hu z') j t) (by positivity)

omit [TopologicalSpace Z] in
theorem gapAt_bound (hR : ∀ z, (C z).Reserve (R+1) p)
    (hu : ∀ z, ‖u z‖ ≤ r) (hb : b ≤ p)
    (hL : 1 ≤ L) (h : ∀ z z' t, (C z).scale t ≤ L*(C z').scale t)
    (j : ℤ) (z : Z × Z) :
    ‖gapAt C u R b j z‖ ≤ 2 * L^p * tail G r j := by
  let f := fun t : Time T =>
    Real.exp (R*|G.freq j|) * P ((C z.1).scale t) (G.freq j)^b *
      ‖(coeff (u z.1) j - coeff (u z.2) j) t‖
  have hm (t : Time T) : 0 ≤ Real.exp (R*|G.freq j|) * P ((C z.1).scale t) (G.freq j)^b :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (P_nonneg ((C z.1).pos t).le _) _)
  have hf (t : Time T) : f t ≤ 2 * L^p * tail G r j := by
    have hu₁ := factor_tail hR hu hb hL h z.1 z.1 j t
    have hu₂ := factor_tail hR hu hb hL h z.1 z.2 j t
    unfold f
    rw [sub_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hm t)).trans ?_
    rw [mul_add]
    linarith only [hu₁,hu₂]
  let t₀ := (C z.1).start
  let : Nonempty (Time T) := ⟨t₀⟩
  have hs : BddAbove (range f) := ⟨_,forall_mem_range.mpr hf⟩
  have hn : 0 ≤ f t₀ := mul_nonneg (hm _) (norm_nonneg _)
  change ‖⨆ t, f t‖ ≤ _
  rw [Real.norm_of_nonneg (hn.trans (le_ciSup hs t₀))]
  exact ciSup_le hf

theorem gap_continuous (hc : Continuous (fun z => (C z).scale)) (hv : Varies u)
    (hR : ∀ z, (C z).Reserve (R+1) p)
    (hu : ∀ z, ‖u z‖ ≤ r) (hb : b ≤ p)
    (hL : 1 ≤ L) (h : ∀ z z' t, (C z).scale t ≤ L*(C z').scale t) :
    Continuous (gap C u R b) :=
  continuous_tsum (gapAt_continuous hc hv R b)
    ((tail_summable G r).mul_left (2*L^p)) (gapAt_bound hR hu hb hL h)

omit [TopologicalSpace Z] in
theorem gap_summable (hR : ∀ z, (C z).Reserve (R+1) p)
    (hu : ∀ z, ‖u z‖ ≤ r) (hb : b ≤ p)
    (hL : 1 ≤ L) (h : ∀ z z' t, (C z).scale t ≤ L*(C z').scale t) (z : Z × Z) :
    Summable fun j => gapAt C u R b j z :=
  Summable.of_norm_bounded ((tail_summable G r).mul_left (2*L^p))
    (fun j => gapAt_bound hR hu hb hL h j z)

omit [TopologicalSpace Z] in
theorem gap_self (C : Z → Clock T) (u : ∀ z, (C z).Paths G (domain ε) m)
    (R b : ℝ) (z : Z) : gap C u R b (z,z) = 0 := by
  let : Nonempty (Time T) := ⟨(C z).start⟩
  simp [gap,gapAt,Clock.realMoment]

theorem gap_limit (hc : Continuous (fun z => (C z).scale)) (hv : Varies u)
    (hR : ∀ z, (C z).Reserve (R+1) p)
    (hu : ∀ z, ‖u z‖ ≤ r) (hb : b ≤ p)
    (hL : 1 ≤ L) (h : ∀ z z' t, (C z).scale t ≤ L*(C z').scale t) (z : Z) :
    Tendsto (fun z' => gap C u R b (z',z)) (𝓝 z) (𝓝 0) ∧
    Tendsto (fun z' => gap C u R b (z,z')) (𝓝 z) (𝓝 0) := by
  have hg := gap_continuous hc hv hR hu hb hL h
  rw [← gap_self C u R b z]
  exact ⟨(hg.comp (continuous_id.prodMk continuous_const)).tendsto z,
    (hg.comp (continuous_const.prodMk continuous_id)).tendsto z⟩

end GsqgSingular.SlowGraph.Parameter
