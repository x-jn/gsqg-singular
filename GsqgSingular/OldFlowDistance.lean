/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSuffix
public import GsqgSingular.OldFlowTorus

@[expose] public section

/-!
# Intrinsic stability for two charged paths on the torus

The terminal lift must realize the shortest separation. At the earlier
comparison time, the distance-minimizing property alone suffices.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame Real
open GsqgSingular.Quotient (Torus rep project rep_mem project_eq_iff project_rep)
set_option maxRecDepth 4096

variable {U : Velocity} {k : ℝ → ℝ} {S l K v a J r p T₀ : ℝ}
    {M : ℝ → Mat} {F : Frame T₀ M}

theorem torusLength_central (x : Point) (hx : ‖x‖ < π) :
    torusLength (project x) = normE x := by
  have hi : x ∈ interior cell := by
    rw [cell,← Icc_prod_Icc,interior_prod_eq,interior_Icc]
    constructor
    · apply abs_lt.mp
      simpa only [Real.norm_eq_abs] using (norm_fst_le x).trans_lt hx
    · apply abs_lt.mp
      simpa only [Real.norm_eq_abs] using (norm_snd_le x).trans_lt hx
  let u := rep (project x)
  obtain ⟨n,hn⟩ := (project_eq_iff x u).mp (project_rep _).symm
  have he := sub_eq_iff_eq_add'.mp hn.symm
  have hu : u + lattice n ∈ interior cell := by rw [← he]; exact hi
  exact congrArg normE (he.trans (central_lift (rep_mem _) hu)).symm

def TorusSuffixes (U : Velocity) (k : ℝ → ℝ) (S l K : ℝ) : Prop :=
  ∀ {a b A B m n : ℝ} {x y z r u q : Torus}, b ≤ S →
    TorusReach U k 0 x a z A → TorusReach U k 0 y a r B →
    TorusReach U k a z b u m → TorusReach U k a r b q n →
    torusLength x/k 0 + (A+m) ≤ allowance l/2 →
    torusLength y/k 0 + (B+n) ≤ allowance l/2 →
    torusLength (z-r) / k a ≤ K * (torusLength (u-q) / k b + (m+n))

theorem Suffixes.on_torus (h : Suffixes U k S l K)
    (hu : ∀ t ∈ Icc 0 S, Periodic (U t)) (hk : ∀ t ∈ Icc 0 S, 0 < k t)
    (hshort : ∀ ⦃t x y m⦄, Reach U k 0 x t y m → t ≤ S →
      normE x/k 0 + m ≤ allowance l/2 → ‖y‖ ≤ 1) :
    TorusSuffixes U k S l K := by
  intro a b A B m n x y z r u q hb hx hy hz hr h₁ h₂
  have ha := hz.time.trans hb
  have hleft : ∀ t ∈ Icc 0 a, Periodic (U t) := fun _ ht => hu _ (Icc_subset_Icc_right ha ht)
  have hright : ∀ t ∈ Icc a b, Periodic (U t) :=
    fun _ ht => hu _ (Icc_subset_Icc hx.time hb ht)
  obtain ⟨z',hz',hx'⟩ := hx.lift hleft (rep x) (project_rep _)
  obtain ⟨r',hr',hy'⟩ := hy.lift hleft (rep y) (project_rep _)
  obtain ⟨u',hu',hs⟩ := hz.lift hright z' hz'
  obtain ⟨q',hq',ht⟩ := hr.lift hright r' hr'
  have h₃ := hshort (.trans hx' hs) hb h₁
  have h₄ := hshort (.trans hy' ht) hb h₂
  have h₅ := h hb hx' hy' hs ht h₁ h₂
  have hd : ‖u'-q'‖ < π := (norm_sub_le _ _).trans_lt (by linarith only [h₃,h₄,Real.pi_gt_three])
  rw [← hz',← hr',← hu',← hq',← map_sub,← map_sub,torusLength_central _ hd]
  exact (div_le_div_of_nonneg_right (torusLength_min _) (hk _ ⟨hx.time,ha⟩).le).trans h₅

theorem Suffixes.intrinsic (h : Suffixes U k S l K)
    (hu : ∀ t ∈ Icc 0 S, Periodic (U t)) (hk : ∀ t ∈ Icc 0 S, 0 < k t)
    (hp : Supports F v l a S U k (allowance l/2))
    (hv : 0 < v) (hs : S ≤ T₀) (hm : Margins J r l p) (hl : 1 < l)
    (hδ : ∀ t ∈ Icc 0 S, 2 * F.δ v t * l^6 ≤ 1) :
    TorusSuffixes U k S l K := by
  apply h.on_torus hu hk
  intro t x y m hr ht hb
  have hinside := hp hr ht hb
  have hc := hinside.narrow_ball hv ⟨hr.time,ht.trans hs⟩ hm hl le_rfl
    (hδ _ ⟨hr.time,ht⟩)
  exact mem_closedBall_zero_iff.mp hc.2

end GsqgSingular.OldFlow
end
