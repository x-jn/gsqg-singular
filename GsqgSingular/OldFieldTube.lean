/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldJets
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# The full observation tube lies inside all older plateaux

The horizontal extent is arbitrary at the first layer. Every later
layer allows any prescribed fixed power of its own Q. The comparison
uses the transverse margins of the older rectangles only.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.OldField
open PV MovingFrame Scales

variable {e x : Point} {X Y R α ρ H : ℝ} {i : ℕ} {r b l : ℕ → ℝ}
  {g : ℕ → Field} {u : ℕ → Point}

theorem rectangle_convex (e : Point) (X Y : ℝ) : Convex ℝ (rectangle e X Y) := by
  intro x hx y hy a b ha hb hab
  have h {U c d : ℝ} (hc : |c| ≤ U) (hd : |d| ≤ U) : |a*c + b*d| ≤ U := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left hd hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  simp only [rectangle,mem_ofPred_eq,map_add,map_smul,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨h hx.1 hy.1,h hx.2 hy.2⟩

theorem rectangle_radius (he : dot e e = 1) (hx : x ∈ rectangle e X Y) (hy : Y ≤ X) :
    radius x ≤ 2*X := by
  rw [← radius_transpose he x]
  refine (PV.Convolution.radius_le_twice _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hx.1 (hx.2.trans hy)

theorem Layers.tube (h : Layers α ρ H (Finset.range (i+1)) g r b l u)
    (hR : 1 ≤ R) (hl : r i*(R+1/4) ≤ l i)
    (hs : ∀ j < i, 8*R*r i ≤ r j) :
    rectangle (u i) (r i*R) (r i/4) ⊆ interior (Finset.range (i+1)) r l u := by
  have hi : i ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
  have hr := h.positive.trans_le (h.lower i hi)
  intro x hx j hj
  have hji := Finset.mem_range.mp hj
  rcases (Nat.le_of_lt_succ hji).eq_or_lt with he|ht
  · subst j
    exact rectangle_mono (by linarith only [hl]) le_rfl hx
  have hk := rectangle_radius (h.unit i hi) hx
    (show r i / 4 ≤ r i * R by nlinarith only [hr,hR])
  apply rectangle_small (h.unit j hj) <;> linarith only [h.length j hj,hk,hs j ht]

theorem tube_cost (ha : 1 < α) (hb : α < 2) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ,
      let D := exp (α/100 * √(L x i))
      let d := D ^ (1-(α-1)/20)
      let R := Q x (i+1)^m
      let τ := exp (-(9/10)*L x i ^ (9/10:ℝ))
      8*R*τ ≤ 1 ∧ R+1/4 ≤ √d := by
  have hk : 0 < α/100*(1-(α-1)/20)/2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have h₁ := uniform_log_cost (p := 9/10) (q := 0) (ε := 9/10)
    (by norm_num) (by norm_num) (by norm_num) (log 8) 0 ((m:ℝ)*(25/16)) 0
  have h₂ := uniform_log_cost (p := 1/2) (q := 0)
    (by norm_num) (by norm_num) hk (log 2) 0 ((m:ℝ)*(25/16)) 0
  filter_upwards [h₁,h₂] with x ht hl
  intro i D d R τ
  have hD : 0 < D := exp_pos _
  have hd : 0 < d := Real.rpow_pos_of_pos hD _
  have hR : 0 < R := pow_pos (Q_pos x (i+1)) _
  have hR' : 1 ≤ R := one_le_pow₀ (one_le_Q x (i+1))
  have hτ : 0 < τ := exp_pos _
  have hq : log R = (m:ℝ)*(25/16)*(log (L x i))^2 := by
    unfold R
    rw [log_pow,log_Q,log_L_succ]
    ring
  constructor
  · rw [← log_le_log_iff (by positivity) zero_lt_one,
      log_mul (by positivity) hτ.ne',log_mul (by norm_num) hR.ne',hq,log_one,
      show log τ = -(9/10)*L x i ^ (9/10:ℝ) from log_exp _]
    linarith only [ht i]
  · refine le_trans (show R+1/4 ≤ 2*R by linarith) ?_
    rw [← log_le_log_iff (by positivity) (sqrt_pos.mpr hd),log_mul (by norm_num) hR.ne',hq,
      sqrt_eq_rpow,log_rpow hd,show log d = (1-(α-1)/20)*log D from Real.log_rpow hD _,
      show log D = α/100 * √(L x i) from log_exp _,sqrt_eq_rpow]
    linarith only [hl i]

end GsqgSingular.OldField
end
