import Mathlib

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PC000761

abbrev Vec := EuclideanSpace ℝ (Fin 3)

/-- Relativistic velocity in units with mass and light speed equal to one. -/
def velocity (p : Vec) : Vec := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p

/-- Unit-mass radial charge profile supported in the ball of radius `ε > 0`. -/
def profile (ε : ℝ) (x : Vec) : ℝ :=
  105 / (32 * Real.pi * ε ^ 3) * (max 0 (1 - ‖x‖ ^ 2 / ε ^ 2)) ^ 2

def cross (u v : Vec) : Vec :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

def spatialPartial (G : Vec → Vec) (i : Fin 3) (x : Vec) : Vec :=
  fderiv ℝ G x (EuclideanSpace.single i 1)

def curl (G : Vec → Vec) (x : Vec) : Vec :=
  WithLp.toLp 2 ![(spatialPartial G 1 x) 2 - (spatialPartial G 2 x) 1,
    (spatialPartial G 2 x) 0 - (spatialPartial G 0 x) 2,
    (spatialPartial G 0 x) 1 - (spatialPartial G 1 x) 0]

def divergence (G : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, (spatialPartial G i x) i

def l2Norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (f : Ω → E) : ℝ :=
  (eLpNorm f 2 μ).toReal

def fieldNorm (E B : Vec → Vec) : ℝ :=
  Real.sqrt (l2Norm volume E ^ 2 + l2Norm volume B ^ 2)

def smoothField (ε : ℝ) (G : Vec → Vec) (x : Vec) : Vec :=
  ∫ y, profile ε (x - y) • G y ∂volume

structure State (Ω : Type*) where
  position : ℝ → Ω → Vec
  momentum : ℝ → Ω → Vec
  electric : ℝ → Vec → Vec
  magnetic : ℝ → Vec → Vec

def chargeDensity {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (μ : Measure Ω) (s : State Ω) (t : ℝ) (x : Vec) : ℝ :=
  ∫ a, profile ε (x - s.position t a) ∂μ

def currentDensity {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (μ : Measure Ω) (s : State Ω) (t : ℝ) (x : Vec) : Vec :=
  ∫ a, profile ε (x - s.position t a) • velocity (s.momentum t a) ∂μ

def force {Ω : Type*} (ε : ℝ) (s : State Ω) (t : ℝ) (a : Ω) : Vec :=
  smoothField ε (s.electric t) (s.position t a) +
    cross (velocity (s.momentum t a)) (smoothField ε (s.magnetic t) (s.position t a))

/-- Time differentiation in strong `L²` on the closed time interval. -/
def HasL2Derivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℝ → Ω → Vec) (hF : ∀ t, MemLp (F t) 2 μ)
    (G : Ω → Vec) (T t : ℝ) : Prop :=
  ∃ hG : MemLp G 2 μ,
    HasDerivWithinAt (fun τ => (hF τ).toLp (F τ)) (hG.toLp G) (Icc 0 T) t

structure IsSolution {Ω : Type*} [MeasurableSpace Ω] (ε T : ℝ)
    (μ : Measure Ω) (s : State Ω) : Prop where
  positionL2 : ∀ t, MemLp (s.position t) 2 μ
  momentumL2 : ∀ t, MemLp (s.momentum t) 2 μ
  electricL2 : ∀ t, MemLp (s.electric t) 2 volume
  magneticL2 : ∀ t, MemLp (s.magnetic t) 2 volume
  spatialRegularity : ∀ t ∈ Icc 0 T,
    ContDiff ℝ 1 (s.electric t) ∧ ContDiff ℝ 1 (s.magnetic t)
  positionEquation : ∀ t ∈ Icc 0 T,
    HasL2Derivative μ s.position positionL2 (fun a => velocity (s.momentum t a)) T t
  momentumEquation : ∀ t ∈ Icc 0 T,
    HasL2Derivative μ s.momentum momentumL2 (force ε s t) T t
  ampere : ∀ t ∈ Icc 0 T,
    HasL2Derivative volume s.electric electricL2
      (fun x => curl (s.magnetic t) x - currentDensity ε μ s t x) T t
  faraday : ∀ t ∈ Icc 0 T,
    HasL2Derivative volume s.magnetic magneticL2 (fun x => -curl (s.electric t) x) T t
  gauss : ∀ t ∈ Icc 0 T, ∀ x, divergence (s.electric t) x = chargeDensity ε μ s t x
  magneticGauss : ∀ t ∈ Icc 0 T, ∀ x, divergence (s.magnetic t) x = 0

def profileNorm (ε : ℝ) : ℝ := l2Norm volume (profile ε)

def slopeNorm (ε : ℝ) : ℝ := l2Norm volume (fderiv ℝ (profile ε))

def positionWeight (ε M : ℝ) : ℝ := Real.sqrt ((1 + Real.sqrt 2 * M) * slopeNorm ε)

def growthRate (ε M : ℝ) : ℝ :=
  max (positionWeight ε M + profileNorm ε * (1 + M)) (Real.sqrt 2 * profileNorm ε)

def stateDistance {Ω : Type*} [MeasurableSpace Ω] (ε M : ℝ) (μ : Measure Ω)
    (s₁ s₂ : State Ω) (t : ℝ) : ℝ :=
  positionWeight ε M * l2Norm μ (fun a => s₁.position t a - s₂.position t a) +
    l2Norm μ (fun a => s₁.momentum t a - s₂.momentum t a) +
    fieldNorm (fun x => s₁.electric t x - s₂.electric t x)
      (fun x => s₁.magnetic t x - s₂.magnetic t x)

end PC000761

namespace PC000761Proof

open PC000761 Filter Topology

lemma one_ne_zero_withTop : (1 : WithTop ℕ∞) ≠ 0 := by norm_num

/-! ### Section 1: Algebraic bounds on relativistic velocity, cross product, and Grönwall -/

theorem norm_velocity_le_one (p : Vec) : ‖velocity p‖ ≤ 1 := by
  unfold velocity
  have hpos : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
  calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
    _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

theorem continuous_velocity : Continuous velocity := by
  unfold velocity
  have hne : ∀ p : Vec, Real.sqrt (1 + ‖p‖ ^ 2) ≠ 0 :=
    fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((Continuous.sqrt (by fun_prop)).inv₀ hne).smul continuous_id

theorem norm_velocity_sub_le (p₁ p₂ : Vec) :
    ‖velocity p₁ - velocity p₂‖ ≤ ‖p₁ - p₂‖ := by
  unfold velocity
  set a := ‖p₁‖
  set b := ‖p₂‖
  set c := @inner ℝ Vec _ p₁ p₂
  set A := Real.sqrt (1 + a ^ 2)
  set B := Real.sqrt (1 + b ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hA_ge : 1 ≤ A := by
    have : (1 : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith [hA_pos]
  have hB_ge : 1 ≤ B := by
    have : (1 : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith [hB_pos]
  have hcs : c ≤ a * b := le_trans (le_abs_self c) (abs_real_inner_le_norm p₁ p₂)
  have hab_le_AB : 1 + a * b ≤ A * B := by
    have hsq : (1 + a * b) ^ 2 ≤ (A * B) ^ 2 := by
      have : (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
      rw [this, hA_sq, hB_sq]
      nlinarith [sq_nonneg (a - b), norm_nonneg p₁, norm_nonneg p₂]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hc_le_AB : 1 + c ≤ A * B := by linarith
  have hd_sq : ‖p₁ - p₂‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * c := by
    rw [norm_sub_sq_real]; ring
  have hv_sq : ‖A⁻¹ • p₁ - B⁻¹ • p₂‖ ^ 2 =
      (A⁻¹) ^ 2 * a ^ 2 + (B⁻¹) ^ 2 * b ^ 2 - 2 * (A⁻¹ * B⁻¹) * c := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hA_pos, abs_of_pos hB_pos,
      conj_trivial]
    ring
  have hscaled : (A * B) ^ 2 * ‖A⁻¹ • p₁ - B⁻¹ • p₂‖ ^ 2 =
      B ^ 2 * a ^ 2 + A ^ 2 * b ^ 2 - 2 * A * B * c := by
    rw [hv_sq]
    field_simp [hA_pos.ne', hB_pos.ne']
  have hdiff : (A * B) ^ 2 * ‖p₁ - p₂‖ ^ 2 - (A * B) ^ 2 * ‖A⁻¹ • p₁ - B⁻¹ • p₂‖ ^ 2 =
      (A ^ 2 * B ^ 2 + 1) * (A - B) ^ 2 + 2 * A * B * (A * B - 1) * (A * B - 1 - c) := by
    rw [hscaled, hd_sq]
    have ha2 : a ^ 2 = A ^ 2 - 1 := by linarith
    have hb2 : b ^ 2 = B ^ 2 - 1 := by linarith
    rw [ha2, hb2]
    ring
  have hnonneg : 0 ≤ (A * B) ^ 2 * ‖p₁ - p₂‖ ^ 2 - (A * B) ^ 2 * ‖A⁻¹ • p₁ - B⁻¹ • p₂‖ ^ 2 := by
    rw [hdiff]
    have hAB1 : 0 ≤ A * B - 1 := by nlinarith
    have hABc : 0 ≤ A * B - 1 - c := by linarith
    have h1 : 0 ≤ (A ^ 2 * B ^ 2 + 1) * (A - B) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * A * B * (A * B - 1) * (A * B - 1 - c) :=
      mul_nonneg (mul_nonneg (by positivity) hAB1) hABc
    linarith
  have hsq_le : ‖A⁻¹ • p₁ - B⁻¹ • p₂‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
    have hAB2_pos : 0 < (A * B) ^ 2 := by positivity
    nlinarith
  nlinarith [norm_nonneg (A⁻¹ • p₁ - B⁻¹ • p₂), norm_nonneg (p₁ - p₂)]

theorem norm_cross_le (u v : Vec) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross, WithLp.ofLp_toLp,
      crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2

theorem continuous_cross : Continuous (fun p : Vec × Vec => cross p.1 p.2) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun x : Vec => x i) :=
    fun i => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [crossProduct, LinearMap.mk₂_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    fun_prop

theorem gronwall_of_hasDerivWithinAt {D D' : ℝ → ℝ} {R T t : ℝ}
    (ht : t ∈ Icc 0 T)
    (hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt D (D' τ) (Icc 0 T) τ)
    (hle : ∀ τ ∈ Icc 0 T, D' τ ≤ R * D τ) :
    D t ≤ Real.exp (R * t) * D 0 := by
  let g : ℝ → ℝ := fun τ => -(Real.exp (-(R * τ)) * D τ)
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hD_cont : ContinuousOn D (Icc 0 T) :=
      fun τ hτ => (hderiv τ hτ).continuousWithinAt
    exact (Continuous.continuousOn (by fun_prop)).mul hD_cont |>.neg
  have hg_deriv : ∀ τ ∈ interior (Icc 0 T),
      HasDerivWithinAt g (-(Real.exp (-(R * τ)) * (D' τ - R * D τ))) (interior (Icc 0 T)) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Icc 0 T := interior_subset hτ
    have hD_at : HasDerivAt D (D' τ) τ :=
      (hderiv τ hτ_mem).hasDerivAt (mem_nhds_iff.mpr ⟨interior (Icc 0 T), interior_subset,
        isOpen_interior, hτ⟩)
    have hexp : HasDerivAt (fun s => Real.exp (-(R * s))) (-R * Real.exp (-(R * τ))) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul R).neg.exp
    have hprod : HasDerivAt g (-(Real.exp (-(R * τ)) * (D' τ - R * D τ))) τ := by
      convert (hexp.mul hD_at).neg using 1
      ring
    exact hprod.hasDerivWithinAt
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_cont hg_deriv
    intro τ hτ
    have hτ_mem : τ ∈ Icc 0 T := interior_subset hτ
    have hsub : D' τ - R * D τ ≤ 0 := sub_nonpos.mpr (hle τ hτ_mem)
    have hexp_pos : 0 ≤ Real.exp (-(R * τ)) := (Real.exp_pos _).le
    have : Real.exp (-(R * τ)) * (D' τ - R * D τ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos hsub
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hle_g : g 0 ≤ g t := hg_mono h0_mem ht ht.1
  dsimp [g] at hle_g
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hle_g
  have h1 : Real.exp (-(R * t)) * D t ≤ D 0 := by linarith
  calc D t = Real.exp (R * t) * (Real.exp (-(R * t)) * D t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (R * t) * D 0 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-! ### Section 2: Charge profile regularity and translation `L²` Lipschitz estimate -/

def sqMaxZero (u : ℝ) : ℝ := (max 0 u) ^ 2

lemma hasDerivAt_sqMaxZero (u : ℝ) : HasDerivAt sqMaxZero (2 * max 0 u) u := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have heq : sqMaxZero =ᶠ[𝓝 u] fun t => t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      have ht' : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
      simp [sqMaxZero, max_eq_right ht']
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    rw [max_eq_right (le_of_lt hu)]
    exact hd.congr_of_eventuallyEq heq
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh ⊢
    simp only [zero_add, sqMaxZero, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_zero]
    by_cases h0 : 0 ≤ h
    · rw [max_eq_right h0, abs_of_nonneg (sq_nonneg h), abs_of_nonneg h0]
      rw [abs_of_nonneg h0] at hh
      nlinarith
    · have h0' : h ≤ 0 := le_of_lt (lt_of_not_ge h0)
      rw [max_eq_left h0']
      simp only [zero_pow (by decide : 2 ≠ 0), abs_zero]
      exact mul_nonneg (le_of_lt hε) (abs_nonneg h)
  · have heq : sqMaxZero =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      have ht' : t ≤ 0 := le_of_lt (mem_Iio.mp ht)
      simp [sqMaxZero, max_eq_left ht']
    rw [max_eq_left (le_of_lt hu), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

lemma contDiff_sqMaxZero : ContDiff ℝ 1 sqMaxZero := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_sqMaxZero u).differentiableAt, ?_⟩
  have hderiv : deriv sqMaxZero = fun u => 2 * max 0 u :=
    funext fun u => (hasDerivAt_sqMaxZero u).deriv
  rw [hderiv]
  fun_prop

lemma contDiff_profile (ε : ℝ) : ContDiff ℝ 1 (profile ε) := by
  have hquad : ContDiff ℝ 1 (fun x : Vec => 1 - ‖x‖ ^ 2 / ε ^ 2) := by
    have heq : (fun x : Vec => 1 - ‖x‖ ^ 2 / ε ^ 2) =
        fun x : Vec => 1 - (@inner ℝ Vec _ x x) / ε ^ 2 := by
      funext x
      rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_id).div_const (ε ^ 2))
  have hcomp : ContDiff ℝ 1 (fun x : Vec => sqMaxZero (1 - ‖x‖ ^ 2 / ε ^ 2)) :=
    contDiff_sqMaxZero.comp hquad
  have hprof : profile ε = fun x : Vec =>
      (105 / (32 * Real.pi * ε ^ 3)) * sqMaxZero (1 - ‖x‖ ^ 2 / ε ^ 2) := rfl
  rw [hprof]
  exact contDiff_const.mul hcomp

lemma profile_eq_zero_of_lt_norm {ε : ℝ} (hε : 0 < ε) {x : Vec} (hx : ε ≤ ‖x‖) :
    profile ε x = 0 := by
  unfold profile
  have hdiv : 1 ≤ ‖x‖ ^ 2 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε)]
    nlinarith [norm_nonneg x]
  have hmax : max (0 : ℝ) (1 - ‖x‖ ^ 2 / ε ^ 2) = 0 := max_eq_left (by linarith)
  simp [hmax]

lemma profile_nonneg {ε : ℝ} (hε : 0 < ε) (x : Vec) : 0 ≤ profile ε x := by
  unfold profile
  have h1 : 0 ≤ 105 / (32 * Real.pi * ε ^ 3) := by positivity
  exact mul_nonneg h1 (sq_nonneg _)

lemma hasCompactSupport_profile {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (profile ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec) ε) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  have hlt : ε < ‖x‖ := lt_of_not_ge hnot
  exact hx (profile_eq_zero_of_lt_norm hε (le_of_lt hlt))

lemma hasCompactSupport_fderiv_profile {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fderiv ℝ (profile ε)) :=
  (hasCompactSupport_profile hε).fderiv ℝ

lemma memLp_profile {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞) :
    MemLp (profile ε) p volume :=
  (contDiff_profile ε).continuous.memLp_of_hasCompactSupport (hasCompactSupport_profile hε)

lemma memLp_fderiv_profile {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞) :
    MemLp (fderiv ℝ (profile ε)) p volume := by
  have hcont : Continuous (fderiv ℝ (profile ε)) :=
    (contDiff_profile ε).continuous_fderiv one_ne_zero_withTop
  exact hcont.memLp_of_hasCompactSupport (hasCompactSupport_fderiv_profile hε)

lemma profile_even (ε : ℝ) (x : Vec) : profile ε (-x) = profile ε x := by
  simp [profile, norm_neg]

lemma profile_sub_comm (ε : ℝ) (x y : Vec) : profile ε (x - y) = profile ε (y - x) := by
  rw [← neg_sub y x, profile_even]

/-! ### Section 3: `L²` norm identities and Cauchy–Schwarz helpers -/

lemma l2Norm_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (f : Ω → E) : 0 ≤ l2Norm μ f :=
  ENNReal.toReal_nonneg

lemma l2Norm_eq_norm_toLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    l2Norm μ f = ‖hf.toLp f‖ :=
  (Lp.norm_toLp f hf).symm

lemma l2Norm_norm_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    l2Norm μ (fun a => ‖f a‖) = l2Norm μ f := by
  unfold l2Norm
  rw [eLpNorm_norm f hf]

lemma l2Norm_sq_eq_integral_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    l2Norm μ f ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [l2Norm_eq_norm_toLp hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with a ha
  rw [ha, real_inner_self_eq_norm_sq]

lemma l2Norm_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    l2Norm μ f ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [← l2Norm_norm_eq hf.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, sq_abs] using l2Norm_sq_eq_integral_real hf.norm

lemma integrable_norm_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun a => ‖f a‖ ^ 2) μ := by
  simpa using hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a => f a * g a) μ :=
  hf.integrable_mul hg

lemma integral_mul_le_l2Norm_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, f a * g a ∂μ ≤ l2Norm μ f * l2Norm μ g := by
  have hinner : ∫ a, f a * g a ∂μ = @inner ℝ (Lp ℝ 2 μ) _ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a hfa hga
    rw [hfa, hga, Real.inner_apply, mul_comm]
  rw [hinner, l2Norm_eq_norm_toLp hf, l2Norm_eq_norm_toLp hg]
  exact real_inner_le_norm _ _

lemma sq_integral_le_integral_sq_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, (f a) ^ 2 ∂μ := by
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hmul : ∫ a, f a ∂μ = ∫ a, f a * 1 ∂μ := by simp
  have hle : ∫ a, f a ∂μ ≤ l2Norm μ f * l2Norm μ (fun _ : Ω => (1 : ℝ)) := by
    rw [hmul]; exact integral_mul_le_l2Norm_mul hf h1
  have hneg : MemLp (-f) 2 μ := hf.neg
  have hle_neg : -(∫ a, f a ∂μ) ≤ l2Norm μ f * l2Norm μ (fun _ : Ω => (1 : ℝ)) := by
    have hm : -(∫ a, f a ∂μ) = ∫ a, (-f) a * 1 ∂μ := by
      simp [Pi.neg_apply, integral_neg]
    have hnorm_neg : l2Norm μ (-f) = l2Norm μ f := by
      unfold l2Norm; rw [eLpNorm_neg]
    rw [hm, ← hnorm_neg]
    exact integral_mul_le_l2Norm_mul hneg h1
  have habs : |∫ a, f a ∂μ| ≤ l2Norm μ f * l2Norm μ (fun _ : Ω => (1 : ℝ)) :=
    abs_le.mpr ⟨by linarith, hle⟩
  have h1_norm : l2Norm μ (fun _ : Ω => (1 : ℝ)) ^ 2 = 1 := by
    rw [l2Norm_sq_eq_integral h1]
    simp [Measure.real_def]
  have hf_norm : l2Norm μ f ^ 2 = ∫ a, (f a) ^ 2 ∂μ := by
    simpa [Real.norm_eq_abs, sq_abs] using l2Norm_sq_eq_integral hf
  have hsq : (∫ a, f a ∂μ) ^ 2 ≤ (l2Norm μ f * l2Norm μ (fun _ : Ω => (1 : ℝ))) ^ 2 := by
    rw [← sq_abs (∫ a, f a ∂μ)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _))]; exact habs)
  calc (∫ a, f a ∂μ) ^ 2
      ≤ l2Norm μ f ^ 2 * l2Norm μ (fun _ : Ω => (1 : ℝ)) ^ 2 := by
        simpa [mul_pow] using hsq
    _ = ∫ a, (f a) ^ 2 ∂μ := by rw [h1_norm, mul_one, hf_norm]

/-! ### Section 4: Translation difference of `profile ε` bounded by `slopeNorm ε` -/

lemma memLp_profile_sub_right {ε : ℝ} (hε : 0 < ε) (y : Vec) :
    MemLp (fun x => profile ε (x - y)) 2 volume :=
  ((contDiff_profile ε).continuous.comp (continuous_id.sub continuous_const)).memLp_of_hasCompactSupport
    ((hasCompactSupport_profile hε).comp_homeomorph (Homeomorph.subRight y))

lemma l2Norm_profile_sub_right {ε : ℝ} (hε : 0 < ε) (y : Vec) :
    l2Norm volume (fun x => profile ε (x - y)) = profileNorm ε := by
  unfold profileNorm
  have hm_shift : MemLp (fun x => profile ε (x - y)) 2 volume := memLp_profile_sub_right hε y
  have hm_base : MemLp (profile ε) 2 volume := memLp_profile hε 2
  have hsq : l2Norm volume (fun x => profile ε (x - y)) ^ 2 = l2Norm volume (profile ε) ^ 2 := by
    rw [l2Norm_sq_eq_integral hm_shift, l2Norm_sq_eq_integral hm_base]
    exact integral_sub_right_eq_self (fun x : Vec => ‖profile ε x‖ ^ 2) y
  nlinarith [l2Norm_nonneg volume (fun x => profile ε (x - y)), l2Norm_nonneg volume (profile ε)]

lemma l2Norm_profile_sub_le {ε : ℝ} (hε : 0 < ε) (y₁ y₂ : Vec) :
    l2Norm volume (fun x => profile ε (x - y₁) - profile ε (x - y₂)) ≤
      slopeNorm ε * ‖y₁ - y₂‖ := by
  have hC1 : ContDiff ℝ 1 (profile ε) := contDiff_profile ε
  have hdiff_prof : Differentiable ℝ (profile ε) := hC1.differentiable one_ne_zero_withTop
  have hcont_fd : Continuous (fderiv ℝ (profile ε)) := hC1.continuous_fderiv one_ne_zero_withTop
  have hmem_sub : MemLp (fun x => profile ε (x - y₁) - profile ε (x - y₂)) 2 volume :=
    (memLp_profile_sub_right hε y₁).sub (memLp_profile_sub_right hε y₂)
  let μ01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ01_prob : IsProbabilityMeasure μ01 := by
    constructor
    simp [μ01, Real.volume_Icc]
  have hpt : ∀ x : Vec,
      (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 ≤
        ‖y₁ - y₂‖ ^ 2 * ∫ θ, ‖fderiv ℝ (profile ε) (x - y₂ - θ • (y₁ - y₂))‖ ^ 2 ∂μ01 := by
    intro x
    let γ : ℝ → ℝ := fun θ => profile ε (x - y₂ - θ • (y₁ - y₂))
    let γ' : ℝ → ℝ := fun θ => -(fderiv ℝ (profile ε) (x - y₂ - θ • (y₁ - y₂)) (y₁ - y₂))
    have hγ_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' θ) θ := by
      intro θ _
      have hlin : HasDerivAt (fun s : ℝ => x - y₂ - s • (y₁ - y₂)) (-(y₁ - y₂)) θ := by
        convert (hasDerivAt_const θ (x - y₂)).sub ((hasDerivAt_id θ).smul_const (y₁ - y₂)) using 1
        · funext s; rfl
        · simp
      have hcomp := (hdiff_prof (x - y₂ - θ • (y₁ - y₂))).hasFDerivAt.comp_hasDerivAt θ hlin
      simpa only [γ, γ', Function.comp_def, map_neg] using hcomp
    have hγ'_cont : Continuous γ' := by
      unfold γ'
      have h1 : Continuous (fun θ : ℝ => fderiv ℝ (profile ε) (x - y₂ - θ • (y₁ - y₂))) :=
        hcont_fd.comp (by fun_prop)
      exact (ContinuousLinearMap.apply ℝ ℝ (y₁ - y₂)).continuous.comp h1 |>.neg
    have hint : ∫ θ in (0 : ℝ)..1, γ' θ = γ 1 - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv (hγ'_cont.intervalIntegrable 0 1)
    have hγ10 : γ 1 - γ 0 = profile ε (x - y₁) - profile ε (x - y₂) := by
      dsimp [γ]
      simp [sub_sub]
    have hIoc_eq : ∫ θ in (0 : ℝ)..1, γ' θ = ∫ θ, γ' θ ∂μ01 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      dsimp [μ01]
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have heq_int : profile ε (x - y₁) - profile ε (x - y₂) = ∫ θ, γ' θ ∂μ01 := by
      linarith
    let g : ℝ → ℝ := fun θ => ‖fderiv ℝ (profile ε) (x - y₂ - θ • (y₁ - y₂))‖
    have hg_cont : Continuous g := (hcont_fd.comp (by fun_prop)).norm
    have hg_mem2 : MemLp g 2 μ01 := by
      have : IsFiniteMeasure μ01 := inferInstance
      obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      refine MemLp.of_bound hg_cont.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hC θ hθ
    have habs_le : |∫ θ, γ' θ ∂μ01| ≤ ‖y₁ - y₂‖ * ∫ θ, g θ ∂μ01 := by
      calc |∫ θ, γ' θ ∂μ01|
          ≤ ∫ θ, |γ' θ| ∂μ01 := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm γ'
        _ ≤ ∫ θ, g θ * ‖y₁ - y₂‖ ∂μ01 := by
            refine integral_mono (hγ'_cont.abs.integrableOn_Icc)
              ((hg_cont.mul continuous_const).integrableOn_Icc) fun θ => ?_
            dsimp [γ', g]
            rw [abs_neg, ← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖y₁ - y₂‖ * ∫ θ, g θ ∂μ01 := by
            rw [integral_mul_const, mul_comm]
    have hg_nonneg : 0 ≤ ‖y₁ - y₂‖ * ∫ θ, g θ ∂μ01 :=
      mul_nonneg (norm_nonneg _) (integral_nonneg fun θ => norm_nonneg _)
    have hsq1 : (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 ≤
        ‖y₁ - y₂‖ ^ 2 * (∫ θ, g θ ∂μ01) ^ 2 := by
      rw [heq_int, ← sq_abs (∫ θ, γ' θ ∂μ01), ← mul_pow]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hg_nonneg]; exact habs_le)
    have hcs_θ : (∫ θ, g θ ∂μ01) ^ 2 ≤ ∫ θ, (g θ) ^ 2 ∂μ01 :=
      sq_integral_le_integral_sq_of_prob μ01 hg_mem2
    exact le_trans hsq1 (mul_le_mul_of_nonneg_left hcs_θ (sq_nonneg _))
  -- Integrate over `x : Vec` and swap integrals via Fubini on `volume.prod μ01`
  let F : Vec × ℝ → ℝ := fun p => ‖fderiv ℝ (profile ε) (p.1 - y₂ - p.2 • (y₁ - y₂))‖ ^ 2
  have hF_cont : Continuous F := by
    unfold F
    exact ((hcont_fd.comp (by fun_prop)).norm).pow 2
  have hfd_mem : MemLp (fderiv ℝ (profile ε)) 2 volume := memLp_fderiv_profile hε 2
  have hfd_int : Integrable (fun x : Vec => ‖fderiv ℝ (profile ε) x‖ ^ 2) volume :=
    integrable_norm_sq_of_memLp hfd_mem
  have hF_slice_int : ∀ θ : ℝ, Integrable (fun x : Vec => F (x, θ)) volume := by
    intro θ
    have heq : (fun x : Vec => F (x, θ)) =
        fun x : Vec => ‖fderiv ℝ (profile ε) (x - (y₂ + θ • (y₁ - y₂)))‖ ^ 2 := by
      funext x; dsimp [F]; rw [sub_sub]
    rw [heq]
    exact hfd_int.comp_sub_right (y₂ + θ • (y₁ - y₂))
  have hF_slice_eq : ∀ θ : ℝ, (∫ x : Vec, F (x, θ) ∂volume) = slopeNorm ε ^ 2 := by
    intro θ
    have heq : (fun x : Vec => F (x, θ)) =
        fun x : Vec => ‖fderiv ℝ (profile ε) (x - (y₂ + θ • (y₁ - y₂)))‖ ^ 2 := by
      funext x; dsimp [F]; rw [sub_sub]
    rw [heq, integral_sub_right_eq_self (fun x : Vec => ‖fderiv ℝ (profile ε) x‖ ^ 2)]
    unfold slopeNorm
    exact (l2Norm_sq_eq_integral hfd_mem).symm
  have hF_int : Integrable F (volume.prod μ01) := by
    have : IsFiniteMeasure μ01 := inferInstance
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hF_slice_int, ?_⟩
    have hnorm_eq : (fun θ : ℝ => ∫ x : Vec, ‖F (x, θ)‖ ∂volume) =
        fun _ : ℝ => slopeNorm ε ^ 2 := by
      funext θ
      have hn : ∀ x : Vec, ‖F (x, θ)‖ = F (x, θ) :=
        fun x => Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hn]
      exact hF_slice_eq θ
    rw [hnorm_eq]
    exact integrable_const _
  have hRHS_int : Integrable (fun x : Vec => ‖y₁ - y₂‖ ^ 2 * ∫ θ, F (x, θ) ∂μ01) volume :=
    hF_int.integral_prod_left.const_mul (‖y₁ - y₂‖ ^ 2)
  have hLHS_int : Integrable (fun x : Vec => (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp hmem_sub
  have hint_le : (∫ x : Vec, (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 ∂volume) ≤
      (slopeNorm ε * ‖y₁ - y₂‖) ^ 2 := by
    calc (∫ x : Vec, (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 ∂volume)
        ≤ ∫ x : Vec, ‖y₁ - y₂‖ ^ 2 * (∫ θ, F (x, θ) ∂μ01) ∂volume :=
          integral_mono hLHS_int hRHS_int hpt
      _ = ‖y₁ - y₂‖ ^ 2 * ∫ x : Vec, (∫ θ, F (x, θ) ∂μ01) ∂volume :=
          integral_const_mul _ _
      _ = ‖y₁ - y₂‖ ^ 2 * ∫ θ, (∫ x : Vec, F (x, θ) ∂volume) ∂μ01 := by
          rw [integral_integral_swap hF_int]
      _ = ‖y₁ - y₂‖ ^ 2 * ∫ _θ, slopeNorm ε ^ 2 ∂μ01 := by
          simp_rw [hF_slice_eq]
      _ = (slopeNorm ε * ‖y₁ - y₂‖) ^ 2 := by
          have : IsProbabilityMeasure μ01 := hμ01_prob
          simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
            one_smul]
          ring
  have hsq_lhs : l2Norm volume (fun x => profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 =
      ∫ x : Vec, (profile ε (x - y₁) - profile ε (x - y₂)) ^ 2 ∂volume := by
    simpa [Real.norm_eq_abs, sq_abs] using l2Norm_sq_eq_integral hmem_sub
  rw [← hsq_lhs] at hint_le
  exact (abs_le_of_sq_le_sq' hint_le (mul_nonneg (l2Norm_nonneg _ _) (norm_nonneg _))).2

/-! ### Section 5: Integration by parts for `curl` on `ℝ³` without boundary hypotheses -/

lemma integral_fderiv_eq_zero_of_hasCompactSupport {g : Vec → ℝ}
    (hC1 : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (v : Vec) :
    ∫ x : Vec, fderiv ℝ g x v ∂volume = 0 := by
  have hdiff : Differentiable ℝ g := hC1.differentiable one_ne_zero_withTop
  have hcont_fd : Continuous (fderiv ℝ g) := hC1.continuous_fderiv one_ne_zero_withTop
  have hsupp_fd : HasCompactSupport (fderiv ℝ g) := hsupp.fderiv ℝ
  obtain ⟨M, hM⟩ := hsupp_fd.exists_bound_of_continuous hcont_fd
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ g 0)) (hM 0)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : Vec))).mp
    hsupp.isCompact.isBounded
  let R' : ℝ := max 0 R + ‖v‖
  let K : Set Vec := Metric.closedBall (0 : Vec) R'
  let bound : Vec → ℝ := K.indicator (fun _ => M * ‖v‖)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hbound_int : Integrable bound volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec) R')
      continuous_const.continuousOn).integrable_indicator hK_meas
  let dq : ℕ → Vec → ℝ := fun n x =>
    ((n + 1 : ℝ)) * (g (x + ((n + 1 : ℝ))⁻¹ • v) - g x)
  have hdq_meas : ∀ n : ℕ, AEStronglyMeasurable (dq n) volume := by
    intro n
    have hc : Continuous (dq n) := by
      unfold dq
      have h1 : Continuous (fun x : Vec => g (x + ((n + 1 : ℝ))⁻¹ • v)) :=
        hC1.continuous.comp (continuous_id.add continuous_const)
      exact continuous_const.mul (h1.sub hC1.continuous)
    exact hc.aestronglyMeasurable
  have hdq_bound : ∀ n : ℕ, ∀ᵐ x : Vec ∂volume, ‖dq n x‖ ≤ bound x := by
    intro n
    refine ae_of_all _ fun x => ?_
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hinv_pos : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := inv_pos.mpr hn_pos
    have hinv_le : ((n + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    by_cases hxK : x ∈ K
    · dsimp only [bound]
      rw [Set.indicator_of_mem hxK]
      have hmv : ‖g (x + ((n + 1 : ℝ))⁻¹ • v) - g x‖ ≤ M * ‖((n + 1 : ℝ))⁻¹ • v‖ := by
        simpa using Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
          (fun y _ => hdiff y) (fun y _ => hM y) convex_univ (Set.mem_univ x)
          (Set.mem_univ (x + ((n + 1 : ℝ))⁻¹ • v))
      rw [norm_smul, Real.norm_of_nonneg hinv_pos.le] at hmv
      dsimp only [dq]
      rw [norm_mul, Real.norm_of_nonneg hn_pos.le]
      calc (n + 1 : ℝ) * ‖g (x + ((n + 1 : ℝ))⁻¹ • v) - g x‖
          ≤ (n + 1 : ℝ) * (M * (((n + 1 : ℝ))⁻¹ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hmv hn_pos.le
        _ = M * ‖v‖ := by field_simp [hn_pos.ne']
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hxK]
      have hx_gt : R' < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
      have hx_not_supp : x ∉ tsupport g := by
        intro hmem
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        have : R ≤ max 0 R := le_max_right 0 R
        have : 0 ≤ ‖v‖ := norm_nonneg v
        dsimp [R'] at hx_gt
        linarith
      have hxv_not_supp : x + ((n + 1 : ℝ))⁻¹ • v ∉ tsupport g := by
        intro hmem
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        have htri : ‖x‖ ≤ ‖x + ((n + 1 : ℝ))⁻¹ • v‖ + ‖((n + 1 : ℝ))⁻¹ • v‖ := by
          calc ‖x‖ = ‖(x + ((n + 1 : ℝ))⁻¹ • v) - ((n + 1 : ℝ))⁻¹ • v‖ := by
                rw [add_sub_cancel_right]
            _ ≤ ‖x + ((n + 1 : ℝ))⁻¹ • v‖ + ‖((n + 1 : ℝ))⁻¹ • v‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg hinv_pos.le] at htri
        have h2 : ((n + 1 : ℝ))⁻¹ * ‖v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right hinv_le (norm_nonneg v)
        have : R ≤ max 0 R := le_max_right 0 R
        dsimp [R'] at hx_gt
        linarith
      have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
      have hg2 : g (x + ((n + 1 : ℝ))⁻¹ • v) = 0 :=
        image_eq_zero_of_notMem_tsupport hxv_not_supp
      simp [dq, hg1, hg2]
  have hdq_int_zero : ∀ n : ℕ, ∫ x : Vec, dq n x ∂volume = 0 := by
    intro n
    have hg_int : Integrable g volume :=
      hC1.continuous.integrable_of_hasCompactSupport hsupp
    have hg_shift_int : Integrable (fun x : Vec => g (x + ((n + 1 : ℝ))⁻¹ • v)) volume :=
      hg_int.comp_add_right (((n + 1 : ℝ))⁻¹ • v)
    unfold dq
    rw [integral_const_mul, integral_sub hg_shift_int hg_int,
      integral_add_right_eq_self g (((n + 1 : ℝ))⁻¹ • v), sub_self, mul_zero]
  have hdq_tendsto : ∀ᵐ x : Vec ∂volume,
      Tendsto (fun n : ℕ => dq n x) atTop (𝓝 (fderiv ℝ g x v)) := by
    refine ae_of_all _ fun x => ?_
    have hline : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
        · funext t; rfl
        · simp
      have hcomp := (hdiff (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      simpa only [Function.comp_def, zero_smul, add_zero] using hcomp
    have hline' : Tendsto
        (fun t : ℝ => t⁻¹ • (g (x + (0 + t) • v) - g (x + (0 : ℝ) • v)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ g x v)) :=
      hline.tendsto_slope_zero
    have hseq : Tendsto (fun n : ℕ => ((n + 1 : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => inv_ne_zero (by positivity)⟩
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [one_div] using h0
    have hcomp := hline'.comp hseq
    refine hcomp.congr fun n => ?_
    dsimp [Function.comp_def, dq]
    simp only [inv_inv, zero_add, zero_smul, add_zero]
  have hlim := tendsto_integral_of_dominated_convergence bound hdq_meas hbound_int
    hdq_bound hdq_tendsto
  simp_rw [hdq_int_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma continuous_curl {G : Vec → Vec} (hG : ContDiff ℝ 1 G) : Continuous (curl G) := by
  have hpart : ∀ m l : Fin 3, Continuous (fun x : Vec => (spatialPartial G m x) l) :=
    fun m l => (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ Vec (EuclideanSpace.single m 1)).continuous.comp
        (hG.continuous_fderiv one_ne_zero_withTop))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact (hpart 1 2).sub (hpart 2 1)
  · exact (hpart 2 0).sub (hpart 0 2)
  · exact (hpart 0 1).sub (hpart 1 0)

def poyntingComp (E B : Vec → Vec) : Fin 3 → Vec → ℝ
  | 0, x => E x 2 * B x 1 - E x 1 * B x 2
  | 1, x => E x 0 * B x 2 - E x 2 * B x 0
  | 2, x => E x 1 * B x 0 - E x 0 * B x 1

lemma contDiff_poyntingComp {E B : Vec → Vec}
    (hEC1 : ContDiff ℝ 1 E) (hBC1 : ContDiff ℝ 1 B) (i : Fin 3) :
    ContDiff ℝ 1 (poyntingComp E B i) := by
  have hEc : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : Vec => E x j) :=
    fun j => (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff.comp hEC1
  have hBc : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : Vec => B x j) :=
    fun j => (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff.comp hBC1
  fin_cases i <;> dsimp [poyntingComp] <;> exact ((hEc _).mul (hBc _)).sub ((hEc _).mul (hBc _))

lemma abs_poyntingComp_le (E B : Vec → Vec) (i : Fin 3) (x : Vec) :
    |poyntingComp E B i x| ≤ 2 * (‖E x‖ * ‖B x‖) := by
  have hcoord_le : ∀ (w : Vec) (j : Fin 3), |w j| ≤ ‖w‖ := by
    intro w j
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  have hE0 := hcoord_le (E x) 0; have hE1 := hcoord_le (E x) 1; have hE2 := hcoord_le (E x) 2
  have hB0 := hcoord_le (B x) 0; have hB1 := hcoord_le (B x) 1; have hB2 := hcoord_le (B x) 2
  fin_cases i <;> dsimp [poyntingComp]
  · calc |E x 2 * B x 1 - E x 1 * B x 2|
        ≤ |E x 2 * B x 1| + |E x 1 * B x 2| := abs_sub _ _
      _ = |E x 2| * |B x 1| + |E x 1| * |B x 2| := by rw [abs_mul, abs_mul]
      _ ≤ ‖E x‖ * ‖B x‖ + ‖E x‖ * ‖B x‖ :=
          add_le_add (mul_le_mul hE2 hB1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hE1 hB2 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (‖E x‖ * ‖B x‖) := by ring
  · calc |E x 0 * B x 2 - E x 2 * B x 0|
        ≤ |E x 0 * B x 2| + |E x 2 * B x 0| := abs_sub _ _
      _ = |E x 0| * |B x 2| + |E x 2| * |B x 0| := by rw [abs_mul, abs_mul]
      _ ≤ ‖E x‖ * ‖B x‖ + ‖E x‖ * ‖B x‖ :=
          add_le_add (mul_le_mul hE0 hB2 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hE2 hB0 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (‖E x‖ * ‖B x‖) := by ring
  · calc |E x 1 * B x 0 - E x 0 * B x 1|
        ≤ |E x 1 * B x 0| + |E x 0 * B x 1| := abs_sub _ _
      _ = |E x 1| * |B x 0| + |E x 0| * |B x 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖E x‖ * ‖B x‖ + ‖E x‖ * ‖B x‖ :=
          add_le_add (mul_le_mul hE1 hB0 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hE0 hB1 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (‖E x‖ * ‖B x‖) := by ring

lemma sum_fderiv_poyntingComp {E B : Vec → Vec}
    (hEC1 : ContDiff ℝ 1 E) (hBC1 : ContDiff ℝ 1 B) (x : Vec) :
    (∑ i : Fin 3, fderiv ℝ (poyntingComp E B i) x (EuclideanSpace.single i 1)) =
      @inner ℝ Vec _ (E x) (curl B x) - @inner ℝ Vec _ (curl E x) (B x) := by
  have hEdiff : Differentiable ℝ E := hEC1.differentiable one_ne_zero_withTop
  have hBdiff : Differentiable ℝ B := hBC1.differentiable one_ne_zero_withTop
  have hEd : ∀ j : Fin 3, HasFDerivAt (fun y : Vec => E y j)
      ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).comp (fderiv ℝ E x)) x :=
    fun j => (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt.comp x (hEdiff x).hasFDerivAt
  have hBd : ∀ j : Fin 3, HasFDerivAt (fun y : Vec => B y j)
      ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).comp (fderiv ℝ B x)) x :=
    fun j => (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt.comp x (hBdiff x).hasFDerivAt
  have hproj : ∀ (j : Fin 3) (w : Vec), (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) w = w j :=
    fun _ _ => rfl
  have hF0 : fderiv ℝ (poyntingComp E B 0) x (EuclideanSpace.single 0 1) =
      (spatialPartial E 0 x) 2 * B x 1 + E x 2 * (spatialPartial B 0 x) 1 -
        ((spatialPartial E 0 x) 1 * B x 2 + E x 1 * (spatialPartial B 0 x) 2) := by
    have hd : HasFDerivAt (poyntingComp E B 0) _ x := ((hEd 2).mul (hBd 1)).sub ((hEd 1).mul (hBd 2))
    rw [hd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      hproj, spatialPartial]
    ring
  have hF1 : fderiv ℝ (poyntingComp E B 1) x (EuclideanSpace.single 1 1) =
      (spatialPartial E 1 x) 0 * B x 2 + E x 0 * (spatialPartial B 1 x) 2 -
        ((spatialPartial E 1 x) 2 * B x 0 + E x 2 * (spatialPartial B 1 x) 0) := by
    have hd : HasFDerivAt (poyntingComp E B 1) _ x := ((hEd 0).mul (hBd 2)).sub ((hEd 2).mul (hBd 0))
    rw [hd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      hproj, spatialPartial]
    ring
  have hF2 : fderiv ℝ (poyntingComp E B 2) x (EuclideanSpace.single 2 1) =
      (spatialPartial E 2 x) 1 * B x 0 + E x 1 * (spatialPartial B 2 x) 0 -
        ((spatialPartial E 2 x) 0 * B x 1 + E x 0 * (spatialPartial B 2 x) 1) := by
    have hd : HasFDerivAt (poyntingComp E B 2) _ x := ((hEd 1).mul (hBd 0)).sub ((hEd 0).mul (hBd 1))
    rw [hd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      hproj, spatialPartial]
    ring
  rw [Fin.sum_univ_three, hF0, hF1, hF2]
  dsimp [curl]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma inner_curl_eq {E B : Vec → Vec}
    (hEC1 : ContDiff ℝ 1 E) (hBC1 : ContDiff ℝ 1 B)
    (hEL2 : MemLp E 2 volume) (hBL2 : MemLp B 2 volume)
    (hCurlEL2 : MemLp (curl E) 2 volume) (hCurlBL2 : MemLp (curl B) 2 volume) :
    ∫ x : Vec, @inner ℝ Vec _ (E x) (curl B x) ∂volume =
      ∫ x : Vec, @inner ℝ Vec _ (curl E x) (B x) ∂volume := by
  let bump0 : ContDiffBump (0 : Vec) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbump_C1 : ContDiff ℝ 1 (bump0 : Vec → ℝ) := bump0.contDiff (n := 1)
  have hbump_supp : HasCompactSupport (bump0 : Vec → ℝ) := bump0.hasCompactSupport
  obtain ⟨Cb, hCb⟩ := (hbump_supp.fderiv ℝ).exists_bound_of_continuous
    (hbump_C1.continuous_fderiv one_ne_zero_withTop)
  have hCb_nn : 0 ≤ Cb := le_trans (norm_nonneg _) (hCb 0)
  let η : ℕ → Vec → ℝ := fun k x => bump0 (((k + 1 : ℝ))⁻¹ • x)
  have hη_C1 : ∀ k : ℕ, ContDiff ℝ 1 (η k) := fun k =>
    hbump_C1.comp (by fun_prop : ContDiff ℝ 1 (fun x : Vec => ((k + 1 : ℝ))⁻¹ • x))
  have hη_supp : ∀ k : ℕ, HasCompactSupport (η k) := by
    intro k
    have hk_ne : ((k + 1 : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact hbump_supp.comp_homeomorph (Homeomorph.smulOfNeZero (((k + 1 : ℝ))⁻¹) hk_ne)
  have hη_bounds : ∀ (k : ℕ) (x : Vec), 0 ≤ η k x ∧ η k x ≤ 1 := fun k x =>
    ⟨bump0.nonneg' _, bump0.le_one⟩
  have hη_tendsto : ∀ x : Vec, Tendsto (fun k : ℕ => η k x) atTop (𝓝 1) := by
    intro x
    rw [tendsto_atTop']
    intro s hs
    refine ⟨Nat.ceil ‖x‖, fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hnorm : ‖((k + 1 : ℝ))⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos), inv_mul_le_iff₀ hk_pos,
        mul_one]
      have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hone : η k x = 1 := bump0.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm)
    rw [hone]
    exact mem_of_mem_nhds hs
  have hη_fderiv_le : ∀ (k : ℕ) (x : Vec), ‖fderiv ℝ (η k) x‖ ≤ Cb * ((k + 1 : ℝ))⁻¹ := by
    intro k x
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    let L : Vec →L[ℝ] Vec := ((k + 1 : ℝ))⁻¹ • ContinuousLinearMap.id ℝ Vec
    have hfd : HasFDerivAt (η k) ((fderiv ℝ (bump0 : Vec → ℝ) (L x)).comp L) x :=
      ((hbump_C1.differentiable one_ne_zero_withTop) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [hfd.fderiv]
    calc ‖(fderiv ℝ (bump0 : Vec → ℝ) (L x)).comp L‖
        ≤ ‖fderiv ℝ (bump0 : Vec → ℝ) (L x)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cb * (((k + 1 : ℝ))⁻¹ * ‖ContinuousLinearMap.id ℝ Vec‖) := by
          refine mul_le_mul (hCb (L x)) ?_ (norm_nonneg _) hCb_nn
          dsimp [L]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      _ ≤ Cb * (((k + 1 : ℝ))⁻¹ * 1) := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = Cb * ((k + 1 : ℝ))⁻¹ := by ring
  let F : Fin 3 → Vec → ℝ := poyntingComp E B
  have hF_C1 : ∀ i : Fin 3, ContDiff ℝ 1 (F i) := contDiff_poyntingComp hEC1 hBC1
  have hF_bound : ∀ (i : Fin 3) (x : Vec), |F i x| ≤ 2 * (‖E x‖ * ‖B x‖) := abs_poyntingComp_le E B
  let D : Vec → ℝ := fun x =>
    @inner ℝ Vec _ (E x) (curl B x) - @inner ℝ Vec _ (curl E x) (B x)
  have hdiv_F : ∀ x : Vec,
      (∑ i : Fin 3, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = D x :=
    sum_fderiv_poyntingComp hEC1 hBC1
  -- Apply `integral_fderiv_eq_zero_of_hasCompactSupport` to `(η k) * (F i)`
  have hprod_eq : ∀ (k : ℕ) (i : Fin 3) (x : Vec),
      fderiv ℝ (fun y => η k y * F i y) x (EuclideanSpace.single i 1) =
        η k x * fderiv ℝ (F i) x (EuclideanSpace.single i 1) +
          (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x := by
    intro k i x
    have hdη := ((hη_C1 k).differentiable one_ne_zero_withTop x).hasFDerivAt
    have hdF := ((hF_C1 i).differentiable one_ne_zero_withTop x).hasFDerivAt
    have hd : HasFDerivAt (fun y => η k y * F i y) _ x := hdη.mul hdF
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hint2 : ∀ (k : ℕ) (i : Fin 3),
      Integrable (fun x : Vec => (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x) volume := by
    intro k i
    have hc : Continuous (fun x : Vec => (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x) := by
      have h1 : Continuous (fderiv ℝ (η k)) := (hη_C1 k).continuous_fderiv one_ne_zero_withTop
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp h1).mul
        (hF_C1 i).continuous
    have hsupp2 : HasCompactSupport
        (fun x : Vec => (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x) := by
      refine HasCompactSupport.of_support_subset_isCompact ((hη_supp k).fderiv ℝ).isCompact
        fun x hx => subset_tsupport _ fun hzero => ?_
      rw [Function.mem_support] at hx
      apply hx
      simp [hzero]
    exact hc.integrable_of_hasCompactSupport hsupp2
  have hcutoff_id : ∀ k : ℕ,
      (∫ x : Vec, η k x * D x ∂volume) =
        -(∑ i : Fin 3, ∫ x : Vec,
          (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume) := by
    intro k
    have hzero : ∀ i : Fin 3,
        ∫ x : Vec, fderiv ℝ (fun y => η k y * F i y) x (EuclideanSpace.single i 1) ∂volume = 0 := by
      intro i
      refine integral_fderiv_eq_zero_of_hasCompactSupport ((hη_C1 k).mul (hF_C1 i)) ?_ _
      exact (hη_supp k).mul_right
    have hint1 : ∀ i : Fin 3,
        Integrable (fun x : Vec => η k x * fderiv ℝ (F i) x (EuclideanSpace.single i 1)) volume := by
      intro i
      have hc : Continuous (fun x : Vec => η k x * fderiv ℝ (F i) x (EuclideanSpace.single i 1)) := by
        have h1 : Continuous (fderiv ℝ (F i)) := (hF_C1 i).continuous_fderiv one_ne_zero_withTop
        exact (hη_C1 k).continuous.mul
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp h1)
      exact hc.integrable_of_hasCompactSupport ((hη_supp k).mul_right)
    have hsum0 : (∑ i : Fin 3, ∫ x : Vec, η k x * fderiv ℝ (F i) x (EuclideanSpace.single i 1) ∂volume) +
        (∑ i : Fin 3, ∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← integral_add (hint1 i) (hint2 k i)]
      simp_rw [← hprod_eq k i]
      exact hzero i
    have hsumD : (∑ i : Fin 3, ∫ x : Vec, η k x * fderiv ℝ (F i) x (EuclideanSpace.single i 1) ∂volume) =
        ∫ x : Vec, η k x * D x ∂volume := by
      rw [← integral_finsetSum _ (fun i _ => hint1 i)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← Finset.mul_sum, hdiv_F x]
    linarith
  -- Pass to `k → ∞`: LHS → `∫ D`, RHS → `0`
  have hEB_int : Integrable (fun x : Vec => ‖E x‖ * ‖B x‖) volume :=
    hEL2.norm.integrable_mul hBL2.norm
  have hECurlB_int : Integrable (fun x : Vec => @inner ℝ Vec _ (E x) (curl B x)) volume := by
    have h1 : Integrable (fun x : Vec => ‖E x‖ * ‖curl B x‖) volume :=
      hEL2.norm.integrable_mul hCurlBL2.norm
    have hm : AEStronglyMeasurable (fun x : Vec => @inner ℝ Vec _ (E x) (curl B x)) volume :=
      (hEC1.continuous.inner (continuous_curl hBC1)).aestronglyMeasurable
    refine h1.mono' hm (ae_of_all _ fun x => ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (E x) (curl B x)
  have hCurlEB_int : Integrable (fun x : Vec => @inner ℝ Vec _ (curl E x) (B x)) volume := by
    have h1 : Integrable (fun x : Vec => ‖curl E x‖ * ‖B x‖) volume :=
      hCurlEL2.norm.integrable_mul hBL2.norm
    have hm : AEStronglyMeasurable (fun x : Vec => @inner ℝ Vec _ (curl E x) (B x)) volume :=
      ((continuous_curl hEC1).inner hBC1.continuous).aestronglyMeasurable
    refine h1.mono' hm (ae_of_all _ fun x => ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (curl E x) (B x)
  have hD_int : Integrable D volume := hECurlB_int.sub hCurlEB_int
  have hLHS_lim : Tendsto (fun k : ℕ => ∫ x : Vec, η k x * D x ∂volume) atTop
      (𝓝 (∫ x : Vec, D x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun k => ((hη_C1 k).continuous.aestronglyMeasurable.mul hD_int.aestronglyMeasurable))
      hD_int.norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_bounds k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη_bounds k x).2
    · simpa only [one_mul] using (hη_tendsto x).mul tendsto_const_nhds
  have hRHS_lim : Tendsto (fun k : ℕ =>
      -(∑ i : Fin 3, ∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume))
      atTop (𝓝 0) := by
    suffices hsum_lim : ∀ i : Fin 3, Tendsto (fun k : ℕ =>
        ∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume) atTop (𝓝 0) by
      have h1 : Tendsto (fun k : ℕ =>
          ∑ i : Fin 3, ∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume)
          atTop (𝓝 (∑ _i : Fin 3, (0 : ℝ))) := tendsto_finsetSum _ (fun i _ => hsum_lim i)
      simpa using h1.neg
    intro i
    have hmaj_bound : ∀ k : ℕ,
        ‖∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume‖ ≤
          (Cb * ((k + 1 : ℝ))⁻¹) * (2 * ∫ x : Vec, ‖E x‖ * ‖B x‖ ∂volume) := by
      intro k
      calc ‖∫ x : Vec, (fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x ∂volume‖
          ≤ ∫ x : Vec, ‖(fderiv ℝ (η k) x (EuclideanSpace.single i 1)) * F i x‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : Vec, (Cb * ((k + 1 : ℝ))⁻¹) * (2 * (‖E x‖ * ‖B x‖)) ∂volume := by
            refine integral_mono (hint2 k i).norm
              ((hEB_int.const_mul 2).const_mul (Cb * ((k + 1 : ℝ))⁻¹)) fun x => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : Vec)‖ ≤ 1 := by
              have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : Vec)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                fin_cases i <;> simp [EuclideanSpace.single]
              exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
            have hfd_le : |fderiv ℝ (η k) x (EuclideanSpace.single i 1)| ≤ Cb * ((k + 1 : ℝ))⁻¹ := by
              calc |fderiv ℝ (η k) x (EuclideanSpace.single i 1)|
                  ≤ ‖fderiv ℝ (η k) x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Vec)‖ := by
                    simpa only [Real.norm_eq_abs] using
                      ContinuousLinearMap.le_opNorm (fderiv ℝ (η k) x) (EuclideanSpace.single i 1)
                _ ≤ (Cb * ((k + 1 : ℝ))⁻¹) * 1 :=
                    mul_le_mul (hη_fderiv_le k x) hsingle (norm_nonneg _)
                      (mul_nonneg hCb_nn (by positivity))
                _ = Cb * ((k + 1 : ℝ))⁻¹ := mul_one _
            exact mul_le_mul hfd_le (hF_bound i x) (abs_nonneg _)
              (mul_nonneg hCb_nn (by positivity))
        _ = (Cb * ((k + 1 : ℝ))⁻¹) * (2 * ∫ x : Vec, ‖E x‖ * ‖B x‖ ∂volume) := by
            rw [integral_const_mul, integral_const_mul]
    have hmaj_lim : Tendsto (fun k : ℕ =>
        (Cb * ((k + 1 : ℝ))⁻¹) * (2 * ∫ x : Vec, ‖E x‖ * ‖B x‖ ∂volume)) atTop (𝓝 0) := by
      have h0' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Tendsto (fun k : ℕ => ((k + 1 : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div] using h0'
      simpa using (h0.const_mul Cb).mul_const (2 * ∫ x : Vec, ‖E x‖ * ‖B x‖ ∂volume)
    exact squeeze_zero_norm hmaj_bound hmaj_lim
  have hD_zero : ∫ x : Vec, D x ∂volume = 0 := by
    have hRHS_lim' : Tendsto (fun k : ℕ => ∫ x : Vec, η k x * D x ∂volume) atTop (𝓝 0) := by
      simpa only [← hcutoff_id] using hRHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim'
  dsimp [D] at hD_zero
  rw [integral_sub hECurlB_int hCurlEB_int] at hD_zero
  linarith

/-! ### Section 6: Smoothed field, Lorentz force, current density, and Grönwall assembly -/

lemma cross_sub_right (u v₁ v₂ : Vec) : cross u (v₁ - v₂) = cross u v₁ - cross u v₂ := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross, PiLp.sub_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_sub, Pi.sub_apply, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma cross_sub_left (u₁ u₂ v : Vec) : cross (u₁ - u₂) v = cross u₁ v - cross u₂ v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross, PiLp.sub_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_sub, Pi.sub_apply, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma memLp_profile_sub_left {ε : ℝ} (hε : 0 < ε) (x : Vec) :
    MemLp (fun y => profile ε (x - y)) 2 volume := by
  have heq : (fun y => profile ε (x - y)) = fun y => profile ε (y - x) :=
    funext fun y => profile_sub_comm ε x y
  rw [heq]
  exact memLp_profile_sub_right hε x

lemma l2Norm_profile_sub_left {ε : ℝ} (hε : 0 < ε) (x : Vec) :
    l2Norm volume (fun y => profile ε (x - y)) = profileNorm ε := by
  have heq : (fun y => profile ε (x - y)) = fun y => profile ε (y - x) :=
    funext fun y => profile_sub_comm ε x y
  rw [heq]
  exact l2Norm_profile_sub_right hε x

lemma integrable_profile_smul {ε : ℝ} (hε : 0 < ε) {G : Vec → Vec}
    (hG : MemLp G 2 volume) (x : Vec) :
    Integrable (fun y => profile ε (x - y) • G y) volume := by
  have hdom : Integrable (fun y => profile ε (x - y) * ‖G y‖) volume :=
    (memLp_profile_sub_left hε x).integrable_mul hG.norm
  have hmeas : AEStronglyMeasurable (fun y => profile ε (x - y) • G y) volume :=
    (((contDiff_profile ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hG.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (profile_nonneg hε _)]

lemma norm_smoothField_le {ε : ℝ} (hε : 0 < ε) {G : Vec → Vec}
    (hG : MemLp G 2 volume) (x : Vec) :
    ‖smoothField ε G x‖ ≤ profileNorm ε * l2Norm volume G := by
  unfold smoothField
  calc ‖∫ y, profile ε (x - y) • G y ∂volume‖
      ≤ ∫ y, ‖profile ε (x - y) • G y‖ ∂volume := norm_integral_le_integral_norm _
    _ = ∫ y, profile ε (x - y) * ‖G y‖ ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (profile_nonneg hε _)]
    _ ≤ l2Norm volume (fun y => profile ε (x - y)) * l2Norm volume (fun y => ‖G y‖) :=
        integral_mul_le_l2Norm_mul (memLp_profile_sub_left hε x) hG.norm
    _ = profileNorm ε * l2Norm volume G := by
        rw [l2Norm_profile_sub_left hε x, l2Norm_norm_eq hG.aestronglyMeasurable]

lemma smoothField_sub {ε : ℝ} (hε : 0 < ε) {G₁ G₂ : Vec → Vec}
    (hG₁ : MemLp G₁ 2 volume) (hG₂ : MemLp G₂ 2 volume) (x : Vec) :
    smoothField ε G₁ x - smoothField ε G₂ x = smoothField ε (fun y => G₁ y - G₂ y) x := by
  unfold smoothField
  rw [← integral_sub (integrable_profile_smul hε hG₁ x) (integrable_profile_smul hε hG₂ x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_sub]

lemma norm_smoothField_sub_arg_le {ε : ℝ} (hε : 0 < ε) {G : Vec → Vec}
    (hG : MemLp G 2 volume) (x₁ x₂ : Vec) :
    ‖smoothField ε G x₁ - smoothField ε G x₂‖ ≤
      slopeNorm ε * l2Norm volume G * ‖x₁ - x₂‖ := by
  unfold smoothField
  rw [← integral_sub (integrable_profile_smul hε hG x₁) (integrable_profile_smul hε hG x₂)]
  let Δp : Vec → ℝ := fun y => profile ε (y - x₁) - profile ε (y - x₂)
  have hΔp : MemLp Δp 2 volume :=
    (memLp_profile_sub_right hε x₁).sub (memLp_profile_sub_right hε x₂)
  calc ‖∫ y, (profile ε (x₁ - y) • G y - profile ε (x₂ - y) • G y) ∂volume‖
      ≤ ∫ y, ‖profile ε (x₁ - y) • G y - profile ε (x₂ - y) • G y‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ = ∫ y, ‖Δp y‖ * ‖G y‖ ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← sub_smul, norm_smul, profile_sub_comm ε x₁ y, profile_sub_comm ε x₂ y]
    _ ≤ l2Norm volume (fun y => ‖Δp y‖) * l2Norm volume (fun y => ‖G y‖) :=
        integral_mul_le_l2Norm_mul hΔp.norm hG.norm
    _ = l2Norm volume Δp * l2Norm volume G := by
        rw [l2Norm_norm_eq hΔp.aestronglyMeasurable, l2Norm_norm_eq hG.aestronglyMeasurable]
    _ ≤ (slopeNorm ε * ‖x₁ - x₂‖) * l2Norm volume G :=
        mul_le_mul_of_nonneg_right (l2Norm_profile_sub_le hε x₁ x₂) (l2Norm_nonneg _ _)
    _ = slopeNorm ε * l2Norm volume G * ‖x₁ - x₂‖ := by ring

lemma add_le_sqrt_two_mul_fieldNorm (E B : Vec → Vec) :
    l2Norm volume E + l2Norm volume B ≤ Real.sqrt 2 * fieldNorm E B := by
  unfold fieldNorm
  set a := l2Norm volume E
  set b := l2Norm volume B
  have ha : 0 ≤ a := l2Norm_nonneg _ _
  have hb : 0 ≤ b := l2Norm_nonneg _ _
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

lemma l2Norm_magnetic_le_fieldNorm (E B : Vec → Vec) :
    l2Norm volume B ≤ fieldNorm E B := by
  unfold fieldNorm
  calc l2Norm volume B = Real.sqrt (l2Norm volume B ^ 2) :=
        (Real.sqrt_sq (l2Norm_nonneg _ _)).symm
    _ ≤ Real.sqrt (l2Norm volume E ^ 2 + l2Norm volume B ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (l2Norm volume E)])

lemma l2Norm_const_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    l2Norm μ (fun _ : Ω => c) = c := by
  have hm : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hsq : l2Norm μ (fun _ : Ω => c) ^ 2 = c ^ 2 := by
    rw [l2Norm_sq_eq_integral hm]
    simp [Measure.real_def, Real.norm_of_nonneg hc]
  nlinarith [l2Norm_nonneg μ (fun _ : Ω => c)]

lemma l2Norm_const_mul_norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {c : ℝ} (hc : 0 ≤ c) {q : Ω → E} (hq : MemLp q 2 μ) :
    l2Norm μ (fun a => c * ‖q a‖) = c * l2Norm μ q := by
  have hm : MemLp (fun a => c * ‖q a‖) 2 μ := hq.norm.const_mul c
  have hsq : l2Norm μ (fun a => c * ‖q a‖) ^ 2 = (c * l2Norm μ q) ^ 2 := by
    rw [l2Norm_sq_eq_integral hm, mul_pow, l2Norm_sq_eq_integral hq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)), mul_pow]
  nlinarith [l2Norm_nonneg μ (fun a => c * ‖q a‖), mul_nonneg hc (l2Norm_nonneg μ q)]

lemma l2Norm_le_of_pointwise_three {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F q p : Ω → Vec} (hF : MemLp F 2 μ) (hq : MemLp q 2 μ) (hp : MemLp p 2 μ)
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpt : ∀ a : Ω, ‖F a‖ ≤ c₀ + c₁ * ‖q a‖ + c₂ * ‖p a‖) :
    l2Norm μ F ≤ c₀ + c₁ * l2Norm μ q + c₂ * l2Norm μ p := by
  let g₀ : Ω → ℝ := fun _ => c₀
  let g₁ : Ω → ℝ := fun a => c₁ * ‖q a‖
  let g₂ : Ω → ℝ := fun a => c₂ * ‖p a‖
  have hg₀ : MemLp g₀ 2 μ := memLp_const c₀
  have hg₁ : MemLp g₁ 2 μ := hq.norm.const_mul c₁
  have hg₂ : MemLp g₂ 2 μ := hp.norm.const_mul c₂
  have hg₀₁ : MemLp (g₀ + g₁) 2 μ := hg₀.add hg₁
  have hg : MemLp (g₀ + g₁ + g₂) 2 μ := hg₀₁.add hg₂
  have hle_int : l2Norm μ F ^ 2 ≤ l2Norm μ (g₀ + g₁ + g₂) ^ 2 := by
    rw [l2Norm_sq_eq_integral hF, l2Norm_sq_eq_integral hg]
    refine integral_mono (integrable_norm_sq_of_memLp hF) (integrable_norm_sq_of_memLp hg) fun a => ?_
    have hga_nn : 0 ≤ (g₀ + g₁ + g₂) a := by
      dsimp [g₀, g₁, g₂]
      positivity
    rw [Real.norm_of_nonneg hga_nn]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hga_nn]
      exact hpt a)
  have htri : l2Norm μ (g₀ + g₁ + g₂) ≤ c₀ + c₁ * l2Norm μ q + c₂ * l2Norm μ p := by
    rw [l2Norm_eq_norm_toLp hg, hg₀₁.toLp_add hg₂, hg₀.toLp_add hg₁]
    calc ‖hg₀.toLp g₀ + hg₁.toLp g₁ + hg₂.toLp g₂‖
        ≤ ‖hg₀.toLp g₀ + hg₁.toLp g₁‖ + ‖hg₂.toLp g₂‖ := norm_add_le _ _
      _ ≤ ‖hg₀.toLp g₀‖ + ‖hg₁.toLp g₁‖ + ‖hg₂.toLp g₂‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = l2Norm μ g₀ + l2Norm μ g₁ + l2Norm μ g₂ := by
          rw [← l2Norm_eq_norm_toLp hg₀, ← l2Norm_eq_norm_toLp hg₁, ← l2Norm_eq_norm_toLp hg₂]
      _ = c₀ + c₁ * l2Norm μ q + c₂ * l2Norm μ p := by
          rw [l2Norm_const_prob μ hc₀, l2Norm_const_mul_norm hc₁ hq, l2Norm_const_mul_norm hc₂ hp]
  have hsq2 : l2Norm μ F ^ 2 ≤ (c₀ + c₁ * l2Norm μ q + c₂ * l2Norm μ p) ^ 2 := by
    have hnn1 : 0 ≤ l2Norm μ (g₀ + g₁ + g₂) := l2Norm_nonneg _ _
    nlinarith
  have hRHS_nn : 0 ≤ c₀ + c₁ * l2Norm μ q + c₂ * l2Norm μ p :=
    add_nonneg (add_nonneg hc₀ (mul_nonneg hc₁ (l2Norm_nonneg _ _)))
      (mul_nonneg hc₂ (l2Norm_nonneg _ _))
  exact (abs_le_of_sq_le_sq' hsq2 hRHS_nn).2

lemma l2Norm_force_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε M τ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (s₁ s₂ : State Ω)
    (hq₁ : MemLp (s₁.position τ) 2 μ) (hq₂ : MemLp (s₂.position τ) 2 μ)
    (hp₁ : MemLp (s₁.momentum τ) 2 μ) (hp₂ : MemLp (s₂.momentum τ) 2 μ)
    (hE₁ : MemLp (s₁.electric τ) 2 volume) (hE₂ : MemLp (s₂.electric τ) 2 volume)
    (hB₁ : MemLp (s₁.magnetic τ) 2 volume) (hB₂ : MemLp (s₂.magnetic τ) 2 volume)
    (hF₁ : MemLp (force ε s₁ τ) 2 μ) (hF₂ : MemLp (force ε s₂ τ) 2 μ)
    (hRef : fieldNorm (s₂.electric τ) (s₂.magnetic τ) ≤ M) :
    l2Norm μ (fun a => force ε s₁ τ a - force ε s₂ τ a) ≤
      Real.sqrt 2 * profileNorm ε *
          fieldNorm (fun x => s₁.electric τ x - s₂.electric τ x)
            (fun x => s₁.magnetic τ x - s₂.magnetic τ x) +
        Real.sqrt 2 * M * slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) +
        profileNorm ε * M * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) := by
  let dE : Vec → Vec := fun x => s₁.electric τ x - s₂.electric τ x
  let dB : Vec → Vec := fun x => s₁.magnetic τ x - s₂.magnetic τ x
  have hdE : MemLp dE 2 volume := hE₁.sub hE₂
  have hdB : MemLp dB 2 volume := hB₁.sub hB₂
  refine l2Norm_le_of_pointwise_three μ (hF₁.sub hF₂) (hq₁.sub hq₂) (hp₁.sub hp₂)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (l2Norm_nonneg _ _))
    (mul_nonneg (l2Norm_nonneg _ _) hM) (fun a => ?_)
  set q₁ := s₁.position τ a
  set q₂ := s₂.position τ a
  set p₁ := s₁.momentum τ a
  set p₂ := s₂.momentum τ a
  have hdecomp : force ε s₁ τ a - force ε s₂ τ a =
      ((smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
        cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁)) +
      ((smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
        cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)) +
      cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂) := by
    unfold force
    rw [cross_sub_right, cross_sub_right, cross_sub_left]
    abel
  have h1 : ‖(smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
      cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁)‖ ≤
        Real.sqrt 2 * profileNorm ε * fieldNorm dE dB := by
    rw [smoothField_sub hε hE₁ hE₂, smoothField_sub hε hB₁ hB₂]
    calc ‖smoothField ε dE q₁ + cross (velocity p₁) (smoothField ε dB q₁)‖
        ≤ ‖smoothField ε dE q₁‖ + ‖cross (velocity p₁) (smoothField ε dB q₁)‖ := norm_add_le _ _
      _ ≤ profileNorm ε * l2Norm volume dE + ‖velocity p₁‖ * ‖smoothField ε dB q₁‖ :=
          add_le_add (norm_smoothField_le hε hdE q₁) (norm_cross_le _ _)
      _ ≤ profileNorm ε * l2Norm volume dE + 1 * (profileNorm ε * l2Norm volume dB) :=
          add_le_add le_rfl (mul_le_mul (norm_velocity_le_one p₁) (norm_smoothField_le hε hdB q₁)
            (norm_nonneg _) zero_le_one)
      _ = profileNorm ε * (l2Norm volume dE + l2Norm volume dB) := by ring
      _ ≤ profileNorm ε * (Real.sqrt 2 * fieldNorm dE dB) :=
          mul_le_mul_of_nonneg_left (add_le_sqrt_two_mul_fieldNorm dE dB) (l2Norm_nonneg _ _)
      _ = Real.sqrt 2 * profileNorm ε * fieldNorm dE dB := by ring
  have h2 : ‖(smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
      cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)‖ ≤
        Real.sqrt 2 * M * slopeNorm ε * ‖q₁ - q₂‖ := by
    have hEB2 : l2Norm volume (s₂.electric τ) + l2Norm volume (s₂.magnetic τ) ≤ Real.sqrt 2 * M :=
      le_trans (add_le_sqrt_two_mul_fieldNorm _ _)
        (mul_le_mul_of_nonneg_left hRef (Real.sqrt_nonneg _))
    calc ‖(smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
          cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)‖
        ≤ ‖smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂‖ +
            ‖cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)‖ :=
          norm_add_le _ _
      _ ≤ slopeNorm ε * l2Norm volume (s₂.electric τ) * ‖q₁ - q₂‖ +
            1 * (slopeNorm ε * l2Norm volume (s₂.magnetic τ) * ‖q₁ - q₂‖) := by
          refine add_le_add (norm_smoothField_sub_arg_le hε hE₂ q₁ q₂) ?_
          calc ‖cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)‖
              ≤ ‖velocity p₁‖ * ‖smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂‖ :=
                norm_cross_le _ _
            _ ≤ 1 * (slopeNorm ε * l2Norm volume (s₂.magnetic τ) * ‖q₁ - q₂‖) :=
                mul_le_mul (norm_velocity_le_one p₁) (norm_smoothField_sub_arg_le hε hB₂ q₁ q₂)
                  (norm_nonneg _) zero_le_one
      _ = slopeNorm ε * (l2Norm volume (s₂.electric τ) + l2Norm volume (s₂.magnetic τ)) * ‖q₁ - q₂‖ := by
          ring
      _ ≤ slopeNorm ε * (Real.sqrt 2 * M) * ‖q₁ - q₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hEB2 (l2Norm_nonneg _ _)) (norm_nonneg _)
      _ = Real.sqrt 2 * M * slopeNorm ε * ‖q₁ - q₂‖ := by ring
  have h3 : ‖cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂)‖ ≤
      profileNorm ε * M * ‖p₁ - p₂‖ := by
    have hB2M : l2Norm volume (s₂.magnetic τ) ≤ M :=
      le_trans (l2Norm_magnetic_le_fieldNorm _ _) hRef
    calc ‖cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂)‖
        ≤ ‖velocity p₁ - velocity p₂‖ * ‖smoothField ε (s₂.magnetic τ) q₂‖ := norm_cross_le _ _
      _ ≤ ‖p₁ - p₂‖ * (profileNorm ε * l2Norm volume (s₂.magnetic τ)) :=
          mul_le_mul (norm_velocity_sub_le p₁ p₂) (norm_smoothField_le hε hB₂ q₂)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖p₁ - p₂‖ * (profileNorm ε * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB2M (l2Norm_nonneg _ _)) (norm_nonneg _)
      _ = profileNorm ε * M * ‖p₁ - p₂‖ := by ring
  dsimp only [Pi.sub_apply]
  rw [hdecomp]
  calc ‖((smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
          cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁)) +
        ((smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
          cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)) +
        cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂)‖
      ≤ ‖(smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
          cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁)‖ +
        ‖(smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
          cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)‖ +
        ‖cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂)‖ := by
        linarith [norm_add_le
          (((smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
            cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁)) +
          ((smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
            cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂)))
          (cross (velocity p₁ - velocity p₂) (smoothField ε (s₂.magnetic τ) q₂)),
          norm_add_le
          ((smoothField ε (s₁.electric τ) q₁ - smoothField ε (s₂.electric τ) q₁) +
            cross (velocity p₁) (smoothField ε (s₁.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₁))
          ((smoothField ε (s₂.electric τ) q₁ - smoothField ε (s₂.electric τ) q₂) +
            cross (velocity p₁) (smoothField ε (s₂.magnetic τ) q₁ - smoothField ε (s₂.magnetic τ) q₂))]
    _ ≤ Real.sqrt 2 * profileNorm ε * fieldNorm dE dB +
          Real.sqrt 2 * M * slopeNorm ε * ‖q₁ - q₂‖ +
          profileNorm ε * M * ‖p₁ - p₂‖ := add_le_add (add_le_add h1 h2) h3

lemma memLp_and_l2Norm_integral_smul_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ : Vec → Ω → ℝ} {w : Ω → Vec} {m r : Ω → ℝ} {C_φ : ℝ} (hC_nn : 0 ≤ C_φ)
    (hφ_meas1 : AEStronglyMeasurable (fun z : Ω × Vec => φ z.2 z.1) (μ.prod volume))
    (hφ_meas2 : AEStronglyMeasurable (fun z : Vec × Ω => φ z.1 z.2) (volume.prod μ))
    (hφ_x_meas : ∀ x : Vec, AEStronglyMeasurable (fun a : Ω => φ x a) μ)
    (hw_meas : AEStronglyMeasurable w μ)
    (hm : MemLp m 2 μ) (hr : MemLp r 2 μ)
    (hφ_bdd : ∀ (x : Vec) (a : Ω), |φ x a| ≤ C_φ)
    (hw_le : ∀ a : Ω, ‖w a‖ ≤ m a)
    (hslice_int : ∀ a : Ω, Integrable (fun x : Vec => (φ x a * m a) ^ 2) volume)
    (hslice_le : ∀ a : Ω, (∫ x : Vec, (φ x a * m a) ^ 2 ∂volume) ≤ (r a) ^ 2) :
    MemLp (fun x => ∫ a, φ x a • w a ∂μ) 2 volume ∧
      l2Norm volume (fun x => ∫ a, φ x a • w a ∂μ) ≤ l2Norm μ r := by
  let J : Vec → Vec := fun x => ∫ a, φ x a • w a ∂μ
  have hJ_meas : AEStronglyMeasurable J volume :=
    (hφ_meas2.smul hw_meas.comp_snd).integral_prod_right'
  have hpt : ∀ x : Vec, ‖J x‖ ^ 2 ≤ ∫ a, (φ x a * m a) ^ 2 ∂μ := by
    intro x
    let gx : Ω → ℝ := fun a => |φ x a| * m a
    have hgx_meas : AEStronglyMeasurable gx μ :=
      (hφ_x_meas x).norm.mul hm.aestronglyMeasurable
    have hgx_sq_int : Integrable (fun a => ‖gx a‖ ^ 2) μ := by
      refine ((integrable_norm_sq_of_memLp hm).const_mul (C_φ ^ 2)).mono'
        (hgx_meas.norm.pow 2) (ae_of_all _ fun a => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [gx]
      simp only [sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hC_nn]; exact hφ_bdd x a))
        (sq_nonneg (m a))
    have hgx_mem2 : MemLp gx 2 μ := (memLp_two_iff_integrable_sq_norm hgx_meas).mpr hgx_sq_int
    have hgx_int : Integrable gx μ := hgx_mem2.integrable one_le_two
    have hfw_int : Integrable (fun a => ‖φ x a • w a‖) μ := by
      refine hgx_int.mono' (((hφ_x_meas x).smul hw_meas).norm) (ae_of_all _ fun a => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le a) (abs_nonneg _)
    have hJ_le : ‖J x‖ ≤ ∫ a, gx a ∂μ := by
      calc ‖J x‖ ≤ ∫ a, ‖φ x a • w a‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ a, gx a ∂μ := integral_mono hfw_int hgx_int fun a => by
            dsimp [gx]
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hw_le a) (abs_nonneg _)
    have hgx_nn : 0 ≤ ∫ a, gx a ∂μ :=
      integral_nonneg fun a => mul_nonneg (abs_nonneg _) (le_trans (norm_nonneg _) (hw_le a))
    have hsq1 : ‖J x‖ ^ 2 ≤ (∫ a, gx a ∂μ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hgx_nn]; exact hJ_le)
    have hcs := sq_integral_le_integral_sq_of_prob μ hgx_mem2
    have heq_sq : (fun a => (gx a) ^ 2) = fun a => (φ x a * m a) ^ 2 := by
      funext a; dsimp [gx]; rw [mul_pow, sq_abs, ← mul_pow]
    rw [heq_sq] at hcs
    exact le_trans hsq1 hcs
  let H : Ω × Vec → ℝ := fun z => (φ z.2 z.1 * m z.1) ^ 2
  have hH_meas : AEStronglyMeasurable H (μ.prod volume) :=
    ((hφ_meas1.mul hm.aestronglyMeasurable.comp_fst).pow 2)
  have hH_int : Integrable H (μ.prod volume) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨ae_of_all _ hslice_int, ?_⟩
    have hslice_meas : AEStronglyMeasurable (fun a : Ω => ∫ x : Vec, ‖H (a, x)‖ ∂volume) μ :=
      hH_meas.norm.integral_prod_right'
    refine (integrable_norm_sq_of_memLp hr).mono' hslice_meas (ae_of_all _ fun a => ?_)
    have heq : (fun x : Vec => ‖H (a, x)‖) = fun x : Vec => (φ x a * m a) ^ 2 :=
      funext fun x => Real.norm_of_nonneg (sq_nonneg _)
    rw [heq, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _), Real.norm_eq_abs, sq_abs]
    exact hslice_le a
  let H_swap : Vec × Ω → ℝ := fun z => (φ z.1 z.2 * m z.2) ^ 2
  have hH_swap_int : Integrable H_swap (volume.prod μ) := hH_int.swap
  have hRHS_int : Integrable (fun x : Vec => ∫ a, H_swap (x, a) ∂μ) volume :=
    hH_swap_int.integral_prod_left
  have hJ_sq_int : Integrable (fun x : Vec => ‖J x‖ ^ 2) volume := by
    refine hRHS_int.mono' (hJ_meas.norm.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hJ_mem : MemLp J 2 volume := (memLp_two_iff_integrable_sq_norm hJ_meas).mpr hJ_sq_int
  refine ⟨hJ_mem, ?_⟩
  have hint_le : l2Norm volume J ^ 2 ≤ l2Norm μ r ^ 2 := by
    rw [l2Norm_sq_eq_integral hJ_mem, l2Norm_sq_eq_integral hr]
    calc (∫ x : Vec, ‖J x‖ ^ 2 ∂volume)
        ≤ ∫ x : Vec, (∫ a, H_swap (x, a) ∂μ) ∂volume :=
          integral_mono hJ_sq_int hRHS_int hpt
      _ = ∫ a : Ω, (∫ x : Vec, H_swap (x, a) ∂volume) ∂μ :=
          integral_integral_swap hH_swap_int
      _ ≤ ∫ a : Ω, ‖r a‖ ^ 2 ∂μ := by
          refine integral_mono hH_int.integral_prod_left (integrable_norm_sq_of_memLp hr) fun a => ?_
          rw [Real.norm_eq_abs, sq_abs]
          exact hslice_le a
  exact (abs_le_of_sq_le_sq' hint_le (l2Norm_nonneg _ _)).2

lemma memLp_currentDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (s : State Ω) (τ : ℝ) (hq : MemLp (s.position τ) 2 μ) (hp : MemLp (s.momentum τ) 2 μ) :
    MemLp (currentDensity ε μ s τ) 2 volume := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_profile hε).exists_bound_of_continuous
    (contDiff_profile ε).continuous
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hprof_cont : Continuous (profile ε) := (contDiff_profile ε).continuous
  refine (memLp_and_l2Norm_integral_smul_le μ
    (φ := fun x a => profile ε (x - s.position τ a))
    (w := fun a => velocity (s.momentum τ a))
    (m := fun _ => (1 : ℝ))
    (r := fun _ => profileNorm ε)
    hC_nn
    (hprof_cont.comp_aestronglyMeasurable
      (measurable_snd.aestronglyMeasurable.sub hq.aestronglyMeasurable.comp_fst))
    (hprof_cont.comp_aestronglyMeasurable
      (measurable_fst.aestronglyMeasurable.sub hq.aestronglyMeasurable.comp_snd))
    (fun x => hprof_cont.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hq.aestronglyMeasurable))
    (continuous_velocity.comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (memLp_const (1 : ℝ)) (memLp_const (profileNorm ε))
    (fun x a => by simpa only [Real.norm_eq_abs] using hC (x - s.position τ a))
    (fun a => norm_velocity_le_one (s.momentum τ a))
    (fun a => by
      simpa only [mul_one, Real.norm_eq_abs, sq_abs] using
        integrable_norm_sq_of_memLp (memLp_profile_sub_right hε (s.position τ a)))
    (fun a => by
      have heq := l2Norm_sq_eq_integral (memLp_profile_sub_right hε (s.position τ a))
      rw [l2Norm_profile_sub_right hε] at heq
      simpa only [mul_one, Real.norm_eq_abs, sq_abs] using heq.symm.le)).1

lemma integrable_current_integrand {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {q p : Ω → Vec} (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ) (x : Vec) :
    Integrable (fun a => profile ε (x - q a) • velocity (p a)) μ := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_profile hε).exists_bound_of_continuous
    (contDiff_profile ε).continuous
  have hmeas : AEStronglyMeasurable (fun a => profile ε (x - q a) • velocity (p a)) μ :=
    (((contDiff_profile ε).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hq)).smul
      (continuous_velocity.comp_aestronglyMeasurable hp))
  refine (integrable_const C).mono' hmeas (ae_of_all _ fun a => ?_)
  rw [norm_smul]
  calc ‖profile ε (x - q a)‖ * ‖velocity (p a)‖
      ≤ C * 1 := mul_le_mul (hC (x - q a)) (norm_velocity_le_one (p a))
        (norm_nonneg _) (le_trans (norm_nonneg _) (hC 0))
    _ = C := mul_one C

lemma l2Norm_currentDensity_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (s₁ s₂ : State Ω) (τ : ℝ)
    (hq₁ : MemLp (s₁.position τ) 2 μ) (hq₂ : MemLp (s₂.position τ) 2 μ)
    (hp₁ : MemLp (s₁.momentum τ) 2 μ) (hp₂ : MemLp (s₂.momentum τ) 2 μ) :
    l2Norm volume (fun x => currentDensity ε μ s₁ τ x - currentDensity ε μ s₂ τ x) ≤
      slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) +
        profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_profile hε).exists_bound_of_continuous
    (contDiff_profile ε).continuous
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hprof_cont : Continuous (profile ε) := (contDiff_profile ε).continuous
  let JA : Vec → Vec := fun x =>
    ∫ a, (profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)) •
      velocity (s₁.momentum τ a) ∂μ
  let JB : Vec → Vec := fun x =>
    ∫ a, profile ε (x - s₂.position τ a) •
      (velocity (s₁.momentum τ a) - velocity (s₂.momentum τ a)) ∂μ
  have hJA : MemLp JA 2 volume ∧
      l2Norm volume JA ≤ slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) := by
    have hres := memLp_and_l2Norm_integral_smul_le μ
      (φ := fun x a => profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a))
      (w := fun a => velocity (s₁.momentum τ a))
      (m := fun _ => (1 : ℝ))
      (r := fun a => slopeNorm ε * ‖(s₁.position τ - s₂.position τ) a‖)
      (by positivity : 0 ≤ 2 * C)
      ((hprof_cont.comp_aestronglyMeasurable
          (measurable_snd.aestronglyMeasurable.sub hq₁.aestronglyMeasurable.comp_fst)).sub
        (hprof_cont.comp_aestronglyMeasurable
          (measurable_snd.aestronglyMeasurable.sub hq₂.aestronglyMeasurable.comp_fst)))
      ((hprof_cont.comp_aestronglyMeasurable
          (measurable_fst.aestronglyMeasurable.sub hq₁.aestronglyMeasurable.comp_snd)).sub
        (hprof_cont.comp_aestronglyMeasurable
          (measurable_fst.aestronglyMeasurable.sub hq₂.aestronglyMeasurable.comp_snd)))
      (fun x => (hprof_cont.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.sub hq₁.aestronglyMeasurable)).sub
        (hprof_cont.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.sub hq₂.aestronglyMeasurable)))
      (continuous_velocity.comp_aestronglyMeasurable hp₁.aestronglyMeasurable)
      (memLp_const (1 : ℝ))
      ((hq₁.sub hq₂).norm.const_mul (slopeNorm ε))
      (fun x a => by
        calc |profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)|
            ≤ |profile ε (x - s₁.position τ a)| + |profile ε (x - s₂.position τ a)| := abs_sub _ _
          _ ≤ C + C := add_le_add (by simpa only [Real.norm_eq_abs] using hC _)
              (by simpa only [Real.norm_eq_abs] using hC _)
          _ = 2 * C := by ring)
      (fun a => norm_velocity_le_one (s₁.momentum τ a))
      (fun a => by
        have hm := (memLp_profile_sub_right hε (s₁.position τ a)).sub
          (memLp_profile_sub_right hε (s₂.position τ a))
        simpa only [Pi.sub_apply, mul_one, Real.norm_eq_abs, sq_abs] using
          integrable_norm_sq_of_memLp hm)
      (fun a => by
        have hm := (memLp_profile_sub_right hε (s₁.position τ a)).sub
          (memLp_profile_sub_right hε (s₂.position τ a))
        have hle := l2Norm_profile_sub_le hε (s₁.position τ a) (s₂.position τ a)
        have hslope_nn : 0 ≤ slopeNorm ε := by unfold slopeNorm; exact l2Norm_nonneg _ _
        have hsq : l2Norm volume
            (fun x => profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)) ^ 2 ≤
            (slopeNorm ε * ‖s₁.position τ a - s₂.position τ a‖) ^ 2 := by
          nlinarith [hle,
            l2Norm_nonneg volume
              (fun x => profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)),
            mul_nonneg hslope_nn (norm_nonneg (s₁.position τ a - s₂.position τ a))]
        have hhm : l2Norm volume (fun x => profile ε (x - s₁.position τ a) -
            profile ε (x - s₂.position τ a)) ^ 2 =
            ∫ x : Vec, ‖profile ε (x - s₁.position τ a) -
              profile ε (x - s₂.position τ a)‖ ^ 2 ∂volume :=
          l2Norm_sq_eq_integral hm
        rw [hhm] at hsq
        simpa only [Pi.sub_apply, mul_one, Real.norm_eq_abs, sq_abs] using hsq)
    have hslope_nn : 0 ≤ slopeNorm ε := by unfold slopeNorm; exact l2Norm_nonneg _ _
    have hnorm_eq : l2Norm μ (fun a => slopeNorm ε * ‖(s₁.position τ - s₂.position τ) a‖) =
        slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) :=
      l2Norm_const_mul_norm hslope_nn (hq₁.sub hq₂)
    rw [hnorm_eq] at hres
    exact hres
  have hJB : MemLp JB 2 volume ∧
      l2Norm volume JB ≤ profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) := by
    have hres := memLp_and_l2Norm_integral_smul_le μ
      (φ := fun x a => profile ε (x - s₂.position τ a))
      (w := fun a => velocity (s₁.momentum τ a) - velocity (s₂.momentum τ a))
      (m := fun a => ‖(s₁.momentum τ - s₂.momentum τ) a‖)
      (r := fun a => profileNorm ε * ‖(s₁.momentum τ - s₂.momentum τ) a‖)
      hC_nn
      (hprof_cont.comp_aestronglyMeasurable
        (measurable_snd.aestronglyMeasurable.sub hq₂.aestronglyMeasurable.comp_fst))
      (hprof_cont.comp_aestronglyMeasurable
        (measurable_fst.aestronglyMeasurable.sub hq₂.aestronglyMeasurable.comp_snd))
      (fun x => hprof_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub hq₂.aestronglyMeasurable))
      ((continuous_velocity.comp_aestronglyMeasurable hp₁.aestronglyMeasurable).sub
        (continuous_velocity.comp_aestronglyMeasurable hp₂.aestronglyMeasurable))
      (hp₁.sub hp₂).norm
      ((hp₁.sub hp₂).norm.const_mul (profileNorm ε))
      (fun x a => by simpa only [Real.norm_eq_abs] using hC (x - s₂.position τ a))
      (fun a => norm_velocity_sub_le (s₁.momentum τ a) (s₂.momentum τ a))
      (fun a => by
        have hm := memLp_profile_sub_right hε (s₂.position τ a)
        have heq : (fun x : Vec => (profile ε (x - s₂.position τ a) *
            ‖(s₁.momentum τ - s₂.momentum τ) a‖) ^ 2) =
            fun x : Vec => ‖(s₁.momentum τ - s₂.momentum τ) a‖ ^ 2 *
              ‖profile ε (x - s₂.position τ a)‖ ^ 2 := by
          funext x; simp only [Real.norm_eq_abs, sq_abs]; ring
        rw [heq]
        exact (integrable_norm_sq_of_memLp hm).const_mul _)
      (fun a => by
        have hm := memLp_profile_sub_right hε (s₂.position τ a)
        have heq : (fun x : Vec => (profile ε (x - s₂.position τ a) *
            ‖(s₁.momentum τ - s₂.momentum τ) a‖) ^ 2) =
            fun x : Vec => ‖(s₁.momentum τ - s₂.momentum τ) a‖ ^ 2 *
              ‖profile ε (x - s₂.position τ a)‖ ^ 2 := by
          funext x; simp only [Real.norm_eq_abs, sq_abs]; ring
        rw [heq, integral_const_mul, ← l2Norm_sq_eq_integral hm,
          l2Norm_profile_sub_right hε (s₂.position τ a)]
        exact le_of_eq (by ring))
    have hprof_nn : 0 ≤ profileNorm ε := by unfold profileNorm; exact l2Norm_nonneg _ _
    have hnorm_eq : l2Norm μ (fun a => profileNorm ε * ‖(s₁.momentum τ - s₂.momentum τ) a‖) =
        profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) :=
      l2Norm_const_mul_norm hprof_nn (hp₁.sub hp₂)
    rw [hnorm_eq] at hres
    exact hres
  have hsplit : (fun x => currentDensity ε μ s₁ τ x - currentDensity ε μ s₂ τ x) = JA + JB := by
    funext x
    dsimp [currentDensity, JA, JB]
    have hi₁ := integrable_current_integrand μ hε hq₁.aestronglyMeasurable hp₁.aestronglyMeasurable x
    have hi₂ := integrable_current_integrand μ hε hq₂.aestronglyMeasurable hp₂.aestronglyMeasurable x
    have hiA : Integrable (fun a =>
        (profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)) •
          velocity (s₁.momentum τ a)) μ := by
      have h1 := integrable_current_integrand μ hε hq₂.aestronglyMeasurable hp₁.aestronglyMeasurable x
      have heq : (fun a =>
          (profile ε (x - s₁.position τ a) - profile ε (x - s₂.position τ a)) •
            velocity (s₁.momentum τ a)) =
          (fun a => profile ε (x - s₁.position τ a) • velocity (s₁.momentum τ a)) -
            fun a => profile ε (x - s₂.position τ a) • velocity (s₁.momentum τ a) := by
        funext a; simp [sub_smul]
      rw [heq]
      exact hi₁.sub h1
    have hiB : Integrable (fun a =>
        profile ε (x - s₂.position τ a) •
          (velocity (s₁.momentum τ a) - velocity (s₂.momentum τ a))) μ := by
      have h1 := integrable_current_integrand μ hε hq₂.aestronglyMeasurable hp₁.aestronglyMeasurable x
      have heq : (fun a =>
          profile ε (x - s₂.position τ a) •
            (velocity (s₁.momentum τ a) - velocity (s₂.momentum τ a))) =
          (fun a => profile ε (x - s₂.position τ a) • velocity (s₁.momentum τ a)) -
            fun a => profile ε (x - s₂.position τ a) • velocity (s₂.momentum τ a) := by
        funext a; simp [smul_sub]
      rw [heq]
      exact h1.sub hi₂
    rw [← integral_sub hi₁ hi₂, ← integral_add hiA hiB]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hAB : MemLp (JA + JB) 2 volume := hJA.1.add hJB.1
  rw [l2Norm_eq_norm_toLp hAB, hJA.1.toLp_add hJB.1]
  calc ‖hJA.1.toLp JA + hJB.1.toLp JB‖
      ≤ ‖hJA.1.toLp JA‖ + ‖hJB.1.toLp JB‖ := norm_add_le _ _
    _ = l2Norm volume JA + l2Norm volume JB := by
        rw [← l2Norm_eq_norm_toLp hJA.1, ← l2Norm_eq_norm_toLp hJB.1]
    _ ≤ slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) +
          profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) :=
        add_le_add hJA.2 hJB.2

lemma curl_sub {G₁ G₂ : Vec → Vec}
    (h₁ : ContDiff ℝ 1 G₁) (h₂ : ContDiff ℝ 1 G₂) (x : Vec) :
    curl (fun y => G₁ y - G₂ y) x = curl G₁ x - curl G₂ x := by
  have hpart : ∀ i : Fin 3,
      spatialPartial (fun y => G₁ y - G₂ y) i x = spatialPartial G₁ i x - spatialPartial G₂ i x := by
    intro i
    have hd₁ := (h₁.differentiable one_ne_zero_withTop x).hasFDerivAt
    have hd₂ := (h₂.differentiable one_ne_zero_withTop x).hasFDerivAt
    have hd : HasFDerivAt (fun y => G₁ y - G₂ y) _ x := hd₁.sub hd₂
    unfold spatialPartial
    rw [hd.fderiv, sub_apply]
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curl, hpart, PiLp.sub_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    ring

lemma hasDerivWithinAt_sqrt_norm_sq_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℝ → H} {u' : H} {s : Set ℝ} {τ δ : ℝ}
    (hδ : 0 < δ) (hu : HasDerivWithinAt u u' s τ) :
    HasDerivWithinAt (fun t => Real.sqrt (‖u t‖ ^ 2 + δ ^ 2))
      ((@inner ℝ H _ (u τ) u') / Real.sqrt (‖u τ‖ ^ 2 + δ ^ 2)) s τ := by
  have hsq : HasDerivWithinAt (fun t => ‖u t‖ ^ 2) (2 * @inner ℝ H _ (u τ) u') s τ := by
    have hi := hu.inner ℝ hu
    have heq : (fun t => @inner ℝ H _ (u t) (u t)) = fun t => ‖u t‖ ^ 2 :=
      funext fun t => real_inner_self_eq_norm_sq (u t)
    rw [heq, real_inner_comm (u τ) u', ← two_mul] at hi
    exact hi
  have hadd := hsq.add_const (δ ^ 2)
  have hne : ‖u τ‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  convert hadd.sqrt hne using 1
  have hpos : 0 < Real.sqrt (‖u τ‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

lemma hasDerivWithinAt_sqrt_two_norm_sq_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : ℝ → H} {u' v' : H} {s : Set ℝ} {τ δ : ℝ}
    (hδ : 0 < δ) (hu : HasDerivWithinAt u u' s τ) (hv : HasDerivWithinAt v v' s τ) :
    HasDerivWithinAt (fun t => Real.sqrt (‖u t‖ ^ 2 + ‖v t‖ ^ 2 + δ ^ 2))
      ((@inner ℝ H _ (u τ) u' + @inner ℝ H _ (v τ) v') /
        Real.sqrt (‖u τ‖ ^ 2 + ‖v τ‖ ^ 2 + δ ^ 2)) s τ := by
  have hsq_u : HasDerivWithinAt (fun t => ‖u t‖ ^ 2) (2 * @inner ℝ H _ (u τ) u') s τ := by
    have hi := hu.inner ℝ hu
    have heq : (fun t => @inner ℝ H _ (u t) (u t)) = fun t => ‖u t‖ ^ 2 :=
      funext fun t => real_inner_self_eq_norm_sq (u t)
    rw [heq, real_inner_comm (u τ) u', ← two_mul] at hi
    exact hi
  have hsq_v : HasDerivWithinAt (fun t => ‖v t‖ ^ 2) (2 * @inner ℝ H _ (v τ) v') s τ := by
    have hi := hv.inner ℝ hv
    have heq : (fun t => @inner ℝ H _ (v t) (v t)) = fun t => ‖v t‖ ^ 2 :=
      funext fun t => real_inner_self_eq_norm_sq (v t)
    rw [heq, real_inner_comm (v τ) v', ← two_mul] at hi
    exact hi
  have hadd : HasDerivWithinAt (fun t => ‖u t‖ ^ 2 + ‖v t‖ ^ 2 + δ ^ 2)
      (2 * @inner ℝ H _ (u τ) u' + 2 * @inner ℝ H _ (v τ) v') s τ :=
    (hsq_u.add hsq_v).add_const (δ ^ 2)
  have hne : ‖u τ‖ ^ 2 + ‖v τ‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  convert hadd.sqrt hne using 1
  have hpos : 0 < Real.sqrt (‖u τ‖ ^ 2 + ‖v τ‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

lemma maxwell_inner_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε T τ : ℝ}
    (hε : 0 < ε) (s₁ s₂ : State Ω)
    (hs₁ : IsSolution ε T μ s₁) (hs₂ : IsSolution ε T μ s₂) (hτ : τ ∈ Icc 0 T)
    (hAmp₁ : MemLp (fun x => curl (s₁.magnetic τ) x - currentDensity ε μ s₁ τ x) 2 volume)
    (hAmp₂ : MemLp (fun x => curl (s₂.magnetic τ) x - currentDensity ε μ s₂ τ x) 2 volume)
    (hFar₁ : MemLp (fun x => -curl (s₁.electric τ) x) 2 volume)
    (hFar₂ : MemLp (fun x => -curl (s₂.electric τ) x) 2 volume) :
    @inner ℝ (Lp Vec 2 volume) _
        ((hs₁.electricL2 τ).toLp (s₁.electric τ) - (hs₂.electricL2 τ).toLp (s₂.electric τ))
        (hAmp₁.toLp _ - hAmp₂.toLp _) +
      @inner ℝ (Lp Vec 2 volume) _
        ((hs₁.magneticL2 τ).toLp (s₁.magnetic τ) - (hs₂.magneticL2 τ).toLp (s₂.magnetic τ))
        (hFar₁.toLp _ - hFar₂.toLp _) ≤
      ‖(hs₁.electricL2 τ).toLp (s₁.electric τ) - (hs₂.electricL2 τ).toLp (s₂.electric τ)‖ *
        (slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) +
          profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a)) := by
  let dE : Vec → Vec := fun x => s₁.electric τ x - s₂.electric τ x
  let dB : Vec → Vec := fun x => s₁.magnetic τ x - s₂.magnetic τ x
  have hdE : MemLp dE 2 volume := (hs₁.electricL2 τ).sub (hs₂.electricL2 τ)
  have hdB : MemLp dB 2 volume := (hs₁.magneticL2 τ).sub (hs₂.magneticL2 τ)
  have hdEC1 : ContDiff ℝ 1 dE :=
    (hs₁.spatialRegularity τ hτ).1.sub (hs₂.spatialRegularity τ hτ).1
  have hdBC1 : ContDiff ℝ 1 dB :=
    (hs₁.spatialRegularity τ hτ).2.sub (hs₂.spatialRegularity τ hτ).2
  have hJ₁ : MemLp (currentDensity ε μ s₁ τ) 2 volume :=
    memLp_currentDensity μ hε s₁ τ (hs₁.positionL2 τ) (hs₁.momentumL2 τ)
  have hJ₂ : MemLp (currentDensity ε μ s₂ τ) 2 volume :=
    memLp_currentDensity μ hε s₂ τ (hs₂.positionL2 τ) (hs₂.momentumL2 τ)
  let dJ : Vec → Vec := fun x => currentDensity ε μ s₁ τ x - currentDensity ε μ s₂ τ x
  have hdJ : MemLp dJ 2 volume := hJ₁.sub hJ₂
  have hcurldE_eq : curl dE = fun x => (-curl (s₂.electric τ) x) - (-curl (s₁.electric τ) x) := by
    funext x
    dsimp [dE]
    rw [curl_sub (hs₁.spatialRegularity τ hτ).1 (hs₂.spatialRegularity τ hτ).1 x]
    abel
  have hcurldE : MemLp (curl dE) 2 volume := by
    rw [hcurldE_eq]
    exact hFar₂.sub hFar₁
  have hcurlB₁_eq : curl (s₁.magnetic τ) =
      (fun x => curl (s₁.magnetic τ) x - currentDensity ε μ s₁ τ x) + currentDensity ε μ s₁ τ := by
    funext x; simp [Pi.add_apply]
  have hcurlB₂_eq : curl (s₂.magnetic τ) =
      (fun x => curl (s₂.magnetic τ) x - currentDensity ε μ s₂ τ x) + currentDensity ε μ s₂ τ := by
    funext x; simp [Pi.add_apply]
  have hcurlB₁ : MemLp (curl (s₁.magnetic τ)) 2 volume := by
    rw [hcurlB₁_eq]; exact hAmp₁.add hJ₁
  have hcurlB₂ : MemLp (curl (s₂.magnetic τ)) 2 volume := by
    rw [hcurlB₂_eq]; exact hAmp₂.add hJ₂
  have hcurldB_eq : curl dB = fun x => curl (s₁.magnetic τ) x - curl (s₂.magnetic τ) x := by
    funext x
    exact curl_sub (hs₁.spatialRegularity τ hτ).2 (hs₂.spatialRegularity τ hτ).2 x
  have hcurldB : MemLp (curl dB) 2 volume := by
    rw [hcurldB_eq]; exact hcurlB₁.sub hcurlB₂
  have hE_toLp : (hs₁.electricL2 τ).toLp (s₁.electric τ) -
      (hs₂.electricL2 τ).toLp (s₂.electric τ) = hdE.toLp dE :=
    ((hs₁.electricL2 τ).toLp_sub (hs₂.electricL2 τ)).symm
  have hB_toLp : (hs₁.magneticL2 τ).toLp (s₁.magnetic τ) -
      (hs₂.magneticL2 τ).toLp (s₂.magnetic τ) = hdB.toLp dB :=
    ((hs₁.magneticL2 τ).toLp_sub (hs₂.magneticL2 τ)).symm
  have hAmp_toLp : hAmp₁.toLp _ - hAmp₂.toLp _ = hcurldB.toLp (curl dB) - hdJ.toLp dJ := by
    have h1 : hAmp₁.toLp _ - hAmp₂.toLp _ = (hAmp₁.sub hAmp₂).toLp _ :=
      (hAmp₁.toLp_sub hAmp₂).symm
    have h2 : hcurldB.toLp (curl dB) - hdJ.toLp dJ = (hcurldB.sub hdJ).toLp _ :=
      (hcurldB.toLp_sub hdJ).symm
    rw [h1, h2]
    refine MemLp.toLp_congr (hAmp₁.sub hAmp₂) (hcurldB.sub hdJ) (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, hcurldB_eq, dJ]
    abel
  have hFar_toLp : hFar₁.toLp _ - hFar₂.toLp _ = -(hcurldE.toLp (curl dE)) := by
    have h1 : hFar₁.toLp _ - hFar₂.toLp _ = (hFar₁.sub hFar₂).toLp _ :=
      (hFar₁.toLp_sub hFar₂).symm
    have h2 : -(hcurldE.toLp (curl dE)) = hcurldE.neg.toLp (-curl dE) :=
      (hcurldE.toLp_neg).symm
    rw [h1, h2]
    refine MemLp.toLp_congr (hFar₁.sub hFar₂) hcurldE.neg (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.neg_apply, hcurldE_eq]
    abel
  rw [hE_toLp, hB_toLp, hAmp_toLp, hFar_toLp, inner_sub_right, inner_neg_right]
  have hcurl_cancel : @inner ℝ (Lp Vec 2 volume) _ (hdE.toLp dE) (hcurldB.toLp (curl dB)) =
      @inner ℝ (Lp Vec 2 volume) _ (hdB.toLp dB) (hcurldE.toLp (curl dE)) := by
    rw [L2.inner_def, L2.inner_def]
    have hL : (∫ x, @inner ℝ Vec _ (hdE.toLp dE x) (hcurldB.toLp (curl dB) x) ∂volume) =
        ∫ x, @inner ℝ Vec _ (dE x) (curl dB x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hdE.coeFn_toLp, hcurldB.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    have hR : (∫ x, @inner ℝ Vec _ (hdB.toLp dB x) (hcurldE.toLp (curl dE) x) ∂volume) =
        ∫ x, @inner ℝ Vec _ (curl dE x) (dB x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hdB.coeFn_toLp, hcurldE.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, real_inner_comm]
    rw [hL, hR]
    exact inner_curl_eq hdEC1 hdBC1 hdE hdB hcurldE hcurldB
  have hcancel_eq : @inner ℝ (Lp Vec 2 volume) _ (hdE.toLp dE) (hcurldB.toLp (curl dB)) -
      @inner ℝ (Lp Vec 2 volume) _ (hdE.toLp dE) (hdJ.toLp dJ) +
      -@inner ℝ (Lp Vec 2 volume) _ (hdB.toLp dB) (hcurldE.toLp (curl dE)) =
      @inner ℝ (Lp Vec 2 volume) _ (hdE.toLp dE) (-(hdJ.toLp dJ)) := by
    rw [inner_neg_right, hcurl_cancel]
    ring
  rw [hcancel_eq]
  calc @inner ℝ (Lp Vec 2 volume) _ (hdE.toLp dE) (-(hdJ.toLp dJ))
      ≤ ‖hdE.toLp dE‖ * ‖-(hdJ.toLp dJ)‖ := real_inner_le_norm _ _
    _ = ‖hdE.toLp dE‖ * l2Norm volume dJ := by
        rw [norm_neg, ← l2Norm_eq_norm_toLp hdJ]
    _ ≤ ‖hdE.toLp dE‖ *
          (slopeNorm ε * l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) +
            profileNorm ε * l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a)) :=
        mul_le_mul_of_nonneg_left
          (l2Norm_currentDensity_sub_le μ hε s₁ s₂ τ
            (hs₁.positionL2 τ) (hs₂.positionL2 τ) (hs₁.momentumL2 τ) (hs₂.momentumL2 τ))
          (norm_nonneg _)

end PC000761Proof

open PC000761 PC000761Proof

/-- Finite-time stability for two coupled families of characteristics and fields. -/
theorem regularized_maxwell_characteristic_field_stability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε T M : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hM : 0 ≤ M)
    (s₁ s₂ : State Ω) (hs₁ : IsSolution ε T μ s₁) (hs₂ : IsSolution ε T μ s₂)
    (hReference : ∀ t ∈ Icc 0 T, fieldNorm (s₂.electric t) (s₂.magnetic t) ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateDistance ε M μ s₁ s₂ t ≤
      Real.exp (growthRate ε M * t) * stateDistance ε M μ s₁ s₂ 0 := by
  have _hT_nn : 0 ≤ T := hT.le
  let w : ℝ := positionWeight ε M
  let Γ : ℝ := growthRate ε M
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = (1 + Real.sqrt 2 * M) * slopeNorm ε := by
    dsimp [w, positionWeight]
    exact Real.sq_sqrt (mul_nonneg (by positivity) (l2Norm_nonneg _ _))
  have hw_le_Γ : w ≤ Γ := by
    dsimp [Γ, growthRate]
    refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ profileNorm ε * (1 + M) := mul_nonneg (l2Norm_nonneg _ _) (by linarith)
    linarith [show w = positionWeight ε M from rfl]
  have hp_le_Γ : w + profileNorm ε * (1 + M) ≤ Γ := le_max_left _ _
  have hf_le_Γ : Real.sqrt 2 * profileNorm ε ≤ Γ := le_max_right _ _
  have hΓ_nn : 0 ≤ Γ := le_trans hw_nn hw_le_Γ
  let ΔQ : ℝ → Lp Vec 2 μ := fun τ =>
    (hs₁.positionL2 τ).toLp (s₁.position τ) - (hs₂.positionL2 τ).toLp (s₂.position τ)
  let ΔP : ℝ → Lp Vec 2 μ := fun τ =>
    (hs₁.momentumL2 τ).toLp (s₁.momentum τ) - (hs₂.momentumL2 τ).toLp (s₂.momentum τ)
  let ΔE : ℝ → Lp Vec 2 volume := fun τ =>
    (hs₁.electricL2 τ).toLp (s₁.electric τ) - (hs₂.electricL2 τ).toLp (s₂.electric τ)
  let ΔB : ℝ → Lp Vec 2 volume := fun τ =>
    (hs₁.magneticL2 τ).toLp (s₁.magnetic τ) - (hs₂.magneticL2 τ).toLp (s₂.magnetic τ)
  have hQ_norm : ∀ τ : ℝ, l2Norm μ (fun a => s₁.position τ a - s₂.position τ a) = ‖ΔQ τ‖ := by
    intro τ
    have hm := (hs₁.positionL2 τ).sub (hs₂.positionL2 τ)
    change l2Norm μ (s₁.position τ - s₂.position τ) = ‖ΔQ τ‖
    rw [l2Norm_eq_norm_toLp hm, (hs₁.positionL2 τ).toLp_sub (hs₂.positionL2 τ)]
  have hP_norm : ∀ τ : ℝ, l2Norm μ (fun a => s₁.momentum τ a - s₂.momentum τ a) = ‖ΔP τ‖ := by
    intro τ
    have hm := (hs₁.momentumL2 τ).sub (hs₂.momentumL2 τ)
    change l2Norm μ (s₁.momentum τ - s₂.momentum τ) = ‖ΔP τ‖
    rw [l2Norm_eq_norm_toLp hm, (hs₁.momentumL2 τ).toLp_sub (hs₂.momentumL2 τ)]
  have hE_norm : ∀ τ : ℝ, l2Norm volume (fun x => s₁.electric τ x - s₂.electric τ x) = ‖ΔE τ‖ := by
    intro τ
    have hm := (hs₁.electricL2 τ).sub (hs₂.electricL2 τ)
    change l2Norm volume (s₁.electric τ - s₂.electric τ) = ‖ΔE τ‖
    rw [l2Norm_eq_norm_toLp hm, (hs₁.electricL2 τ).toLp_sub (hs₂.electricL2 τ)]
  have hB_norm : ∀ τ : ℝ, l2Norm volume (fun x => s₁.magnetic τ x - s₂.magnetic τ x) = ‖ΔB τ‖ := by
    intro τ
    have hm := (hs₁.magneticL2 τ).sub (hs₂.magneticL2 τ)
    change l2Norm volume (s₁.magnetic τ - s₂.magnetic τ) = ‖ΔB τ‖
    rw [l2Norm_eq_norm_toLp hm, (hs₁.magneticL2 τ).toLp_sub (hs₂.magneticL2 τ)]
  have hstate_eq : ∀ τ : ℝ,
      stateDistance ε M μ s₁ s₂ τ =
        w * ‖ΔQ τ‖ + ‖ΔP τ‖ + Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) := by
    intro τ
    unfold stateDistance fieldNorm
    rw [hQ_norm, hP_norm, hE_norm, hB_norm]
  -- Prove for every `δ > 0` via the smoothed distance `D_δ`
  have h_delta : ∀ δ : ℝ, 0 < δ →
      stateDistance ε M μ s₁ s₂ t ≤
        Real.exp (Γ * t) * stateDistance ε M μ s₁ s₂ 0 + Real.exp (Γ * t) * (w + 2) * δ := by
    intro δ hδ
    let Dδ : ℝ → ℝ := fun τ =>
      w * Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) +
        Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) +
        Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2)
    have hstep : ∀ τ ∈ Icc 0 T, ∃ d' : ℝ,
        HasDerivWithinAt Dδ d' (Icc 0 T) τ ∧ d' ≤ Γ * Dδ τ := by
      intro τ hτ
      obtain ⟨hV₁, hdQ₁⟩ := hs₁.positionEquation τ hτ
      obtain ⟨hV₂, hdQ₂⟩ := hs₂.positionEquation τ hτ
      obtain ⟨hF₁, hdP₁⟩ := hs₁.momentumEquation τ hτ
      obtain ⟨hF₂, hdP₂⟩ := hs₂.momentumEquation τ hτ
      obtain ⟨hAmp₁, hdE₁⟩ := hs₁.ampere τ hτ
      obtain ⟨hAmp₂, hdE₂⟩ := hs₂.ampere τ hτ
      obtain ⟨hFar₁, hdB₁⟩ := hs₁.faraday τ hτ
      obtain ⟨hFar₂, hdB₂⟩ := hs₂.faraday τ hτ
      have hdQ : HasDerivWithinAt ΔQ (hV₁.toLp _ - hV₂.toLp _) (Icc 0 T) τ := hdQ₁.sub hdQ₂
      have hdP : HasDerivWithinAt ΔP (hF₁.toLp _ - hF₂.toLp _) (Icc 0 T) τ := hdP₁.sub hdP₂
      have hdE_d : HasDerivWithinAt ΔE (hAmp₁.toLp _ - hAmp₂.toLp _) (Icc 0 T) τ := hdE₁.sub hdE₂
      have hdB_d : HasDerivWithinAt ΔB (hFar₁.toLp _ - hFar₂.toLp _) (Icc 0 T) τ := hdB₁.sub hdB₂
      have hterm1 := (hasDerivWithinAt_sqrt_norm_sq_add hδ hdQ).const_mul w
      have hterm2 := hasDerivWithinAt_sqrt_norm_sq_add hδ hdP
      have hterm3 := hasDerivWithinAt_sqrt_two_norm_sq_add hδ hdE_d hdB_d
      refine ⟨_, (hterm1.add hterm2).add hterm3, ?_⟩
      -- Bound term 1: `w * (⟨ΔQ, ΔV⟩ / √(‖ΔQ‖² + δ²)) ≤ w * ‖ΔP τ‖`
      have hV_le : ‖hV₁.toLp _ - hV₂.toLp _‖ ≤ ‖ΔP τ‖ := by
        have hmV := hV₁.sub hV₂
        rw [← hV₁.toLp_sub hV₂, ← l2Norm_eq_norm_toLp hmV, ← hP_norm τ]
        have hmP := (hs₁.momentumL2 τ).sub (hs₂.momentumL2 τ)
        have hsq : l2Norm μ ((fun a => velocity (s₁.momentum τ a)) -
            (fun a => velocity (s₂.momentum τ a))) ^ 2 ≤
            l2Norm μ (s₁.momentum τ - s₂.momentum τ) ^ 2 := by
          rw [l2Norm_sq_eq_integral hmV, l2Norm_sq_eq_integral hmP]
          refine integral_mono (integrable_norm_sq_of_memLp hmV) (integrable_norm_sq_of_memLp hmP)
            fun a => sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
              exact norm_velocity_sub_le _ _)
        exact (abs_le_of_sq_le_sq' hsq (l2Norm_nonneg _ _)).2
      have h1_le : w * (@inner ℝ (Lp Vec 2 μ) _ (ΔQ τ) (hV₁.toLp _ - hV₂.toLp _) /
          Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2)) ≤ w * ‖ΔP τ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hden_pos : 0 < Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ hden_pos]
        have hQ_le : ‖ΔQ τ‖ ≤ Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := by
          calc ‖ΔQ τ‖ = Real.sqrt (‖ΔQ τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        calc @inner ℝ (Lp Vec 2 μ) _ (ΔQ τ) (hV₁.toLp _ - hV₂.toLp _)
            ≤ ‖ΔQ τ‖ * ‖hV₁.toLp _ - hV₂.toLp _‖ := real_inner_le_norm _ _
          _ ≤ Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) * ‖ΔP τ‖ :=
              mul_le_mul hQ_le hV_le (norm_nonneg _) hden_pos.le
          _ = ‖ΔP τ‖ * Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := mul_comm _ _
      -- Bound term 2: `⟨ΔP, ΔF⟩ / √(‖ΔP‖² + δ²) ≤ ...`
      have h2_le : @inner ℝ (Lp Vec 2 μ) _ (ΔP τ) (hF₁.toLp _ - hF₂.toLp _) /
          Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) ≤
          Real.sqrt 2 * profileNorm ε * Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) +
            Real.sqrt 2 * M * slopeNorm ε * ‖ΔQ τ‖ +
            profileNorm ε * M * ‖ΔP τ‖ := by
        have hden_pos : 0 < Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hP_le : ‖ΔP τ‖ ≤ Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := by
          calc ‖ΔP τ‖ = Real.sqrt (‖ΔP τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hF_le : ‖hF₁.toLp _ - hF₂.toLp _‖ ≤
            Real.sqrt 2 * profileNorm ε * Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) +
              Real.sqrt 2 * M * slopeNorm ε * ‖ΔQ τ‖ +
              profileNorm ε * M * ‖ΔP τ‖ := by
          have hmF := hF₁.sub hF₂
          rw [← hF₁.toLp_sub hF₂, ← l2Norm_eq_norm_toLp hmF]
          have hfb := l2Norm_force_sub_le μ hε hM s₁ s₂
            (hs₁.positionL2 τ) (hs₂.positionL2 τ) (hs₁.momentumL2 τ) (hs₂.momentumL2 τ)
            (hs₁.electricL2 τ) (hs₂.electricL2 τ) (hs₁.magneticL2 τ) (hs₂.magneticL2 τ)
            hF₁ hF₂ (hReference τ hτ)
          unfold fieldNorm at hfb
          rw [hQ_norm τ, hP_norm τ, hE_norm τ, hB_norm τ] at hfb
          exact hfb
        have hdiv : @inner ℝ (Lp Vec 2 μ) _ (ΔP τ) (hF₁.toLp _ - hF₂.toLp _) /
            Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) ≤ ‖hF₁.toLp _ - hF₂.toLp _‖ := by
          rw [div_le_iff₀ hden_pos]
          calc @inner ℝ (Lp Vec 2 μ) _ (ΔP τ) (hF₁.toLp _ - hF₂.toLp _)
              ≤ ‖ΔP τ‖ * ‖hF₁.toLp _ - hF₂.toLp _‖ := real_inner_le_norm _ _
            _ ≤ Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) * ‖hF₁.toLp _ - hF₂.toLp _‖ :=
                mul_le_mul_of_nonneg_right hP_le (norm_nonneg _)
            _ = ‖hF₁.toLp _ - hF₂.toLp _‖ * Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := mul_comm _ _
        exact le_trans hdiv hF_le
      -- Bound term 3: Maxwell curl cancellation + current density difference
      have h3_le : (@inner ℝ (Lp Vec 2 volume) _ (ΔE τ) (hAmp₁.toLp _ - hAmp₂.toLp _) +
            @inner ℝ (Lp Vec 2 volume) _ (ΔB τ) (hFar₁.toLp _ - hFar₂.toLp _)) /
          Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) ≤
          slopeNorm ε * ‖ΔQ τ‖ + profileNorm ε * ‖ΔP τ‖ := by
        have hden_pos : 0 < Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        have hE_le : ‖ΔE τ‖ ≤ Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) := by
          calc ‖ΔE τ‖ = Real.sqrt (‖ΔE τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ΔB τ‖, sq_nonneg δ])
        have hmaxw := maxwell_inner_le μ hε s₁ s₂ hs₁ hs₂ hτ hAmp₁ hAmp₂ hFar₁ hFar₂
        rw [hQ_norm τ, hP_norm τ] at hmaxw
        rw [div_le_iff₀ hden_pos]
        have hRHS_nn : 0 ≤ slopeNorm ε * ‖ΔQ τ‖ + profileNorm ε * ‖ΔP τ‖ :=
          add_nonneg (mul_nonneg (l2Norm_nonneg _ _) (norm_nonneg _))
            (mul_nonneg (l2Norm_nonneg _ _) (norm_nonneg _))
        calc @inner ℝ (Lp Vec 2 volume) _ (ΔE τ) (hAmp₁.toLp _ - hAmp₂.toLp _) +
              @inner ℝ (Lp Vec 2 volume) _ (ΔB τ) (hFar₁.toLp _ - hFar₂.toLp _)
            ≤ ‖ΔE τ‖ * (slopeNorm ε * ‖ΔQ τ‖ + profileNorm ε * ‖ΔP τ‖) := hmaxw
          _ ≤ Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) *
                (slopeNorm ε * ‖ΔQ τ‖ + profileNorm ε * ‖ΔP τ‖) :=
              mul_le_mul_of_nonneg_right hE_le hRHS_nn
          _ = (slopeNorm ε * ‖ΔQ τ‖ + profileNorm ε * ‖ΔP τ‖) *
                Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) := mul_comm _ _
      -- Combine the three bounds using `w ^ 2 = (1 + √2 M) * slopeNorm ε`
      have hQ_coeff : (1 + Real.sqrt 2 * M) * slopeNorm ε * ‖ΔQ τ‖ ≤ Γ * (w * ‖ΔQ τ‖) := by
        rw [← hw_sq]
        have : w ^ 2 * ‖ΔQ τ‖ = w * (w * ‖ΔQ τ‖) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hw_le_Γ (mul_nonneg hw_nn (norm_nonneg _))
      have hP_coeff : (w + profileNorm ε * (1 + M)) * ‖ΔP τ‖ ≤ Γ * ‖ΔP τ‖ :=
        mul_le_mul_of_nonneg_right hp_le_Γ (norm_nonneg _)
      have hF_coeff : Real.sqrt 2 * profileNorm ε * Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) ≤
          Γ * Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hf_le_Γ (Real.sqrt_nonneg _)
      have hQ_δ : ‖ΔQ τ‖ ≤ Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := by
        calc ‖ΔQ τ‖ = Real.sqrt (‖ΔQ τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hP_δ : ‖ΔP τ‖ ≤ Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := by
        calc ‖ΔP τ‖ = Real.sqrt (‖ΔP τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hF_δ : Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) ≤
          Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hD_le_Dδ : w * ‖ΔQ τ‖ + ‖ΔP τ‖ + Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2) ≤ Dδ τ := by
        dsimp [Dδ]
        linarith [mul_le_mul_of_nonneg_left hQ_δ hw_nn]
      have hsum_le :
          w * (@inner ℝ (Lp Vec 2 μ) _ (ΔQ τ) (hV₁.toLp _ - hV₂.toLp _) /
              Real.sqrt (‖ΔQ τ‖ ^ 2 + δ ^ 2)) +
            @inner ℝ (Lp Vec 2 μ) _ (ΔP τ) (hF₁.toLp _ - hF₂.toLp _) /
              Real.sqrt (‖ΔP τ‖ ^ 2 + δ ^ 2) +
            (@inner ℝ (Lp Vec 2 volume) _ (ΔE τ) (hAmp₁.toLp _ - hAmp₂.toLp _) +
              @inner ℝ (Lp Vec 2 volume) _ (ΔB τ) (hFar₁.toLp _ - hFar₂.toLp _)) /
              Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2 + δ ^ 2) ≤
            Γ * (w * ‖ΔQ τ‖ + ‖ΔP τ‖ + Real.sqrt (‖ΔE τ‖ ^ 2 + ‖ΔB τ‖ ^ 2)) := by
        linarith
      exact le_trans hsum_le (mul_le_mul_of_nonneg_left hD_le_Dδ hΓ_nn)
    choose D' hD'_mem using fun τ : {s // s ∈ Icc 0 T} => hstep τ.1 τ.2
    let D'_fn : ℝ → ℝ := fun τ =>
      if h : τ ∈ Icc 0 T then D' ⟨τ, h⟩ else 0
    have hD'_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Dδ (D'_fn τ) (Icc 0 T) τ := by
      intro τ hτ
      simp only [D'_fn, hτ, ↓reduceDIte]
      exact (hD'_mem ⟨τ, hτ⟩).1
    have hD'_le : ∀ τ ∈ Icc 0 T, D'_fn τ ≤ Γ * Dδ τ := by
      intro τ hτ
      simp only [D'_fn, hτ, ↓reduceDIte]
      exact (hD'_mem ⟨τ, hτ⟩).2
    have hgron := gronwall_of_hasDerivWithinAt ht hD'_deriv hD'_le
    have hsqrt_add : ∀ a : ℝ, 0 ≤ a → Real.sqrt (a ^ 2 + δ ^ 2) ≤ a + δ := by
      intro a ha
      have hsq : (Real.sqrt (a ^ 2 + δ ^ 2)) ^ 2 ≤ (a + δ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have h_low : stateDistance ε M μ s₁ s₂ t ≤ Dδ t := by
      rw [hstate_eq t]
      dsimp [Dδ]
      have h1 : ‖ΔQ t‖ ≤ Real.sqrt (‖ΔQ t‖ ^ 2 + δ ^ 2) := by
        calc ‖ΔQ t‖ = Real.sqrt (‖ΔQ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖ΔQ t‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have h2 : ‖ΔP t‖ ≤ Real.sqrt (‖ΔP t‖ ^ 2 + δ ^ 2) := by
        calc ‖ΔP t‖ = Real.sqrt (‖ΔP t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖ΔP t‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have h3 : Real.sqrt (‖ΔE t‖ ^ 2 + ‖ΔB t‖ ^ 2) ≤
          Real.sqrt (‖ΔE t‖ ^ 2 + ‖ΔB t‖ ^ 2 + δ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      linarith [mul_le_mul_of_nonneg_left h1 hw_nn]
    have h_high : Dδ 0 ≤ stateDistance ε M μ s₁ s₂ 0 + (w + 2) * δ := by
      rw [hstate_eq 0]
      dsimp [Dδ]
      have h1 := hsqrt_add ‖ΔQ 0‖ (norm_nonneg _)
      have h2 := hsqrt_add ‖ΔP 0‖ (norm_nonneg _)
      have h3 : Real.sqrt (‖ΔE 0‖ ^ 2 + ‖ΔB 0‖ ^ 2 + δ ^ 2) ≤
          Real.sqrt (‖ΔE 0‖ ^ 2 + ‖ΔB 0‖ ^ 2) + δ := by
        calc Real.sqrt ((‖ΔE 0‖ ^ 2 + ‖ΔB 0‖ ^ 2) + δ ^ 2)
            = Real.sqrt ((Real.sqrt (‖ΔE 0‖ ^ 2 + ‖ΔB 0‖ ^ 2)) ^ 2 + δ ^ 2) := by
              rw [Real.sq_sqrt (by positivity)]
          _ ≤ Real.sqrt (‖ΔE 0‖ ^ 2 + ‖ΔB 0‖ ^ 2) + δ :=
              hsqrt_add _ (Real.sqrt_nonneg _)
      linarith [mul_le_mul_of_nonneg_left h1 hw_nn]
    calc stateDistance ε M μ s₁ s₂ t
        ≤ Dδ t := h_low
      _ ≤ Real.exp (Γ * t) * Dδ 0 := hgron
      _ ≤ Real.exp (Γ * t) * (stateDistance ε M μ s₁ s₂ 0 + (w + 2) * δ) :=
          mul_le_mul_of_nonneg_left h_high (Real.exp_pos _).le
      _ = Real.exp (Γ * t) * stateDistance ε M μ s₁ s₂ 0 + Real.exp (Γ * t) * (w + 2) * δ := by
          ring
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hK_pos : 0 < Real.exp (Γ * t) * (w + 2) :=
    mul_pos (Real.exp_pos _) (by linarith)
  let δ : ℝ := ε' / (Real.exp (Γ * t) * (w + 2))
  have hδ_pos : 0 < δ := div_pos hε' hK_pos
  have hbound := h_delta δ hδ_pos
  have hcancel : Real.exp (Γ * t) * (w + 2) * δ = ε' := by
    dsimp [δ]
    field_simp [hK_pos.ne']
  rw [hcancel] at hbound
  exact hbound
