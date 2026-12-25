import Mathlib

open MeasureTheory Set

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

open PC000761

/-- Finite-time stability for two coupled families of characteristics and fields. -/
theorem regularized_maxwell_characteristic_field_stability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε T M : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hM : 0 ≤ M)
    (s₁ s₂ : State Ω) (hs₁ : IsSolution ε T μ s₁) (hs₂ : IsSolution ε T μ s₂)
    (hReference : ∀ t ∈ Icc 0 T, fieldNorm (s₂.electric t) (s₂.magnetic t) ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateDistance ε M μ s₁ s₂ t ≤
      Real.exp (growthRate ε M * t) * stateDistance ε M μ s₁ s₂ 0 := by sorry
