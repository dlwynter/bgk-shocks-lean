module

public import BGK.SonicFluxKernel

/-! # Actual sonic flux-chart coordinates

The three longitudinal chart columns are differentiated from the physical
Maxwellian chart. Their invertibility is proved, and the correction from
raw chart coordinates to the orthogonal kernel complement is explicit.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

abbrev ComplexFluxState := ℂ × (ℂ × ℂ)

def sonicMassFluxCoefficients (n : ℕ) (m : ℝ) : CollisionCoefficients n :=
  naturalDirectionCoefficients
    (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) (0, (1, 0)))

def sonicMassFluxColumn (n : ℕ) (m : ℝ) : CollisionCoefficients n
  | none => 1
  | some none => sonicEulerJ (gasDimension n) m
  | some (some _) => 0

theorem sonicMassFluxCoefficients_flux {n : ℕ} {m : ℝ} (hm : 0 < m) :
    velocityMomentSymbol (sonicNaturalState n m) 1 (sonicMassFluxCoefficients n m) =
      sonicMassFluxColumn n m := by
  let y := sonicVolume (gasDimension n) m
  let p := momentumFlux m
  have hphys := sonicVolume_physical (gasDimension_ge_one n) hm
  have hγ : HasDerivAt (fun s : ℝ => (y, (s, p))) (0, (1, 0)) m :=
    (hasDerivAt_const m y).prodMk ((hasDerivAt_id m).prodMk (hasDerivAt_const m p))
  funext i
  have hmoment := hasDerivAt_fluxVelocityMoment (n := n) (r := 1) hγ hphys.1 hphys.2 i
  have hnear : (fun s => fluxVelocityMoment n 1 i (y, (s, p))) =ᶠ[𝓝 m]
      (fun s => fluxChartCollisionFlux n y s p i) := by
    filter_upwards [((continuous_id.pow 2).mul continuous_const).continuousAt.eventually_lt
      continuous_const.continuousAt hphys.2] with s hs
    exact fluxVelocityMoment_one hphys.1 hs i
  have hEuler : HasDerivAt (fun s => fluxChartCollisionFlux n y s p i)
      (sonicMassFluxColumn n m i).re m := by
    cases i with
    | none => exact hasDerivAt_id m
    | some i => cases i with
      | none => exact sonicEulerJ_derivative _ _
      | some i =>
        change HasDerivAt (fun _ : ℝ => if i = 0 then p else 0) 0 m
        exact hasDerivAt_const m _
  have he := hmoment.unique (hEuler.congr_of_eventuallyEq hnear)
  change velocityMomentSymbol (fluxNaturalState n (y, (m, p))) 1
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (0, (1, 0)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  rw [show (∫ ξ, (ξ 0) ^ 1 * momentWeight (collisionMomentIndex i) ξ *
      (naturalMaxwellian (fluxNaturalState n (y, (m, p))) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (0, (1, 0))) ξ) ∂velocityMeasure n) =
      (sonicMassFluxColumn n m i).re from he]
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem fderiv_fluxNaturalState_transverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hT : 0 < fluxChartTemperature b.1 b.2.1 b.2.2)
    {i : Fin (n + 1)} (hi : i ≠ 0) (w : FluxState) :
    (fderiv ℝ (fluxNaturalState n) b w).2.1 i = 0 := by
  have hD := ((contDiffAt_fluxNaturalState n hy hT).differentiableAt (by simp)).hasFDerivAt
  have hcoord := (ContinuousLinearMap.proj i : Velocity n →L[ℝ] ℝ).hasFDerivAt.comp b hD.snd.fst
  have he : (fun z : FluxState => (fluxNaturalState n z).2.1 i) = fun _ => (0 : ℝ) := by
    funext z
    simp [fluxNaturalState, physicalToNatural, fluxPhysicalState, normalMean, hi]
  change HasFDerivAt (fun z : FluxState => (fluxNaturalState n z).2.1 i) _ b at hcoord
  rw [he] at hcoord
  have hh := hcoord.unique (hasFDerivAt_const (0 : ℝ) b)
  exact congrArg (fun L : FluxState →L[ℝ] ℝ => L w) hh

def longitudinalCoefficients (n : ℕ) : Submodule ℂ (CollisionCoefficients n) where
  carrier := {a | ∀ i : Fin (n + 1), i ≠ 0 → a (some (some i)) = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

theorem sonicChart_columns_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicCenterCoefficients n m ∈ longitudinalCoefficients n ∧
    sonicMassFluxCoefficients n m ∈ longitudinalCoefficients n ∧
    sonicPressureCoefficients n m ∈ longitudinalCoefficients n := by
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) hm
  have hT := fluxChartTemperature_pos hy hp
  have hh (w : FluxState) : naturalDirectionCoefficients
      (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w) ∈ longitudinalCoefficients n := by
    intro i hi
    change ((fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w).2.1 i : ℂ) = 0
    rw [fderiv_fluxNaturalState_transverse hy hT hi, Complex.ofReal_zero]
  exact ⟨hh _, hh _, hh _⟩

def sonicFluxChartL (n : ℕ) (m : ℝ) : ComplexFluxState →ₗ[ℂ] CollisionCoefficients n where
  toFun w := w.1 • sonicCenterCoefficients n m + w.2.1 • sonicMassFluxCoefficients n m +
    w.2.2 • sonicPressureCoefficients n m
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl

theorem sonicFluxChartL_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    sonicFluxChartL n m w ∈ longitudinalCoefficients n := by
  obtain ⟨hr, hj, hp⟩ := sonicChart_columns_longitudinal hm
  exact (longitudinalCoefficients n).add_mem
    ((longitudinalCoefficients n).add_mem ((longitudinalCoefficients n).smul_mem _ hr)
      ((longitudinalCoefficients n).smul_mem _ hj)) ((longitudinalCoefficients n).smul_mem _ hp)

theorem sonicFluxChartL_flux {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    velocityMomentSymbol (sonicNaturalState n m) 1 (sonicFluxChartL n m w) =
      w.2.1 • sonicMassFluxColumn n m + w.2.2 • sonicPressureFluxColumn n m := by
  change (velocityMomentSymbolL _ (sonicNaturalState_temperature_pos hm) 1)
    (w.1 • sonicCenterCoefficients n m + w.2.1 • sonicMassFluxCoefficients n m +
      w.2.2 • sonicPressureCoefficients n m) = _
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  change w.1 • velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) +
    w.2.1 • velocityMomentSymbol (sonicNaturalState n m) 1 (sonicMassFluxCoefficients n m) +
    w.2.2 • velocityMomentSymbol (sonicNaturalState n m) 1 (sonicPressureCoefficients n m) = _
  rw [sonicCenterCoefficients_zero_flux hm, sonicMassFluxCoefficients_flux hm,
    sonicPressureCoefficients_flux hm, smul_zero, zero_add]

theorem sonicFluxChartL_injective {n : ℕ} {m : ℝ} (hm : 0 < m) :
    Function.Injective (sonicFluxChartL n m) := by
  -- The zero-fiber criterion avoids assuming a kernel dimension.
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hflux := sonicFluxChartL_flux (n := n) hm w
  rw [hw] at hflux
  have hz : velocityMomentSymbol (sonicNaturalState n m) 1 0 = 0 :=
    (velocityMomentSymbolL _ (sonicNaturalState_temperature_pos hm) 1).map_zero
  rw [hz] at hflux
  have hj : w.2.1 = 0 := by
    have h := congrFun hflux none
    simpa [sonicMassFluxColumn, sonicPressureFluxColumn] using h.symm
  have hp : w.2.2 = 0 := by
    have h := congrFun hflux (some (some 0))
    simpa [sonicMassFluxColumn, sonicPressureFluxColumn] using h.symm
  have hr : w.1 = 0 := by
    have h : w.1 • sonicCenterCoefficients n m = 0 := by simpa [sonicFluxChartL, hj, hp] using hw
    exact (smul_eq_zero.mp h).resolve_right (sonicCenterCoefficients_ne_zero hm)
  exact Prod.ext hr (Prod.ext hj hp)

def longitudinalExtractL (n : ℕ) : CollisionCoefficients n →ₗ[ℂ] ComplexFluxState where
  toFun a := (a none, (a (some (some 0)), a (some none)))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem longitudinalExtractL_inj {n : ℕ} {a b : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) (hb : b ∈ longitudinalCoefficients n)
    (h : longitudinalExtractL n a = longitudinalExtractL n b) : a = b := by
  funext i
  cases i with
  | none => exact congrArg Prod.fst h
  | some i => cases i with
    | none => exact congrArg (fun w : ComplexFluxState => w.2.2) h
    | some i =>
      by_cases hi : i = 0
      · subst i; exact congrArg (fun w : ComplexFluxState => w.2.1) h
      · rw [ha i hi, hb i hi]

theorem sonicFluxChartL_surjective_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    ∃ w : ComplexFluxState, sonicFluxChartL n m w = a := by
  let A := (longitudinalExtractL n).comp (sonicFluxChartL n m)
  have hinj : Function.Injective A := by
    intro w v h
    exact sonicFluxChartL_injective hm (longitudinalExtractL_inj
      (sonicFluxChartL_longitudinal hm w) (sonicFluxChartL_longitudinal hm v) h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) (longitudinalExtractL n a)
  exact ⟨w, longitudinalExtractL_inj (sonicFluxChartL_longitudinal hm w) ha hw⟩

/-- The differentiated physical chart is an actual equivalence onto all
longitudinal collision coefficients, with no assumed determinant. -/
def sonicFluxChartEquiv {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ComplexFluxState ≃L[ℂ] longitudinalCoefficients n :=
  (LinearEquiv.ofBijective
    ((sonicFluxChartL n m).codRestrict (longitudinalCoefficients n) (sonicFluxChartL_longitudinal hm))
    ⟨fun _ _ h => sonicFluxChartL_injective hm (congrArg Subtype.val h),
      fun a => by
        obtain ⟨w, hw⟩ := sonicFluxChartL_surjective_longitudinal hm a.property
        exact ⟨w, Subtype.ext hw⟩⟩).toContinuousLinearEquiv

@[simp] theorem sonicFluxChartEquiv_apply {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    (sonicFluxChartEquiv (n := n) hm w : CollisionCoefficients n) = sonicFluxChartL n m w := rfl

def naturalDirectionCoefficientsL (n : ℕ) : NaturalState n →ₗ[ℝ] CollisionCoefficients n where
  toFun := naturalDirectionCoefficients
  map_add' := by
    intro a b
    funext i
    cases i with
    | none => simp [naturalDirectionCoefficients]
    | some i => cases i <;> simp [naturalDirectionCoefficients, mul_add]
  map_smul' := by
    intro c a
    funext i
    cases i with
    | none => simp [naturalDirectionCoefficients, Complex.real_smul]
    | some i => cases i <;> simp [naturalDirectionCoefficients, Complex.real_smul, mul_left_comm]

/-- Identification with the existing real Fréchet chart differential. -/
theorem sonicFluxChartL_real (n : ℕ) (m : ℝ) (w : FluxState) :
    sonicFluxChartL n m ((w.1 : ℂ), ((w.2.1 : ℂ), (w.2.2 : ℂ))) =
      naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w) := by
  let L := (naturalDirectionCoefficientsL n).comp
    (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m)).toLinearMap
  have hw : w = w.1 • (1, (0, 0)) + w.2.1 • (0, (1, 0)) + w.2.2 • (0, (0, 1)) := by
    ext <;> simp
  change _ = L w
  conv_rhs => rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
  change _ = w.1 • sonicCenterCoefficients n m + w.2.1 • sonicMassFluxCoefficients n m +
    w.2.2 • sonicPressureCoefficients n m
  simp only [sonicFluxChartL, LinearMap.coe_mk, AddHom.coe_mk, Complex.coe_smul]

def sonicChartCenterFunctional {n : ℕ} {m : ℝ} (_hm : 0 < m) :
    CollisionCoefficients n →ₗ[ℂ] ℂ where
  toFun a := collisionPair (sonicCenterCoefficients n m) a /
    collisionPair (sonicCenterCoefficients n m) (sonicCenterCoefficients n m)
  map_add' := by intros; simp [collisionPair, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' := by intros; rw [collisionPair_smul_right]; simp [mul_div_assoc]

@[simp] theorem sonicChartCenterFunctional_center {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicChartCenterFunctional hm (sonicCenterCoefficients n m) = 1 :=
  div_self (sonicCenterCoefficients_pair_self_ne_zero hm)

/-- Precisely the center leakage of the two noncenter chart columns. -/
def sonicChartCenterLeak {n : ℕ} {m : ℝ} (hm : 0 < m) : ComplexFluxState →ₗ[ℂ] ℂ :=
  (sonicChartCenterFunctional hm).comp
    (show ComplexFluxState →ₗ[ℂ] CollisionCoefficients n from
    { toFun := fun w => sonicFluxChartL n m (0, w.2)
      map_add' := by intro a b; simpa using (sonicFluxChartL n m).map_add (0, a.2) (0, b.2)
      map_smul' := by intro c a; simpa using (sonicFluxChartL n m).map_smul c (0, a.2) })

@[simp] theorem sonicChartCenterLeak_center {n : ℕ} {m : ℝ} (hm : 0 < m) (c : ℂ) :
    sonicChartCenterLeak (n := n) hm (c, (0, 0)) = 0 := by
  change sonicChartCenterFunctional hm (sonicFluxChartL n m 0) = 0
  rw [map_zero, map_zero]

theorem sonicFluxChartL_projection {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicFluxChartL n m w) = (w.1 + sonicChartCenterLeak (n := n) hm w) • sonicCenterCoefficients n m := by
  rw [fluxKernelProjection_sonic_formula hm]
  change sonicChartCenterFunctional hm (sonicFluxChartL n m w) • _ = _
  have hw : sonicFluxChartL n m w = w.1 • sonicCenterCoefficients n m + sonicFluxChartL n m (0, w.2) := by
    simp [sonicFluxChartL, add_assoc]
  rw [hw, map_add, map_smul, sonicChartCenterFunctional_center, smul_eq_mul, mul_one]
  rfl

/-- A triangular correction, with an explicit inverse for every multiplier.
At multiplier `-1` its noncenter columns are orthogonal to the flux kernel. -/
def sonicChartShear {n : ℕ} {m : ℝ} (hm : 0 < m) (z : ℂ) :
    ComplexFluxState ≃L[ℂ] ComplexFluxState :=
  (show ComplexFluxState ≃ₗ[ℂ] ComplexFluxState from
    { toFun := fun w => (w.1 + z * sonicChartCenterLeak (n := n) hm w, w.2)
      invFun := fun w => (w.1 - z * sonicChartCenterLeak (n := n) hm w, w.2)
      left_inv := by intro w; change (w.1 + z * sonicChartCenterLeak (n := n) hm w - z * sonicChartCenterLeak (n := n) hm w, w.2) = w; simp
      right_inv := by intro w; change (w.1 - z * sonicChartCenterLeak (n := n) hm w + z * sonicChartCenterLeak (n := n) hm w, w.2) = w; simp
      map_add' := by
        intro a b
        apply Prod.ext
        · simp only [Prod.fst_add, map_add, mul_add]; ring
        · rfl
      map_smul' := by
        intro c a
        apply Prod.ext
        · simp only [Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]; ring
        · rfl
    }).toContinuousLinearEquiv

theorem sonicChartShear_orthogonal {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicFluxChartL n m (sonicChartShear (n := n) hm (-1) w)) = w.1 • sonicCenterCoefficients n m := by
  rw [sonicFluxChartL_projection hm]
  change (w.1 + (-1) * sonicChartCenterLeak (n := n) hm w + sonicChartCenterLeak (n := n) hm w) • _ = _
  simp

/-- Mass, normal momentum, and energy embedded into the full collision space. -/
def longitudinalEmbedL (n : ℕ) : ComplexFluxState →ₗ[ℂ] CollisionCoefficients n where
  toFun w i := match i with
    | none => w.1
    | some none => w.2.2
    | some (some j) => if j = 0 then w.2.1 else 0
  map_add' := by
    intro a b
    funext i
    cases i with
    | none => rfl
    | some i => cases i with
      | none => rfl
      | some i => by_cases hi : i = 0 <;> simp [hi]
  map_smul' := by
    intro c a
    funext i
    cases i with
    | none => rfl
    | some i => cases i with
      | none => rfl
      | some i => by_cases hi : i = 0 <;> simp [hi]

theorem longitudinalEmbedL_mem (n : ℕ) (w : ComplexFluxState) :
    longitudinalEmbedL n w ∈ longitudinalCoefficients n := by
  intro i hi
  simp [longitudinalEmbedL, hi]

@[simp] theorem longitudinalExtractL_embed (n : ℕ) (w : ComplexFluxState) :
    longitudinalExtractL n (longitudinalEmbedL n w) = w := by
  simp [longitudinalExtractL, longitudinalEmbedL]

theorem longitudinalEmbedL_extract {n : ℕ} {a : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) :
    longitudinalEmbedL n (longitudinalExtractL n a) = a := by
  apply longitudinalExtractL_inj (longitudinalEmbedL_mem _ _) ha
  exact longitudinalExtractL_embed _ _

def longitudinalOutputEquiv (n : ℕ) : longitudinalCoefficients n ≃L[ℂ] ComplexFluxState :=
  (show longitudinalCoefficients n ≃ₗ[ℂ] ComplexFluxState from
    { toFun := fun a => longitudinalExtractL n a
      invFun := fun w => ⟨longitudinalEmbedL n w, longitudinalEmbedL_mem n w⟩
      left_inv := fun a => Subtype.ext (longitudinalEmbedL_extract a.property)
      right_inv := longitudinalExtractL_embed n
      map_add' := fun _ _ => (longitudinalExtractL n).map_add _ _
      map_smul' := fun _ _ => (longitudinalExtractL n).map_smul _ _ }).toContinuousLinearEquiv

/-- Chart decoding extended to arbitrary collision vectors by discarding
transverse output coordinates. On the proved longitudinal subspace it is
exactly the inverse physical chart differential. -/
def sonicFluxChartDecode {n : ℕ} {m : ℝ} (hm : 0 < m) :
    CollisionCoefficients n →L[ℂ] ComplexFluxState :=
  (sonicFluxChartEquiv hm).symm.toContinuousLinearMap.comp
    ((longitudinalOutputEquiv n).symm.toContinuousLinearMap.comp
      (longitudinalExtractL n).toContinuousLinearMap)

theorem sonicFluxChartDecode_chart {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    sonicFluxChartDecode hm (sonicFluxChartL n m w) = w := by
  have he : (longitudinalOutputEquiv n).symm (longitudinalExtractL n (sonicFluxChartL n m w)) =
      sonicFluxChartEquiv hm w := by
    apply Subtype.ext
    exact longitudinalEmbedL_extract (sonicFluxChartL_longitudinal hm w)
  change (sonicFluxChartEquiv hm).symm ((longitudinalOutputEquiv n).symm
    (longitudinalExtractL n (sonicFluxChartL n m w))) = w
  rw [he, ContinuousLinearEquiv.symm_apply_apply]

theorem sonicFluxChart_chartDecode {n : ℕ} {m : ℝ} (hm : 0 < m) {a : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) :
    sonicFluxChartL n m (sonicFluxChartDecode hm a) = a := by
  obtain ⟨w, rfl⟩ := sonicFluxChartL_surjective_longitudinal hm ha
  rw [sonicFluxChartDecode_chart]

end BGK
