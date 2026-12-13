import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section PhonologicalCalculus_Selection_MatchedPair
namespace PhonologicalCalculus.Selection

structure BinaryVector where
  first : ℤ
  second : ℤ
  deriving DecidableEq, Repr

structure BinaryMatrix where
  firstFirst : ℤ
  firstSecond : ℤ
  secondFirst : ℤ
  secondSecond : ℤ
  deriving DecidableEq, Repr

def bilinear (left : BinaryVector) (matrix : BinaryMatrix)
    (right : BinaryVector) : ℤ :=
  left.first * matrix.firstFirst * right.first +
    left.first * matrix.firstSecond * right.second +
    left.second * matrix.secondFirst * right.first +
    left.second * matrix.secondSecond * right.second

def binaryHarmony (input output : BinaryVector)
    (faithfulness markedness : BinaryMatrix) : ℤ :=
  bilinear input faithfulness output + bilinear output markedness output

def firstInput : BinaryVector := ⟨1, 0⟩
def secondInput : BinaryVector := ⟨0, 1⟩

def zeroOutput : BinaryVector := ⟨0, 0⟩
def firstOutput : BinaryVector := ⟨1, 0⟩
def secondOutput : BinaryVector := ⟨0, 1⟩
def jointOutput : BinaryVector := ⟨1, 1⟩

def counterexampleFaithfulness : BinaryMatrix :=
  ⟨20, -17, 3, 17⟩

def counterexampleMarkedness : BinaryMatrix :=
  ⟨0, -1, -1, 0⟩

def completeOutputs : List BinaryVector :=
  [zeroOutput, firstOutput, secondOutput, jointOutput]

def scoreRow (input : BinaryVector) : List ℤ :=
  completeOutputs.map
    (fun output => binaryHarmony input output
      counterexampleFaithfulness counterexampleMarkedness)

theorem sel_f2_scores_01 :
    scoreRow firstInput = [0, 20, -17, 1] ∧
      scoreRow secondInput = [0, 3, 17, 18] ∧
      (20 : ℤ) > 0 ∧ 20 > -17 ∧ 20 > 1 ∧
      (18 : ℤ) > 0 ∧ 18 > 3 ∧ 18 > 17 := by
  decide

theorem matchedPairPremises :
    bilinear firstInput counterexampleFaithfulness firstOutput = 20 ∧
      bilinear secondInput counterexampleFaithfulness jointOutput = 20 ∧
      bilinear firstInput counterexampleFaithfulness jointOutput = 3 ∧
      bilinear secondInput counterexampleFaithfulness firstOutput = 3 ∧
      bilinear firstOutput counterexampleMarkedness firstOutput = 0 ∧
      bilinear jointOutput counterexampleMarkedness jointOutput = -2 ∧
      (19 : ℤ) > 15 ∧
      (1 : ℤ) ^ 2 + 2 ^ 2 = 5 ∧
      ((-1 : ℤ) ^ 2 + (-2 : ℤ) ^ 2 = 5) := by
  decide

structure Disruption where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def euclideanSquared (point : Disruption) : ℝ :=
  point.a ^ 2 + point.b ^ 2 + point.c ^ 2 + point.d ^ 2 + point.e ^ 2

def frobeniusSquared (point : Disruption) : ℝ :=
  point.a ^ 2 + point.b ^ 2 + point.c ^ 2 + point.d ^ 2 + 2 * point.e ^ 2

def firstSelectedClosure (point : Disruption) : Prop :=
  0 ≤ 1 + point.a + point.b + 2 * point.e ∧
    19 ≤ point.b + 2 * point.e ∧
    0 ≤ 18 + point.a + 2 * point.e

def firstSelectedStrict (point : Disruption) : Prop :=
  0 < 1 + point.a + point.b + 2 * point.e ∧
    19 < point.b + 2 * point.e ∧
    0 < 18 + point.a + 2 * point.e

def secondSelectedClosure (point : Disruption) : Prop :=
  -3 ≤ point.c ∧
    14 ≤ point.c - point.d ∧
    15 ≤ -point.d - 2 * point.e

def secondSelectedStrict (point : Disruption) : Prop :=
  -3 < point.c ∧
    14 < point.c - point.d ∧
    15 < -point.d - 2 * point.e

theorem secondSelectedStrict_toClosure {point : Disruption}
    (h : secondSelectedStrict point) : secondSelectedClosure point := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨h₁.le, h₂.le, h₃.le⟩

noncomputable def euclideanFirstProjection : Disruption :=
  ⟨0, 19 / 5, 0, 0, 38 / 5⟩

noncomputable def euclideanSecondProjection : Disruption :=
  ⟨0, 0, 55 / 9, -71 / 9, -32 / 9⟩

theorem euclidean_first_lower_bound {point : Disruption}
    (hregion : firstSelectedClosure point) :
    361 / 5 ≤ euclideanSquared point := by
  rcases hregion with ⟨h₁, hmain, h₃⟩
  have ha := sq_nonneg point.a
  have hc := sq_nonneg point.c
  have hd := sq_nonneg point.d
  have horth := sq_nonneg (2 * point.b - point.e)
  have hsum : 0 ≤ point.b + 2 * point.e + 19 := by linarith
  have hthreshold :
      0 ≤ (point.b + 2 * point.e - 19) *
        (point.b + 2 * point.e + 19) :=
    mul_nonneg (sub_nonneg.mpr hmain) hsum
  unfold euclideanSquared
  nlinarith

theorem euclidean_second_lower_bound {point : Disruption}
    (hregion : secondSelectedClosure point) :
    1010 / 9 ≤ euclideanSquared point := by
  rcases hregion with ⟨hfirst, hone, htwo⟩
  have ha := sq_nonneg point.a
  have hb := sq_nonneg point.b
  have hc := sq_nonneg (point.c - 55 / 9)
  have hd := sq_nonneg (point.d + 71 / 9)
  have he := sq_nonneg (point.e + 32 / 9)
  have hdot :
      1010 / 9 ≤
        (55 / 9) * point.c - (71 / 9) * point.d - (32 / 9) * point.e := by
    nlinarith
  unfold euclideanSquared
  nlinarith

theorem sel_f2_euclidean_02 :
    firstSelectedClosure euclideanFirstProjection ∧
      euclideanSquared euclideanFirstProjection = 361 / 5 ∧
      (∀ point, firstSelectedClosure point →
        361 / 5 ≤ euclideanSquared point) ∧
      secondSelectedClosure euclideanSecondProjection ∧
      euclideanSquared euclideanSecondProjection = 1010 / 9 ∧
      (∀ point, secondSelectedClosure point →
        1010 / 9 ≤ euclideanSquared point) ∧
      1010 / 9 - 361 / 5 = 1801 / 45 ∧
      (0 : ℝ) < 16 / 9 ∧ (0 : ℝ) < 55 / 9 := by
  refine ⟨?_, ?_, (fun point h => euclidean_first_lower_bound h), ?_, ?_,
    (fun point h => euclidean_second_lower_bound h), ?_, ?_, ?_⟩ <;>
    norm_num [firstSelectedClosure, secondSelectedClosure,
      euclideanSquared, euclideanFirstProjection, euclideanSecondProjection]

noncomputable def frobeniusFirstProjection : Disruption :=
  ⟨0, 19 / 3, 0, 0, 19 / 3⟩

noncomputable def frobeniusSecondProjection : Disruption :=
  ⟨0, 0, 27 / 5, -43 / 5, -16 / 5⟩

theorem frobenius_first_lower_bound {point : Disruption}
    (hregion : firstSelectedClosure point) :
    361 / 3 ≤ frobeniusSquared point := by
  rcases hregion with ⟨h₁, hmain, h₃⟩
  have ha := sq_nonneg point.a
  have hc := sq_nonneg point.c
  have hd := sq_nonneg point.d
  have horth := sq_nonneg (point.b - point.e)
  have hsum : 0 ≤ point.b + 2 * point.e + 19 := by linarith
  have hthreshold :
      0 ≤ (point.b + 2 * point.e - 19) *
        (point.b + 2 * point.e + 19) :=
    mul_nonneg (sub_nonneg.mpr hmain) hsum
  unfold frobeniusSquared
  nlinarith

theorem frobenius_second_lower_bound {point : Disruption}
    (hregion : secondSelectedClosure point) :
    618 / 5 ≤ frobeniusSquared point := by
  rcases hregion with ⟨hfirst, hone, htwo⟩
  have ha := sq_nonneg point.a
  have hb := sq_nonneg point.b
  have hc := sq_nonneg (point.c - 27 / 5)
  have hd := sq_nonneg (point.d + 43 / 5)
  have he := sq_nonneg (point.e + 16 / 5)
  have hdot :
      618 / 5 ≤
        (27 / 5) * point.c - (43 / 5) * point.d - (32 / 5) * point.e := by
    nlinarith
  unfold frobeniusSquared
  nlinarith

theorem sel_f2_frobenius_03 :
    firstSelectedClosure frobeniusFirstProjection ∧
      frobeniusSquared frobeniusFirstProjection = 361 / 3 ∧
      (∀ point, firstSelectedClosure point →
        361 / 3 ≤ frobeniusSquared point) ∧
      secondSelectedClosure frobeniusSecondProjection ∧
      frobeniusSquared frobeniusSecondProjection = 618 / 5 ∧
      (∀ point, secondSelectedClosure point →
        618 / 5 ≤ frobeniusSquared point) ∧
      618 / 5 - 361 / 3 = 49 / 15 := by
  refine ⟨?_, ?_, (fun point h => frobenius_first_lower_bound h), ?_, ?_,
    (fun point h => frobenius_second_lower_bound h), ?_⟩ <;>
    norm_num [firstSelectedClosure, secondSelectedClosure,
      frobeniusSquared, frobeniusFirstProjection, frobeniusSecondProjection]

def coordinateClose (radius : ℝ) (x y : Disruption) : Prop :=
  |x.a - y.a| < radius ∧ |x.b - y.b| < radius ∧
    |x.c - y.c| < radius ∧ |x.d - y.d| < radius ∧
    |x.e - y.e| < radius

noncomputable def euclideanShellPoint : Disruption :=
  ⟨0, 4, 0, 0, 8⟩

theorem euclideanShellPatch_stable {point : Disruption}
    (hclose : coordinateClose (1 / 4) point euclideanShellPoint) :
    firstSelectedStrict point := by
  rcases hclose with ⟨ha, hb, hc, hd, he⟩
  rcases abs_lt.mp ha with ⟨haL, haU⟩
  rcases abs_lt.mp hb with ⟨hbL, hbU⟩
  rcases abs_lt.mp he with ⟨heL, heU⟩
  norm_num [euclideanShellPoint] at haL haU hbL hbU heL heU
  exact ⟨by linarith, by linarith, by linarith⟩

theorem euclidean_common_shell_geometry :
    euclideanSquared euclideanShellPoint = 80 ∧
      firstSelectedStrict euclideanShellPoint ∧
      (∀ point, secondSelectedClosure point →
        80 < euclideanSquared point) ∧
      (0 : ℝ) < 1 / 4 ∧
      (∀ point, coordinateClose (1 / 4) point euclideanShellPoint →
        firstSelectedStrict point) := by
  refine ⟨?_, ?_, ?_, by norm_num,
    (fun point h => euclideanShellPatch_stable h)⟩
  · norm_num [euclideanSquared, euclideanShellPoint]
  · norm_num [firstSelectedStrict, euclideanShellPoint]
  · intro point hregion
    have hlower := euclidean_second_lower_bound hregion
    linarith

noncomputable def frobeniusShellPoint : Disruption :=
  ⟨9 / 10, 127 / 20, 2 / 5, 1 / 4, 127 / 20⟩

theorem frobeniusShellPatch_stable {point : Disruption}
    (hclose : coordinateClose (1 / 100) point frobeniusShellPoint) :
    firstSelectedStrict point := by
  rcases hclose with ⟨ha, hb, hc, hd, he⟩
  rcases abs_lt.mp ha with ⟨haL, haU⟩
  rcases abs_lt.mp hb with ⟨hbL, hbU⟩
  rcases abs_lt.mp he with ⟨heL, heU⟩
  norm_num [frobeniusShellPoint] at haL haU hbL hbU heL heU
  exact ⟨by linarith, by linarith, by linarith⟩

theorem frobenius_common_shell_geometry :
    frobeniusSquared frobeniusShellPoint = 122 ∧
      firstSelectedStrict frobeniusShellPoint ∧
      (∀ point, secondSelectedClosure point →
        122 < frobeniusSquared point) ∧
      (0 : ℝ) < 1 / 100 ∧
      (∀ point, coordinateClose (1 / 100) point frobeniusShellPoint →
        firstSelectedStrict point) := by
  refine ⟨?_, ?_, ?_, by norm_num,
    (fun point h => frobeniusShellPatch_stable h)⟩
  · norm_num [frobeniusSquared, frobeniusShellPoint]
  · norm_num [firstSelectedStrict, frobeniusShellPoint]
  · intro point hregion
    have hlower := frobenius_second_lower_bound hregion
    linarith

end PhonologicalCalculus.Selection
end PhonologicalCalculus_Selection_MatchedPair

section PhonologicalCalculus_Selection_SphericalMeasure
namespace PhonologicalCalculus.Selection

open MeasureTheory Metric Set
open scoped NNReal ENNReal

noncomputable section

section GenericSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def haarSphereFiniteMeasure (ambient : Measure E) [ambient.IsAddHaarMeasure] :
    FiniteMeasure (sphere (0 : E) 1) :=
  ⟨ambient.toSphere, inferInstance⟩

def haarSphereProbability (ambient : Measure E) [ambient.IsAddHaarMeasure]
    [Nontrivial E] [Nonempty (sphere (0 : E) 1)] :
    ProbabilityMeasure (sphere (0 : E) 1) :=
  (haarSphereFiniteMeasure ambient).normalize

theorem haarSphereFiniteMeasure_ne_zero
    (ambient : Measure E) [ambient.IsAddHaarMeasure] [Nontrivial E] :
    haarSphereFiniteMeasure ambient ≠ 0 := by
  intro hzero
  have hmeasure : ambient.toSphere = 0 := by
    exact congrArg FiniteMeasure.toMeasure hzero
  exact ambient.toSphere_ne_zero hmeasure

theorem haarSphereProbability_open_pos
    (ambient : Measure E) [ambient.IsAddHaarMeasure] [Nontrivial E]
    [Nonempty (sphere (0 : E) 1)]
    {U : Set (sphere (0 : E) 1)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    0 < (haarSphereProbability ambient : Measure (sphere (0 : E) 1)) U := by
  have hraw : 0 < ambient.toSphere U :=
    hUopen.measure_pos ambient.toSphere hUne
  change 0 < ((haarSphereFiniteMeasure ambient).normalize :
    Measure (sphere (0 : E) 1)) U
  rw [(haarSphereFiniteMeasure ambient).toMeasure_normalize_eq_of_nonzero
    (haarSphereFiniteMeasure_ne_zero ambient)]
  rw [Measure.smul_apply]
  have hmass : (haarSphereFiniteMeasure ambient).mass ≠ 0 :=
    (haarSphereFiniteMeasure ambient).mass_nonzero_iff.mpr
      (haarSphereFiniteMeasure_ne_zero ambient)
  let massInv : ℝ≥0 := (haarSphereFiniteMeasure ambient).mass⁻¹
  have hcoef : 0 < (massInv : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (inv_pos.mpr (bot_lt_iff_ne_bot.mpr hmass))
  exact ENNReal.mul_pos hcoef.ne' hraw.ne'

end GenericSphere

abbrev EuclideanFive := EuclideanSpace ℝ (Fin 5)
abbrev EuclideanUnitSphere := sphere (0 : EuclideanFive) 1

local instance euclideanFiveMeasurableSpace : MeasurableSpace EuclideanFive :=
  borel EuclideanFive

local instance euclideanFiveBorelSpace : BorelSpace EuclideanFive := ⟨rfl⟩

def disruptionOfEuclidean (point : EuclideanFive) : Disruption :=
  ⟨point 0, point 1, point 2, point 3, point 4⟩

def euclideanOfDisruption (point : Disruption) : EuclideanFive :=
  WithLp.toLp 2 ![point.a, point.b, point.c, point.d, point.e]

@[simp]
theorem disruptionOfEuclidean_euclideanOfDisruption (point : Disruption) :
    disruptionOfEuclidean (euclideanOfDisruption point) = point := by
  cases point
  rfl

theorem euclideanSquared_disruptionOfEuclidean (point : EuclideanFive) :
    euclideanSquared (disruptionOfEuclidean point) = ‖point‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [euclideanSquared, disruptionOfEuclidean, Fin.sum_univ_succ]
  ring

def euclideanFirstDirectionEvent (radius : ℝ) : Set EuclideanUnitSphere :=
  {direction | firstSelectedStrict
    (disruptionOfEuclidean (radius • (direction : EuclideanFive)))}

def euclideanSecondDirectionEvent (radius : ℝ) : Set EuclideanUnitSphere :=
  {direction | secondSelectedStrict
    (disruptionOfEuclidean (radius • (direction : EuclideanFive)))}

theorem euclideanFirstDirectionEvent_isOpen (radius : ℝ) :
    IsOpen (euclideanFirstDirectionEvent radius) := by
  unfold euclideanFirstDirectionEvent firstSelectedStrict disruptionOfEuclidean
  change IsOpen ({direction : EuclideanUnitSphere |
      0 < 1 + (radius • (direction : EuclideanFive)) 0 +
        (radius • (direction : EuclideanFive)) 1 +
        2 * (radius • (direction : EuclideanFive)) 4} ∩
    ({direction : EuclideanUnitSphere |
      19 < (radius • (direction : EuclideanFive)) 1 +
        2 * (radius • (direction : EuclideanFive)) 4} ∩
    {direction : EuclideanUnitSphere |
      0 < 18 + (radius • (direction : EuclideanFive)) 0 +
        2 * (radius • (direction : EuclideanFive)) 4}))
  refine (isOpen_lt continuous_const ?_).inter
    ((isOpen_lt continuous_const ?_).inter
      (isOpen_lt continuous_const ?_)) <;> fun_prop

noncomputable def euclideanShellRadius : ℝ := Real.sqrt 80

theorem euclideanShellRadius_pos : 0 < euclideanShellRadius := by
  norm_num [euclideanShellRadius]

theorem euclideanShellRadius_sq : euclideanShellRadius ^ 2 = 80 := by
  norm_num [euclideanShellRadius]

theorem euclideanOfDisruption_shell_norm :
    ‖euclideanOfDisruption euclideanShellPoint‖ = euclideanShellRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) (euclideanShellRadius_pos.le)).mp
  rw [← euclideanSquared_disruptionOfEuclidean]
  simp only [disruptionOfEuclidean_euclideanOfDisruption]
  rw [euclideanShellRadius_sq]
  exact euclidean_common_shell_geometry.1

def euclideanShellDirection : EuclideanUnitSphere :=
  ⟨euclideanShellRadius⁻¹ • euclideanOfDisruption euclideanShellPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul,
      euclideanOfDisruption_shell_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr euclideanShellRadius_pos)]
    exact inv_mul_cancel₀ euclideanShellRadius_pos.ne'⟩

theorem euclideanShellDirection_mem_first :
    euclideanShellDirection ∈
      euclideanFirstDirectionEvent euclideanShellRadius := by
  change firstSelectedStrict (disruptionOfEuclidean
    (euclideanShellRadius • (euclideanShellRadius⁻¹ •
      euclideanOfDisruption euclideanShellPoint)))
  simpa [smul_smul, mul_inv_cancel₀ euclideanShellRadius_pos.ne'] using
    euclidean_common_shell_geometry.2.1

theorem euclideanSecondDirectionEvent_eq_empty :
    euclideanSecondDirectionEvent euclideanShellRadius = ∅ := by
  ext direction
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hsecond
  have hclosure := secondSelectedStrict_toClosure hsecond
  have hbelow := euclidean_common_shell_geometry.2.2.1 _ hclosure
  have hnorm : ‖(euclideanShellRadius •
      (direction : EuclideanFive))‖ ^ 2 = 80 := by
    rw [norm_smul, Real.norm_of_nonneg euclideanShellRadius_pos.le,
      mul_pow, euclideanShellRadius_sq]
    have hsphere := direction.property
    simp only [mem_sphere, dist_zero_right] at hsphere
    rw [hsphere]
    norm_num
  rw [euclideanSquared_disruptionOfEuclidean] at hbelow
  linarith

local instance euclideanUnitSphereNonempty : Nonempty EuclideanUnitSphere :=
  ⟨euclideanShellDirection⟩

noncomputable def euclideanSphericalLaw : ProbabilityMeasure EuclideanUnitSphere :=
  haarSphereProbability (volume : Measure EuclideanFive)

theorem sel_f2_commonlaw_euclidean :
    (euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanSecondDirectionEvent euclideanShellRadius) = 0 ∧
      0 < (euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanFirstDirectionEvent euclideanShellRadius) := by
  constructor
  · rw [euclideanSecondDirectionEvent_eq_empty]
    simp
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (euclideanFirstDirectionEvent_isOpen euclideanShellRadius)
      ⟨euclideanShellDirection, euclideanShellDirection_mem_first⟩

def disruptionOfFrobenius (point : EuclideanFive) : Disruption :=
  ⟨point 0, point 1, point 2, point 3, point 4 / Real.sqrt 2⟩

def frobeniusOfDisruption (point : Disruption) : EuclideanFive :=
  WithLp.toLp 2 ![point.a, point.b, point.c, point.d,
    Real.sqrt 2 * point.e]

@[simp]
theorem disruptionOfFrobenius_frobeniusOfDisruption (point : Disruption) :
    disruptionOfFrobenius (frobeniusOfDisruption point) = point := by
  cases point
  simp [disruptionOfFrobenius, frobeniusOfDisruption,
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

theorem frobeniusSquared_disruptionOfFrobenius (point : EuclideanFive) :
    frobeniusSquared (disruptionOfFrobenius point) = ‖point‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  simp [frobeniusSquared, disruptionOfFrobenius, Fin.sum_univ_succ,
    div_pow, hsqrt]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  ring

def frobeniusFirstDirectionEvent (radius : ℝ) : Set EuclideanUnitSphere :=
  {direction | firstSelectedStrict
    (disruptionOfFrobenius (radius • (direction : EuclideanFive)))}

def frobeniusSecondDirectionEvent (radius : ℝ) : Set EuclideanUnitSphere :=
  {direction | secondSelectedStrict
    (disruptionOfFrobenius (radius • (direction : EuclideanFive)))}

theorem frobeniusFirstDirectionEvent_isOpen (radius : ℝ) :
    IsOpen (frobeniusFirstDirectionEvent radius) := by
  unfold frobeniusFirstDirectionEvent firstSelectedStrict disruptionOfFrobenius
  change IsOpen ({direction : EuclideanUnitSphere |
      0 < 1 + (radius • (direction : EuclideanFive)) 0 +
        (radius • (direction : EuclideanFive)) 1 +
        2 * ((radius • (direction : EuclideanFive)) 4 / Real.sqrt 2)} ∩
    ({direction : EuclideanUnitSphere |
      19 < (radius • (direction : EuclideanFive)) 1 +
        2 * ((radius • (direction : EuclideanFive)) 4 / Real.sqrt 2)} ∩
    {direction : EuclideanUnitSphere |
      0 < 18 + (radius • (direction : EuclideanFive)) 0 +
        2 * ((radius • (direction : EuclideanFive)) 4 / Real.sqrt 2)}))
  refine (isOpen_lt continuous_const ?_).inter
    ((isOpen_lt continuous_const ?_).inter
      (isOpen_lt continuous_const ?_)) <;> fun_prop

noncomputable def frobeniusShellRadius : ℝ := Real.sqrt 122

theorem frobeniusShellRadius_pos : 0 < frobeniusShellRadius := by
  norm_num [frobeniusShellRadius]

theorem frobeniusShellRadius_sq : frobeniusShellRadius ^ 2 = 122 := by
  norm_num [frobeniusShellRadius]

theorem frobeniusOfDisruption_shell_norm :
    ‖frobeniusOfDisruption frobeniusShellPoint‖ = frobeniusShellRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frobeniusShellRadius_pos.le)).mp
  rw [← frobeniusSquared_disruptionOfFrobenius]
  simp only [disruptionOfFrobenius_frobeniusOfDisruption]
  rw [frobeniusShellRadius_sq]
  exact frobenius_common_shell_geometry.1

def frobeniusShellDirection : EuclideanUnitSphere :=
  ⟨frobeniusShellRadius⁻¹ • frobeniusOfDisruption frobeniusShellPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul,
      frobeniusOfDisruption_shell_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr frobeniusShellRadius_pos)]
    exact inv_mul_cancel₀ frobeniusShellRadius_pos.ne'⟩

theorem frobeniusShellDirection_mem_first :
    frobeniusShellDirection ∈
      frobeniusFirstDirectionEvent frobeniusShellRadius := by
  change firstSelectedStrict (disruptionOfFrobenius
    (frobeniusShellRadius • (frobeniusShellRadius⁻¹ •
      frobeniusOfDisruption frobeniusShellPoint)))
  simpa [smul_smul, mul_inv_cancel₀ frobeniusShellRadius_pos.ne'] using
    frobenius_common_shell_geometry.2.1

theorem frobeniusSecondDirectionEvent_eq_empty :
    frobeniusSecondDirectionEvent frobeniusShellRadius = ∅ := by
  ext direction
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hsecond
  have hclosure := secondSelectedStrict_toClosure hsecond
  have hbelow := frobenius_common_shell_geometry.2.2.1 _ hclosure
  have hnorm : ‖(frobeniusShellRadius •
      (direction : EuclideanFive))‖ ^ 2 = 122 := by
    rw [norm_smul, Real.norm_of_nonneg frobeniusShellRadius_pos.le,
      mul_pow, frobeniusShellRadius_sq]
    have hsphere := direction.property
    simp only [mem_sphere, dist_zero_right] at hsphere
    rw [hsphere]
    norm_num
  rw [frobeniusSquared_disruptionOfFrobenius] at hbelow
  linarith

noncomputable def frobeniusSphericalLaw : ProbabilityMeasure EuclideanUnitSphere :=
  haarSphereProbability (volume : Measure EuclideanFive)

theorem sel_f2_commonlaw_frobenius :
    (frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusSecondDirectionEvent frobeniusShellRadius) = 0 ∧
      0 < (frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusFirstDirectionEvent frobeniusShellRadius) := by
  constructor
  · rw [frobeniusSecondDirectionEvent_eq_empty]
    simp
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (frobeniusFirstDirectionEvent_isOpen frobeniusShellRadius)
      ⟨frobeniusShellDirection, frobeniusShellDirection_mem_first⟩

theorem sel_f2_commonlaw_04 :
    ((euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanSecondDirectionEvent euclideanShellRadius) = 0 ∧
      0 < (euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanFirstDirectionEvent euclideanShellRadius)) ∧
    ((frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusSecondDirectionEvent frobeniusShellRadius) = 0 ∧
      0 < (frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusFirstDirectionEvent frobeniusShellRadius)) :=
  ⟨sel_f2_commonlaw_euclidean, sel_f2_commonlaw_frobenius⟩

end

end PhonologicalCalculus.Selection
end PhonologicalCalculus_Selection_SphericalMeasure

section PhonologicalCalculus_Selection_TwoShellReversal
namespace PhonologicalCalculus.Selection

open MeasureTheory Metric Set
open scoped NNReal ENNReal

noncomputable section

local instance twoShellEuclideanFiveMeasurableSpace :
    MeasurableSpace EuclideanFive :=
  borel EuclideanFive

local instance twoShellEuclideanFiveBorelSpace :
    BorelSpace EuclideanFive :=
  ⟨rfl⟩

local instance twoShellEuclideanUnitSphereNonempty :
    Nonempty EuclideanUnitSphere :=
  ⟨euclideanShellDirection⟩

structure TwoShellSphericalLaw (Omega : Type*) [MeasurableSpace Omega] where
  angularLaw : ProbabilityMeasure Omega
  nearRadius : Real
  farRadius : Real
  nearRadius_pos : 0 < nearRadius
  farRadius_pos : 0 < farRadius
  nearRadius_lt_farRadius : nearRadius < farRadius
  farWeight : Real
  farWeight_pos : 0 < farWeight
  farWeight_lt_one : farWeight < 1

def TwoShellSphericalLaw.eventProbability
    {Omega : Type*} [MeasurableSpace Omega]
    (law : TwoShellSphericalLaw Omega) (event : Real → Set Omega) : Real :=
  (1 - law.farWeight) * (law.angularLaw : Measure Omega).real
      (event law.nearRadius) +
    law.farWeight * (law.angularLaw : Measure Omega).real
      (event law.farRadius)

theorem exists_positive_twoShell_reversal
    {a b c : Real} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ epsilon : Real,
      0 < epsilon ∧ epsilon < 1 ∧
      0 < (1 - epsilon) * a + epsilon * b ∧
      0 < epsilon * c ∧
      epsilon * c < (1 - epsilon) * a + epsilon * b := by
  let epsilon : Real := a / (2 * (a + c))
  have hac : 0 < a + c := by linarith
  have hden : 0 < 2 * (a + c) := by positivity
  have hepsilonPos : 0 < epsilon := by
    exact div_pos ha hden
  have hepsilonLt : epsilon < 1 := by
    exact (div_lt_one hden).2 (by linarith)
  have hhalf : epsilon * (a + c) = a / 2 := by
    dsimp [epsilon]
    field_simp [ne_of_gt hac]
  have heb : 0 < epsilon * b := mul_pos hepsilonPos hb
  have hec : 0 < epsilon * c := mul_pos hepsilonPos hc
  have hnear : 0 < (1 - epsilon) * a :=
    mul_pos (sub_pos.mpr hepsilonLt) ha
  refine ⟨epsilon, hepsilonPos, hepsilonLt, ?_, hec, ?_⟩
  · linarith
  · nlinarith [hhalf]

def euclideanFarFirstPoint : Disruption :=
  { a := 0, b := 5, c := 12, d := 0, e := 8 }

def euclideanFarSecondPoint : Disruption :=
  { a := 10, b := 0, c := 6, d := -9, e := -4 }

noncomputable def euclideanFarRadius : Real := Real.sqrt 233

theorem euclideanFarRadius_pos : 0 < euclideanFarRadius := by
  norm_num [euclideanFarRadius]

theorem euclideanFarRadius_sq : euclideanFarRadius ^ 2 = 233 := by
  norm_num [euclideanFarRadius]

theorem euclideanFarFirst_geometry :
    euclideanSquared euclideanFarFirstPoint = 233 ∧
      firstSelectedStrict euclideanFarFirstPoint := by
  constructor <;> norm_num [euclideanSquared, euclideanFarFirstPoint,
    firstSelectedStrict]

theorem euclideanFarSecond_geometry :
    euclideanSquared euclideanFarSecondPoint = 233 ∧
      secondSelectedStrict euclideanFarSecondPoint := by
  constructor <;> norm_num [euclideanSquared, euclideanFarSecondPoint,
    secondSelectedStrict]

theorem euclideanFarFirst_norm :
    ‖euclideanOfDisruption euclideanFarFirstPoint‖ = euclideanFarRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) euclideanFarRadius_pos.le).mp
  rw [← euclideanSquared_disruptionOfEuclidean]
  simp only [disruptionOfEuclidean_euclideanOfDisruption]
  rw [euclideanFarRadius_sq]
  exact euclideanFarFirst_geometry.1

theorem euclideanFarSecond_norm :
    ‖euclideanOfDisruption euclideanFarSecondPoint‖ = euclideanFarRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) euclideanFarRadius_pos.le).mp
  rw [← euclideanSquared_disruptionOfEuclidean]
  simp only [disruptionOfEuclidean_euclideanOfDisruption]
  rw [euclideanFarRadius_sq]
  exact euclideanFarSecond_geometry.1

def euclideanFarFirstDirection : EuclideanUnitSphere :=
  ⟨euclideanFarRadius⁻¹ • euclideanOfDisruption euclideanFarFirstPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul, euclideanFarFirst_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr euclideanFarRadius_pos)]
    exact inv_mul_cancel₀ euclideanFarRadius_pos.ne'⟩

def euclideanFarSecondDirection : EuclideanUnitSphere :=
  ⟨euclideanFarRadius⁻¹ • euclideanOfDisruption euclideanFarSecondPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul, euclideanFarSecond_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr euclideanFarRadius_pos)]
    exact inv_mul_cancel₀ euclideanFarRadius_pos.ne'⟩

theorem euclideanFarFirstDirection_mem :
    euclideanFarFirstDirection ∈
      euclideanFirstDirectionEvent euclideanFarRadius := by
  change firstSelectedStrict (disruptionOfEuclidean
    (euclideanFarRadius • (euclideanFarRadius⁻¹ •
      euclideanOfDisruption euclideanFarFirstPoint)))
  simpa [smul_smul, mul_inv_cancel₀ euclideanFarRadius_pos.ne'] using
    euclideanFarFirst_geometry.2

theorem euclideanFarSecondDirection_mem :
    euclideanFarSecondDirection ∈
      euclideanSecondDirectionEvent euclideanFarRadius := by
  change secondSelectedStrict (disruptionOfEuclidean
    (euclideanFarRadius • (euclideanFarRadius⁻¹ •
      euclideanOfDisruption euclideanFarSecondPoint)))
  simpa [smul_smul, mul_inv_cancel₀ euclideanFarRadius_pos.ne'] using
    euclideanFarSecond_geometry.2

theorem euclideanSecondDirectionEvent_isOpen (radius : Real) :
    IsOpen (euclideanSecondDirectionEvent radius) := by
  unfold euclideanSecondDirectionEvent secondSelectedStrict disruptionOfEuclidean
  change IsOpen ({direction : EuclideanUnitSphere |
      -3 < (radius • (direction : EuclideanFive)) 2} ∩
    ({direction : EuclideanUnitSphere |
      14 < (radius • (direction : EuclideanFive)) 2 -
        (radius • (direction : EuclideanFive)) 3} ∩
    {direction : EuclideanUnitSphere |
      15 < -(radius • (direction : EuclideanFive)) 3 -
        2 * (radius • (direction : EuclideanFive)) 4}))
  refine (isOpen_lt continuous_const ?_).inter
    ((isOpen_lt continuous_const ?_).inter
      (isOpen_lt continuous_const ?_)) <;> fun_prop

theorem euclideanFarEvents_positive :
    0 < (euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanFirstDirectionEvent euclideanFarRadius) ∧
      0 < (euclideanSphericalLaw : Measure EuclideanUnitSphere)
        (euclideanSecondDirectionEvent euclideanFarRadius) := by
  constructor
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (euclideanFirstDirectionEvent_isOpen euclideanFarRadius)
      ⟨euclideanFarFirstDirection, euclideanFarFirstDirection_mem⟩
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (euclideanSecondDirectionEvent_isOpen euclideanFarRadius)
      ⟨euclideanFarSecondDirection, euclideanFarSecondDirection_mem⟩

def frobeniusFarFirstPoint : Disruption :=
  { a := 0, b := 5, c := 0, d := 0, e := 8 }

def frobeniusFarSecondPoint : Disruption :=
  { a := 2, b := 0, c := 6, d := -9, e := -4 }

noncomputable def frobeniusFarRadius : Real := Real.sqrt 153

theorem frobeniusFarRadius_pos : 0 < frobeniusFarRadius := by
  norm_num [frobeniusFarRadius]

theorem frobeniusFarRadius_sq : frobeniusFarRadius ^ 2 = 153 := by
  norm_num [frobeniusFarRadius]

theorem frobeniusFarFirst_geometry :
    frobeniusSquared frobeniusFarFirstPoint = 153 ∧
      firstSelectedStrict frobeniusFarFirstPoint := by
  constructor <;> norm_num [frobeniusSquared, frobeniusFarFirstPoint,
    firstSelectedStrict]

theorem frobeniusFarSecond_geometry :
    frobeniusSquared frobeniusFarSecondPoint = 153 ∧
      secondSelectedStrict frobeniusFarSecondPoint := by
  constructor <;> norm_num [frobeniusSquared, frobeniusFarSecondPoint,
    secondSelectedStrict]

theorem frobeniusFarFirst_norm :
    ‖frobeniusOfDisruption frobeniusFarFirstPoint‖ = frobeniusFarRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) frobeniusFarRadius_pos.le).mp
  rw [← frobeniusSquared_disruptionOfFrobenius]
  simp only [disruptionOfFrobenius_frobeniusOfDisruption]
  rw [frobeniusFarRadius_sq]
  exact frobeniusFarFirst_geometry.1

theorem frobeniusFarSecond_norm :
    ‖frobeniusOfDisruption frobeniusFarSecondPoint‖ = frobeniusFarRadius := by
  apply (sq_eq_sq₀ (norm_nonneg _) frobeniusFarRadius_pos.le).mp
  rw [← frobeniusSquared_disruptionOfFrobenius]
  simp only [disruptionOfFrobenius_frobeniusOfDisruption]
  rw [frobeniusFarRadius_sq]
  exact frobeniusFarSecond_geometry.1

def frobeniusFarFirstDirection : EuclideanUnitSphere :=
  ⟨frobeniusFarRadius⁻¹ • frobeniusOfDisruption frobeniusFarFirstPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul, frobeniusFarFirst_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr frobeniusFarRadius_pos)]
    exact inv_mul_cancel₀ frobeniusFarRadius_pos.ne'⟩

def frobeniusFarSecondDirection : EuclideanUnitSphere :=
  ⟨frobeniusFarRadius⁻¹ • frobeniusOfDisruption frobeniusFarSecondPoint, by
    simp only [mem_sphere, dist_zero_right, norm_smul, frobeniusFarSecond_norm]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr frobeniusFarRadius_pos)]
    exact inv_mul_cancel₀ frobeniusFarRadius_pos.ne'⟩

theorem frobeniusFarFirstDirection_mem :
    frobeniusFarFirstDirection ∈
      frobeniusFirstDirectionEvent frobeniusFarRadius := by
  change firstSelectedStrict (disruptionOfFrobenius
    (frobeniusFarRadius • (frobeniusFarRadius⁻¹ •
      frobeniusOfDisruption frobeniusFarFirstPoint)))
  simpa [smul_smul, mul_inv_cancel₀ frobeniusFarRadius_pos.ne'] using
    frobeniusFarFirst_geometry.2

theorem frobeniusFarSecondDirection_mem :
    frobeniusFarSecondDirection ∈
      frobeniusSecondDirectionEvent frobeniusFarRadius := by
  change secondSelectedStrict (disruptionOfFrobenius
    (frobeniusFarRadius • (frobeniusFarRadius⁻¹ •
      frobeniusOfDisruption frobeniusFarSecondPoint)))
  simpa [smul_smul, mul_inv_cancel₀ frobeniusFarRadius_pos.ne'] using
    frobeniusFarSecond_geometry.2

theorem frobeniusSecondDirectionEvent_isOpen (radius : Real) :
    IsOpen (frobeniusSecondDirectionEvent radius) := by
  unfold frobeniusSecondDirectionEvent secondSelectedStrict
    disruptionOfFrobenius
  change IsOpen ({direction : EuclideanUnitSphere |
      -3 < (radius • (direction : EuclideanFive)) 2} ∩
    ({direction : EuclideanUnitSphere |
      14 < (radius • (direction : EuclideanFive)) 2 -
        (radius • (direction : EuclideanFive)) 3} ∩
    {direction : EuclideanUnitSphere |
      15 < -(radius • (direction : EuclideanFive)) 3 -
        2 * ((radius • (direction : EuclideanFive)) 4 / Real.sqrt 2)}))
  refine (isOpen_lt continuous_const ?_).inter
    ((isOpen_lt continuous_const ?_).inter
      (isOpen_lt continuous_const ?_)) <;> fun_prop

theorem frobeniusFarEvents_positive :
    0 < (frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusFirstDirectionEvent frobeniusFarRadius) ∧
      0 < (frobeniusSphericalLaw : Measure EuclideanUnitSphere)
        (frobeniusSecondDirectionEvent frobeniusFarRadius) := by
  constructor
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (frobeniusFirstDirectionEvent_isOpen frobeniusFarRadius)
      ⟨frobeniusFarFirstDirection, frobeniusFarFirstDirection_mem⟩
  · exact haarSphereProbability_open_pos (volume : Measure EuclideanFive)
      (frobeniusSecondDirectionEvent_isOpen frobeniusFarRadius)
      ⟨frobeniusFarSecondDirection, frobeniusFarSecondDirection_mem⟩

theorem sel_f2_common_twoShell_positive_reversal_euclidean :
    ∃ law : TwoShellSphericalLaw EuclideanUnitSphere,
      law.angularLaw = euclideanSphericalLaw ∧
      law.nearRadius = euclideanShellRadius ∧
      law.farRadius = euclideanFarRadius ∧
      0 < law.eventProbability euclideanFirstDirectionEvent ∧
      0 < law.eventProbability euclideanSecondDirectionEvent ∧
      law.eventProbability euclideanSecondDirectionEvent <
        law.eventProbability euclideanFirstDirectionEvent := by
  let mu : Measure EuclideanUnitSphere := euclideanSphericalLaw
  let a : Real := mu.real (euclideanFirstDirectionEvent euclideanShellRadius)
  let b : Real := mu.real (euclideanFirstDirectionEvent euclideanFarRadius)
  let c : Real := mu.real (euclideanSecondDirectionEvent euclideanFarRadius)
  have ha : 0 < a := by
    exact ENNReal.toReal_pos sel_f2_commonlaw_euclidean.2.ne'
      (measure_ne_top mu _)
  have hb : 0 < b := by
    exact ENNReal.toReal_pos euclideanFarEvents_positive.1.ne'
      (measure_ne_top mu _)
  have hc : 0 < c := by
    exact ENNReal.toReal_pos euclideanFarEvents_positive.2.ne'
      (measure_ne_top mu _)
  obtain ⟨epsilon, hepsilonPos, hepsilonLt, hfirst, hsecond, horder⟩ :=
    exists_positive_twoShell_reversal ha hb hc
  let law : TwoShellSphericalLaw EuclideanUnitSphere :=
    { angularLaw := euclideanSphericalLaw
      nearRadius := euclideanShellRadius
      farRadius := euclideanFarRadius
      nearRadius_pos := euclideanShellRadius_pos
      farRadius_pos := euclideanFarRadius_pos
      nearRadius_lt_farRadius := by
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      farWeight := epsilon
      farWeight_pos := hepsilonPos
      farWeight_lt_one := hepsilonLt }
  refine ⟨law, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simpa [TwoShellSphericalLaw.eventProbability, law, mu, a, b] using hfirst
  · have hnearZero : mu.real
        (euclideanSecondDirectionEvent euclideanShellRadius) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top mu _)).2
        sel_f2_commonlaw_euclidean.1
    simpa [TwoShellSphericalLaw.eventProbability, law, mu, c, hnearZero] using
      hsecond
  · have hnearZero : mu.real
        (euclideanSecondDirectionEvent euclideanShellRadius) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top mu _)).2
        sel_f2_commonlaw_euclidean.1
    simpa [TwoShellSphericalLaw.eventProbability, law, mu, a, b, c,
      hnearZero] using horder

theorem sel_f2_common_twoShell_positive_reversal_frobenius :
    ∃ law : TwoShellSphericalLaw EuclideanUnitSphere,
      law.angularLaw = frobeniusSphericalLaw ∧
      law.nearRadius = frobeniusShellRadius ∧
      law.farRadius = frobeniusFarRadius ∧
      0 < law.eventProbability frobeniusFirstDirectionEvent ∧
      0 < law.eventProbability frobeniusSecondDirectionEvent ∧
      law.eventProbability frobeniusSecondDirectionEvent <
        law.eventProbability frobeniusFirstDirectionEvent := by
  let mu : Measure EuclideanUnitSphere := frobeniusSphericalLaw
  let a : Real := mu.real (frobeniusFirstDirectionEvent frobeniusShellRadius)
  let b : Real := mu.real (frobeniusFirstDirectionEvent frobeniusFarRadius)
  let c : Real := mu.real (frobeniusSecondDirectionEvent frobeniusFarRadius)
  have ha : 0 < a := by
    exact ENNReal.toReal_pos sel_f2_commonlaw_frobenius.2.ne'
      (measure_ne_top mu _)
  have hb : 0 < b := by
    exact ENNReal.toReal_pos frobeniusFarEvents_positive.1.ne'
      (measure_ne_top mu _)
  have hc : 0 < c := by
    exact ENNReal.toReal_pos frobeniusFarEvents_positive.2.ne'
      (measure_ne_top mu _)
  obtain ⟨epsilon, hepsilonPos, hepsilonLt, hfirst, hsecond, horder⟩ :=
    exists_positive_twoShell_reversal ha hb hc
  let law : TwoShellSphericalLaw EuclideanUnitSphere :=
    { angularLaw := frobeniusSphericalLaw
      nearRadius := frobeniusShellRadius
      farRadius := frobeniusFarRadius
      nearRadius_pos := frobeniusShellRadius_pos
      farRadius_pos := frobeniusFarRadius_pos
      nearRadius_lt_farRadius := by
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      farWeight := epsilon
      farWeight_pos := hepsilonPos
      farWeight_lt_one := hepsilonLt }
  refine ⟨law, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simpa [TwoShellSphericalLaw.eventProbability, law, mu, a, b] using hfirst
  · have hnearZero : mu.real
        (frobeniusSecondDirectionEvent frobeniusShellRadius) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top mu _)).2
        sel_f2_commonlaw_frobenius.1
    simpa [TwoShellSphericalLaw.eventProbability, law, mu, c, hnearZero] using
      hsecond
  · have hnearZero : mu.real
        (frobeniusSecondDirectionEvent frobeniusShellRadius) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top mu _)).2
        sel_f2_commonlaw_frobenius.1
    simpa [TwoShellSphericalLaw.eventProbability, law, mu, a, b, c,
      hnearZero] using horder

theorem sel_f2_common_twoShell_positive_reversal :
    (∃ law : TwoShellSphericalLaw EuclideanUnitSphere,
      law.angularLaw = euclideanSphericalLaw ∧
      0 < law.eventProbability euclideanFirstDirectionEvent ∧
      0 < law.eventProbability euclideanSecondDirectionEvent ∧
      law.eventProbability euclideanSecondDirectionEvent <
        law.eventProbability euclideanFirstDirectionEvent) ∧
    (∃ law : TwoShellSphericalLaw EuclideanUnitSphere,
      law.angularLaw = frobeniusSphericalLaw ∧
      0 < law.eventProbability frobeniusFirstDirectionEvent ∧
      0 < law.eventProbability frobeniusSecondDirectionEvent ∧
      law.eventProbability frobeniusSecondDirectionEvent <
        law.eventProbability frobeniusFirstDirectionEvent) := by
  constructor
  · obtain ⟨law, hangular, hnear, hfar, hfirst, hsecond, horder⟩ :=
      sel_f2_common_twoShell_positive_reversal_euclidean
    exact ⟨law, hangular, hfirst, hsecond, horder⟩
  · obtain ⟨law, hangular, hnear, hfar, hfirst, hsecond, horder⟩ :=
      sel_f2_common_twoShell_positive_reversal_frobenius
    exact ⟨law, hangular, hfirst, hsecond, horder⟩

end

end PhonologicalCalculus.Selection
end PhonologicalCalculus_Selection_TwoShellReversal

section PhonologicalCalculus_Application_SourceFacing
namespace PhonologicalCalculus.Application

open Filter
open MeasureTheory
open scoped Topology

noncomputable section

local instance sourceFacingEuclideanFiveMeasurableSpace :
    MeasurableSpace Selection.EuclideanFive :=
  borel Selection.EuclideanFive

local instance sourceFacingEuclideanFiveBorelSpace :
    BorelSpace Selection.EuclideanFive :=
  ⟨rfl⟩

local instance sourceFacingEuclideanUnitSphereNonempty :
    Nonempty Selection.EuclideanUnitSphere :=
  ⟨Selection.euclideanShellDirection⟩

theorem goldrickDaland_sel_f2_source_matchedPremises :
    Selection.bilinear Selection.firstInput
        Selection.counterexampleFaithfulness Selection.firstOutput = 20 ∧
      Selection.bilinear Selection.secondInput
        Selection.counterexampleFaithfulness Selection.jointOutput = 20 ∧
      Selection.bilinear Selection.firstInput
        Selection.counterexampleFaithfulness Selection.jointOutput = 3 ∧
      Selection.bilinear Selection.secondInput
        Selection.counterexampleFaithfulness Selection.firstOutput = 3 ∧
      Selection.bilinear Selection.firstOutput
        Selection.counterexampleMarkedness Selection.firstOutput = 0 ∧
      Selection.bilinear Selection.jointOutput
        Selection.counterexampleMarkedness Selection.jointOutput = -2 ∧
      (19 : ℤ) > 15 ∧
      (1 : ℤ) ^ 2 + 2 ^ 2 = 5 ∧
      ((-1 : ℤ) ^ 2 + (-2 : ℤ) ^ 2 = 5) :=
  Selection.matchedPairPremises

theorem goldrickDaland_sel_f2_source_contrastPreservation :
    Selection.firstInput ≠ Selection.secondInput ∧
      Selection.firstOutput ≠ Selection.jointOutput := by
  decide

theorem goldrickDaland_sel_f2_source_scores :
    Selection.scoreRow Selection.firstInput = [0, 20, -17, 1] ∧
      Selection.scoreRow Selection.secondInput = [0, 3, 17, 18] ∧
      (20 : ℤ) > 0 ∧ 20 > -17 ∧ 20 > 1 ∧
      (18 : ℤ) > 0 ∧ 18 > 3 ∧ 18 > 17 :=
  Selection.sel_f2_scores_01

theorem goldrickDaland_sel_f2_source_euclidean :
    Selection.firstSelectedClosure Selection.euclideanFirstProjection ∧
      Selection.euclideanSquared Selection.euclideanFirstProjection = 361 / 5 ∧
      (∀ point, Selection.firstSelectedClosure point →
        361 / 5 ≤ Selection.euclideanSquared point) ∧
      Selection.secondSelectedClosure Selection.euclideanSecondProjection ∧
      Selection.euclideanSquared Selection.euclideanSecondProjection = 1010 / 9 ∧
      (∀ point, Selection.secondSelectedClosure point →
        1010 / 9 ≤ Selection.euclideanSquared point) ∧
      1010 / 9 - 361 / 5 = 1801 / 45 ∧
      (0 : ℝ) < 16 / 9 ∧ (0 : ℝ) < 55 / 9 :=
  Selection.sel_f2_euclidean_02

theorem goldrickDaland_sel_f2_source_frobenius :
    Selection.firstSelectedClosure Selection.frobeniusFirstProjection ∧
      Selection.frobeniusSquared Selection.frobeniusFirstProjection = 361 / 3 ∧
      (∀ point, Selection.firstSelectedClosure point →
        361 / 3 ≤ Selection.frobeniusSquared point) ∧
      Selection.secondSelectedClosure Selection.frobeniusSecondProjection ∧
      Selection.frobeniusSquared Selection.frobeniusSecondProjection = 618 / 5 ∧
      (∀ point, Selection.secondSelectedClosure point →
        618 / 5 ≤ Selection.frobeniusSquared point) ∧
      618 / 5 - 361 / 3 = 49 / 15 :=
  Selection.sel_f2_frobenius_03

theorem goldrickDaland_sel_f2_source_commonLaw :
    ((Selection.euclideanSphericalLaw :
          MeasureTheory.Measure Selection.EuclideanUnitSphere)
        (Selection.euclideanSecondDirectionEvent
          Selection.euclideanShellRadius) = 0 ∧
      0 < (Selection.euclideanSphericalLaw :
          MeasureTheory.Measure Selection.EuclideanUnitSphere)
        (Selection.euclideanFirstDirectionEvent
          Selection.euclideanShellRadius)) ∧
    ((Selection.frobeniusSphericalLaw :
          MeasureTheory.Measure Selection.EuclideanUnitSphere)
        (Selection.frobeniusSecondDirectionEvent
          Selection.frobeniusShellRadius) = 0 ∧
      0 < (Selection.frobeniusSphericalLaw :
          MeasureTheory.Measure Selection.EuclideanUnitSphere)
        (Selection.frobeniusFirstDirectionEvent
          Selection.frobeniusShellRadius)) :=
  Selection.sel_f2_commonlaw_04

theorem goldrickDaland_sel_f2_source_twoShellPositiveReversal :
    (∃ law : Selection.TwoShellSphericalLaw Selection.EuclideanUnitSphere,
      law.angularLaw = Selection.euclideanSphericalLaw ∧
      0 < law.eventProbability Selection.euclideanFirstDirectionEvent ∧
      0 < law.eventProbability Selection.euclideanSecondDirectionEvent ∧
      law.eventProbability Selection.euclideanSecondDirectionEvent <
        law.eventProbability Selection.euclideanFirstDirectionEvent) ∧
    (∃ law : Selection.TwoShellSphericalLaw Selection.EuclideanUnitSphere,
      law.angularLaw = Selection.frobeniusSphericalLaw ∧
      0 < law.eventProbability Selection.frobeniusFirstDirectionEvent ∧
      0 < law.eventProbability Selection.frobeniusSecondDirectionEvent ∧
      law.eventProbability Selection.frobeniusSecondDirectionEvent <
        law.eventProbability Selection.frobeniusFirstDirectionEvent) :=
  Selection.sel_f2_common_twoShell_positive_reversal

end
end PhonologicalCalculus.Application
end PhonologicalCalculus_Application_SourceFacing

#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_matchedPremises
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_contrastPreservation
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_scores
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_euclidean
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_frobenius
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_commonLaw
#print axioms PhonologicalCalculus.Application.goldrickDaland_sel_f2_source_twoShellPositiveReversal
