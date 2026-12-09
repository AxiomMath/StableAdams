module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Functorial
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# The graded Bousfield–Friedlander replacement of the base

First stage of the rigid-section Reedy replacement: the base `𝓑 = E^{0}` is replaced functorially **over `𝒩`**.

* `push_fromZero`, `grade_point`: the basepoint has grade `0`;
* **`gradeHom G : E ⟶ 𝒩`**: the actual grading as a map of Γ-spaces; `gradeHom_natural` (graded maps commute with it);
* `GradedGamma.ofNat`, `gradeHom_ofNat`: a Γ-space over `𝒩` is a graded Γ-space, and the round trip is the identity;
* **`bfGraded G`**: the middle object of the functorial BF factorization `bfFactTriv` (BF cofibration ∩ BF
  weak, BF fibration) of `gradeHom G`, graded by its second factor. `bfEta`, `bfMap` give the unit and the
  functoriality (`bfMap_id`, `bfMap_comp`, `bfEta_natural`);
* **`bfEta_cof_weak`**: the unit is a BF cofibration and a BF weak map;
* **`bfGraded_grade_fib`**: the replaced grading `Ĝ → 𝒩` is a BF fibration.

Correction to the paper step: the paper factors `𝓑 → ∗` and asserts that the grading of the replacement is "well
defined by that of `𝓑`". In general a factorization of `𝓑 → ∗` carries no map to `𝒩`, so here the grading map
`𝓑 → 𝒩` itself is factored. Fibrancy of the replaced base then reduces to BF fibrancy of the discrete `𝒩` composed
with `bfGraded_grade_fib`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

theorem push_fromZero {Y : FinPt} (a : MonoidGamma.Vec ℕ (FinPt.of 0)) :
    MonoidGamma.push (FinPt.fromZero Y) a = ⟨fun _ => 0, rfl⟩ := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [MonoidGamma.push, hs]
  · simp only [MonoidGamma.push, hs, ite_false, FinPt.fromZero]
    exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (Ne.symm hs)

/-- The grade of the basepoint is `0`. -/
theorem grade_point (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    G.grade n K ((G.E.obj.obj (FinPt.of n)).obj K).point = ⟨fun _ => 0, rfl⟩ := by
  rw [← G.E.act_point (FinPt.fromZero (FinPt.of n)) K, G.grade_act, push_fromZero]

/-- The discrete Γ-space `𝒩` of grades, in universe `u`. -/
abbrev natU : GammaSpace.{u} := MonoidGamma.gammaSpace (ULift.{u} ℕ)

/-- Grades lifted to universe `u`. -/
def upV {X : FinPt} (a : MonoidGamma.Vec ℕ X) : MonoidGamma.Vec (ULift.{u} ℕ) X :=
  ⟨fun i => ULift.up (a.1 i), congrArg ULift.up a.2⟩

/-- Grades lowered from universe `u`. -/
def downV {X : FinPt} (a : MonoidGamma.Vec (ULift.{u} ℕ) X) : MonoidGamma.Vec ℕ X :=
  ⟨fun i => (a.1 i).down, congrArg ULift.down a.2⟩

theorem upV_downV {X : FinPt} (a : MonoidGamma.Vec (ULift.{u} ℕ) X) : upV (downV a) = a := rfl

theorem upV_push {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    upV.{u} (MonoidGamma.push f a) = MonoidGamma.push f (upV.{u} a) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [MonoidGamma.push, hs, upV]; rfl
  · apply ULift.ext
    simp only [upV, MonoidGamma.push, hs, ite_false]
    exact (map_sum (AddEquiv.ulift (α := ℕ)) _ _).symm

theorem downV_push {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec (ULift.{u} ℕ) X) :
    downV (MonoidGamma.push f a) = MonoidGamma.push f (downV a) := by
  have h := upV_push.{u} f (downV a)
  rw [upV_downV] at h
  rw [← h]
  rfl

/-- **The grading as a map of Γ-spaces** `E → 𝒩`. -/
def gradeHom (G : GradedGamma.{u}) : G.E ⟶ natU :=
  ObjectProperty.homMk
    { app := fun X =>
        { app := fun K => ⟨fun x => upV (G.grade X.n K x), by rw [grade_point]; rfl⟩
          naturality := fun _ _ θ => Pointed.Hom.ext (funext fun x => congrArg upV (G.grade_map X.n θ x)) }
      naturality := fun _ _ d => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        (congrArg upV (G.grade_act d K x)).trans (upV_push d _))) }

theorem gradeHom_apply (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    (((gradeHom G).hom.app (FinPt.of n)).app K).toFun x = upV (G.grade n K x) := rfl

/-- Graded maps commute with the gradings. -/
theorem gradeHom_natural {G G' : GradedGamma.{u}} (φ : GradedHom G G') : φ.f ≫ gradeHom G' = gradeHom G :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun x => congrArg upV (φ.grade_f X.n K x)))))

/-- **A Γ-space over `𝒩` as a graded Γ-space.** -/
def GradedGamma.ofNat (E : GammaSpace.{u}) (g : E ⟶ natU) : GradedGamma.{u} where
  E := E
  grade n K x := downV (((g.hom.app (FinPt.of n)).app K).toFun x)
  grade_map n _ _ θ x := congrArg downV (congrFun (congrArg Pointed.Hom.toFun ((g.hom.app (FinPt.of n)).naturality θ)) x)
  grade_act d K x := (congrArg downV (congrFun (congrArg Pointed.Hom.toFun
    (congrArg (fun t => NatTrans.app t K) (g.hom.naturality d))) x)).trans (downV_push d _)

theorem gradeHom_ofNat (E : GammaSpace.{u}) (g : E ⟶ natU) : gradeHom (GradedGamma.ofNat E g) = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => rfl)))


/-! ### The graded BF replacement of a graded Γ-space -/

open StableAdams.SectionedFibrationClassification.BFGamma

/-- The grading map as an arrow `E → 𝒩`. -/
abbrev gradeArrow (G : GradedGamma.{u}) : Arrow GammaSpace.{u} := Arrow.mk (gradeHom G)

/-- A graded map as a morphism of grading arrows (identity on `𝒩`). -/
def gradeArrowMap {G G' : GradedGamma.{u}} (φ : GradedHom G G') : gradeArrow G ⟶ gradeArrow G' :=
  Arrow.homMk φ.f (𝟙 _) (by simp [gradeHom_natural φ])

/-- **The graded BF replacement** `Ĝ`: the middle object of the BF (weak cofibration, fibration) factorization of
the grading `E → 𝒩`, graded by the second factor. -/
def bfGraded (G : GradedGamma.{u}) : GradedGamma.{u} :=
  GradedGamma.ofNat (bfFactTriv.Z.obj (gradeArrow G)) (bfFactTriv.p.app (gradeArrow G))

/-- The unit `G → Ĝ`, a graded map. -/
def bfEta (G : GradedGamma.{u}) : GradedHom G (bfGraded G) where
  f := bfFactTriv.i.app (gradeArrow G)
  grade_f n K x := by
    change downV (((((bfFactTriv.i.app (gradeArrow G)) ≫ bfFactTriv.p.app (gradeArrow G)).hom.app (FinPt.of n)).app K).toFun x) = _
    rw [bfFactTriv.fac_app]
    rfl

/-- The replacement of a graded map. -/
def bfMap {G G' : GradedGamma.{u}} (φ : GradedHom G G') : GradedHom (bfGraded G) (bfGraded G') where
  f := bfFactTriv.Z.map (gradeArrowMap φ)
  grade_f n K x := by
    change downV ((((bfFactTriv.Z.map (gradeArrowMap φ) ≫ bfFactTriv.p.app (gradeArrow G')).hom.app (FinPt.of n)).app K).toFun x) = _
    rw [bfFactTriv.p.naturality]
    rfl

theorem bfMap_id (G : GradedGamma.{u}) : bfMap (GradedHom.id G) = GradedHom.id (bfGraded G) := by
  ext : 1
  change bfFactTriv.Z.map (gradeArrowMap (GradedHom.id G)) = 𝟙 _
  rw [show gradeArrowMap (GradedHom.id G) = 𝟙 (gradeArrow G) by ext <;> rfl]
  exact bfFactTriv.Z.map_id _

theorem bfMap_comp {G G' G'' : GradedGamma.{u}} (φ : GradedHom G G') (ψ : GradedHom G' G'') :
    bfMap (φ.comp ψ) = (bfMap φ).comp (bfMap ψ) := by
  ext : 1
  change bfFactTriv.Z.map (gradeArrowMap (φ.comp ψ)) = bfFactTriv.Z.map (gradeArrowMap φ) ≫ bfFactTriv.Z.map (gradeArrowMap ψ)
  rw [← Functor.map_comp]
  congr 1

/-- **The unit is natural.** -/
theorem bfEta_natural {G G' : GradedGamma.{u}} (φ : GradedHom G G') :
    φ.comp (bfEta G') = (bfEta G).comp (bfMap φ) := by
  ext : 1
  exact (bfFactTriv.i.naturality (gradeArrowMap φ))

/-- **The unit is a BF cofibration and a BF weak map.** -/
theorem bfEta_cof_weak (G : GradedGamma.{u}) : BFCof (bfEta G).f ∧ BFWeak (bfEta G).f :=
  bfFactTriv.hi (gradeArrow G)

/-- **The replaced grading `Ĝ → 𝒩` is a BF fibration.** -/
theorem bfGraded_grade_fib (G : GradedGamma.{u}) : BFFib (gradeHom (bfGraded G)) := by
  have h := gradeHom_ofNat (bfFactTriv.Z.obj (gradeArrow G)) (bfFactTriv.p.app (gradeArrow G))
  unfold bfGraded
  rw [h]
  exact bfFactTriv.hp (gradeArrow G)

end StableAdams.ArithmeticFractureSquare.RigidReedyU
