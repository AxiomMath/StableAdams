module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberLiftScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.HomotopyFiberMap
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.ReturnPath
public import StableAdams.Tactic.Extensions

@[expose] public section

/-! A geometric comparison of strict endpoints and concrete mapping-path returns. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

private def remainingPathTime : C(I × I, I) :=
  ⟨fun z => projI ((z.1 : ℝ) + (1 - (z.1 : ℝ)) * max 0 (2 * (z.2 : ℝ) - 1)), by fun_prop⟩

private theorem remainingPathTime_start (r : I) : remainingPathTime (r, 0) = r := by
  change projI ((r : ℝ) + (1 - (r : ℝ)) * max 0 (2 * ((0 : I) : ℝ) - 1)) = r
  rw [Set.Icc.coe_zero, mul_zero, zero_sub, max_eq_left (by norm_num : -(1 : ℝ) ≤ 0),
    mul_zero, add_zero, projI_eq rfl]

private theorem remainingPathTime_end (r : I) : remainingPathTime (r, 1) = 1 := by
  change projI ((r : ℝ) + (1 - (r : ℝ)) * max 0 (2 * ((1 : I) : ℝ) - 1)) = 1
  rw [Set.Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, max_eq_right zero_le_one,
    mul_one, add_sub_cancel, projI_one_eq]

private theorem remainingPathTime_last (t : I) : remainingPathTime (1, t) = 1 := by
  change projI (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * max 0 (2 * (t : ℝ) - 1)) = 1
  rw [Set.Icc.coe_one, sub_self, zero_mul, add_zero, projI_one_eq]

private theorem remainingPathTime_first (t : I) :
    remainingPathTime (0, t) =
      if (t : ℝ) * 2 ≤ 1 then 0 else projI ((t : ℝ) * 2 - 1) := by
  change projI (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * max 0 (2 * (t : ℝ) - 1)) = _
  rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_add, mul_comm 2]
  split_ifs with h
  · rw [max_eq_left (by linarith), projI_zero_eq]
  · rw [max_eq_right (by linarith)]

/-- Move along the supplied lift while attaching the remainder of the same
path. This compares the exact constant-path image of its strict endpoint
to the appended-path representative on the homotopy fibre. -/
def fibreLiftEndpoint_toHomotopy_homotopy {X E B : TopCat.{u}} (p : E ⟶ B)
    {x y : B} (γ : Path x y) (L : C(X × I, E)) (hL : ∀ z, p (L z) = γ z.2)
    (f : X ⟶ fiberTop p x) (h₀ : ∀ z, L (z, 0) = (f z).val) :
    ((homotopyFibrePathEndpoint p γ).hom.comp ((strictHomotopyFibreMap p x).comp f.hom)).Homotopy
      ((strictHomotopyFibreMap p y).comp (fibreLiftEndpoint p γ L hL).hom) := by
  let a : C(I × X, E) := L.comp ⟨Prod.swap, continuous_swap⟩
  let k : C((I × X) × I, B) :=
    γ.toContinuousMap.comp (remainingPathTime.comp ⟨fun z => (z.1.1, z.2), by fun_prop⟩)
  have hstart (z : I × X) : k (z, 0) = p (a z) := by
    change γ (remainingPathTime (z.1, 0)) = p (L (z.2, z.1))
    rw [remainingPathTime_start, hL]
  let u := mappingPathMk p.hom a k hstart
  have hend (z : I × X) : endpointMap p.hom (u z) = y :=
    (congrArg γ (remainingPathTime_end z.1)).trans γ.target
  refine {
    toFun := fun z => ⟨u z, hend z⟩
    continuous_toFun := u.continuous.subtype_mk _
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
  }
  · apply Subtype.ext
    refine mappingPath_ext (h₀ z) ?_
    intro t
    let z' : fiberTop (TopCat.ofHom (endpointMap p.hom)) x := strictHomotopyFibreMap p x (f z)
    change γ (remainingPathTime (0, t)) = (homotopyFibrePathEndpoint p γ z').val.val.2 t
    rw [remainingPathTime_first, homotopyFibrePathEndpoint_apply_snd p γ z' t]
    split_ifs
    · exact γ.source.trans (f z).property.symm
    · rfl
  · apply Subtype.ext
    refine mappingPath_ext rfl ?_
    intro t
    change γ (remainingPathTime (1, t)) = p (L (z, 1))
    rw [remainingPathTime_last, hL]

/-- The section point with constant path in the endpoint fibre. -/
def sectionedHomotopyFibreMark {E B : TopCat.{u}} (p : E ⟶ B) (s : B ⟶ E)
    (hs : s ≫ p = 𝟙 B) (b : B) : fiberTop (TopCat.ofHom (endpointMap p.hom)) b :=
  strictHomotopyFibreMap p b ⟨s b, ConcreteCategory.congr_hom hs b⟩

/-- The derived return comes with the track of the section along the given
return path, even when the underlying map moves the constant-path mark. -/
def sectionedReturnMarkPath {E B : TopCat.{u}} (p : E ⟶ B) (s : B ⟶ E)
    (hs : s ≫ p = 𝟙 B) (a : E ⟶ E) (c : B ⟶ B)
    (sq : a ≫ p = p ≫ c) (hsec : s ≫ a = c ≫ s) (b : B) (γ : Path (c b) b) :
    Path (homotopyFibrePathEndpoint p γ
      (homotopyFibreSquareMap a.hom c.hom (congrArg TopCat.Hom.hom sq) b
        (sectionedHomotopyFibreMark p s hs b)))
      (sectionedHomotopyFibreMark p s hs b) := by
  let f : B ⟶ fiberTop p (c b) :=
    TopCat.ofHom (ContinuousMap.const B ⟨s (c b), ConcreteCategory.congr_hom hs (c b)⟩)
  let L : C(B × I, E) :=
    s.hom.comp (γ.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩)
  have hL (z : B × I) : p (L z) = γ z.2 :=
    ConcreteCategory.congr_hom hs (γ z.2)
  have h₀ (z : B) : L (z, 0) = (f z).val := congrArg s γ.source
  let H := fibreLiftEndpoint_toHomotopy_homotopy p γ L hL f h₀
  refine ⟨H.toContinuousMap.comp ⟨fun t => (t, b), by fun_prop⟩, ?_, ?_⟩
  · change H (0, b) = _
    refine (H.map_zero_left b).trans ?_
    apply congrArg (homotopyFibrePathEndpoint p γ)
    let z : fiberTop p b := ⟨s b, ConcreteCategory.congr_hom hs b⟩
    have hn := DFunLike.congr_fun (strictHomotopyFibreMap_natural a c sq b) z
    change strictHomotopyFibreMap p (c b) (f b) = _
    rw [show homotopyFibreSquareMap a.hom c.hom (congrArg TopCat.Hom.hom sq) b
      (sectionedHomotopyFibreMark p s hs b) =
        strictHomotopyFibreMap p (c b) (fiberTopMap a c sq b z) from hn]
    apply congrArg (strictHomotopyFibreMap p (c b))
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom hsec b).symm
  · change H (1, b) = _
    refine (H.map_one_left b).trans ?_
    change strictHomotopyFibreMap p b (fibreLiftEndpoint p γ L hL b) = _
    apply congrArg (strictHomotopyFibreMap p b)
    apply Subtype.ext
    exact congrArg s γ.target

variable {A : RigSObj.{u}} (f : A ⟶ A) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "Q" => realizedBlockProjection Y d J i
local notation "B₀" => SSet.toTop.obj (((Y).sec m J).obj (zeroRS m))
local notation "f₀" => realizedSectionMap (RF.map f) m J (zeroRS m)

/-- The specified homotopy between the strict and derived concrete block maps
under the constant-path inclusion. -/
def replacedBlockLiftEndpoint_toReturnedHomotopyFibre_homotopy (b : B₀) (γ : Path (f₀ b) b)
    (L : C(fiberTop Q b × I, SSet.toTop.obj (rQuot Y d J (blockSubset d.toFun i.succ))))
    (hL : ∀ z, Q (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap f d J i b z).val) :
    ((replacedBlockReturnedHomotopyFibreMap f d J i b γ).hom.comp (strictHomotopyFibreMap Q b)).Homotopy
      ((strictHomotopyFibreMap Q b).comp (fibreLiftEndpoint Q γ L hL).hom) := by
  let φ := (show RigSHom Y Y from RF.map f)
  let v := realizedBlockMap Y d J i Y φ
  let w := realizedBlockMap_projection Y d J i Y φ
  let H := fibreLiftEndpoint_toHomotopy_homotopy Q γ L hL (replacedBlockFibreMap f d J i b) h₀
  refine ⟨H.toContinuousMap, fun z => ?_, H.map_one_left⟩
  refine (H.map_zero_left z).trans ?_
  exact congrArg (homotopyFibrePathEndpoint Q γ)
    (DFunLike.congr_fun (strictHomotopyFibreMap_natural v f₀ w b) z).symm

local notation "U" => blockSubset d.toFun i.succ
local notation "s₀" => SSet.toTop.map (rQuotSec Y d J U)
local notation "hs₀" => (by
  rw [← SSet.toTop.map_comp, rQuotSec_proj, SSet.toTop.map_id] : s₀ ≫ Q = 𝟙 B₀)

/-- The concrete returned block map carries the specified section track on
the actual replaced quotient. -/
def replacedBlockReturnedHomotopyFibre_sectionTrack (b : B₀) (γ : Path (f₀ b) b) :
    Path (replacedBlockReturnedHomotopyFibreMap f d J i b γ
      (sectionedHomotopyFibreMark Q s₀ hs₀ b)) (sectionedHomotopyFibreMark Q s₀ hs₀ b) := by
  let φ := (show RigSHom Y Y from RF.map f)
  let a := realizedBlockMap Y d J i Y φ
  have hsec : s₀ ≫ a = f₀ ≫ s₀ := by
    change SSet.toTop.map (rQuotSec Y d J U) ≫
        SSet.toTop.map (rQuotMapH φ d J U) =
      SSet.toTop.map (φ.φ m J (zeroRS m)) ≫ SSet.toTop.map (rQuotSec Y d J U)
    rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, quotSec_rQuotMapH]
  exact sectionedReturnMarkPath Q s₀ hs₀ a f₀
    (realizedBlockMap_projection Y d J i Y φ) hsec b γ

/-- On the actual section point the block comparison follows exactly the
prescribed section track when the supplied lift preserves the section. -/
theorem replacedBlockLiftEndpoint_toReturnedHomotopyFibre_sectionTrack
    (b : B₀) (γ : Path (f₀ b) b)
    (L : C(fiberTop Q b × I, SSet.toTop.obj (rQuot Y d J U)))
    (hL : ∀ z, Q (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap f d J i b z).val)
    (hsec : ∀ t, L (StableAdams.SectionedSmashFibration.SectionedGammaSpace.quotientPoint Y d J i.succ b, t) = s₀ (γ t))
    (t : I) :
    replacedBlockLiftEndpoint_toReturnedHomotopyFibre_homotopy f d J i b γ L hL h₀
      (t, StableAdams.SectionedSmashFibration.SectionedGammaSpace.quotientPoint Y d J i.succ b) =
      replacedBlockReturnedHomotopyFibre_sectionTrack f d J i b γ t := by
  apply Subtype.ext
  exact mappingPath_ext (hsec t) fun _ => rfl

end StableAdams.RankOneFiberDegree
