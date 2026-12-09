module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.GammaSpace.BinaryFold.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Binary
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
import StableAdams.AlgebraicTopology.GammaSpace.BinaryFold.SegalRows
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private abbrev U := PtSSet.toSSet.{u}

def coordSpectrum (B : GammaSpace.{u}) (i : Fin 2) : (doubleGamma B).nabla ⟶ B.nabla :=
  nablaFunctor.map (gammaCoord B i)

def foldSpectrum (B : GammaSpace.{u}) : (doubleGamma B).nabla ⟶ B.nabla :=
  nablaFunctor.map (gammaFold B)

def insertSpectrum (B : GammaSpace.{u}) (i : Fin 2) : B.nabla ⟶ (doubleGamma B).nabla :=
  nablaFunctor.map (gammaInsert B i)

def pairSpectrum (B : GammaSpace.{u}) : (doubleGamma B).nabla ⟶ B.nabla ⨯ B.nabla :=
  Limits.prod.lift (coordSpectrum B 0) (coordSpectrum B 1)

theorem foldSpectrum_zero (B : GammaSpace.{u}) :
    (foldSpectrum B).f 0 ≫ B.nablaZeroIso.hom =
      (doubleGamma B).nablaZeroIso.hom ≫ B.obj.map (FinPt.fold 2) := by
  apply NatTrans.ext (funext fun K ↦ ?_)
  change (B.obj.map (finFold.app (FinPt.of 1))).app K ≫ 𝟙 _ =
    𝟙 _ ≫ (B.obj.map (FinPt.fold 2)).app K
  rw [finFold_one, Category.comp_id, Category.id_comp] <;> rfl

theorem coordSpectrum_zero (B : GammaSpace.{u}) (i : Fin 2) :
    (coordSpectrum B i).f 0 ≫ B.nablaZeroIso.hom =
      (doubleGamma B).nablaZeroIso.hom ≫ B.obj.map (FinPt.proj 2 i) := by
  apply NatTrans.ext (funext fun K ↦ ?_)
  change (B.obj.map ((finCoord i).app (FinPt.of 1))).app K ≫ 𝟙 _ =
    𝟙 _ ≫ (B.obj.map (FinPt.proj 2 i)).app K
  rw [finCoord_one, Category.comp_id, Category.id_comp] <;> rfl

private def rows (B : GammaSpace.{u}) (n : ℕ) := sphere n ⋙ B.obj ⋙ U

private def pairRows (B : GammaSpace.{u}) (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj K := (rows B n).obj K ⊗ (rows B n).obj K
  map f := (rows B n).map f ⊗ₘ (rows B n).map f
  map_id K := by rw [(rows B n).map_id K, id_tensorHom_id]
  map_comp f g := by rw [Functor.map_comp, tensorHom_comp_tensorHom]

private def pairRowsSplit (B : GammaSpace.{u}) (n : ℕ) : rows (doubleGamma B) n ⟶ pairRows B n where
  app K := rowSplit B ((sphere n).obj K)
  naturality K L θ := by
    apply NatTrans.ext (funext fun T ↦ ?_)
    ext x
    apply Prod.ext
    · have h := NatTrans.congr_app ((gammaCoord B 0).hom.naturality ((sphere n).map θ)) T
      exact congrFun (congrArg Pointed.Hom.toFun h) x
    · have h := NatTrans.congr_app ((gammaCoord B 1).hom.naturality ((sphere n).map θ)) T
      exact congrFun (congrArg Pointed.Hom.toFun h) x

private def diagPairIso (B : GammaSpace.{u}) (n : ℕ) :
    diag.obj (pairRows B n) ≅ U.obj (B.nablaLevel n) ⊗ U.obj (B.nablaLevel n) :=
  NatIso.ofComponents (fun K ↦ Iso.refl _) (by
    intro K L θ
    ext x <;> rfl)

private def diagSplit (B : GammaSpace.{u}) (n : ℕ) :
    U.obj ((doubleGamma B).nablaLevel n) ⟶ U.obj (B.nablaLevel n) ⊗ U.obj (B.nablaLevel n) :=
  diag.map (pairRowsSplit B n) ≫ (diagPairIso B n).hom

private theorem diagSplit_weak (B : GammaSpace.{u}) (hB : B.IsSpecial) (n : ℕ) :
    SSetW.IsWeakEquivalence (diagSplit B n) :=
  (Diagonal.diag_weakEquivalence_of_levelwise (pairRowsSplit B n) fun k ↦ rowSplit_weak B hB _).comp
    (SSetW.isWeakEquivalence_of_isIso _)

theorem pairSpectrum_levelWeak (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    Spectrum.IsLevelWeakEquivalence (pairSpectrum B) := by
  intro n
  let P := B.nabla ⨯ B.nabla
  let p₀ : P ⟶ B.nabla := Limits.prod.fst
  let p₁ : P ⟶ B.nabla := Limits.prod.snd
  let w := U.obj (B.nabla.E n)
  have hl : IsLimit (BinaryFan.mk (U.map (p₀.f n)) (U.map (p₁.f n))) :=
    (isLimitMapConeBinaryFanEquiv (Spectrum.level n ⋙ U) p₀ p₁)
      (isLimitOfPreserves (Spectrum.level n ⋙ U) (prodIsProd _ _))
  let t := CartesianMonoidalCategory.tensorProductIsBinaryProduct w w
  let φ : U.obj (P.E n) ≅ w ⊗ w := hl.conePointUniqueUpToIso t
  have hf₀ : φ.hom ≫ CartesianMonoidalCategory.fst w w = U.map (p₀.f n) :=
    hl.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.left⟩
  have hf₁ : φ.hom ≫ CartesianMonoidalCategory.snd w w = U.map (p₁.f n) :=
    hl.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.right⟩
  have hs : U.map ((pairSpectrum B).f n) ≫ φ.hom = diagSplit B n := by
    apply t.hom_ext
    intro j
    cases j with
    | mk k =>
      cases k
      · change (U.map ((pairSpectrum B).f n) ≫ φ.hom) ≫ CartesianMonoidalCategory.fst w w =
          diagSplit B n ≫ CartesianMonoidalCategory.fst w w
        rw [Category.assoc, hf₀, ← Functor.map_comp]
        change U.map ((pairSpectrum B ≫ p₀).f n) = _
        rw [show pairSpectrum B ≫ p₀ = coordSpectrum B 0 from Limits.prod.lift_fst _ _]
        rfl
      · change (U.map ((pairSpectrum B).f n) ≫ φ.hom) ≫ CartesianMonoidalCategory.snd w w =
          diagSplit B n ≫ CartesianMonoidalCategory.snd w w
        rw [Category.assoc, hf₁, ← Functor.map_comp]
        change U.map ((pairSpectrum B ≫ p₁).f n) = _
        rw [show pairSpectrum B ≫ p₁ = coordSpectrum B 1 from Limits.prod.lift_snd _ _]
        rfl
  have h := diagSplit_weak B hB n
  rw [← hs] at h
  exact (SSetW.isWeakEquivalence_of_isIso φ.hom).of_comp_left h

theorem insertSpectrum_fold (B : GammaSpace.{u}) (i : Fin 2) :
    insertSpectrum B i ≫ foldSpectrum B = 𝟙 B.nabla := by
  change nablaFunctor.map _ ≫ nablaFunctor.map _ = _
  rw [← nablaFunctor.map_comp, gammaInsert_fold, nablaFunctor.map_id] <;> rfl

private theorem insertSpectrum_coord (B : GammaSpace.{u}) (i j : Fin 2) :
    insertSpectrum B i ≫ coordSpectrum B j = if i = j then 𝟙 B.nabla else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h]
    apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext (funext fun K ↦ ?_)
    apply Pointed.Hom.ext
    funext x
    let S := (sphere n).obj K
    let a : (B.obj.obj S).obj K := x
    have hm : (finInsert i).app S ≫ (finCoord j).app S = 𝟙 S :=
      (finInsert_coord i j S).trans (ite_eq_left h)
    exact (B.act_comp ((finInsert i).app S) ((finCoord j).app S) K a).symm.trans
      ((congrArg (fun f ↦ B.act f K a) hm).trans (B.act_id K a))
  have hz : (0 : B.nabla ⟶ B.nabla) = Spectrum.toZero B.nabla ≫ Spectrum.fromZero B.nabla :=
    zero_eq_factor.trans (congrArg₂ (· ≫ ·) (Spectrum.toZero_ext _) (Spectrum.fromZero_ext _))
  rw [ite_eq_right h, hz]
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext (funext fun K ↦ ?_)
  apply Pointed.Hom.ext
  funext x
  let S := (sphere n).obj K
  let a : (B.obj.obj S).obj K := x
  have hm : (finInsert i).app S ≫ (finCoord j).app S = FinPt.zeroHom S S :=
    (finInsert_coord i j S).trans (ite_eq_right h)
  exact (B.act_comp ((finInsert i).app S) ((finCoord j).app S) K a).symm.trans
    ((congrArg (fun f ↦ B.act f K a) hm).trans (B.act_zeroHom S S K a))

private theorem stableHomotopyGroupMap_apply_comp {E F G : Spectrum.{u}} (f : E ⟶ F) (g : F ⟶ G)
    (n : ℤ) (x : ToType (E.stableHomotopyGroup n)) :
    stableHomotopyGroupMap g n (stableHomotopyGroupMap f n x) = stableHomotopyGroupMap (f ≫ g) n x :=
  ConcreteCategory.congr_hom (stableHomotopyGroupMap_comp f g n).symm x

theorem stableFold_eq_right (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (n : ℤ) (x : ToType ((doubleGamma B).nabla.stableHomotopyGroup n))
    (h₀ : stableHomotopyGroupMap (coordSpectrum B 0) n x = 0) :
    stableHomotopyGroupMap (foldSpectrum B) n x = stableHomotopyGroupMap (coordSpectrum B 1) n x := by
  let y := stableHomotopyGroupMap (coordSpectrum B 1) n x
  let j := insertSpectrum B 1
  let p := pairSpectrum B
  have hp : Function.Injective (stableHomotopyGroupMap p n) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      (RelativeCategoryHammocks.levelWeak_le_stableWeak (pairSpectrum_levelWeak B hB) n)).injective
  have hpr₀ : p ≫ Limits.prod.fst = coordSpectrum B 0 := Limits.prod.lift_fst _ _
  have hpr₁ : p ≫ Limits.prod.snd = coordSpectrum B 1 := Limits.prod.lift_snd _ _
  have hj₀ : j ≫ coordSpectrum B 0 = 0 :=
    (insertSpectrum_coord B 1 0).trans (ite_eq_right (by decide))
  have hj₁ : j ≫ coordSpectrum B 1 = 𝟙 B.nabla :=
    (insertSpectrum_coord B 1 1).trans (ite_eq_left rfl)
  have hpair : x = stableHomotopyGroupMap j n y := by
    apply hp
    apply (bijective_stableHomotopyGroupMap_prod (prodIsProd B.nabla B.nabla) n).injective
    apply Prod.ext
    · change stableHomotopyGroupMap Limits.prod.fst n (stableHomotopyGroupMap p n x) =
        stableHomotopyGroupMap Limits.prod.fst n (stableHomotopyGroupMap p n (stableHomotopyGroupMap j n y))
      simp only [stableHomotopyGroupMap_apply_comp, Category.assoc, hpr₀, hj₀, stableHomotopyGroupMap_zero, h₀] <;> rfl
    · change stableHomotopyGroupMap Limits.prod.snd n (stableHomotopyGroupMap p n x) =
        stableHomotopyGroupMap Limits.prod.snd n (stableHomotopyGroupMap p n (stableHomotopyGroupMap j n y))
      simp only [stableHomotopyGroupMap_apply_comp, Category.assoc, hpr₁, hj₁, stableHomotopyGroupMap_id] <;> rfl
  calc
    stableHomotopyGroupMap (foldSpectrum B) n x = stableHomotopyGroupMap (foldSpectrum B) n (stableHomotopyGroupMap j n y) :=
      congrArg (stableHomotopyGroupMap (foldSpectrum B) n) hpair
    _ = y := by simp only [stableHomotopyGroupMap_apply_comp, j, insertSpectrum_fold, stableHomotopyGroupMap_id] <;> rfl

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
