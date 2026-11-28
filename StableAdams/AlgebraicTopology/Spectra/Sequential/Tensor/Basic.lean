module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction

@[expose] public section

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.Spectrum

universe u

namespace StableAdams.SequentialSpectrumTensor

def tensor (E : Spectrum.{u}) (K : PtSSet.{u}) : Spectrum.{u} where
  E n := smash (E.E n) K
  σ n := assocInv _ _ _ ≫ smashMap (E.σ n) (𝟙 _)

def tensorMap {E E' : Spectrum.{u}} (f : E ⟶ E') (K : PtSSet.{u}) :
    tensor E K ⟶ tensor E' K :=
  ⟨fun n => smashMap (f.f n) (𝟙 _), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c a y =>
      congrArg (fun z => PointedSmash.mk z y) (Hom.comm_apply f n k c a)⟩

def tensorFunctor (K : PtSSet.{u}) : Spectrum.{u} ⥤ Spectrum.{u} where
  obj E := tensor E K
  map f := tensorMap f K
  map_id _ := hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext fun _ _ => rfl
  map_comp _ _ := hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext fun _ _ => rfl

def cotensor (F : Spectrum.{u}) (K : PtSSet.{u}) : Spectrum.{u} where
  E n := mapObj K (F.E n)
  σ n := curryEquiv (swapLeft _ _ _ ≫ smashMap (𝟙 ptCircle) (ev _ _) ≫ F.σ n)

def cotensorMap {F F' : Spectrum.{u}} (f : F ⟶ F') (K : PtSSet.{u}) :
    cotensor F K ⟶ cotensor F' K :=
  ⟨fun n => mapObjMap (f.f n), fun n =>
    NatTrans.ext <| funext fun _m => PointedSmash.hom_ext fun _c _φ =>
      MapFam.ext <| funext fun k => funext fun _α => Pointed.Hom.ext <| funext fun _y =>
        Hom.comm_apply f n k _ _⟩

def cotensorFunctor (K : PtSSet.{u}) : Spectrum.{u} ⥤ Spectrum.{u} where
  obj F := cotensor F K
  map f := cotensorMap f K
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

theorem cotensor_structure (F : Spectrum.{u}) (K : PtSSet.{u}) (n : ℕ)
    (m : SimplexCategoryᵒᵖ) (c : ptCircle.obj m)
    (φ : (mapObj K (F.E n)).obj m) (k : SimplexCategoryᵒᵖ)
    (α : k.unop ⟶ m.unop) (y : K.obj k) :
    (((((cotensor F K).σ n).app m).toFun (PointedSmash.mk c φ)).app k α).toFun y =
      ((F.σ n).app k).toFun (PointedSmash.mk ((ptCircle.map α.op).toFun c)
        ((φ.app k (𝟙 _ ≫ α)).toFun y)) := rfl

def tensorCotensorEquiv {E F : Spectrum.{u}} {K : PtSSet.{u}} :
    (E ⟶ cotensor F K) ≃ (tensor E K ⟶ F) where
  toFun h := ⟨fun n => curryEquivLeft.symm (h.f n), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext_right fun c a y => by
      have hh := congrFun (congrArg Pointed.Hom.toFun
        (congrFun (congrFun (congrArg MapFam.app (Hom.comm_apply h n k c a)) k) (𝟙 _))) y
      change (((((h.f (n + 1)).app k).toFun (((E.σ n).app k).toFun
        (PointedSmash.mk c a))).app k (𝟙 _)).toFun y) =
        ((F.σ n).app k).toFun (PointedSmash.mk c
          (((((h.f n).app k).toFun a).app k (𝟙 _)).toFun y))
      rw [hh]
      change ((F.σ n).app k).toFun (PointedSmash.mk ((ptCircle.map (𝟙 k)).toFun c)
        (((((h.f n).app k).toFun a).app k (𝟙 _ ≫ 𝟙 _)).toFun y)) = _
      rw [map_id_toFun, Category.comp_id]⟩
  invFun f := ⟨fun n => curryEquivLeft (f.f n), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun c a =>
      MapFam.ext <| funext fun k' => funext fun α => Pointed.Hom.ext <| funext fun y => by
        change ((f.f (n + 1)).app k').toFun (PointedSmash.mk
          (((E.E (n + 1)).map α.op).toFun (((E.σ n).app k).toFun (PointedSmash.mk c a))) y) =
          ((F.σ n).app k').toFun (PointedSmash.mk ((ptCircle.map α.op).toFun c)
            (((f.f n).app k').toFun (PointedSmash.mk (((E.E n).map (𝟙 _ ≫ α).op).toFun a) y)))
        rw [← app_naturality_toFun (E.σ n), Category.id_comp]
        exact Hom.comm_apply f n k' _ (PointedSmash.mk _ y)⟩
  left_inv h := hom_ext fun n => curryEquivLeft.apply_symm_apply (h.f n)
  right_inv f := hom_ext fun n => curryEquivLeft.symm_apply_apply (f.f n)

theorem tensorCotensorEquiv_natural_left {E E' F : Spectrum.{u}} {K : PtSSet.{u}}
    (e : E' ⟶ E) (g : E ⟶ cotensor F K) :
    tensorCotensorEquiv (e ≫ g) = tensorMap e K ≫ tensorCotensorEquiv g := by
  apply hom_ext
  intro n
  apply NatTrans.ext
  funext k
  exact PointedSmash.hom_ext fun _ _ => rfl

theorem tensorCotensorEquiv_natural_right {E F F' : Spectrum.{u}} {K : PtSSet.{u}}
    (g : E ⟶ cotensor F K) (f : F ⟶ F') :
    tensorCotensorEquiv (g ≫ cotensorMap f K) = tensorCotensorEquiv g ≫ f := by
  apply hom_ext
  intro n
  apply NatTrans.ext
  funext k
  exact PointedSmash.hom_ext fun _ _ => rfl

def tensorCotensorAdj (K : PtSSet.{u}) : tensorFunctor K ⊣ cotensorFunctor K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => tensorCotensorEquiv.symm
      homEquiv_naturality_left_symm := fun e g => tensorCotensorEquiv_natural_left e g
      homEquiv_naturality_right := fun {E F F'} g f => by
        change tensor E K ⟶ F at g
        change tensorCotensorEquiv.symm (g ≫ f) =
          tensorCotensorEquiv.symm g ≫ cotensorMap f K
        apply tensorCotensorEquiv.injective
        rw [Equiv.apply_symm_apply, tensorCotensorEquiv_natural_right,
          Equiv.apply_symm_apply] }

abbrev loopFunctor : Spectrum.{u} ⥤ Spectrum.{u} := cotensorFunctor ptCircle

theorem plus_tensor (E : Spectrum.{u}) (K : SSet.{u}) :
    tensor E (plus.obj K) = Spectrum.tensor E K := rfl

theorem plus_cotensor (E : Spectrum.{u}) (K : SSet.{u}) :
    cotensor E (plus.obj K) = Spectrum.cotensor E K := rfl

end StableAdams.SequentialSpectrumTensor
