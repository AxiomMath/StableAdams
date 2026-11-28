module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.Tensor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint spans for Segal interval tensors

The two-point parameter is the constant simplicial set on lifted Booleans.
Its tensor is explicitly identified with the spectral coproduct used by
`StableAdams.FreeSequentialSpectra.parallelCylinder`, preserving the ordered endpoints.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The constant simplicial set with two ordered points. -/
abbrev twoPoints : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The ordered inclusion of the two points into the actual simplicial interval. -/
def ends : twoPoints.{u} ⟶ interval.{u} where
  app k := TypeCat.ofHom fun b => endpoint (if b.down then 1 else 0) k
  naturality _ _ _ := by ext b; rfl

/-- Inclusion at one of the constant two-point labels. -/
def twoInclusion (E : Spectrum.{u}) (b : Bool) : E ⟶ Spectrum.tensor E twoPoints :=
  ⟨fun _ => {
    app _ := ⟨fun a => PointedSmash.mk a (some (ULift.up b)), PointedSmash.mk_point_left _⟩
    naturality _ _ _ := Pointed.Hom.ext (funext fun _ => rfl) },
   fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl⟩

/-- The pointed map selecting the appropriate one of two endpoint maps. -/
def endptP {X Y : PtSSet.{u}} (g₀ g₁ : X ⟶ Y) :
    PtSSet.smash X (PtSSet.plus.obj twoPoints) ⟶ Y where
  app k := PointedSmash.lift
    (fun x y => Option.elim y (Y.obj k).point fun t =>
      if t.down then (g₁.app k).toFun x else (g₀.app k).toFun x)
    (fun y => by
      rcases y with _ | ⟨_ | _⟩
      · rfl
      · exact (g₀.app k).map_point
      · exact (g₁.app k).map_point)
    (fun _ => rfl)
  naturality _ _ θ := PointedSmash.hom_ext fun x y => by
    rcases y with _ | ⟨_ | _⟩
    · exact ((Y.map θ).map_point).symm
    · exact PtSSet.app_naturality_toFun g₀ θ x
    · exact PtSSet.app_naturality_toFun g₁ θ x

/-- The corresponding two-point endpoint map of spectra. -/
def endptS {E F : Spectrum.{u}} (a b : E ⟶ F) : Spectrum.tensor E twoPoints ⟶ F :=
  ⟨fun n => endptP (a.f n) (b.f n), fun n => NatTrans.ext <| funext fun k =>
    PointedSmash.hom_ext_right fun c x y => by
      rcases y with _ | ⟨_ | _⟩
      · change ((F.E (n + 1)).obj k).point =
          ((F.σ n).app k).toFun (PointedSmash.mk c ((F.E n).obj k).point)
        rw [PointedSmash.mk_point_right]
        exact ((F.σ n).app k).map_point.symm
      · exact Spectrum.Hom.comm_apply a n k c x
      · exact Spectrum.Hom.comm_apply b n k c x⟩

/-- The two-point endpoint map of Γ-spaces, in the actual tensor model. -/
def endptGamma {B C : GammaSpace.{u}} (a b : B ⟶ C) : tensObj B twoPoints ⟶ C :=
  ObjectProperty.homMk {
    app S := endptP (a.hom.app S) (b.hom.app S)
    naturality S S' g := NatTrans.ext <| funext fun k =>
      PointedSmash.hom_ext fun x y => by
        rcases y with _ | ⟨_ | _⟩
        · exact ((C.obj.map g |>.app k).map_point).symm
        · exact congrFun (congrArg Pointed.Hom.toFun
            (congrArg (fun φ => φ.app k) (a.hom.naturality g))) x
        · exact congrFun (congrArg Pointed.Hom.toFun
            (congrArg (fun φ => φ.app k) (b.hom.naturality g))) x }

/-- Spectrification takes the actual Γ two-point endpoint map to its spectral map. -/
theorem nabla_endpt {B C : GammaSpace.{u}} (a b : B ⟶ C) :
    nablaTensInv B twoPoints ≫ GammaSpace.nablaMap (endptGamma a b) =
      endptS (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) :=
  Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext fun _ y => by rcases y with _ | ⟨_ | _⟩ <;> rfl

@[simp] theorem twoInclusion_false_desc {E F : Spectrum.{u}} (a b : E ⟶ F) :
    twoInclusion E false ≫ endptS a b = a :=
  Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext (funext fun _ => rfl)

@[simp] theorem twoInclusion_true_desc {E F : Spectrum.{u}} (a b : E ⟶ F) :
    twoInclusion E true ≫ endptS a b = b :=
  Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext (funext fun _ => rfl)

/-- Explicit isomorphism from the spectral coproduct to the two-point tensor. -/
def twoSpectrumIso (E : Spectrum.{u}) : E ⨿ E ≅ Spectrum.tensor E twoPoints where
  hom := coprod.desc (twoInclusion E false) (twoInclusion E true)
  inv := endptS coprod.inl coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext <;> simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc,
      twoInclusion_false_desc, twoInclusion_true_desc, Category.comp_id]
  inv_hom_id := by
    apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext
    funext k
    apply PointedSmash.hom_ext
    intro x y
    rcases y with _ | ⟨_ | _⟩
    · change ((coprod.desc (twoInclusion E false) (twoInclusion E true)).f n |>.app k).toFun
          (((E ⨿ E).E n).obj k).point =
        PointedSmash.mk x ((PtSSet.plus.obj twoPoints).obj k).point
      exact (((coprod.desc (twoInclusion E false) (twoInclusion E true)).f n |>.app k).map_point).trans
        (PointedSmash.mk_point_right x).symm
    · exact congrArg (fun m : E ⟶ Spectrum.tensor E twoPoints => (m.f n |>.app k).toFun x)
        (coprod.inl_desc (twoInclusion E false) (twoInclusion E true))
    · exact congrArg (fun m : E ⟶ Spectrum.tensor E twoPoints => (m.f n |>.app k).toFun x)
        (coprod.inr_desc (twoInclusion E false) (twoInclusion E true))

/-- The first leg of the retained coproduct span is the ordered two-point endpoint map. -/
theorem twoSpectrumIso_desc {E F : Spectrum.{u}} (a b : E ⟶ F) :
    (twoSpectrumIso E).hom ≫ endptS a b = coprod.desc a b := by
  apply coprod.hom_ext <;> simp only [twoSpectrumIso, coprod.inl_desc_assoc,
    coprod.inr_desc_assoc, twoInclusion_false_desc, twoInclusion_true_desc,
    coprod.inl_desc, coprod.inr_desc]

/-- The second leg is the retained pair of actual interval endpoint maps. -/
theorem twoSpectrumIso_ends (E : Spectrum.{u}) :
    (twoSpectrumIso E).hom ≫ Spectrum.tensorMapRight E ends =
      StableAdams.FreeSequentialSpectra.endpoints E := by
  apply coprod.hom_ext
  · rw [twoSpectrumIso, coprod.inl_desc_assoc]
    exact (Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ =>
      Pointed.Hom.ext (funext fun _ => rfl)).trans (coprod.inl_desc _ _).symm
  · rw [twoSpectrumIso, coprod.inr_desc_assoc]
    exact (Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ =>
      Pointed.Hom.ext (funext fun _ => rfl)).trans (coprod.inr_desc _ _).symm

/-- The actual Γ interval inclusion at the chosen endpoint. -/
def gammaEndpoint (B : GammaSpace.{u}) (i : Fin 2) : B ⟶ tensObj B interval :=
  ObjectProperty.homMk {
    app _ := {
      app k := ⟨fun x => PointedSmash.mk x (some (endpoint i k)), PointedSmash.mk_point_left _⟩
      naturality _ _ _ := Pointed.Hom.ext (funext fun _ => rfl) }
    naturality _ _ _ := NatTrans.ext <| funext fun _ => Pointed.Hom.ext (funext fun _ => rfl) }

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
