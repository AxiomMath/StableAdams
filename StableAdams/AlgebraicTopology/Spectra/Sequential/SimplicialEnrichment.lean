module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The zero spectrum and the simplicial enrichment of spectra

* `Spectrum.zero`: the spectrum with every level the point; it is both initial and terminal,
  hence a zero object.
* `Spectrum.comp`, `Spectrum.idMap`: degreewise composition
  `Map(E, F) ⊗ Map(F, G) → Map(E, G)`, `(ψ ∘ φ)ₖ(α) = ψₖ(α) ∘ φₖ(α)`, and the identity
  `𝟙 → Map(E, E)`, with associativity and unit laws, and the identification of `0`-simplices of
  `Map(E, F)` with maps of spectra, compatibly with composition and identities.
* `Spectrum.cotensorMap`: functoriality of the cotensor `F^K` in `K`, and naturality of
  `cotensorEquiv` in `K`; functoriality of `Map(E, F)` in both variables.
-/

open CategoryTheory Limits MonoidalCategory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtSSet

/-! ### The point -/

/-- The point: the constant pointed simplicial set on a one-point pointed type. -/
def pt : PtSSet.{u} := (Functor.const _).obj (Pointed.of (PUnit.unit : PUnit.{u + 1}))

instance (k : SimplexCategoryᵒᵖ) : Subsingleton (pt.{u}.obj k) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The unique map `pt ⟶ X`, at the basepoint. -/
def fromPt (X : PtSSet.{u}) : pt ⟶ X where
  app k := ⟨fun _ => (X.obj k).point, rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun _ => ((X.map θ).map_point).symm)

/-- The unique map `X ⟶ pt`. -/
def toPt (X : PtSSet.{u}) : X ⟶ pt where
  app _ := ⟨fun _ => PUnit.unit, rfl⟩
  naturality _ _ _ := rfl

lemma fromPt_ext {X : PtSSet.{u}} (f : pt ⟶ X) : f = fromPt X :=
  NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun x => by
    obtain rfl : x = (pt.obj k).point := Subsingleton.elim _ _
    exact (f.app k).map_point

lemma toPt_ext {X : PtSSet.{u}} (f : X ⟶ pt) : f = toPt X :=
  NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun _ => Subsingleton.elim _ _

/-! ### Precomposition on mapping objects and composition of families -/

variable {A A' A'' B C D X : PtSSet.{u}}

/-- Precomposition `M(A, X) → M(A', X)` with `g : A' ⟶ A`. -/
def mapObjPre (g : A' ⟶ A) : mapObj A X ⟶ mapObj A' X where
  app m := ⟨fun φ =>
    { app := fun k α => g.app k ≫ φ.app k α
      nat := fun θ α a => by
        change (φ.app _ _).toFun ((g.app _).toFun _) = _
        rw [app_naturality_toFun, φ.nat]
        rfl }, by
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    rfl⟩
  naturality _ _ _ := rfl

lemma mapObjPre_id : mapObjPre (𝟙 A) = 𝟙 (mapObj A X) := rfl

lemma mapObjPre_comp (g : A' ⟶ A) (g' : A'' ⟶ A') :
    mapObjPre (X := X) (g' ≫ g) = mapObjPre g ≫ mapObjPre g' := rfl

lemma mapObjPre_mapObjMap {X' : PtSSet.{u}} (g : A' ⟶ A) (h : X ⟶ X') :
    mapObjPre g ≫ mapObjMap h = mapObjMap h ≫ mapObjPre g := rfl

/-- The composite family `(ψ ∘ φ)ₖ(α) = ψₖ(α) ∘ φₖ(α)`. -/
def MapFam.comp {m : SimplexCategory} (φ : MapFam A B m) (ψ : MapFam B C m) : MapFam A C m where
  app k α := φ.app k α ≫ ψ.app k α
  nat θ α a := by
    change (ψ.app _ _).toFun ((φ.app _ _).toFun _) = _
    rw [φ.nat, ψ.nat]
    rfl

/-- The identity family. -/
def MapFam.id (m : SimplexCategory) : MapFam A A m where
  app _ _ := 𝟙 _
  nat _ _ _ := rfl

lemma MapFam.comp_assoc {m : SimplexCategory} (φ : MapFam A B m) (ψ : MapFam B C m)
    (χ : MapFam C D m) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := rfl

lemma MapFam.id_comp {m : SimplexCategory} (φ : MapFam A B m) : (MapFam.id m).comp φ = φ := rfl

lemma MapFam.comp_id {m : SimplexCategory} (φ : MapFam A B m) : φ.comp (MapFam.id m) = φ := rfl

lemma MapFam.restrict_comp {m m' : SimplexCategory} (ρ : m' ⟶ m) (φ : MapFam A B m)
    (ψ : MapFam B C m) : (φ.comp ψ).restrict ρ = (φ.restrict ρ).comp (ψ.restrict ρ) := rfl

/-- The unique map `k ⟶ [0]`. -/
def toZero (k : SimplexCategory) : k ⟶ SimplexCategory.mk 0 := SimplexCategory.const _ _ 0

/-- The `0`-simplices of `M(A, X)` are the pointed maps `A ⟶ X`. -/
def MapFam.zeroEquiv : MapFam A X (SimplexCategory.mk 0) ≃ (A ⟶ X) where
  toFun φ :=
    { app := fun k => φ.app k (toZero _)
      naturality := fun k l θ => Pointed.Hom.ext <| funext fun a => by
        have := φ.nat θ (toZero _) a
        rw [Subsingleton.elim (θ.unop ≫ toZero k.unop) (toZero l.unop)] at this
        exact this }
  invFun f :=
    { app := fun k _ => f.app k
      nat := fun θ _ a => app_naturality_toFun f θ a }
  left_inv φ := MapFam.ext <| funext fun k => funext fun α => by
    change φ.app k (toZero _) = φ.app k α
    rw [Subsingleton.elim (toZero k.unop) α]
  right_inv _ := rfl

lemma MapFam.zeroEquiv_comp (φ : MapFam A B (SimplexCategory.mk 0))
    (ψ : MapFam B C (SimplexCategory.mk 0)) :
    MapFam.zeroEquiv (φ.comp ψ) = MapFam.zeroEquiv φ ≫ MapFam.zeroEquiv ψ := rfl

lemma MapFam.zeroEquiv_id : MapFam.zeroEquiv (MapFam.id (A := A) (SimplexCategory.mk 0)) = 𝟙 A :=
  rfl

end PtSSet

namespace Spectrum

open PtSSet

/-! ### The zero spectrum -/

/-- The zero spectrum: every level is the point. -/
def zero : Spectrum.{u} where
  E _ := pt
  σ _ := toPt _

/-- The unique map `0 ⟶ E`. -/
def fromZero (E : Spectrum.{u}) : zero ⟶ E :=
  ⟨fun _ => fromPt _, fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun c x => by
    change ((E.E (n + 1)).obj k).point =
      ((E.σ n).app k).toFun (PointedSmash.mk c ((E.E n).obj k).point)
    rw [PointedSmash.mk_point_right]
    exact ((E.σ n).app k).map_point.symm⟩

/-- The unique map `E ⟶ 0`. -/
def toZero (E : Spectrum.{u}) : E ⟶ zero :=
  ⟨fun _ => toPt _, fun _ => toPt_ext _ |>.trans (toPt_ext _).symm⟩

lemma fromZero_ext {E : Spectrum.{u}} (f : zero ⟶ E) : f = fromZero E :=
  hom_ext fun _ => fromPt_ext _

lemma toZero_ext {E : Spectrum.{u}} (f : E ⟶ zero) : f = toZero E :=
  hom_ext fun _ => toPt_ext _

/-- The zero spectrum is initial. -/
def isInitialZero : IsInitial zero.{u} :=
  IsInitial.ofUniqueHom fromZero fun _ f => fromZero_ext f

/-- The zero spectrum is terminal. -/
def isTerminalZero : IsTerminal zero.{u} :=
  IsTerminal.ofUniqueHom toZero fun _ f => toZero_ext f

lemma isZero_zero : IsZero zero.{u} :=
  ⟨fun E => ⟨⟨⟨fromZero E⟩, fromZero_ext⟩⟩, fun E => ⟨⟨⟨toZero E⟩, toZero_ext⟩⟩⟩

instance : HasZeroObject Spectrum.{u} := ⟨⟨zero, isZero_zero⟩⟩

/-! ### Composition in `Map(E, F)` -/

variable {E F G H : Spectrum.{u}} {m : SimplexCategory}

lemma Compat.comp {φ : ∀ n, MapFam (E.E n) (F.E n) m} {ψ : ∀ n, MapFam (F.E n) (G.E n) m}
    (hφ : Compat φ) (hψ : Compat ψ) : Compat fun n => (φ n).comp (ψ n) := by
  rw [compat_iff] at hφ hψ ⊢
  intro n k α c a
  change ((G.σ n).app k).toFun (PointedSmash.mk c (((ψ n).app k α).toFun
      (((φ n).app k α).toFun a))) = ((ψ (n + 1)).app k α).toFun (((φ (n + 1)).app k α).toFun
      (((E.σ n).app k).toFun (PointedSmash.mk c a)))
  rw [hψ, hφ]

lemma Compat.id (E : Spectrum.{u}) (m : SimplexCategory) :
    Compat fun n => (MapFam.id m : MapFam (E.E n) (E.E n) m) :=
  (compat_iff _).mpr fun _ _ _ _ _ => rfl

variable (E F G H)

/-- The composition `Map(E, F) ⊗ Map(F, G) → Map(E, G)`, degreewise composition of families. -/
def comp : mapSSet E F ⊗ mapSSet F G ⟶ mapSSet E G where
  app _ := TypeCat.ofHom fun p => ⟨fun n => (p.1.1 n).comp (p.2.1 n), p.1.2.comp p.2.2⟩
  naturality _ _ _ := rfl

/-- The identity `𝟙 → Map(E, E)`, the identity family in every degree. -/
def idMap : 𝟙_ SSet.{u} ⟶ mapSSet E E where
  app m := TypeCat.ofHom fun _ => ⟨fun _ => MapFam.id m.unop, Compat.id E m.unop⟩
  naturality _ _ _ := rfl

lemma comp_app_apply (k : SimplexCategoryᵒᵖ) (φ : (mapSSet E F).obj k)
    (ψ : (mapSSet F G).obj k) (n : ℕ) :
    ((comp E F G).app k (φ, ψ)).1 n = (φ.1 n).comp (ψ.1 n) := rfl

/-- Associativity of composition. -/
lemma comp_assoc :
    (α_ (mapSSet E F) (mapSSet F G) (mapSSet G H)).inv ≫ (comp E F G ▷ mapSSet G H) ≫
        comp E G H =
      (mapSSet E F ◁ comp F G H) ≫ comp E F H := rfl

/-- Associativity of composition, with the associator on the other side. -/
lemma comp_assoc' :
    (comp E F G ▷ mapSSet G H) ≫ comp E G H =
      (α_ (mapSSet E F) (mapSSet F G) (mapSSet G H)).hom ≫ (mapSSet E F ◁ comp F G H) ≫
        comp E F H := rfl

/-- The left unit law. -/
lemma id_comp : (λ_ (mapSSet E F)).inv ≫ (idMap E ▷ mapSSet E F) ≫ comp E E F = 𝟙 _ := rfl

/-- The right unit law. -/
lemma comp_id : (ρ_ (mapSSet E F)).inv ≫ (mapSSet E F ◁ idMap F) ≫ comp E F F = 𝟙 _ := rfl

/-! ### Zero-simplices of `Map(E, F)` are maps of spectra -/

/-- The `0`-simplices of `Map(E, F)` are the maps of spectra `E ⟶ F`. -/
def mapSSetZeroEquiv : (mapSSet E F).obj (op (SimplexCategory.mk 0)) ≃ (E ⟶ F) where
  toFun φ := ⟨fun n => MapFam.zeroEquiv (φ.1 n), fun n =>
    NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun c a =>
      (((compat_iff _).mp φ.2) n k (PtSSet.toZero _) c a).symm⟩
  invFun f := ⟨fun n => MapFam.zeroEquiv.symm (f.f n), by
    rw [compat_iff]
    intro n k _ c a
    exact (Hom.comm_apply f n k c a).symm⟩
  left_inv φ := Subtype.ext <| funext fun n => MapFam.zeroEquiv.symm_apply_apply (φ.1 n)
  right_inv _ := rfl

/-- Under `mapSSetZeroEquiv`, composition of `0`-simplices is composition of maps. -/
lemma mapSSetZeroEquiv_comp (φ : (mapSSet E F).obj (op (SimplexCategory.mk 0)))
    (ψ : (mapSSet F G).obj (op (SimplexCategory.mk 0))) :
    mapSSetZeroEquiv E G ((comp E F G).app _ (φ, ψ)) =
      mapSSetZeroEquiv E F φ ≫ mapSSetZeroEquiv F G ψ := rfl

/-- Under `mapSSetZeroEquiv`, the identity `0`-simplex is the identity map. -/
lemma mapSSetZeroEquiv_id :
    mapSSetZeroEquiv E E ((idMap E).app _ PUnit.unit) = 𝟙 E := rfl

/-- Maps `𝟙 ⟶ Map(E, F)` are the maps of spectra `E ⟶ F`. -/
noncomputable def unitHomEquiv : (𝟙_ SSet.{u} ⟶ mapSSet E F) ≃ (E ⟶ F) :=
  (SSet.unitHomEquiv _).trans (mapSSetZeroEquiv E F)

lemma unitHomEquiv_idMap : unitHomEquiv E E (idMap E) = 𝟙 E := rfl

/-- Under `unitHomEquiv`, composition of points is composition of maps. -/
lemma unitHomEquiv_comp (φ : 𝟙_ SSet.{u} ⟶ mapSSet E F) (ψ : 𝟙_ SSet.{u} ⟶ mapSSet F G) :
    unitHomEquiv E G (CartesianMonoidalCategory.lift φ ψ ≫ comp E F G) = unitHomEquiv E F φ ≫ unitHomEquiv F G ψ := rfl

/-! ### Functoriality of `Map(E, F)` -/

variable {E F G H}

lemma mapSSetMapRight_id : mapSSetMapRight (E := E) (𝟙 F) = 𝟙 _ := rfl

lemma mapSSetMapRight_comp (h : F ⟶ G) (h' : G ⟶ H) :
    mapSSetMapRight (E := E) (h ≫ h') = mapSSetMapRight h ≫ mapSSetMapRight h' := rfl

lemma mapSSetMapLeft_id : mapSSetMapLeft (F := F) (𝟙 E) = 𝟙 _ := rfl

lemma mapSSetMapLeft_comp (e : F ⟶ G) (e' : E ⟶ F) :
    mapSSetMapLeft (F := H) (e' ≫ e) = mapSSetMapLeft e ≫ mapSSetMapLeft e' := rfl

/-- The left and right actions on `Map(-, -)` commute. -/
lemma mapSSetMapLeft_mapSSetMapRight {E' F' : Spectrum.{u}} (e : E' ⟶ E) (h : F ⟶ F') :
    mapSSetMapLeft e ≫ mapSSetMapRight h = mapSSetMapRight h ≫ mapSSetMapLeft e := rfl

/-- `Map(E, -)` as a functor to simplicial sets. -/
@[simps]
def mapSSetFunctorRight (E : Spectrum.{u}) : Spectrum.{u} ⥤ SSet.{u} where
  obj F := mapSSet E F
  map h := mapSSetMapRight h

/-- `Map(-, -)` as a bifunctor. -/
@[simps]
def mapSSetBifunctor : Spectrum.{u}ᵒᵖ ⥤ Spectrum.{u} ⥤ SSet.{u} where
  obj E := mapSSetFunctorRight E.unop
  map e := { app := fun F => mapSSetMapLeft e.unop }

/-- Composition is natural: postcomposing the second factor. -/
lemma comp_mapSSetMapRight {G' : Spectrum.{u}} (h : G ⟶ G') :
    (mapSSet E F ◁ mapSSetMapRight h) ≫ comp E F G' = comp E F G ≫ mapSSetMapRight h := rfl

/-- Composition is natural: precomposing the first factor. -/
lemma mapSSetMapLeft_comp_comp {E' : Spectrum.{u}} (e : E' ⟶ E) :
    (mapSSetMapLeft e ▷ mapSSet F G) ≫ comp E' F G = comp E F G ≫ mapSSetMapLeft e := rfl

/-- Composition is dinatural in the middle variable. -/
lemma comp_dinatural {F' : Spectrum.{u}} (h : F ⟶ F') :
    (mapSSetMapRight h ▷ mapSSet F' G) ≫ comp E F' G =
      (mapSSet E F ◁ mapSSetMapLeft h) ≫ comp E F G := rfl

/-! ### Functoriality of the cotensor in the simplicial set -/

variable {K K' K'' : SSet.{u}}

/-- `F^h : F^K ⟶ F^{K'}` for `h : K' ⟶ K`, levelwise precomposition with `h₊`. -/
def cotensorMap (F : Spectrum.{u}) (h : K' ⟶ K) : cotensor F K ⟶ cotensor F K' :=
  ⟨fun _ => mapObjPre (plus.map h), fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl⟩

lemma cotensorMap_id (F : Spectrum.{u}) (K : SSet.{u}) :
    cotensorMap F (𝟙 K) = 𝟙 _ :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun _ =>
    MapFam.ext <| funext fun _ => funext fun _ => Pointed.Hom.ext <| funext fun y => by
      cases y <;> rfl

lemma cotensorMap_comp (F : Spectrum.{u}) (h : K' ⟶ K) (h' : K'' ⟶ K') :
    cotensorMap F (h' ≫ h) = cotensorMap F h ≫ cotensorMap F h' :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun _ =>
    MapFam.ext <| funext fun _ => funext fun _ => Pointed.Hom.ext <| funext fun y => by
      cases y <;> rfl

/-- Naturality of `cotensorTensorEquiv` in the simplicial set. -/
lemma cotensorTensorEquiv_naturality (h : K' ⟶ K) (f : E ⟶ cotensor F K) :
    cotensorTensorEquiv (f ≫ cotensorMap F h) = tensorMapRight E h ≫ cotensorTensorEquiv f :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
