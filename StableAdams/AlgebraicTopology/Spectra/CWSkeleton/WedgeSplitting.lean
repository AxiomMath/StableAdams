module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Coproduct
public import StableAdams.Topology.CWComplex.Attachment.Basic
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SingularCofiber
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Splitting the singular / free-zero cofiber of a wedge

Let `Q : ι → TopCat.{0}` be a family of spaces with basepoints `q i`, each well-pointed (`IsClosedHEP {q i}`), and
`i₀ : ι`. Put `T = Σ i, Q i` (the actual topological disjoint union) and `A = {⟨i, q i⟩}` (the set of basepoints, the
actual subspace), pointed at `⟨i₀, q i₀⟩`.

* **`baseHomeo : (Σ i, ∗) ≃ₜ A`** and **`singA_hom_ext`**: maps out of `Sing A` are determined on the singular points
  `Sing ∗ ⟶ Sing A` (via `singSigmaIso`);
* **`sigmaWedgeHomeo : T/A ≃ₜ ⋁_i Q i`** (`IndexedWedge`);
* **`psi i : Sing Q i ⟶ Sing T ⊔_{Sing A} Δ[0]`** (pointed: `Sing` of the summand inclusion, then the first cofiber
  map), and **`isColimit_psi`**: the pointed simplicial cofiber is the coproduct in `PointedSSet` of the pointed
  `Sing Q i`, with these actual injections;
* **`splitW`**: the actual weak comparison `Sing T ⊔_{Sing A} Δ[0] ⟶ Sing (⋁_i Q i)` (`splitW_weak`;
  `cofSingP` for the pair `(T, A)` followed by `Sing` of `sigmaWedgeHomeo`), with **`psi_splitW`**:
  `psi i ≫ splitW = Sing (Q i ⟶ ⋁ Q)`;
* **`isColimit_smash_psi`**: for every symmetric spectrum `X`, `X ⊗ F₀ (cofiber)` is the coproduct of the
  `X ⊗ F₀ Sing Q i` (actual injections `X ◁ F₀ psi i`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

variable {ι : Type} (Q : ι → TopCat.{0}) (q : ∀ i, Q i)

/-- The set of basepoints in `Σ i, Q i`. -/
def baseSet : Set (sigmaTop Q) := Set.ofPred (fun x : (Σ i, Q i) => x.2 ∈ ({q x.1} : Set (Q x.1)))

theorem baseSet_closedHEP (hq : ∀ i, IsClosedHEP.{0} ({q i} : Set (Q i))) : IsClosedHEP.{0} (baseSet Q q) :=
  isClosedHEP_sigma hq

/-- The family of points. -/
abbrev ptFam : ι → TopCat.{0} := fun _ => TopCat.of PUnit

/-- **`(Σ i, ∗) ≃ₜ A`.** -/
def baseHomeo : (Σ _ : ι, PUnit.{1}) ≃ₜ baseSet Q q where
  toFun x := ⟨⟨x.1, q x.1⟩, rfl⟩
  invFun a := ⟨a.1.1, PUnit.unit⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, x⟩, hx⟩
    have hx' : x = q i := hx
    subst hx'
    rfl
  continuous_toFun :=
    (continuous_sigma fun i => (continuous_const : Continuous fun _ : PUnit.{1} => (⟨i, q i⟩ : Σ k, Q k))).subtype_mk _
  continuous_invFun := by
    have : Continuous (fun x : Σ i, Q i => (⟨x.1, PUnit.unit⟩ : Σ _ : ι, PUnit.{1})) :=
      continuous_sigma fun i => (continuous_sigmaMk (σ := fun _ : ι => PUnit.{1})).comp continuous_const
    exact this.comp continuous_subtype_val

/-- The singular point `∗ ⟶ A` at `⟨i, q i⟩`. -/
def ptA (i : ι) : TopCat.of PUnit ⟶ TopCat.of (baseSet Q q) :=
  sigmaIncl (ptFam (ι := ι)) i ≫ TopCat.ofHom (baseHomeo Q q : C(_, _))

/-- The inclusion `A ⟶ T`. -/
def inclA : TopCat.of (baseSet Q q) ⟶ sigmaTop Q := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The constant map `∗ ⟶ Q i` at `q i`. -/
def cq (i : ι) : TopCat.of PUnit ⟶ Q i := TopCat.ofHom (ContinuousMap.const _ (q i))

theorem ptA_inclA (i : ι) : ptA Q q i ≫ inclA Q q = cq Q q i ≫ sigmaIncl Q i := rfl

/-- **Maps out of `Sing A` are determined on the singular points.** -/
theorem singA_hom_ext {Y : SSet.{0}} {f g : TopCat.toSSet.obj (TopCat.of (baseSet Q q)) ⟶ Y}
    (h : ∀ i, TopCat.toSSet.map (ptA Q q i) ≫ f = TopCat.toSSet.map (ptA Q q i) ≫ g) : f = g := by
  let e : TopCat.toSSet.obj (sigmaTop (ptFam (ι := ι))) ≅ TopCat.toSSet.obj (TopCat.of (baseSet Q q)) :=
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (baseHomeo Q q))
  rw [← cancel_epi ((singSigmaIso (ptFam (ι := ι))).hom ≫ e.hom)]
  refine Sigma.hom_ext _ _ fun i => ?_
  have hi : Sigma.ι _ i ≫ (singSigmaIso (ptFam (ι := ι))).hom ≫ e.hom = TopCat.toSSet.map (ptA Q q i) := by
    rw [← Category.assoc, ι_singSigmaIso]
    change _ ≫ TopCat.toSSet.map _ = _
    rw [← Functor.map_comp]
    rfl
  simp only [Category.assoc] at hi ⊢
  rw [← Category.assoc, ← Category.assoc, Category.assoc (Sigma.ι _ i), hi, h i]
  rw [← Category.assoc (Sigma.ι _ i), ← Category.assoc, Category.assoc (Sigma.ι _ i), hi]

/-! ### The singular point -/

/-- The vertex `Δ[0] ⟶ Sing ∗`. -/
def ptVert : (Δ[0] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of PUnit) :=
  sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))

def isTerminalSingPt : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{1})) :=
  IsTerminal.isTerminalObj TopCat.toSSet _ TopCat.isTerminalPUnit

/-- Maps out of `Sing ∗` are determined at its vertex. -/
theorem singPt_hom_ext {Y : SSet.{0}} {f g : TopCat.toSSet.obj (TopCat.of PUnit) ⟶ Y}
    (h : ptVert ≫ f = ptVert ≫ g) : f = g := by
  have hu : SSet.stdSimplex.isTerminalObj₀.from _ ≫ ptVert = 𝟙 _ := isTerminalSingPt.hom_ext _ _
  rw [← Category.id_comp f, ← Category.id_comp g, ← hu, Category.assoc, Category.assoc, h]

theorem ptVert_cq (i : ι) :
    ptVert ≫ TopCat.toSSet.map (cq Q q i) = (pointSing (Q i) (q i)).s := by
  unfold ptVert
  rw [← Adjunction.homEquiv_naturality_right]
  rfl

theorem ptVert_ptA_p (i : ι) (r : TopCat.toSSet.obj (TopCat.of (baseSet Q q)) ⟶ (Δ[0] : SSet.{0})) :
    ptVert ≫ TopCat.toSSet.map (ptA Q q i) ≫ r = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### The cofiber as a coproduct -/

variable (i₀ : ι)

/-- The basepoint `⟨i₀, q i₀⟩`. -/
abbrev sigPt : sigmaTop Q := ⟨i₀, q i₀⟩

theorem sigPt_mem : sigPt Q q i₀ ∈ baseSet Q q := rfl

/-- The pointed `Sing Q i`. -/
abbrev sK (i : ι) : PointedSSet.{0} := ptOf (pointSing (Q i) (q i))

/-- The pointed cofiber `Sing T ⊔_{Sing A} Δ[0]`. -/
abbrev sC : PointedSSet.{0} := cofP (sigmaTop Q) (baseSet Q q) (sigPt Q q i₀) (sigPt_mem Q q i₀)

/-- The singular inclusion `Sing A ⟶ Sing T`. -/
abbrev fI : TopCat.toSSet.obj (TopCat.of (baseSet Q q)) ⟶ TopCat.toSSet.obj (sigmaTop Q) :=
  (singularInclusion (sigmaTop Q) (baseSet Q q) (sigPt Q q i₀) (sigPt_mem Q q i₀)).f

/-- `Sing A ⟶ Δ[0]`. -/
abbrev gI : TopCat.toSSet.obj (TopCat.of (baseSet Q q)) ⟶ (Δ[0] : SSet.{0}) :=
  (pointSing (TopCat.of (baseSet Q q)) ⟨sigPt Q q i₀, sigPt_mem Q q i₀⟩).p

theorem fI_eq : fI Q q i₀ = TopCat.toSSet.map (inclA Q q) := rfl

theorem fI_condition : fI Q q i₀ ≫ pushout.inl (fI Q q i₀) (gI Q q i₀) =
    gI Q q i₀ ≫ pushout.inr (fI Q q i₀) (gI Q q i₀) := pushout.condition

theorem ptA_fI (i : ι) : TopCat.toSSet.map (ptA Q q i) ≫ fI Q q i₀ =
    TopCat.toSSet.map (cq Q q i) ≫ TopCat.toSSet.map (sigmaIncl Q i) := by
  rw [fI_eq, ← Functor.map_comp, ← Functor.map_comp, ptA_inclA]

theorem psi_w (i : ι) : (sK Q q i).hom ≫ TopCat.toSSet.map (sigmaIncl Q i) ≫
      pushout.inl (fI Q q i₀) (gI Q q i₀) = (sC Q q i₀).hom := by
  change (pointSing (Q i) (q i)).s ≫ _ = pushout.inr (fI Q q i₀) (gI Q q i₀)
  calc (pointSing (Q i) (q i)).s ≫ TopCat.toSSet.map (sigmaIncl Q i) ≫ pushout.inl (fI Q q i₀) (gI Q q i₀)
      = ptVert ≫ (TopCat.toSSet.map (cq Q q i) ≫ TopCat.toSSet.map (sigmaIncl Q i)) ≫
          pushout.inl (fI Q q i₀) (gI Q q i₀) := by erw [← ptVert_cq]; rfl
    _ = ptVert ≫ TopCat.toSSet.map (ptA Q q i) ≫ fI Q q i₀ ≫ pushout.inl (fI Q q i₀) (gI Q q i₀) := by
          rw [← ptA_fI Q q i₀ i]; rfl
    _ = (ptVert ≫ TopCat.toSSet.map (ptA Q q i) ≫ gI Q q i₀) ≫ pushout.inr (fI Q q i₀) (gI Q q i₀) := by
          rw [fI_condition]; simp only [Category.assoc]
    _ = pushout.inr (fI Q q i₀) (gI Q q i₀) := by rw [ptVert_ptA_p Q q i (gI Q q i₀), Category.id_comp]

/-- **The actual summand injection** `Sing Q i ⟶ Sing T ⊔_{Sing A} Δ[0]`. -/
def psi (i : ι) : sK Q q i ⟶ sC Q q i₀ :=
  Under.homMk (TopCat.toSSet.map (sigmaIncl Q i) ≫ pushout.inl (fI Q q i₀) (gI Q q i₀)) (psi_w Q q i₀ i)

theorem sigmaIncl_inv_desc (s : Cofan (sK Q q)) (i : ι) :
    TopCat.toSSet.map (sigmaIncl Q i) ≫ (singSigmaIso Q).inv ≫ Sigma.desc (fun i => (s.inj i).right) =
      (s.inj i).right := by
  rw [← ι_singSigmaIso Q i, Category.assoc, Iso.hom_inv_id_assoc]
  exact Sigma.ι_desc _ _

theorem psiDesc_w (s : Cofan (sK Q q)) :
    fI Q q i₀ ≫ ((singSigmaIso Q).inv ≫ Sigma.desc (fun i => (s.inj i).right)) = gI Q q i₀ ≫ s.pt.hom := by
  apply singA_hom_ext Q q
  intro i
  apply singPt_hom_ext
  calc ptVert ≫ TopCat.toSSet.map (ptA Q q i) ≫ fI Q q i₀ ≫ ((singSigmaIso Q).inv ≫
        Sigma.desc (fun i => (s.inj i).right))
      = (ptVert ≫ TopCat.toSSet.map (cq Q q i)) ≫ (TopCat.toSSet.map (sigmaIncl Q i) ≫ (singSigmaIso Q).inv ≫
          Sigma.desc (fun i => (s.inj i).right)) := by
        rw [← Category.assoc (TopCat.toSSet.map (ptA Q q i)), ptA_fI Q q i₀ i]; simp only [Category.assoc]
    _ = (sK Q q i).hom ≫ (s.inj i).right := by
        rw [sigmaIncl_inv_desc]
        erw [ptVert_cq]
        rfl
    _ = s.pt.hom := Under.w (s.inj i)
    _ = ptVert ≫ TopCat.toSSet.map (ptA Q q i) ≫ gI Q q i₀ ≫ s.pt.hom := by
        rw [← Category.assoc, ← Category.assoc, Category.assoc ptVert, ptVert_ptA_p Q q i (gI Q q i₀),
          Category.id_comp]

/-- The descended map of a cofan. -/
def psiDesc (s : Cofan (sK Q q)) : sC Q q i₀ ⟶ s.pt :=
  Under.homMk (pushout.desc (f := fI Q q i₀) (g := gI Q q i₀) ((singSigmaIso Q).inv ≫ Sigma.desc (fun i => (s.inj i).right)) s.pt.hom
      (psiDesc_w Q q i₀ s))
    (pushout.inr_desc _ _ _)

theorem psi_desc (s : Cofan (sK Q q)) (i : ι) : psi Q q i₀ i ≫ psiDesc Q q i₀ s = s.inj i := by
  apply Under.UnderMorphism.ext
  change (TopCat.toSSet.map (sigmaIncl Q i) ≫ pushout.inl (fI Q q i₀) (gI Q q i₀)) ≫ pushout.desc _ _ _ = _
  erw [Category.assoc, pushout.inl_desc]
  exact sigmaIncl_inv_desc Q q s i

/-- **The pointed simplicial cofiber is the coproduct of the pointed `Sing Q i`.** -/
def isColimit_psi : IsColimit (Cofan.mk (sC Q q i₀) (psi Q q i₀)) :=
  Cofan.IsColimit.mk _ (psiDesc Q q i₀) (psi_desc Q q i₀) (fun s m hm => by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext
    · change pushout.inl (fI Q q i₀) (gI Q q i₀) ≫ m.right = pushout.inl (fI Q q i₀) (gI Q q i₀) ≫ pushout.desc _ _ _
      erw [pushout.inl_desc]
      rw [← cancel_epi (singSigmaIso Q).hom, Iso.hom_inv_id_assoc]
      refine Sigma.hom_ext _ _ fun i => ?_
      erw [Sigma.ι_desc, ← Category.assoc, ι_singSigmaIso]
      exact congrArg CommaMorphism.right (hm i)
    · change pushout.inr (fI Q q i₀) (gI Q q i₀) ≫ m.right = pushout.inr (fI Q q i₀) (gI Q q i₀) ≫ pushout.desc _ _ _
      erw [pushout.inr_desc]
      exact Under.w m)

/-! ### The topological wedge -/

/-- `T/A ⟶ ⋁ Q`. -/
def toW : C(quot (sigmaTop Q) (baseSet Q q), IndexedWedge q) :=
  ⟨Pushout.desc (fun x : Σ i, Q i => IndexedWedge.incl (p₀ := q) x.1 x.2) (fun _ => IndexedWedge.base) (by
      rintro ⟨⟨i, x⟩, hx⟩
      have hx' : x = q i := hx
      subst hx'
      exact IndexedWedge.incl_base i),
    Pushout.continuous_of (continuous_sigma fun i => (IndexedWedge.incl (p₀ := q) i).continuous) continuous_const⟩

/-- `⋁ Q ⟶ T/A`. -/
def fromW : C(IndexedWedge q, quot (sigmaTop Q) (baseSet Q q)) :=
  IndexedWedge.lift (fun i => (quotMap (sigmaTop Q) (baseSet Q q)).hom.comp (sigmaMkC Q i))
    (quotPt (sigmaTop Q) (baseSet Q q)) (fun i => quotMap_mem _ _ _ (show ⟨i, q i⟩ ∈ baseSet Q q from rfl))

/-- **`T/A ≃ₜ ⋁_i Q i`.** -/
def sigmaWedgeHomeo : quot (sigmaTop Q) (baseSet Q q) ≃ₜ IndexedWedge q where
  toFun := toW Q q
  invFun := fromW Q q
  left_inv x := by
    induction x using Pushout.ind with
    | hB b => obtain ⟨i, z⟩ := b; rfl
    | hX _ => rfl
  right_inv w := by
    induction w using IndexedWedge.ind with
    | hb => rfl
    | hi i z => rfl
  continuous_toFun := (toW Q q).continuous
  continuous_invFun := (fromW Q q).continuous

/-- The wedge as a space. -/
abbrev wedgeTop : TopCat.{0} := TopCat.of (IndexedWedge q)

/-- The pointed `Sing (⋁ Q)`. -/
abbrev sWq : PointedSSet.{0} := ptOf (pointSing (wedgeTop Q q) IndexedWedge.base)

/-- **The actual weak comparison** `Sing T ⊔_{Sing A} Δ[0] ⟶ Sing (⋁_i Q i)`. -/
def splitW : sC Q q i₀ ⟶ sWq Q q :=
  cofSingP _ _ _ (sigPt_mem Q q i₀) ≫
    ptMap (pointSingMap (TopCat.ofHom (sigmaWedgeHomeo Q q : C(_, _))) rfl)

theorem splitW_weak (hq : ∀ i, IsClosedHEP.{0} ({q i} : Set (Q i))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (splitW Q q i₀).right := by
  rw [splitW, Under.comp_right]
  refine (cofSingP_weak _ _ _ _ (baseSet_closedHEP Q q hq)).comp ?_
  let e : quot (sigmaTop Q) (baseSet Q q) ≅ wedgeTop Q q := TopCat.isoOfHomeo (sigmaWedgeHomeo Q q)
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.mapIso e).hom
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
  exact StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (TopCat.toSSet.mapIso e)))

/-- The pointed summand map `Sing Q i ⟶ Sing (⋁ Q)`. -/
def wedgeInclP (i : ι) : sK Q q i ⟶ sWq Q q :=
  ptMap (pointSingMap (TopCat.ofHom (IndexedWedge.incl (p₀ := q) i)) (IndexedWedge.incl_base i))

/-- The first cofiber map, with its source written as `Sing T`. -/
def lI : TopCat.toSSet.obj (sigmaTop Q) ⟶ cofE (sigmaTop Q) (baseSet Q q) (sigPt Q q i₀) (sigPt_mem Q q i₀) :=
  (strictLeft (singularInclusion (sigmaTop Q) (baseSet Q q) (sigPt Q q i₀) (sigPt_mem Q q i₀))).f

theorem lI_cofSing : lI Q q i₀ ≫ cofSing _ _ _ (sigPt_mem Q q i₀) =
    TopCat.toSSet.map (quotMap (sigmaTop Q) (baseSet Q q)) :=
  cofSing_left _ _ _ (sigPt_mem Q q i₀)

theorem psi_splitW (i : ι) : psi Q q i₀ i ≫ splitW Q q i₀ = wedgeInclP Q q i := by
  apply Under.UnderMorphism.ext
  change (TopCat.toSSet.map (sigmaIncl Q i) ≫ lI Q q i₀) ≫
      (cofSing _ _ _ (sigPt_mem Q q i₀) ≫ TopCat.toSSet.map (TopCat.ofHom (sigmaWedgeHomeo Q q : C(_, _)))) =
    TopCat.toSSet.map (TopCat.ofHom (IndexedWedge.incl (p₀ := q) i))
  rw [Category.assoc, ← Category.assoc (lI Q q i₀), lI_cofSing, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-! ### Free-zero and smash -/

/-- **`X ⊗ F₀ (cofiber)` is the coproduct of the `X ⊗ F₀ Sing Q i`**, with the actual injections, for every
symmetric spectrum `X`. -/
def isColimit_smash_psi (X : SymmetricSpectrum) :
    IsColimit ((smashF X).mapCocone (Cofan.mk (sC Q q i₀) (psi Q q i₀))) :=
  isColimitOfPreserves (smashF X) (isColimit_psi Q q i₀)

theorem freeSplitW_levelW (hq : ∀ i, IsClosedHEP.{0} ({q i} : Set (Q i))) :
    StableAdams.SectionedFibrationClassification.SymSp.ProjLevel.levelW ((freeSpectrum 0).map (splitW Q q i₀)) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.freeMap_levelW_of_weak 0 _ (splitW_weak Q q i₀ hq)

end StableAdams.ConnectiveComplexKTheory.CWTransport
