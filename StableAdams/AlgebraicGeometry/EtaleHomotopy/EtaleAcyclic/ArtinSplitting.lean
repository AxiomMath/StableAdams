module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.IndEtaleCover
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.AffineProEtale
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.ArtinSplitting
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Morphisms.AffineEtaleCover
import StableAdams.AlgebraicGeometry.Morphisms.CechTerm
import StableAdams.AlgebraicGeometry.Morphisms.SeparatedCriterion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The displayed Artin splitting for quasi-compact schemes with finite subsets in affines

**`artinCechSplitting_of_finiteAffine_of_HS714`**: for `X : Scheme.{u}` quasi-compact such that
every finite subset lies in an affine open,

`HS714 → ArtinCechSplitting X`

for the exact predicate of `Hypercover/ArtinDisplayed.lean`: every `n`, arbitrary étale
surjections `p : U ⟶ X` and `q : V ⟶ Čech_n(U/X)` (`n+1` factors), no noetherianity, no
`Ω`. The only input not proved here is `HS714`, Hübner–Schmidt Prop. 7.14(i), taken as a hypothesis.

Proof (following Hübner–Schmidt, Thm. 7.16):
1. `X` is separated (`isSeparated_of_pairs`) and has an affine étale surjective cover
   `π : Spec A ⟶ X` (`exists_affine_etale_cover`).
2. The rigid cover `Ũ = Spec Ã ⟶ Spec A ⟶ X` is étale acyclic
   (`RigidCoverRing.isEtaleAcyclic`). It is the cofiltered limit of the étale surjective stages
   `Spec N.R ⟶ X`.
3. `p` splits over `Ũ`. Mathlib's limit descent
   (`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`, EGA IV 8) gives a stage `Uᵢ` with
   `rᵢ : Uᵢ ⟶ U` over `X`.
4. The Čech terms of affine `X`-schemes are affine (`isAffine_cech`), and those of `Ũ` are the limit
   of those of the stages (`isLimitCechCone`). `HS714` makes `Čech_n(Ũ)` acyclic, so `q` splits over it.
   Limit descent over the stages under `i` gives `s : Čech_n(U_j) ⟶ V` lifting the Čech map of
   `U_j ⟶ Uᵢ ⟶ U`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open RigidCoverRing

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (π : Spec A ⟶ X)

/-- The stage diagram `N ↦ Spec N.R`. -/
abbrev stageD : (Obj A)ᵒᵖ ⥤ Scheme.{u} := (diagram A).op ⋙ Scheme.Spec

/-- The limit cone with point `Spec Ã`. -/
abbrev stageCone : Cone (stageD (A := A)) :=
  Scheme.Spec.mapCone (colimit.cocone (diagram A)).op

def isLimit_stageCone : IsLimit (stageCone (A := A)) :=
  isLimitOfPreserves Scheme.Spec (colimit.isColimit _).op

/-- The stage maps to `X`. -/
def stageT : stageD (A := A) ⟶ (Functor.const _).obj X where
  app N := Spec.map (CommRingCat.ofHom (algebraMap A N.unop.R)) ≫ π
  naturality N M f := by
    simp only [Functor.const_obj_map, Category.comp_id]
    change Spec.map ((diagram A).map f.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A M.unop.R)) ≫ π = _
    rw [← Category.assoc, spec_transition_comp f.unop]
    exact (Category.comp_id _).symm

/-- The structure map of `Ũ`. -/
abbrev tauInf : Spec (Atil A) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap A (Atil A))) ≫ π

lemma stage_hτ (N : (Obj A)ᵒᵖ) :
    (stageCone (A := A)).π.app N ≫ (stageT π).app N = tauInf π := by
  change Spec.map (colimit.ι (diagram A) N.unop) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A N.unop.R)) ≫ π = _
  rw [← Category.assoc, spec_stage_comp]

lemma isAffineProEtale_tauInf [Etale π] : IsAffineProEtale (tauInf π) := by
  refine ⟨Obj A, inferInstance, inferInstance, diagram A,
    fun N => Spec.map (CommRingCat.ofHom (algebraMap A N.R)) ≫ π, Iso.refl _,
    fun N => show Etale (Spec.map (CommRingCat.ofHom (algebraMap A N.R)) ≫ π) from by
      have := etale_stage N; infer_instance,
    fun {M N} f => ?_, fun N => ?_⟩
  · rw [← Category.assoc, spec_transition_comp f]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    exact stage_hτ π (op N)

/-- **The displayed Artin splitting, conditional only on Hübner–Schmidt Prop. 7.14(i).** -/
theorem artinCechSplitting_of_finiteAffine_of_HS714 (hHS : HS714.{u}) [CompactSpace X]
    (hX : ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U) :
    ArtinCechSplitting X := by
  classical
  haveI : X.IsSeparated := isSeparated_of_pairs fun x y => by
    obtain ⟨U, hU, h⟩ := hX {x, y}
    exact ⟨U, hU, h x (by simp), h y (by simp)⟩
  obtain ⟨A, π, hπe, hπs⟩ := exists_affine_etale_cover X
  intro n U p _ _ V q _ _
  have hacyc : IsEtaleAcyclic (Spec (Atil A)) := isEtaleAcyclic
  haveI hSa : ∀ i : (Obj A)ᵒᵖ, IsAffine ((stageD (A := A)).obj i) := fun i =>
    (inferInstance : IsAffine (Spec _))
  haveI : ∀ i : (Obj A)ᵒᵖ, CompactSpace ((stageD (A := A)).obj i) := fun i => inferInstance
  haveI : ∀ i : (Obj A)ᵒᵖ, QuasiSeparatedSpace ((stageD (A := A)).obj i) := fun i => inferInstance
  haveI : ∀ {i j : (Obj A)ᵒᵖ} (f : i ⟶ j), IsAffineHom ((stageD (A := A)).map f) := fun f =>
    isAffineHom_of_isAffine _
  -- Step 3: refine `p`.
  obtain ⟨g, hg⟩ := hacyc.lift (tauInf π) p
  obtain ⟨i, r₀, -, hr₀p⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (stageD (A := A)) (stageT π) p (stageCone (A := A)) isLimit_stageCone g (by
      ext N : 2
      change (stageCone (A := A)).π.app N ≫ (stageT π).app N = g ≫ p
      rw [stage_hτ, hg])
  -- Step 4: the Čech terms.
  let CD := cechDiagram (stageT π) n
  let CC := cechCone (stageT π) (stage_hτ π) n
  have hCC : IsLimit CC := isLimitCechCone (stageT π) isLimit_stageCone (stage_hτ π) n
  haveI hCa : ∀ N : (Obj A)ᵒᵖ, IsAffine (CD.obj N) := fun N =>
    @isAffine_cech X _ ((stageT π).app N) (hSa N) ‹X.IsSeparated› n
  have hCacyc : IsEtaleAcyclic (cech (tauInf π) n) :=
    hHS X hX n (fun _ => Spec (Atil A)) (fun _ => tauInf π) (fun _ => inferInstance)
      (fun _ => isAffineProEtale_tauInf π) (fun _ => hacyc)
  let m₀ : cech ((stageT π).app i) n ⟶ cech p n := cechMap n r₀ hr₀p
  obtain ⟨gC, hgC⟩ := hCacyc.lift (CC.π.app i ≫ m₀) q
  let D' := Over.forget i ⋙ CD
  let c' := CC.whisker (Over.forget i)
  have hc' : IsLimit c' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) CC).symm hCC
  let t' : D' ⟶ (Functor.const _).obj (cech p n) :=
    { app := fun j => CD.map j.hom ≫ m₀
      naturality := fun j k f => by
        change CD.map f.left ≫ CD.map k.hom ≫ m₀ = (CD.map j.hom ≫ m₀) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← CD.map_comp, Over.w f] }
  haveI hDa : ∀ j : Over i, IsAffine (D'.obj j) := fun j => hCa j.left
  haveI : ∀ j : Over i, CompactSpace (D'.obj j) := fun j => inferInstance
  haveI : ∀ j : Over i, QuasiSeparatedSpace (D'.obj j) := fun j => inferInstance
  haveI : ∀ {j k : Over i} (f : j ⟶ k), IsAffineHom (D'.map f) := fun _ =>
    isAffineHom_of_isAffine _
  obtain ⟨j, s, -, hs⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D' t' q c' hc'
    gC (by
      ext k : 2
      change CC.π.app k.left ≫ CD.map k.hom ≫ m₀ = gC ≫ q
      rw [← Category.assoc, CC.w, hgC])
  have hr : (stageD (A := A)).map j.hom ≫ r₀ ≫ p = (stageT π).app j.left ≫ 𝟙 X := by
    rw [hr₀p]
    exact (stageT π).naturality j.hom
  haveI : Etale ((stageT π).app j.left) := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap A j.left.unop.R)) ≫ π)
    infer_instance
  haveI : Surjective ((stageT π).app j.left) := by
    change Surjective (Spec.map (CommRingCat.ofHom (algebraMap A j.left.unop.R)) ≫ π)
    haveI := surjective_stage j.left.unop
    infer_instance
  refine ⟨(stageD (A := A)).obj j.left, (stageT π).app j.left, inferInstance, inferInstance,
    (stageD (A := A)).map j.hom ≫ r₀, (Category.assoc _ _ _).trans hr, s, ?_⟩
  refine hs.trans (cech_hom_ext p fun k => ?_)
  show (CD.map j.hom ≫ m₀) ≫ cechπ p n k = _
  rw [Category.assoc, cechMap_π]
  erw [← Category.assoc, cechMap_π]
  · rw [Category.assoc]
    symm
    exact WidePullback.lift_π (fun _ : Fin (n + 1) => p) _ _ _ k
  · exact ((stageT π).naturality j.hom).trans (Category.comp_id _)

end StableAdams.EtaleHomotopyType
