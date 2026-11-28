/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
public import StableAdams.Topology.Sheaves.LocalSystem.IsoFramesTrivialization
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.LocalSystem.Cokernel
import StableAdams.Topology.Sheaves.ConstantSheaf.ContinuousMapDiscreteGroup
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.CokernelLocalSystem
import StableAdams.Topology.Sheaves.ExtensionByZero.Germ
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.CoveringLocusBasis
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.FiniteEtaleFrame
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.LocalSystem
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame cokernel satisfies the hypotheses of the frame construction again

* `contG_stalk_surj`, `const_stalk_finite`, `const_sections_nsmul`, `stalk_nsmul_of_sections` (generic): the
  stalks of the constant sheaf `G` are quotients of `G`, its sections are killed by `p` when `G` is, and so are the
  stalks of any sheaf whose sections are.
* `frameBasisOf`, **`frameBasisOf_basis`**, **`frameCokerOf_germ_bijective`**: let `Bs` be a basis
  of contractible opens of `{δ ≠ 0}` on which the germ maps of `R` are bijective. The members of
  `Bs` on which the germ maps of `π̄_*(j'_! G)` are bijective (`frameBasisOf`) again form a basis of
  `{δ ≠ 0}`, and on them the germ maps of `coker(frameEmbedBd)` are bijective. So the cokernel is
  again a local system on a basis of contractible opens.
* **`frameCoker_stalk_finite`**, **`frameCoker_stalk_nsmul`**: for `G` finite and killed by `p`, every stalk of
  `coker(frameEmbedBd)` is finite and killed by `p`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {X : TopCat.{0}}

/-- **The stalks of `C(-, G)` are quotients of `G`** (constants on `X`). -/
lemma contG_stalk_surj (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [DiscreteTopology G] (x : X) :
    Function.Surjective (fun c : G => TopCat.Presheaf.germ (contGSh X G).obj ⊤ x trivial
      (ContinuousMap.const _ c : C(((⊤ : Opens X)), G))) := by
  intro t
  obtain ⟨W, hyW, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (contGSh X G).obj t
  let f : C((W : Opens X), G) := r
  let c : G := f ⟨x, hyW⟩
  let N : Opens X := ⟨Subtype.val '' (f ⁻¹' {c}),
    W.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage f.continuous)⟩
  have hyN : x ∈ N := ⟨⟨x, hyW⟩, rfl, rfl⟩
  have hNW : N ≤ W := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  refine ⟨c, ?_⟩
  refine TopCat.Presheaf.germ_ext (contGSh X G).obj N hyN (homOfLE le_top) (homOfLE hNW) ?_
  change (ContinuousMap.compAddMonoidHom' _ (ContinuousMap.const _ c) : C((N : Opens X), G)) =
    ContinuousMap.compAddMonoidHom' _ f
  ext ⟨z, hzN⟩
  obtain ⟨z', hz', rfl⟩ := hzN
  exact hz'.symm

/-- **Stalks of a sheaf whose sections are killed by `n` are killed by `n`.** -/
lemma stalk_nsmul_of_sections (F : OSh X) (n : ℕ)
    (h : ∀ (U : Opens X) (s : ToType (F.obj.obj (op U))), n • s = 0) (x : X) (t : (stalkG x).obj F) :
    n • t = 0 := by
  obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj t
  have e := map_nsmul (ConcreteCategory.hom (TopCat.Presheaf.germ F.obj U x hx)) n s
  rw [h U s, map_zero] at e
  exact e.symm

/-- **Stalk maps of a cokernel projection are surjective.** -/
lemma stalk_coker_surj {A B : OSh X} (φ : A ⟶ B) (y : X) :
    Function.Surjective ((stalkG y).map (cokernel.π φ)) := by
  have he : Epi (cokernel.π φ) := inferInstance
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π φ).hom) :=
    @epi_stalk_of_epi _ (B : TopCat.Sheaf AddCommGrpCat.{0} X) (cokernel φ : TopCat.Sheaf _ X) (cokernel.π φ) he y
  exact (AddCommGrpCat.epi_iff_surjective _).1 hepi

/-- **Stalks of a cokernel are killed by `n` when those of the target are.** -/
lemma coker_stalk_nsmul {A B : OSh X} (φ : A ⟶ B) (n : ℕ) (y : X) (hB : ∀ t : (stalkG y).obj B, n • t = 0)
    (t : (stalkG y).obj (cokernel φ)) : n • t = 0 := by
  obtain ⟨s, rfl⟩ := stalk_coker_surj φ y t
  rw [← map_nsmul, hB s, map_zero]

/-- **Sections of a pushed kernel are killed by `n` when those of the source are.** -/
lemma push_kernel_sections_nsmul {Y : TopCat.{0}} (π : X ⟶ Y) {H B : OSh X} (f : H ⟶ B) (n : ℕ)
    (hH : ∀ (U : Opens X) (s : ToType (H.obj.obj (op U))), n • s = 0) (U : Opens Y)
    (s : ToType (((oPush π).obj (kernel f)).obj.obj (op U))) : n • s = 0 := by
  let s' : ToType ((secG ((Opens.map π).obj U)).obj (kernel f)) := s
  change n • s' = 0
  apply sections_kernel_injective f ((Opens.map π).obj U)
  rw [map_nsmul, map_zero]
  exact hH _ _

/-- **The stalks of the constant sheaf on a finite group are finite.** -/
lemma const_stalk_finite (G : AddCommGrpCat.{0}) [Finite G] (x : X) :
    Finite ((stalkG x).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj G)) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have b : Function.Bijective ((stalkG x).map (constantSheafIsoContG X G).hom) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  have : Finite ((stalkG x).obj (contGSh X G)) := Finite.of_surjective _ (contG_stalk_surj G x)
  exact Finite.of_injective _ b.1

/-- **Sections of the constant sheaf on a group killed by `n` are killed by `n`.** -/
lemma const_sections_nsmul (G : AddCommGrpCat.{0}) (n : ℕ) (hG : ∀ c : G, n • c = 0) (U : Opens X)
    (s : ToType (((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj G).obj.obj (op U))) :
    n • s = 0 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have b : Function.Bijective ((constantSheafIsoContG X G).hom.hom.app (op U)) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  apply b.1
  rw [map_nsmul, map_zero]
  let f : C((U : Opens X), G) := (constantSheafIsoContG X G).hom.hom.app (op U) s
  change n • f = 0
  ext z
  exact hG (f z)

end generic

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S) (G : AddCommGrpCat.{0})
  (Bs : Set (Opens (TopCat.of (Fin m → ℂ))))

/-- The members of `Bs` on which the germ maps of `π̄_*(j'_! G)` are bijective. -/
def frameBasisOf : Set (Opens (TopCat.of (Fin m → ℂ))) :=
  {U | U ∈ Bs ∧ ∀ (y : Fin m → ℂ) (hy : y ∈ U),
    Function.Bijective (TopCat.Presheaf.germ
      ((oPush (modelMap δ g hS)).obj (kernel (restrC (bdIncl δ g hS) G))).obj U y hy)}

include hden in
/-- **`frameBasisOf Bs` is a basis of `{δ ≠ 0}`** for a basis `Bs` of contractible opens. -/
theorem frameBasisOf_basis [AlgebraicGeometry.IsFinite g.left] [Etale g.left]
    (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite) (hBs : Bs ⊆ contrOpens (complOpen δ))
    (hbasis : ∀ y ∈ complOpen δ, ∀ W' : Opens (TopCat.of (Fin m → ℂ)), y ∈ W' → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W')
    (y : Fin m → ℂ) (hy : y ∈ complOpen δ) (W' : Opens (TopCat.of (Fin m → ℂ))) (hyW : y ∈ W') :
    ∃ U ∈ frameBasisOf δ g hS G Bs, y ∈ U ∧ U ≤ W' := by
  have hcov := isCoveringMapOn_modelMap δ g hS hden
  obtain ⟨U, hU, hyU, hUW, hb⟩ := push_bijective_basis (modelMap δ g hS)
    (kernel (restrC (bdIncl δ g hS) G) : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (AffPt S)))
    (isFiniteClosed_modelMap δ g hS hfin) (complOpen δ).isOpen hcov Bs hbasis
    (fun U hU V hVU hinj himg x hx => by
      have : ContractibleSpace (U : Set (Fin m → ℂ)) := (hBs hU).2.2
      have : ContractibleSpace (V : Set (AffPt S)) := sheet_contractible (modelMap δ g hS).hom.continuous hcov
        V.isOpen (fun z hz => (hBs hU).1 (hVU hz)) hinj himg
      exact bdKer_germ_bijective δ g hS G V (by rw [himg]; exact (hBs hU).1)
        (isPreconnected_iff_preconnectedSpace.2 inferInstance) x hx)
    y hy W' hyW
  exact ⟨U, ⟨hU, hb⟩, hyU, hUW⟩

variable (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ)))
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

include hden in
/-- **The frame cokernel is a local system on `frameBasisOf Bs`** when `R` is one on `Bs`. -/
theorem frameCokerOf_germ_bijective [AlgebraicGeometry.IsFinite g.left] [Etale g.left]
    (hBs : Bs ⊆ contrOpens (complOpen δ))
    (hbasis : ∀ y ∈ complOpen δ, ∀ W' : Opens (TopCat.of (Fin m → ℂ)), y ∈ W' → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W')
    (hR : ∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ R.obj U y hy))
    (U : Opens (TopCat.of (Fin m → ℂ))) (hU : U ∈ frameBasisOf δ g hS G Bs) (y : Fin m → ℂ) (hy : y ∈ U) :
    Function.Bijective (TopCat.Presheaf.germ (cokernel (frameEmbedBd δ g hS hden hfin R G τ)).obj U y hy) :=
  cokernel_germ_bijective (frameEmbedBd δ g hS hden hfin R G τ) (frameBasisOf δ g hS G Bs)
    (fun U' hU' y' hy' => jShriek_germ_bijective U' _ R
      (fun z hz ⟨w, hw⟩ => w.2 (by
        have e : (w : Fin m → ℂ) = z := hw
        rw [e]
        exact (hBs hU'.1).1 hz)) (hR U' hU'.1) y' hy')
    (fun U' hU' y' hy' => hU'.2 y' hy')
    (frameBasisOf_basis δ g hS hden G Bs hfin hBs hbasis)
    (fun U' hU' => ⟨(hBs hU'.1).1, isPreconnected_iff_preconnectedSpace.2
      (have : ContractibleSpace (U' : Set (Fin m → ℂ)) := (hBs hU'.1).2.2; inferInstance)⟩)
    U hU y hy

/-- **Every stalk of the frame cokernel is killed by `p`** when `G` is. -/
theorem frameCoker_stalk_nsmul (p : ℕ) (hG : ∀ c : G, p • c = 0) (y : Fin m → ℂ)
    (t : (stalkG y).obj (cokernel (frameEmbedBd δ g hS hden hfin R G τ))) : p • t = 0 :=
  coker_stalk_nsmul (frameEmbedBd δ g hS hden hfin R G τ) p y
    (stalk_nsmul_of_sections ((oPush (modelMap δ g hS)).obj (kernel (restrC (bdIncl δ g hS) G))) p
      (push_kernel_sections_nsmul (modelMap δ g hS) (restrC (bdIncl δ g hS) G) p
        (const_sections_nsmul G p hG)) y) t

/-- **Every stalk of the frame cokernel is finite** when `G` is. -/
theorem frameCoker_stalk_finite [Finite G] (y : Fin m → ℂ) :
    Finite ((stalkG y).obj (cokernel (frameEmbedBd δ g hS hden hfin R G τ))) := by
  have hK : ∀ x : AffPt S, Finite ((stalkG (Y := TopCat.of (AffPt S)) x).obj (kernel (restrC (bdIncl δ g hS) G))) :=
    fun x => by
      have := const_stalk_finite (X := TopCat.of (AffPt S)) G x
      exact Finite.of_injective _ (stalk_kernel_injective (restrC (bdIncl δ g hS) G) x)
  have hB : Finite ((stalkG y).obj (pushRestrSeq (bdIncl δ g hS) G (modelMap δ g hS)).X₁) :=
    finite_push_stalk (modelMap δ g hS)
      (kernel (restrC (bdIncl δ g hS) G) : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (AffPt S)))
      (isFiniteClosed_modelMap δ g hS hfin) y fun x _ => hK x
  exact Finite.of_surjective _ (stalk_coker_surj (frameEmbedBd δ g hS hden hfin R G τ) y)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
