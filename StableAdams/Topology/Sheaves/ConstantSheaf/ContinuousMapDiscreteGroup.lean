/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.IsoFramesTrivialization
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous functions to a discrete group form the constant sheaf

For a space `X` and a discrete abelian group `G`, constants define a morphism of presheaves
`constCont : G ⟶ C(-, G)` (**`constCont`**) which is locally injective (two constants agreeing at a point are equal)
and locally surjective (a continuous function to the discrete `G` is constant near each point), hence a
sheafification: **`constantSheafIsoContG : constantSheaf G ≅ C(-, G)`** (Mathlib's constant sheaf).

`restrSh`: the restriction `F|_O` of a sheaf to an open `O`, as an abelian sheaf on `O`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section const

variable (X : TopCat.{0}) (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- **Constants as continuous functions.** -/
def constCont : (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of G) ⟶ contGPresheaf X G where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun c => ContinuousMap.const _ c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ := rfl

lemma constCont_app (U : (Opens X)ᵒᵖ) (c : G) :
    (show C((unop U : Opens X), G) from (constCont X G).app U c) = ContinuousMap.const _ c := rfl

instance isLocallyInjective_constCont :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (constCont X G) where
  equalizerSieve_mem {U} c c' hcc := by
    intro x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    change c = c'
    exact ContinuousMap.congr_fun (show ContinuousMap.const (unop U : Opens X) (show G from c) =
      ContinuousMap.const _ (show G from c') from hcc) ⟨x, hx⟩

theorem isLocallySurjective_constCont [DiscreteTopology G] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (constCont X G) where
  imageSieve_mem {U} s := by
    intro x hx
    let f : C(U, G) := s
    let c := f ⟨x, hx⟩
    obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 ((isOpen_discrete ({c} : Set G)).preimage f.continuous)
    let N : Opens X := ⟨t, ht⟩ ⊓ U
    have hxt : (⟨x, hx⟩ : U) ∈ Subtype.val ⁻¹' t := by
      rw [hteq]
      rfl
    refine ⟨N, homOfLE inf_le_right, ⟨c, ?_⟩, ⟨hxt, hx⟩⟩
    apply ContinuousMap.ext
    rintro ⟨y, hyt, hyU⟩
    have hy : (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' t := hyt
    rw [hteq] at hy
    exact hy.symm

/-- **The constant sheaf `G` is the sheaf of continuous `G`-valued functions** (`G` discrete). -/
def constantSheafIsoContG [DiscreteTopology G] :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G) ≅ contGSh X G :=
  have := isLocallySurjective_constCont X G
  @asIso _ _ _ _ ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map (constCont X G))
    (((Opens.grothendieckTopology X).W_iff (constCont X G)).1
      (((Opens.grothendieckTopology X).W_iff_isLocallyBijective (constCont X G)).2 ⟨inferInstance, inferInstance⟩)) ≪≫
    (sheafificationIso (contGSh X G)).symm

end const

section generic

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G]

/-- `F|_O` as an abelian sheaf on `O`. -/
abbrev restrSh : OSh (TopCat.of O) := traceTgt F O

end generic

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
