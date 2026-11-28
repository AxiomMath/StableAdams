module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivity
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import TauCeti.AlgebraicTopology.Singular.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite generation of `singH`: model comparisons and elementary computations

For a ring `Λ` and spaces in `TopCat.{u}`, with the actual `StableAdams.ArithmeticFractureSquare.SerreSS.singH Λ`
(normalized singular chains, concrete kernel/image homology):

* `fg_singH_iff_mathlibH`: `singH Λ X n` is finitely generated iff Mathlib's (unnormalized) singular
  homology is, by the comparison `SerreSS.abutmentEquiv`;
* `fg_singH_iff_of_kanW`: **weak homotopy equivalences** (`StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence`)
  preserve and reflect finite generation, by `StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff` and the relative
  Hurewicz corollary `StableAdams.ConnectiveComplexKTheory.Connectivity.isIso_homologyMap_of_kanW` on `Sing`;
* `fg_singH_iff_of_iso`: homeomorphisms (isomorphisms in `TopCat`);
* `fg_singH_zero`: `H_0` of a path-connected space is `Λ` (`SerreSS.εN`);
* `fg_singH_contractible`: all degrees for a contractible space.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.SerreSS HomotopicalAlgebra SSet.modelCategoryQuillen AlgebraicTopology
  Simplicial StableAdams.ArithmeticFractureSquare.SimplicialModel

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable (Λ : Type u) [CommRing Λ]

theorem fg_singH_iff_mathlibH (X : TopCat.{u}) (n : ℕ) :
    AddGroup.FG (singH Λ X n) ↔ FGM (mathlibH Λ X n) :=
  fg_iff_of_addEquiv (abutmentEquiv Λ X n).toAddEquiv

/-- **Weak homotopy equivalences preserve finite generation.** -/
theorem fg_singH_iff_of_kanW {Y Z : TopCat.{u}} (f : Y ⟶ Z)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) (n : ℕ) :
    AddGroup.FG (singH Λ Y n) ↔ AddGroup.FG (singH Λ Z n) := by
  have hW : StableAdams.GammaSpaceHomotopyTheory.KanW (TopCat.toSSet.map f) := (StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff f).2 hf
  have := StableAdams.ConnectiveComplexKTheory.Connectivity.isIso_homologyMap_of_kanW (ModuleCat.of Λ Λ)
    (TopCat.toSSet.map f) hW n
  rw [fg_singH_iff_mathlibH, fg_singH_iff_mathlibH]
  exact ⟨fgm_of_iso (asIso (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of Λ Λ) n)),
    fgm_of_iso (asIso (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of Λ Λ) n)).symm⟩

/-- Homeomorphisms preserve finite generation. -/
theorem fg_singH_iff_of_iso {Y Z : TopCat.{u}} (e : Y ≅ Z) (n : ℕ) :
    AddGroup.FG (singH Λ Y n) ↔ AddGroup.FG (singH Λ Z n) := by
  rw [fg_singH_iff_mathlibH, fg_singH_iff_mathlibH]
  let F := (singularHomologyFunctor (ModuleCat.{u} Λ) n).obj (ModuleCat.of Λ Λ)
  exact ⟨fgm_of_iso (F.mapIso e), fgm_of_iso (F.mapIso e).symm⟩

/-- `H_0` of a path-connected space is `Λ`. -/
theorem fg_singH_zero (hΛ : AddGroup.FG Λ) (X : TopCat.{u}) [PathConnectedSpace X] :
    AddGroup.FG (singH Λ X 0) := by
  have : (TopCat.toSSet.obj X).IsConnected := inferInstance
  have : IsIso (εN Λ (TopCat.toSSet.obj X)) := isIso_εN Λ _
  rw [fg_iff_of_addEquiv (hcEquivHomology (singChains Λ X) 0).toAddEquiv]
  exact fgm_of_iso (asIso (εN Λ (TopCat.toSSet.obj X))).symm hΛ

/-- A contractible space. -/
theorem fg_singH_contractible (hΛ : AddGroup.FG Λ) (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ) :
    AddGroup.FG (singH Λ X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : PathConnectedSpace X := inferInstance
    exact fg_singH_zero Λ hΛ X
  · have h := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of Λ Λ) X
      (C := ModuleCat.{u} Λ) hn.ne'
    have : Subsingleton (mathlibH Λ X n) := ModuleCat.subsingleton_of_isZero h
    have : Subsingleton (singH Λ X n) := (abutmentEquiv Λ X n).toEquiv.subsingleton
    exact fg_of_subsingleton

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

/-- **Base edge over a contractible total space** (the loop-space step in abstract form): for a map
`p : E ⟶ Z` with `Sing p` a Kan fibration, `E` contractible, `Z` path connected and simply
connected, and the fibre `p⁻¹(z₀)` path connected with finitely generated homology in every degree,
every `H_n(Z)` is finitely generated. -/
theorem fg_base_of_contractible_total (Λ : Type u) [CommRing Λ] [hΛ : Fact (AddGroup.FG Λ)]
    {E Z : TopCat.{u}} (p : E ⟶ Z) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace Z]
    [SimplyConnectedSpace Z] [ContractibleSpace E] (z₀ : Z) [PathConnectedSpace (p.hom ⁻¹' {z₀})]
    (hF : ∀ q, AddGroup.FG (singH Λ (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p z₀) q))
    (n : ℕ) : AddGroup.FG (singH Λ Z n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact fg_base Λ p z₀ n (fun a ha => ih a ha) (fg_singH_contractible Λ hΛ.out E n)
      (fun b _ => hF b)

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

open StableAdams.ConnectiveComplexKTheory.Connectivity

/-- **Hurewicz vanishing from the relative Hurewicz theorem.** If `Y` is path connected
and `π_k(Y, y) = 0` for `1 ≤ k < n` at every point (hypothesis `hY` for `k + 1 < n`), then `H_m(Y) = 0` for `0 < m < n`. -/
theorem subsingleton_singH_of_connected (Λ : Type u) [CommRing Λ] (Y : TopCat.{u})
    [PathConnectedSpace Y] (n : ℕ)
    (hY : ∀ (y : Y) (k : ℕ), k + 1 < n → Subsingleton (HomotopyGroup (Fin (k + 1)) Y y))
    {m : ℕ} (hm0 : m ≠ 0) (hm : m < n) : Subsingleton (singH Λ Y m) := by
  let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let c : Y ⟶ pt := TopCat.ofHom (ContinuousMap.const Y PUnit.unit)
  have hsubY : ∀ (x : (TopCat.toSSet.obj Y) _⦋0⦌) (k : ℕ), k + 1 < n →
      Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π (TopCat.toSSet.obj Y) (k + 1) x) := fun x k hk => by
    obtain ⟨t, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := Y)).symm.surjective x
    have := hY t k hk
    exact (StableAdams.GammaSpaceHomotopyTheory.SingularCube.singularCubicalEquiv (t := t)).subsingleton
  have hsubpt : ∀ (x : (TopCat.toSSet.obj pt) _⦋0⦌) (k : ℕ),
      Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π (TopCat.toSSet.obj pt) k x) := fun x k => by
    obtain ⟨t, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := pt)).symm.surjective x
    have : Subsingleton (HomotopyGroup (Fin k) pt t) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ =>
        congrArg _ (GenLoop.ext γ δ fun _ => Subsingleton.elim _ _)⟩
    exact (StableAdams.GammaSpaceHomotopyTheory.SingularCube.singularCubicalEquiv (t := t)).subsingleton
  have hπ₀Y : Subsingleton (TopCat.toSSet.obj Y).π₀ := by
    have : Subsingleton (ZerothHomotopy Y) := inferInstance
    exact (StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv Y).subsingleton
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hconn : Conn (TopCat.toSSet.map c) n := by
    refine ⟨fun d => ⟨SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm y₀), Subsingleton.elim _ _⟩, ?_, ?_, ?_⟩
    · intro _ a b _; exact Subsingleton.elim a b
    · intro k x hk
      have := hsubY x k (by omega)
      have := hsubpt ((TopCat.toSSet.map c).app _ x) (k + 1)
      exact ⟨fun a b _ => Subsingleton.elim a b,
        fun b => ⟨StableAdams.GammaSpaceHomotopyTheory.KanCx.π.mk SSet.RelativeMorphism.const, Subsingleton.elim _ _⟩⟩
    · intro k x _
      have := hsubpt ((TopCat.toSSet.map c).app _ x) (k + 1)
      exact fun b => ⟨StableAdams.GammaSpaceHomotopyTheory.KanCx.π.mk SSet.RelativeMorphism.const, Subsingleton.elim _ _⟩
  have hiso := (homConn_of_conn (ModuleCat.of Λ Λ) (TopCat.toSSet.map c) n hconn).1 m hm
  have hpt : Subsingleton (mathlibH Λ pt m) := by
    have : ContractibleSpace pt := inferInstanceAs (ContractibleSpace PUnit.{u + 1})
    exact ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of Λ Λ) pt
        (C := ModuleCat.{u} Λ) hm0)
  have : Subsingleton (mathlibH Λ Y m) :=
    (asIso (SSet.homologyMap (TopCat.toSSet.map c) (ModuleCat.of Λ Λ) m)).toLinearEquiv.toEquiv.subsingleton
  exact (abutmentEquiv Λ Y m).toEquiv.subsingleton

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
