module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.Kernel
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclicity along fibrations; the limit of a tower

The fibration step of the Postnikov induction for the derived-limit comparison, on elements, and
the limit of a tower of simplicial modules.

* **`mooreAcyclic_of_fibre`**: along a Kan fibration `f : A ⟶ B` of simplicial modules, an acyclic
  base and an acyclic fibre give an acyclic source.
* **`holimM_acyclic_of_ses`**: for an objectwise surjective map `α : F ⟶ G` of diagrams, if
  `holimM G` and `holimM (kerDiag α)` are acyclic, so is `holimM F`.
* `towerLim X p`: the limit of a tower `⋯ ⟶ X (n+1) ⟶ X n ⟶ ⋯ ⟶ X 0` of simplicial modules
  (compatible sequences).
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

/-- **An acyclic base and an acyclic fibre give an acyclic source.** -/
theorem mooreAcyclic_of_fibre {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B)
    [Fibration (Umap f)] (hB : MooreAcyclic B) (hF : FibreAcyclic f) : MooreAcyclic A := by
  have hS : H0Surj f := fun b => by
    obtain ⟨v, hv1, hv0⟩ := hB.1 (-b)
    exact ⟨0, v, hv1, by rw [hv0, map_zero, zero_sub]⟩
  have hiso := (homology_isIso_iff_fibre f).2 ⟨hF, hS⟩
  rw [mooreAcyclic_iff_subsingleton] at hB ⊢
  intro n
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 (hiso n)
  exact ⟨fun c c' => hb.1 ((hB n).elim _ _)⟩

/-- **Acyclicity of `holimM` along a short exact sequence of diagrams.** -/
theorem holimM_acyclic_of_ses {J : Type u₁} [Category.{v₁} J]
    {F G : J ⥤ SimplicialObject (ModuleCat.{w} R)} (α : F ⟶ G)
    (hα : ∀ j m, Function.Surjective ((α.app j).app m).hom)
    (hG : MooreAcyclic ((holimM R J).obj G)) (hK : MooreAcyclic ((holimM R J).obj (kerDiag α))) :
    MooreAcyclic ((holimM R J).obj F) := by
  have := holimM_fibration α fun j => fibration_of_surjective (α.app j) (hα j)
  exact mooreAcyclic_of_fibre _ hG ((holimM_fibreAcyclic_iff α).2 hK)

section tower

variable (X : ℕ → SimplicialObject (ModuleCat.{w} R)) (p : ∀ n, X (n + 1) ⟶ X n)

/-- The compatible sequences in degree `m`. -/
def towerSub (m : SimplexCategoryᵒᵖ) : Submodule R (∀ n, (X n).obj m) where
  carrier := {s | ∀ n, ((p n).app m).hom (s (n + 1)) = s n}
  add_mem' {s t} hs ht n := by
    change ((p n).app m).hom (s (n + 1) + t (n + 1)) = s n + t n
    rw [map_add, hs, ht]
  zero_mem' n := map_zero _
  smul_mem' c s hs n := by
    change ((p n).app m).hom (c • s (n + 1)) = c • s n
    rw [map_smul, hs]

/-- **The limit of a tower of simplicial modules.** -/
def towerLim : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (towerSub X p m)
  map {m m'} θ := ModuleCat.ofHom
    { toFun := fun s => ⟨fun n => ((X n).map θ).hom (s.1 n), fun n => by
        change ((p n).app m').hom (((X (n + 1)).map θ).hom (s.1 (n + 1))) = _
        rw [app_map_apply, s.2 n]⟩
      map_add' := fun s t => Subtype.ext (funext fun n => map_add _ _ _)
      map_smul' := fun c s => Subtype.ext (funext fun n => map_smul _ _ _) }
  map_id m := by
    ext s : 2
    apply Subtype.ext
    funext n
    change ((X n).map (𝟙 m)).hom (s.1 n) = s.1 n
    rw [(X n).map_id]; rfl
  map_comp θ θ' := by
    ext s : 2
    apply Subtype.ext
    funext n
    change ((X n).map (θ ≫ θ')).hom (s.1 n) = ((X n).map θ').hom (((X n).map θ).hom (s.1 n))
    rw [(X n).map_comp]; rfl

variable {X p}

lemma towerLim_δ_val {k : ℕ} (i : Fin (k + 2)) (s : (towerLim X p) _⦋k + 1⦌) (n : ℕ) :
    (((towerLim X p).δ i).hom s).1 n = ((X n).δ i).hom (s.1 n) := rfl

variable (hX : ∀ n, MooreAcyclic (X n)) (hp : ∀ n m, Function.Surjective ((p n).app m).hom)

end tower

end HolimTot

end StableAdams.EtaleHomotopyType
