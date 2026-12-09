module

public import StableAdams.Topology.Sheaves.Abelian
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochain
public import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochainNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The presheaf of singular cochains on the opens of a space

The presheaf level of the singular-cochain coresolution of the
constant sheaf. For a field `k` and a space `X`, `cochPre k n` sends an open `U` to the functions
`Sing_n(U) → k` on the actual singular `n`-simplices `(TopCat.toSSet.obj U) _⦋n⦌` (the model of `ConstCoh`), with
restriction along the actual inclusions; `cochD` is the simplicial cochain differential `simpD`.

* `simpD_simpD`: `simpD ∘ simpD = 0` (through `cochainFunEquiv_pull`);
* `inclOp`, `cochPre`, `cochPre_map_apply`, `cochD`, **`cochD_comp`**;
* **`isFlasque_cochPre`**: the cochain presheaf is flasque (extension by zero along the injective map of singular
  simplices of an open into a larger one).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type u) [Field k]

/-- **`simpD ∘ simpD = 0`.** -/
lemma simpD_simpD (S : SSet.{u}) (m : ℕ) (f : S _⦋m⦌ → k) : simpD k S (m + 1) (simpD k S m f) = 0 := by
  obtain ⟨φ, rfl⟩ := (cochainFunEquiv k S m).surjective f
  rw [← cochainFunEquiv_pull, ← cochainFunEquiv_pull]
  have : pull (dIn (simpC k S) (m + 1)) (pull (dIn (simpC k S) m) φ) = 0 := by
    apply Cochain.toLin.injective
    refine LinearMap.ext fun v => ?_
    rw [pull_apply, pull_apply, map_zero, LinearMap.zero_apply]
    have h := congrArg (fun ψ => ModuleCat.Hom.hom ψ v) ((simpC k S).d_comp_d (m + 2) (m + 1) m)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    change Cochain.toLin φ (((simpC k S).d (m + 1) m).hom (((simpC k S).d (m + 2) (m + 1)).hom v)) = 0
    rw [h, map_zero]
  rw [this, map_zero]

variable {X : TopCat.{u}}

/-- The inclusion of opens `V ≤ U` as a map of spaces. -/
def inclOp {V U : Opens X} (h : V ⟶ U) : TopCat.of V ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨x.1, leOfHom h x.2⟩, by fun_prop⟩

lemma inclOp_id (U : Opens X) : inclOp (𝟙 U) = 𝟙 (TopCat.of U) := rfl

lemma inclOp_comp {W V U : Opens X} (g : W ⟶ V) (h : V ⟶ U) : inclOp (g ≫ h) = inclOp g ≫ inclOp h := rfl

/-- **The presheaf of singular `n`-cochains**: `U ↦ (Sing_n(U) → k)`. -/
def cochPre (n : ℕ) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ((TopCat.toSSet.obj (TopCat.of U.unop)) _⦋n⦌ → k)
  map {U V} i := AddCommGrpCat.ofHom (precompK k ((TopCat.toSSet.map (inclOp i.unop)).app _))
  map_id U := by
    ext c σ
    change c ((TopCat.toSSet.map (inclOp (𝟙 U.unop))).app _ σ) = c σ
    rw [inclOp_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {U V W} i j := by
    ext c σ
    change c ((TopCat.toSSet.map (inclOp (j.unop ≫ i.unop))).app _ σ) =
      c ((TopCat.toSSet.map (inclOp i.unop)).app _ ((TopCat.toSSet.map (inclOp j.unop)).app _ σ))
    rw [inclOp_comp, CategoryTheory.Functor.map_comp]
    rfl

lemma cochPre_map_apply (n : ℕ) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (c : (cochPre k n).obj U)
    (σ : (TopCat.toSSet.obj (TopCat.of V.unop)) _⦋n⦌) :
    (cochPre (X := X) k n).map i c σ = c ((TopCat.toSSet.map (inclOp i.unop)).app _ σ) := rfl

/-- **The singular coboundary** `cochPre n ⟶ cochPre (n + 1)`. -/
def cochD (n : ℕ) : cochPre (X := X) k n ⟶ cochPre k (n + 1) where
  app U := AddCommGrpCat.ofHom (simpD k (TopCat.toSSet.obj (TopCat.of U.unop)) n)
  naturality {U V} i := by
    ext c
    exact (simpD_naturality k (TopCat.toSSet.map (inclOp i.unop)) n c).symm

/-- **`d ∘ d = 0` on singular cochains.** -/
theorem cochD_comp (n : ℕ) : cochD (X := X) k n ≫ cochD k (n + 1) = 0 := by
  ext U c
  exact simpD_simpD k _ n c

/-- **The singular cochain presheaf is flasque**: cochains on `V ≤ U` extend by zero to `U`. -/
theorem isFlasque_cochPre (n : ℕ) : TopCat.Presheaf.IsFlasque (cochPre (X := X) k n) where
  epi {U V} i := by
    classical
    rw [AddCommGrpCat.epi_iff_surjective]
    intro c
    let ι := (TopCat.toSSet.map (inclOp i.unop)).app (op ⦋n⦌)
    have hinj : Function.Injective ι := by
      intro σ τ h
      apply ((TopCat.of V.unop).toSSetObjEquiv (op ⦋n⦌)).injective
      ext x
      have := congrArg (fun s => ((TopCat.of U.unop).toSSetObjEquiv (op ⦋n⦌) s x).1) h
      exact this
    refine ⟨fun τ => if h : ∃ σ, ι σ = τ then c h.choose else 0, ?_⟩
    funext σ
    change (if h : ∃ σ', ι σ' = ι σ then c h.choose else 0) = c σ
    rw [dite_eq_left ⟨σ, rfl⟩]
    exact congrArg c (hinj (⟨σ, rfl⟩ : ∃ σ', ι σ' = ι σ).choose_spec)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
