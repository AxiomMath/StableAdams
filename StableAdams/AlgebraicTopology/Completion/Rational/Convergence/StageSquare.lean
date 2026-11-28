module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageFiberMaps
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.MappingModule
public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The commutative square of the stage `Tot_{t+2} Z ⟶ Tot_{t+1} Z`

For a simplicial module `N` and `n : ℕ`, `faceVanish N n I` is the simplicial module of families
`Δ[r] ⊗ Δ[n+1] ⟶ U N` whose restriction to every face `δ_i`, `i ∈ I`, vanishes. Two instances:

* `hornMod N n`: vanishing on the faces `i ≠ 0` (relative to the horn `Λ^{n+1}_0`);
* `relMod N n`: vanishing on every face (the relative mapping module `Ω^{n+1} N`).

`hornRes N n : hornMod N (n+1) ⟶ relMod N n` restricts along the face `δ_0` (its faces are faces
`j + 1 ≠ 0` of the original, `SimplexCategory.δ_comp_δ`).

For a cosimplicial simplicial set `Z` with a linear structure `L` and `N = N^{t+2} = normS L (t+1)`:

* `stageTop L t : Tot_{t+2} Z ⟶ U (hornMod N (t+1))`, `z ↦ π ∘ z_{t+2}` (`top_face_vanish`);
* `stageBot L t : Tot_{t+1} Z ⟶ U (relMod N t)`, `z ↦ π ∘ d⁰ ∘ z_{t+1}` (`bottom_face_vanish`);
* **`stage_square_comm`**: `stageTop ≫ U (hornRes) = (Tot_{t+2} ⟶ Tot_{t+1}) ≫ stageBot`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness.Assembly
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Face-vanishing mapping modules -/

section Modules

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))

/-- Restriction to the face `δ_i : Δ[n] ⟶ Δ[n+1]`. -/
abbrev faceRes (n : ℕ) (i : Fin (n + 2)) : mapMod Δ[n + 1] N ⟶ mapMod Δ[n] N :=
  mapModRes (SSet.stdSimplex.map (SimplexCategory.δ i)) N

/-- The families vanishing on the faces in `I`, degreewise. -/
def faceVanishS (n : ℕ) (I : Fin (n + 2) → Prop) (r : SimplexCategoryᵒᵖ) :
    Submodule R ((mapMod Δ[n + 1] N).obj r) :=
  ⨅ (i : Fin (n + 2)) (_ : I i), LinearMap.ker ((faceRes N n i).app r).hom

lemma faceVanishS_stable (n : ℕ) (I : Fin (n + 2) → Prop) {r r' : SimplexCategoryᵒᵖ}
    (θ : r ⟶ r') (x : (mapMod Δ[n + 1] N).obj r) (hx : x ∈ faceVanishS N n I r) :
    ((mapMod Δ[n + 1] N).map θ).hom x ∈ faceVanishS N n I r' := by
  simp only [faceVanishS, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro i hi
  have h := congrArg (fun φ => φ.hom x) ((faceRes N n i).naturality θ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, hx i hi, map_zero]

/-- **The families `Δ[r] ⊗ Δ[n+1] ⟶ U N` vanishing on the faces in `I`.** -/
abbrev faceVanish (n : ℕ) (I : Fin (n + 2) → Prop) : SimplicialObject (ModuleCat.{u} R) :=
  subObj (mapMod Δ[n + 1] N) (faceVanishS N n I) (faceVanishS_stable N n I)

/-- Vanishing on the faces `i ≠ 0`. -/
abbrev hornMod (n : ℕ) : SimplicialObject (ModuleCat.{u} R) := faceVanish N n (fun i => i ≠ 0)

/-- Vanishing on every face: the relative mapping module `Ω^{n+1} N`. -/
abbrev relMod (n : ℕ) : SimplicialObject (ModuleCat.{u} R) := faceVanish N n (fun _ => True)

lemma mem_faceVanishS {n : ℕ} {I : Fin (n + 2) → Prop} {r : SimplexCategoryᵒᵖ}
    (x : (mapMod Δ[n + 1] N).obj r) :
    x ∈ faceVanishS N n I r ↔ ∀ i, I i → ((faceRes N n i).app r).hom x = 0 := by
  simp only [faceVanishS, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The face restriction of a horn-relative family lies in `relMod`. -/
lemma faceRes_zero_mem (n : ℕ) (r : SimplexCategoryᵒᵖ) (x : (hornMod N (n + 1)).obj r) :
    ((faceRes N (n + 1) 0).app r).hom x.1 ∈ faceVanishS N n (fun _ => True) r := by
  rw [mem_faceVanishS]
  intro j _
  have hx := (mem_faceVanishS N x.1).1 x.2 j.succ (Fin.succ_ne_zero j)
  have hδ : SimplexCategory.δ j ≫ SimplexCategory.δ (0 : Fin (n + 3)) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ j.succ :=
    (SimplexCategory.δ_comp_δ (i := 0) (j := j) (Fin.zero_le _)).symm
  apply Subtype.ext
  funext m y
  have := congrArg (fun g : (mapMod Δ[n + 1] N).obj r => g.1 m
    ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app m y)) hx
  change x.1.1 m ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app m
    ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ j)).app m y)) = 0
  change x.1.1 m ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ j.succ)).app m
    ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app m y)) = 0 at this
  rw [← NatTrans.comp_app_apply, ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, hδ,
    Functor.map_comp, MonoidalCategory.whiskerLeft_comp, NatTrans.comp_app_apply]
  exact this

/-- **Restriction to the face `δ_0`**, `hornMod N (n+1) ⟶ relMod N n`. -/
def hornRes (n : ℕ) : hornMod N (n + 1) ⟶ relMod N n where
  app r := ModuleCat.ofHom (LinearMap.codRestrict _
    (((faceRes N (n + 1) 0).app r).hom ∘ₗ (faceVanishS N (n + 1) (fun i => i ≠ 0) r).subtype)
    fun x => faceRes_zero_mem N n r x)
  naturality r r' θ := by
    ext x
    apply Subtype.ext
    exact congrArg (fun φ => φ.hom x.1) ((faceRes N (n + 1) 0).naturality θ)

lemma hornRes_app_val (n : ℕ) {r : SimplexCategoryᵒᵖ} (x : (hornMod N (n + 1)).obj r) :
    (((hornRes N n).app r).hom x).1 = ((faceRes N (n + 1) 0).app r).hom x.1 := rfl

end Modules

/-! ### The square of the stage -/

section Square

variable {R : Type u} [CommRing R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)
  (t : ℕ)

/-- The top family as an element of `hornMod`. -/
def stageTopFam {r : SimplexCategoryᵒᵖ} (z : ((TotS (t + 2)).obj Z).obj r) :
    (hornMod (normS L (t + 1)) (t + 1)).obj r :=
  ⟨homToHomSub (topFam L (r := r.unop) (s := t + 1) z), (mem_faceVanishS _ _).2 fun i hi => by
    apply Subtype.ext
    funext m y
    exact top_face_vanish L (r := r.unop) (s := t + 1) z i hi m y⟩

/-- **The top map** `Tot_{t+2} Z ⟶ U (hornMod N^{t+2} (t+1))`, `z ↦ π ∘ z_{t+2}`. -/
def stageTop : (TotS (t + 2)).obj Z ⟶ UM (hornMod (normS L (t + 1)) (t + 1)) where
  app _ := TypeCat.ofHom fun z => stageTopFam L t z
  naturality _ _ _ := rfl

/-- The bottom family as an element of `relMod`. -/
def stageBotFam {r : SimplexCategoryᵒᵖ} (z : ((TotS (t + 1)).obj Z).obj r) :
    (relMod (normS L (t + 1)) t).obj r :=
  ⟨homToHomSub (bottomFam L (r := r.unop) (s := t) z), (mem_faceVanishS _ _).2 fun j _ => by
    apply Subtype.ext
    funext m y
    exact bottom_face_vanish L (r := r.unop) (s := t) z j m y⟩

/-- **The bottom map** `Tot_{t+1} Z ⟶ U (relMod N^{t+2} t)`, `z ↦ π ∘ d⁰ ∘ z_{t+1}`. -/
def stageBot : (TotS (t + 1)).obj Z ⟶ UM (relMod (normS L (t + 1)) t) where
  app _ := TypeCat.ofHom fun z => stageBotFam L t z
  naturality _ _ _ := rfl

/-- **The square commutes**: the face `δ_0` of `π ∘ z_{t+2}` is `π ∘ d⁰ ∘ z_{t+1}`. -/
theorem stage_square_comm :
    stageTop L t ≫ Umap (hornRes (normS L (t + 1)) t) = (totSSucc (t + 1)).app Z ≫ stageBot L t := by
  ext r z
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  have hn := znS_naturality (r := r.unop) z (n := t + 1) (m := t + 2) (by omega) le_rfl
    (SimplexCategory.δ 0)
  change ((normProj L (t + 1)).app m).hom ((L.e (t + 2)).inv.app m
    (((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫
      znS z (t + 2) le_rfl).app m y)) = _
  rw [hn]
  rfl

end Square

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
