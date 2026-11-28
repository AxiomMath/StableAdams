module

public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.Relative
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornRestrictionSurjective
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the relative mapping modules

* `relModIsoRelMap`: `U (relMod N n) ≅ RelMap N n` (families vanishing on every face are exactly the
  maps vanishing on `Δ[r] ⊗ ∂Δ[n+1]`, `rel_vanish`);
* `kerHornResIsoRelMap`: `U (ker (hornRes N n)) ≅ RelMap N (n+1)` as simplicial sets;
* **`subsingleton_moore_relMod`**: `H_k(N (relMod N n)) = 0` when `H_j(N N) = 0` for `j ≤ k + n + 1`
  (through `π_k(RelMap N n) = 0`);
* **`subsingleton_moore_kerHornRes`**: `H_k(N (ker hornRes N n)) = 0` when `H_j(N N) = 0` for
  `j ≤ k + n + 2`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet StableAdams.GammaSpaceHomotopyTheory
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))

lemma relMod_boundary_vanish (n : ℕ) {r : SimplexCategoryᵒᵖ} (g : (relMod N n).obj r) :
    SSet.stdSimplex.obj r.unop ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
      homSubToHom g.1 = SSet.const (zeroV N) := by
  ext m z
  change g.1.1 m (z.1, z.2.1) = (N.map (SimplexCategory.const m.unop ⦋0⦌ 0).op).hom 0
  rw [map_zero]
  have hs : ¬ Function.Surjective (SSet.stdSimplex.objEquiv z.2.1).toOrderHom := z.2.2
  obtain ⟨j, hj⟩ := not_forall.1 hs
  exact rel_vanish N n g (z.1, z.2.1) j fun k hk => hj ⟨k, hk⟩

lemma relMap_face_vanish (n : ℕ) {r : SimplexCategoryᵒᵖ} (y : (RelMap N n).obj r) :
    (homToHomSub (y.1 : SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1] ⟶ UM N) :
      (mapMod Δ[n + 1] N).obj r) ∈ faceVanishS N n (fun _ => True) r := by
  refine (mem_faceVanishS N (I := fun _ => True)
    (homToHomSub (y.1 : SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1] ⟶ UM N) :
      (mapMod Δ[n + 1] N).obj r)).2 fun i _ => ?_
  apply Subtype.ext
  funext m z
  have hmiss : ∀ k, (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app m z.2)).toOrderHom k ≠ i :=
    fun k => Fin.succAbove_ne _ _
  have h := congrArg (fun f => f.app m
    ((z.1, ⟨(SSet.stdSimplex.map (SimplexCategory.δ i)).app m z.2, mem_boundary_of_miss _ i hmiss⟩) :
      (SSet.stdSimplex.obj r.unop ⊗ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj m)) y.2
  change (y.1 : SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1] ⟶ UM N).app m (z.1, _) =
    (N.map (SimplexCategory.const m.unop ⦋0⦌ 0).op).hom 0 at h
  rw [map_zero] at h
  exact h

/-- **`U (relMod N n) ≅ RelMap N n`.** -/
def relModIsoRelMap (n : ℕ) : UM (relMod N n) ≅ RelMap N n where
  hom :=
    { app := fun _ => TypeCat.ofHom fun g => ⟨homSubToHom g.1, relMod_boundary_vanish N n g⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun y => ⟨homToHomSub y.1, relMap_face_vanish N n y⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma mem_relS_iff_ker' (n : ℕ) (r : SimplexCategoryᵒᵖ) (x : (mapMod Δ[n + 1 + 1] N).obj r) :
    x ∈ faceVanishS N (n + 1) (fun _ => True) r ↔
      x ∈ faceVanishS N (n + 1) (fun i => i ≠ 0) r ∧ ((faceRes N (n + 1) 0).app r).hom x = 0 := by
  rw [mem_faceVanishS, mem_faceVanishS]
  constructor
  · intro h
    exact ⟨fun i _ => h i trivial, h 0 trivial⟩
  · rintro ⟨h, h0⟩ i _
    by_cases hi : i = 0
    · subst hi; exact h0
    · exact h i hi

lemma kerToRel_mem (n : ℕ) {r : SimplexCategoryᵒᵖ} (x : (kerObj (hornRes N n)).obj r) :
    x.1.1 ∈ faceVanishS N (n + 1) (fun _ => True) r := by
  refine (mem_relS_iff_ker' N n r x.1.1).2 ⟨x.1.2, ?_⟩
  have h0 : ((hornRes N n).app r).hom x.1 = 0 := LinearMap.mem_ker.1 x.2
  have h1 := congrArg Subtype.val h0
  rw [hornRes_app_val] at h1
  exact h1

/-- The map `U (ker (hornRes N n)) ⟶ RelMap N (n+1)`. -/
def kerToRelMap (n : ℕ) : UM (kerObj (hornRes N n)) ⟶ RelMap N (n + 1) where
  app _ := TypeCat.ofHom fun x => ⟨homSubToHom x.1.1,
    relMod_boundary_vanish N (n + 1) (⟨x.1.1, kerToRel_mem N n x⟩ : (relMod N (n + 1)).obj _)⟩
  naturality _ _ _ := rfl

lemma kerToRelMap_bijective (n : ℕ) (r : SimplexCategoryᵒᵖ) :
    Function.Bijective ((kerToRelMap N n).app r) := by
  refine ⟨fun x x' h => ?_, fun y => ?_⟩
  · have h1 := congrArg Subtype.val h
    have h2 : x.1.1 = x'.1.1 := (homSubEquiv _ N).injective h1
    exact Subtype.ext (Subtype.ext h2)
  · let g : (relMod N (n + 1)).obj r := ⟨homToHomSub y.1, relMap_face_vanish N (n + 1) y⟩
    have hmem := (mem_relS_iff_ker' N n r g.1).1 g.2
    refine ⟨⟨⟨g.1, hmem.1⟩, ?_⟩, rfl⟩
    change ((hornRes N n).app r).hom ⟨g.1, hmem.1⟩ = 0
    apply Subtype.ext
    exact hmem.2

/-- **`U (ker (hornRes N n)) ≅ RelMap N (n+1)`.** -/
def kerHornResIsoRelMap (n : ℕ) : UM (kerObj (hornRes N n)) ≅ RelMap N (n + 1) :=
  have : ∀ r, IsIso ((kerToRelMap N n).app r) := fun r =>
    (isIso_iff_bijective _).2 (kerToRelMap_bijective N n r)
  have : IsIso (kerToRelMap N n) := NatIso.isIso_of_isIso_app _
  asIso (kerToRelMap N n)

/-- Moore homology of a simplicial module vanishes in degree `k` if `π_k` of a Kan complex
isomorphic to its underlying simplicial set vanishes at the image of `0`. -/
lemma subsingleton_moore_of_iso {G : SimplicialObject (ModuleCat.{u} R)} {K : SSet.{u}}
    [KanComplex K] (e : UM G ≅ K) (k : ℕ)
    (h : Subsingleton (KanCx.π K k (e.hom.app _ (zeroV G)))) :
    Subsingleton ((moore G).homology k) := by
  have hb := BKCompleteness.mapπ_bijective_of_iso e k (zeroV G)
  have : Subsingleton (KanCx.π (UM G) k (zeroV G)) := hb.1.subsingleton
  rcases k with _ | k
  · exact ((Milnor.π0Equiv (zeroV G)).trans (piZeroEquiv G)).symm.subsingleton
  · exact (vertexEquiv G k (zeroV G)).symm.subsingleton

/-- **`H_k(N (relMod N n)) = 0` when `H_j(N N) = 0` for `j ≤ k + n + 1`.** -/
theorem subsingleton_moore_relMod (n k : ℕ)
    (hN : ∀ j ≤ k + n + 1, Subsingleton ((moore N).homology j)) :
    Subsingleton ((moore (relMod N n)).homology k) := by
  let _ := kanComplex_relMap (N := N) (s := n)
  exact subsingleton_moore_of_iso (relModIsoRelMap N n) k (subsingleton_π_relMap k hN _)

/-- **`H_k(N (ker hornRes N n)) = 0` when `H_j(N N) = 0` for `j ≤ k + n + 2`.** -/
theorem subsingleton_moore_kerHornRes (n k : ℕ)
    (hN : ∀ j ≤ k + n + 2, Subsingleton ((moore N).homology j)) :
    Subsingleton ((moore (kerObj (hornRes N n))).homology k) := by
  let _ := kanComplex_relMap (N := N) (s := n + 1)
  exact subsingleton_moore_of_iso (kerHornResIsoRelMap N n) k
    (subsingleton_π_relMap k (fun j hj => hN j (by omega)) _)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
