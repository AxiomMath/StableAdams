module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.TelescopeRows
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Telescope maps from integral homology localization

* **`bijective_colim_of_loc`** (modules): a map of sequential colimits induced by `α : F ⟶ G` is bijective if
  (a) every element of `G k` becomes, at a later stage, an `α`-image and (b) elements with equal `α`-images become
  equal at a later stage;
* `homology_map_iterate`: on homology, the transition `k → k + j` of a telescope of `τ` is `H(τ)ʲ`;
* **`quasiIso_colimMap_of_loc`**: for `g : X ⟶ Y` intertwining `τ` and `σ`, the telescope map
  `colim (X, τ) → colim (Y, σ)` is an integral quasi-isomorphism if, in every degree, every class of `H(Y)` is
  carried by some `H(σ)ᵏ` into the image of `H(g)`, and classes with equal `H(g)`-image are equalized by some
  `H(τ)ᵏ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.McDuffSegalGroupCompletion.ActionBar

open StableAdams.McDuffSegalGroupCompletion.IntegralBar

/-- **Bijectivity of a map of sequential colimits of modules from the localization conditions.** -/
theorem bijective_colim_of_loc {F G : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ)} (α : F ⟶ G) {cF : Cocone F} {cG : Cocone G}
    (hF : IsColimit cF) (hG : IsColimit cG) (h : cF.pt ⟶ cG.pt)
    (hh : ∀ k, cF.ι.app k ≫ h = α.app k ≫ cG.ι.app k)
    (ha : ∀ k (y : G.obj k), ∃ m, ∃ hkm : k ≤ m, ∃ x : F.obj m, G.map (homOfLE hkm) y = α.app m x)
    (hb : ∀ k (x x' : F.obj k), α.app k x = α.app k x' →
      ∃ m, ∃ hkm : k ≤ m, F.map (homOfLE hkm) x = F.map (homOfLE hkm) x') :
    Function.Bijective h := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{1} (ULift.{1} ℤ))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hwF : ∀ {i j : ℕ} (hij : i ≤ j) (x : F.obj i), cF.ι.app j (F.map (homOfLE hij) x) = cF.ι.app i x :=
    fun hij x => by rw [← ConcreteCategory.comp_apply, cF.w]
  have hwG : ∀ {i j : ℕ} (hij : i ≤ j) (y : G.obj i), cG.ι.app j (G.map (homOfLE hij) y) = cG.ι.app i y :=
    fun hij y => by rw [← ConcreteCategory.comp_apply, cG.w]
  have hh' : ∀ k (x : F.obj k), h (cF.ι.app k x) = cG.ι.app k (α.app k x) := fun k x => by
    rw [← ConcreteCategory.comp_apply, hh, ConcreteCategory.comp_apply]
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep F hF a
    obtain ⟨j, x', rfl⟩ := Concrete.isColimit_exists_rep F hF b
    set m := max i j
    rw [← hwF (le_max_left i j) x, ← hwF (le_max_right i j) x'] at hab ⊢
    rw [hh', hh'] at hab
    obtain ⟨m', f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq G hG _ _ hab
    rw [Subsingleton.elim g f] at hfg
    have hmm : m ≤ m' := leOfHom f
    rw [Subsingleton.elim f (homOfLE hmm)] at hfg
    have n1 := ConcreteCategory.congr_hom (α.naturality (homOfLE hmm)) (F.map (homOfLE (le_max_left i j)) x)
    have n2 := ConcreteCategory.congr_hom (α.naturality (homOfLE hmm)) (F.map (homOfLE (le_max_right i j)) x')
    simp only [ConcreteCategory.comp_apply] at n1 n2
    obtain ⟨m'', hm, hEq⟩ := hb m' _ _ (n1.trans (hfg.trans n2.symm))
    rw [← hwF hmm, ← hwF hmm (F.map _ x'), ← hwF hm, ← hwF hm (F.map _ (F.map _ x')), hEq]
  · obtain ⟨k, y, rfl⟩ := Concrete.isColimit_exists_rep G hG z
    obtain ⟨m, hkm, x, hx⟩ := ha k y
    exact ⟨cF.ι.app m x, by rw [hh', ← hx, hwG]⟩

/-- On homology, the transition `k → k + j` of a telescope is the `j`-th iterate of `H(τ)`. -/
theorem homology_map_iterate {X : SSet.{1}} (τ : X ⟶ X) (q k : ℕ) (j : ℕ) (y : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj X)) :
    ((seqS τ ⋙ SSet.homologyFunctor liftedIntegerCoefficient q).map (homOfLE (Nat.le_add_right k j))) y =
      (⇑(SSet.homologyMap τ liftedIntegerCoefficient q))^[j] y := by
  induction j with
  | zero =>
    rw [show (homOfLE (Nat.le_add_right k 0) : k ⟶ k + 0) = 𝟙 k from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
    rfl
  | succ j ih =>
    rw [show (homOfLE (Nat.le_add_right k (j + 1)) : k ⟶ k + (j + 1)) =
      homOfLE (Nat.le_add_right k j) ≫ homOfLE (Nat.le_add_right (k + j) 1) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_comp]
    erw [ConcreteCategory.comp_apply, ih, Function.iterate_succ_apply']
    change (SSet.homologyFunctor liftedIntegerCoefficient q).map ((seqS τ).map (homOfLE (Nat.le_add_right (k + j) 1))) _ = _
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl

/-- **The telescope map is an integral quasi-isomorphism under the localization conditions.** -/
theorem quasiIso_colimMap_of_loc {X Y : SSet.{1}} (τ : X ⟶ X) (σ : Y ⟶ Y) (g : X ⟶ Y) (hg : τ ≫ g = g ≫ σ)
    (ha : ∀ q (y : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj Y)), ∃ k, ∃ x : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj X),
      (⇑(SSet.homologyMap σ liftedIntegerCoefficient q))^[k] y = SSet.homologyMap g liftedIntegerCoefficient q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor liftedIntegerCoefficient q).obj X)), SSet.homologyMap g liftedIntegerCoefficient q x = SSet.homologyMap g liftedIntegerCoefficient q x' →
      ∃ k, (⇑(SSet.homologyMap τ liftedIntegerCoefficient q))^[k] x = (⇑(SSet.homologyMap τ liftedIntegerCoefficient q))^[k] x') :
    QuasiIso (SSet.chainComplexMap (colimMap (seqSMap τ σ g hg)) liftedIntegerCoefficient) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hX := homology_isColimit (isColimitOfPreserves chZ (colimit.isColimit (seqS τ))) q
  have hY := homology_isColimit (isColimitOfPreserves chZ (colimit.isColimit (seqS σ))) q
  refine bijective_colim_of_loc (Functor.whiskerRight (seqSMap τ σ g hg) (SSet.homologyFunctor liftedIntegerCoefficient q)) hX hY _
    (fun k => ?_) (fun k y => ?_) (fun k x x' hxx => ?_)
  · change HomologicalComplex.homologyMap (chZ.map (colimit.ι (seqS τ) k)) q ≫
      HomologicalComplex.homologyMap (chZ.map (colimMap (seqSMap τ σ g hg))) q =
      HomologicalComplex.homologyMap (chZ.map g) q ≫ HomologicalComplex.homologyMap (chZ.map (colimit.ι (seqS σ) k)) q
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, ι_colimMap, Functor.map_comp,
      HomologicalComplex.homologyMap_comp]
    rfl
  · obtain ⟨j, x, hx⟩ := ha q y
    exact ⟨k + j, Nat.le_add_right k j, x, (homology_map_iterate σ q k j y).trans hx⟩
  · obtain ⟨j, hj⟩ := hb q x x' hxx
    exact ⟨k + j, Nat.le_add_right k j, (homology_map_iterate τ q k j x).trans
      (hj.trans (homology_map_iterate τ q k j x').symm)⟩

end StableAdams.McDuffSegalGroupCompletion.ActionBar
