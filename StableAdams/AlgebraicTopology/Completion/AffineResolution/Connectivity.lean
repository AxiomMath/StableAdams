module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The affine monad and connectivity

For a commutative ring `R`, the notions of connectivity used for the affine free-module functor
`A_R = simplicialMonad R` on simplicial sets, and their comparison on simplicial modules:

* `IsConnectedMap n a` (maps of Kan complexes): `π₀ a` surjective, and for `n > 0` injective;
  `π_k a` bijective at every vertex for `1 ≤ k < n`, surjective for `k = n`
  ("`a` is `n`-connected", in the convention: iso below `n`, epi at `n`, all basepoints);
* `IsHomConnected R n f` (maps of simplicial sets): `H_k(f; R)` an isomorphism for `k < n` and an
  epimorphism for `k = n` (Mathlib's `SSet.homologyMap f (ModuleCat.of R R)`);
* `IsMooreConnected n g` (maps of simplicial modules): the normalized Moore complex map is a
  homology isomorphism for `k < n` and an epimorphism for `k = n`;
* `isConnectedMap_Umap`, `isMooreConnected_of_isConnectedMap_Umap`: a map of simplicial modules is
  Moore-homology `n`-connected if and only if it is `n`-connected on the underlying Kan complexes;
* `mooreHomology_Vmap`: for a pointed map `f`, if `H_k(f; R)` is an isomorphism (resp. an
  epimorphism), so is `H_k` of the normalized Moore complex of the reduced chains `V f`
  (`V X = ker(ε : R[X] → R)`);
* `isConnectedMap_conj`: `n`-connectivity is invariant under conjugation by isomorphisms;
* `kanComplex_affine`: `A_R X` is a Kan complex for a pointed `X`.

The classical theorem that an `n`-connected map of Kan complexes is `R`-homologically
`n`-connected (relative Hurewicz / Whitehead, "`π`-connectivity implies homology connectivity") is
isolated here as the explicit proposition `PiToHomologyConnectivity R n`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory KanCx StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
 StableAdams.ArithmeticFractureSquare.Affine

/-! ### Connectivity of maps -/

/-- **An `n`-connected map of Kan complexes**: `π₀` surjective (and injective if `n > 0`); at
every vertex `x`, `π_k` bijective for `1 ≤ k < n` and surjective for `k = n`. -/
structure IsConnectedMap (n : ℕ) {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) :
    Prop where
  surjective_π₀ : Function.Surjective (SSet.mapπ₀ a)
  injective_π₀ : 0 < n → Function.Injective (SSet.mapπ₀ a)
  bijective_π : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 < n →
    Function.Bijective (mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x))
  surjective_π : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 = n →
    Function.Surjective (mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x))

/-- **An `R`-homologically `n`-connected map of simplicial sets**: `H_k(f; R)` is an isomorphism
for `k < n` and an epimorphism for `k = n`. -/
structure IsHomConnected (R : Type u) [CommRing R] (n : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y) :
    Prop where
  isIso : ∀ k < n, IsIso (SSet.homologyMap f (ModuleCat.of R R) k)
  epi : Epi (SSet.homologyMap f (ModuleCat.of R R) n)

/-- The relative Hurewicz direction: every `n`-connected map of Kan complexes is
`R`-homologically `n`-connected. -/
def PiToHomologyConnectivity (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∀ {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L), IsConnectedMap n a →
    IsHomConnected R n a

/-! ### Homotopy maps of isomorphisms and conjugation -/

section Conj

variable {K L K' L' : SSet.{u}} [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L']

lemma mapπ_bijective_of_iso (e : K ≅ L) (k : ℕ) (x : K _⦋0⦌) :
    Function.Bijective (mapπ (n := k) e.hom (rfl : e.hom.app _ x = e.hom.app _ x)) := by
  have hx : e.inv.app _ (e.hom.app _ x) = x := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id, NatTrans.id_app,
      ConcreteCategory.id_apply]
  have hy : ∀ y : L _⦋0⦌, e.hom.app _ (e.inv.app _ y) = y := fun y => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e.inv_hom_id, NatTrans.id_app,
      ConcreteCategory.id_apply]
  refine Function.bijective_iff_has_inverse.2 ⟨mapπ e.inv hx, fun s => ?_, fun s => ?_⟩
  · rw [mapπ_comp, mapπ_congr e.hom_inv_id _ rfl, mapπ_id]
  · rw [mapπ_comp]
    rw [mapπ_congr e.inv_hom_id _ rfl, mapπ_id]

lemma mapπ_bijective_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    {x : X _⦋0⦌} {y y' : Y _⦋0⦌} {n : ℕ} (h : f.app _ x = y) (e : y = y')
    (hb : Function.Bijective (mapπ (n := n) f h)) :
    Function.Bijective (mapπ (n := n) f (h.trans e)) := by
  subst e; exact hb

lemma mapπ_surjective_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    {x : X _⦋0⦌} {y y' : Y _⦋0⦌} {n : ℕ} (h : f.app _ x = y) (e : y = y')
    (hs : Function.Surjective (mapπ (n := n) f h)) :
    Function.Surjective (mapπ (n := n) f (h.trans e)) := by
  subst e; exact hs

/-- **Conjugation invariance**: if `a ≫ e₂ = e₁ ≫ b` with `e₁`, `e₂` isomorphisms and `b`
`n`-connected, then `a` is `n`-connected. -/
theorem isConnectedMap_conj {n : ℕ} (a : K ⟶ L) (b : K' ⟶ L') (e₁ : K ≅ K') (e₂ : L ≅ L')
    (w : a ≫ e₂.hom = e₁.hom ≫ b) (hb : IsConnectedMap n b) : IsConnectedMap n a := by
  have h0 : SSet.mapπ₀ e₂.hom ∘ SSet.mapπ₀ a = SSet.mapπ₀ b ∘ SSet.mapπ₀ e₁.hom := by
    funext s
    simp only [Function.comp_apply]
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, w]
  have b₁ := StableAdams.GammaSpaceHomotopyTheory.Models.mapπ₀_bijective_of_iso e₁
  have b₂ := StableAdams.GammaSpaceHomotopyTheory.Models.mapπ₀_bijective_of_iso e₂
  have hw : ∀ x : K _⦋0⦌, b.app _ (e₁.hom.app _ x) = e₂.hom.app _ (a.app _ x) := fun x =>
    (congrArg (fun t : K ⟶ L' => t.app _ x) w).symm
  have hpi : ∀ (k : ℕ) (x : K _⦋0⦌),
      mapπ (n := k) e₂.hom rfl ∘ mapπ (n := k) a (rfl : a.app _ x = a.app _ x) =
        mapπ (n := k) b (hw x) ∘
          mapπ (n := k) e₁.hom (rfl : e₁.hom.app _ x = e₁.hom.app _ x) := by
    intro k x
    funext s
    simp only [Function.comp_apply]
    rw [mapπ_comp, mapπ_comp]
    exact mapπ_congr w _ _ s
  refine ⟨?_, fun hn => ?_, fun k x hk => ?_, fun k x hk => ?_⟩
  · have : Function.Surjective (SSet.mapπ₀ e₂.hom ∘ SSet.mapπ₀ a) := by
      rw [h0]; exact hb.surjective_π₀.comp b₁.2
    exact Function.Surjective.of_comp_left this b₂.1
  · have : Function.Injective (SSet.mapπ₀ e₂.hom ∘ SSet.mapπ₀ a) := by
      rw [h0]; exact (hb.injective_π₀ hn).comp b₁.1
    exact Function.Injective.of_comp this
  · have hb' := mapπ_bijective_congr b rfl (hw x) (hb.bijective_π k (e₁.hom.app _ x) hk)
    have : Function.Bijective (mapπ (n := k + 1) e₂.hom rfl ∘
        mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x)) := by
      rw [hpi]; exact hb'.comp (mapπ_bijective_of_iso e₁ (k + 1) x)
    exact (Function.Bijective.of_comp_iff' (mapπ_bijective_of_iso e₂ (k + 1) _) _).1 this
  · have hs := mapπ_surjective_congr b rfl (hw x) (hb.surjective_π k (e₁.hom.app _ x) hk)
    have : Function.Surjective (mapπ (n := k + 1) e₂.hom rfl ∘
        mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x)) := by
      rw [hpi]; exact hs.comp (mapπ_bijective_of_iso e₁ (k + 1) x).2
    intro t
    obtain ⟨s, hs⟩ := this (mapπ (n := k + 1) e₂.hom rfl t)
    exact ⟨s, (mapπ_bijective_of_iso e₂ (k + 1) _).1 hs⟩

end Conj

/-! ### Simplicial modules: homotopy connectivity is Moore-homology connectivity -/

section Modules

variable {R : Type u} [CommRing R] {G H : SimplicialObject (ModuleCat.{u} R)}

/-- Moore-homology `n`-connectivity of a map of simplicial modules. -/
structure IsMooreConnected (n : ℕ) (g : G ⟶ H) : Prop where
  isIso : ∀ k < n, IsIso (HomologicalComplex.homologyMap
    ((normalizedMooreComplex (ModuleCat.{u} R)).map g) k)
  epi : Epi (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map g) n)

lemma bij_of_conj {A B A' B' : Type*} (e₁ : A ≃ A') (e₂ : B ≃ B') {g : A → B}
    {g' : A' → B'} (h : ∀ a, e₂ (g a) = g' (e₁ a)) :
    (Function.Surjective g ↔ Function.Surjective g') ∧
      (Function.Injective g ↔ Function.Injective g') := by
  have hg : g = e₂.symm ∘ g' ∘ e₁ := by
    funext a; simp [← h]
  subst hg
  constructor
  · constructor
    · intro hs b
      obtain ⟨a, ha⟩ := hs (e₂.symm b)
      exact ⟨e₁ a, by simpa using congrArg e₂ ha⟩
    · intro hs
      exact e₂.symm.surjective.comp (hs.comp e₁.surjective)
  · constructor
    · intro hi a a' h
      have := hi (a₁ := e₁.symm a) (a₂ := e₁.symm a') (by simp [h])
      simpa using congrArg e₁ this
    · intro hi
      exact e₂.symm.injective.comp (hi.comp e₁.injective)

/-- **Simplicial modules**: a Moore-homology `n`-connected map is `n`-connected on the underlying
Kan complexes, at every vertex. -/
theorem isConnectedMap_Umap {n : ℕ} (g : G ⟶ H) (hg : IsMooreConnected n g) :
    IsConnectedMap n (Umap g) := by
  have surj_of_epi : ∀ k, Epi (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map g) k) →
      Function.Surjective (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map g) k).hom := fun k h =>
    (ModuleCat.epi_iff_surjective _).1 h
  have h0 := bij_of_conj (piZeroEquiv G) (piZeroEquiv H) (piZeroEquiv_naturality G g)
  have hk := fun (k : ℕ) (a : (U G) _⦋0⦌) =>
    bij_of_conj (vertexEquiv G k a) (vertexEquiv H k ((Umap g).app _ a))
      (vertexEquiv_naturality k g a)
  refine ⟨?_, fun hn => ?_, fun k x hk' => ?_, fun k x hk' => ?_⟩
  · refine h0.1.2 ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact surj_of_epi 0 hg.epi
    · have := hg.isIso 0 hn
      exact (ConcreteCategory.bijective_of_isIso _).2
  · have := hg.isIso 0 hn
    exact h0.2.2 (ConcreteCategory.bijective_of_isIso _).1
  · have := hg.isIso (k + 1) hk'
    exact ⟨(hk k x).2.2 (ConcreteCategory.bijective_of_isIso _).1,
      (hk k x).1.2 (ConcreteCategory.bijective_of_isIso _).2⟩
  · subst hk'
    exact (hk k x).1.2 (surj_of_epi _ hg.epi)

/-- Conversely, an `n`-connected underlying map is Moore-homology `n`-connected (homotopy at the
zero vertex computes all the Moore homology). -/
theorem isMooreConnected_of_isConnectedMap_Umap {n : ℕ} (g : G ⟶ H)
    (hg : IsConnectedMap n (Umap g)) : IsMooreConnected n g := by
  have h0 := bij_of_conj (piZeroEquiv G) (piZeroEquiv H) (piZeroEquiv_naturality G g)
  have hk := fun (k : ℕ) =>
    bij_of_conj (vertexEquiv G k (zeroV G)) (vertexEquiv H k ((Umap g).app _ (zeroV G)))
      (vertexEquiv_naturality k g (zeroV G))
  have iso_of_bij : ∀ k, Function.Bijective (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map g) k).hom →
      IsIso (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map g) k) :=
    fun k h => (ConcreteCategory.isIso_iff_bijective _).2 h
  refine ⟨fun k hk' => ?_, ?_⟩
  · rcases k with _ | k
    · exact iso_of_bij 0 ⟨h0.2.1 (hg.injective_π₀ hk'), h0.1.1 hg.surjective_π₀⟩
    · have hb := hg.bijective_π k (zeroV G) hk'
      exact iso_of_bij (k + 1) ⟨(hk k).2.1 hb.1, (hk k).1.1 hb.2⟩
  · refine (ModuleCat.epi_iff_surjective _).2 ?_
    rcases n with _ | k
    · exact h0.1.1 hg.surjective_π₀
    · exact (hk k).1.1 (hg.surjective_π k (zeroV G) rfl)

end Modules

/-! ### Homology of `f` versus Moore homology of `V f` -/

section Transfer

variable {ι : Type*} {c : ComplexShape ι} {C : Type*} [Category C] [Abelian C]

/-- In a commutative square `φ ≫ e' = e ≫ ψ` whose sides `e`, `e'` are homology isomorphisms
in degree `k`, `φ` is a homology isomorphism (resp. epimorphism) in degree `k` iff `ψ` is. -/
lemma homologyMap_transfer {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (φ : K₁ ⟶ K₂) (ψ : L₁ ⟶ L₂)
    (e : K₁ ⟶ L₁) (e' : K₂ ⟶ L₂) (w : φ ≫ e' = e ≫ ψ) (k : ι)
    [IsIso (HomologicalComplex.homologyMap e k)] [IsIso (HomologicalComplex.homologyMap e' k)] :
    (IsIso (HomologicalComplex.homologyMap φ k) ↔ IsIso (HomologicalComplex.homologyMap ψ k)) ∧
      (Epi (HomologicalComplex.homologyMap φ k) ↔ Epi (HomologicalComplex.homologyMap ψ k)) := by
  have hw := congrArg (fun t => HomologicalComplex.homologyMap t k) w
  simp only [HomologicalComplex.homologyMap_comp] at hw
  have hψ : HomologicalComplex.homologyMap ψ k = inv (HomologicalComplex.homologyMap e k) ≫
      HomologicalComplex.homologyMap φ k ≫ HomologicalComplex.homologyMap e' k := by
    rw [hw, IsIso.inv_hom_id_assoc]
  have hφ : HomologicalComplex.homologyMap φ k = HomologicalComplex.homologyMap e k ≫
      HomologicalComplex.homologyMap ψ k ≫ inv (HomologicalComplex.homologyMap e' k) := by
    rw [← reassoc_of% hw, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hψ]; infer_instance
  · rw [hφ]; infer_instance
  · rw [hψ]; infer_instance
  · rw [hφ]; infer_instance

variable (R : Type u) [CommRing R]

/-- **The homology of `f` controls the Moore homology of `V f`**: for a pointed map `f`, if
`H_k(f; R)` is an isomorphism (resp. epimorphism), so is `H_k(N (V f))`. -/
theorem mooreHomology_Vmap {X Y : SSet.{u}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (k : ℕ) :
    (IsIso (SSet.homologyMap f (ModuleCat.of R R) k) →
      IsIso (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f)) k)) ∧
    (Epi (SSet.homologyMap f (ModuleCat.of R R) k) →
      Epi (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f)) k)) := by
  -- `R[f]` versus Mathlib's chains
  have hF := homologyMap_transfer ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f))
    (SSet.chainComplexMap f (ModuleCat.of R R)) (chainIso R X).hom (chainIso R Y).hom
    (chainIso_comm R f).symm k
  -- the retract `V f` of `R[f]`
  have hr := (retractArrow R f hf).map (alternatingFaceMapComplex (ModuleCat.{u} R)) |>.map
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) k)
  -- normalized versus alternating
  have : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R X)).quasiIso_hom.quasiIsoAt k)
  have : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R Y)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R Y)).quasiIso_hom.quasiIsoAt k)
  have hN := homologyMap_transfer ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f))
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Vmap R f))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R Y))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).naturality (Vmap R f)) k
  refine ⟨fun h => hN.1.2 ?_, fun h => hN.2.2 ?_⟩
  · have h' := hF.1.2 h
    exact (MorphismProperty.isomorphisms _).of_retract hr h'
  · have h' := hF.2.2 h
    exact (MorphismProperty.epimorphisms _).of_retract hr h'

end Transfer

/-! ### The affine monad preserves connectivity -/

section Affine

variable (R : Type u) [CommRing R]

/-- `A_R X` is a Kan complex for a pointed `X`. -/
theorem kanComplex_affine {X : SSet.{u}} (x₀ : X _⦋0⦌) :
    KanComplex ((simplicialMonad R).obj X) :=
  StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (transl R X x₀).symm

end Affine

end StableAdams.ArithmeticFractureSquare.BKCompleteness
