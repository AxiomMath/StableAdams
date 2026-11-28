module

public import StableAdams.Algebra.Homology.UpperTruncation
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Delooping
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.FirstCodegeneracy
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HurewiczSurjective
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Integers
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.IntegralKanComplex
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.IntegralStableRange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral killing map

For a pointed Kan complex `(B, b₀)` with one component and `π_j(B) = 1` for `1 ≤ j < m`
(`m ≥ 2`), over `R = ULift ℤ`:

* `isIso_homologyMap_of_isIso_moore_V`: an isomorphism on the Moore homology `H_k(N V f)` is one
  on `H_k(f; R)`, `k ≥ 1`;
* `hB B b₀ : B ⟶ U (V B)`, `b ↦ [b] - [b₀]`, with `V (hB) ≫ eps (V B) = 𝟙` (`Vmap_hB_eps`);
* `intKG B m = Γ(τ_{≤ m} N V B)`, concentrated in degree `m` (`kG_conc`), and the linear map
  `kψ : V B ⟶ intKG B m`, an isomorphism on `H_k` for `k ≤ m`;
* **`intKillMap B b₀ m = hB ≫ U kψ : B ⟶ U (intKG B m)`**;
* **`bijective_mapπ_intKillMap`**: it is bijective on `π_m`. The proof uses the integral stable
  range for `eps` and the integral Hurewicz comparison.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### From Moore homology of `V f` to the homology of `f` -/

section Transfer

variable (R : Type u) [CommRing R]

/-- `H_k(V X) ≅ H_k(R[X])` for `k ≥ 1` (alternating complexes). -/
lemma isIso_alt_imap (X : SSet.{u}) (x₀ : X _⦋0⦌) (k : ℕ) (hk : 1 ≤ k) :
    IsIso (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) k) := by
  let A := alternatingFaceMapComplex (ModuleCat.{u} R)
  have hid : HomologicalComplex.homologyMap (A.map (rmap R X x₀)) k ≫
      HomologicalComplex.homologyMap (A.map (imap R X)) k = 𝟙 _ := by
    have := congrArg (fun φ => HomologicalComplex.homologyMap (A.map φ) k) (rmap_imap_add R X x₀)
    simp only [Functor.map_add, Functor.map_comp, HomologicalComplex.homologyMap_add,
      HomologicalComplex.homologyMap_comp, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id] at this
    rw [homologyMap_alt_const_eq_zero R X x₀ k hk, add_zero] at this
    exact this
  have hid' : HomologicalComplex.homologyMap (A.map (imap R X)) k ≫
      HomologicalComplex.homologyMap (A.map (rmap R X x₀)) k = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, imap_rmap,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  exact ⟨⟨_, hid', hid⟩⟩

/-- **An isomorphism on Moore homology of `V f` is one on `H_k(f; R)`**, `k ≥ 1`. -/
theorem isIso_homologyMap_of_isIso_moore_V {X Y : SSet.{u}} (f : X ⟶ Y) (x₀ : X _⦋0⦌)
    (y₀ : Y _⦋0⦌) (k : ℕ) (hk : 1 ≤ k) (h : IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f)) k)) :
    IsIso (SSet.homologyMap f (ModuleCat.of R R) k) := by
  let A := alternatingFaceMapComplex (ModuleCat.{u} R)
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
    (A.map (Vmap R f))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R Y))
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).naturality (Vmap R f)) k
  have hV : IsIso (HomologicalComplex.homologyMap (A.map (Vmap R f)) k) := hN.1.1 h
  have hiX := isIso_alt_imap R X x₀ k hk
  have hiY := isIso_alt_imap R Y y₀ k hk
  have hF : IsIso (HomologicalComplex.homologyMap (A.map (Fmap R f)) k) := by
    have hw := congrArg (fun φ => HomologicalComplex.homologyMap (A.map φ) k) (imap_natural R f)
    simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp] at hw
    have h2 : IsIso (HomologicalComplex.homologyMap (A.map (imap R X)) k ≫
        HomologicalComplex.homologyMap (A.map (Fmap R f)) k) := by
      rw [hw]
      infer_instance
    exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap (A.map (imap R X)) k) _
  have e : SSet.chainComplexMap f (ModuleCat.of R R) =
      (chainIso R X).inv ≫ A.map (Fmap R f) ≫ (chainIso R Y).hom := by
    rw [Iso.eq_inv_comp]
    exact chainIso_comm R f
  change IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of R R)) k)
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

end Transfer

/-! ### The section `b ↦ [b] - [b₀]` -/

section HB

variable (R : Type u) [CommRing R] (B : SSet.{u}) (b₀ : B _⦋0⦌)

/-- `hB : B ⟶ U (V B)`, `b ↦ [b] - [b₀]`. -/
def hB : B ⟶ UU (V R B) := (simplicialMonad R).η.app B ≫ (transl R B b₀).hom

lemma hB_app (n : SimplexCategoryᵒᵖ) (b : B.obj n) :
    (hB R B b₀).app n b = translEquiv R (pt B b₀ n) (unit (R := R) b) := rfl

/-- **`V (hB) ≫ eps (V B) = 𝟙`.** -/
theorem Vmap_hB_eps : Vmap R (hB R B b₀) ≫ eps (V R B) = 𝟙 (V R B) := by
  ext n w
  apply Subtype.ext
  change ((evalSum (mapDomain ((hB R B b₀).app n) w.1) : Vsub R (B.obj n)) : B.obj n →₀ R) = w.1
  have hcomp : mapDomain ((hB R B b₀).app n) w.1 =
      mapDomain (translEquiv R (pt B b₀ n)) (mapDomain (unit (R := R)) w.1) := by
    rw [← mapDomain_comp]
    rfl
  erw [hcomp, Normalized.evalSum_mapDomain_transl, flat_mapDomain_unit, aug_mapDomain,
    (mem_Vsub R w.1).1 w.2, zero_smul, sub_zero]

end HB

/-! ### The killing map -/

section Kill

/-- `ULift ℤ` is generated by `ℤ`. -/
lemma zl_intSurj : ∀ c : Circle.Zl.{u}, ∃ n : ℤ, (n : Circle.Zl.{u}) = c :=
  fun c => ⟨c.down, by ext; simp⟩

variable (B : SSet.{u}) (b₀ : B _⦋0⦌) (m : ℕ)

/-- **`Γ(τ_{≤ m} N V B)`.** -/
abbrev intKG : SimplicialObject (ModuleCat.{u} Circle.Zl.{u}) :=
  CategoryTheory.Abelian.DoldKan.Γ.obj (EMC.tq (moore (V Circle.Zl.{u} B)) m)

/-- The linear map `V B ⟶ Γ(τ_{≤ m} N V B)`. -/
def kψ : V Circle.Zl.{u} B ⟶ intKG B m :=
  Base.dkLift (EMC.tqπ (moore (V Circle.Zl.{u} B)) m ≫
    (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app
      (EMC.tq (moore (V Circle.Zl.{u} B)) m)).inv)

/-- **The integral killing map** `B ⟶ U Γ(τ_{≤ m} N V B)`, `b ↦ kψ([b] - [b₀])`. -/
def intKillMap : B ⟶ UU (intKG B m) := hB Circle.Zl.{u} B b₀ ≫ Umap (kψ B m)

lemma isIso_homologyMap_kψ {k : ℕ} (hk : k ≤ m) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} Circle.Zl.{u})).map (kψ B m)) k) := by
  rw [kψ, Base.map_dkLift]
  erw [HomologicalComplex.homologyMap_comp]
  have h1 := EMC.isIso_homologyMap_tqπ (moore (V Circle.Zl.{u} B)) m hk
  have h2 : IsIso (HomologicalComplex.homologyMap
      (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app
        (EMC.tq (moore (V Circle.Zl.{u} B)) m)).inv k) :=
    ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app
        (EMC.tq (moore (V Circle.Zl.{u} B)) m)).symm).isIso_hom
  exact IsIso.comp_isIso' h1 h2

/-- `H_k(N intKG) ≅ H_k(τ_{≤ m} N V B)`. -/
def kG_homologyIso (k : ℕ) : (moore (intKG B m)).homology k ≅
    (EMC.tq (moore (V Circle.Zl.{u} B)) m).homology k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
    (CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app (EMC.tq (moore (V Circle.Zl.{u} B)) m))

/-- **`intKG` is concentrated in degree `m`** when `H_k(N V B) = 0` for `k < m`. -/
theorem kG_conc (hB : ∀ k < m, Subsingleton ((moore (V Circle.Zl.{u} B)).homology k)) (k : ℕ)
    (hk : k ≠ m) : Subsingleton ((moore (intKG B m)).homology k) := by
  rcases Nat.lt_or_ge k m with h | h
  · have := isIso_homologyMap_kψ B m h.le
    have := hB k h
    exact (asIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} Circle.Zl.{u})).map (kψ B m)) k)).toLinearEquiv.toEquiv
        |>.symm.subsingleton
  · have := EMC.subsingleton_homology_tq (moore (V Circle.Zl.{u} B)) m (show m < k by omega)
    exact (kG_homologyIso B m k).toLinearEquiv.toEquiv.subsingleton

/-- `V (intKillMap) ≫ eps = kψ`. -/
lemma Vmap_intKillMap_eps :
    Vmap Circle.Zl.{u} (intKillMap B b₀ m) ≫ eps (intKG B m) = kψ B m := by
  rw [intKillMap, Normalized.Vmap_comp', Category.assoc, eps_naturality, ← Category.assoc,
    Vmap_hB_eps, Category.id_comp]

/-- **The integral killing map is bijective on `π_{n+2}`** for a connected Kan complex with
`π_{j+1} = 1`, `j ≤ n`. -/
theorem bijective_mapπ_intKillMap (n : ℕ) [KanComplex B] (h0 : Subsingleton B.π₀)
    (hc : ∀ j < n + 1, ∀ y : B _⦋0⦌, Subsingleton (KanCx.π B (j + 1) y)) :
    Function.Bijective (KanCx.mapπ (intKillMap B b₀ (n + 2)) rfl :
      KanCx.π B (n + 2) b₀ → KanCx.π (UU (intKG B (n + 2))) (n + 2) ((intKillMap B b₀ (n + 2)).app _ b₀)) := by
  have hV := subsingleton_moore_V_of_conn Circle.Zl.{u} B b₀ (n + 1) h0 hc
  have hconc := kG_conc B (n + 2) (fun k hk => hV k (by omega))
  have heps := isMooreConnected_eps_of_connected_Z zl_intSurj (G := intKG B (n + 2)) (c := n + 1)
    (fun k hk => hconc k (by omega))
  have hepsI := heps.isIso (n + 2) (by omega)
  have hψ := isIso_homologyMap_kψ B (n + 2) le_rfl
  have hVk : IsIso (HomologicalComplex.homologyMap ((normalizedMooreComplex
      (ModuleCat.{u} Circle.Zl.{u})).map (Vmap Circle.Zl.{u} (intKillMap B b₀ (n + 2)))) (n + 2)) := by
    have hw := congrArg (fun φ => HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} Circle.Zl.{u})).map φ) (n + 2))
      (Vmap_intKillMap_eps B b₀ (n + 2))
    simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp] at hw
    have h2 : IsIso (HomologicalComplex.homologyMap ((normalizedMooreComplex
        (ModuleCat.{u} Circle.Zl.{u})).map (Vmap Circle.Zl.{u} (intKillMap B b₀ (n + 2)))) (n + 2) ≫
        HomologicalComplex.homologyMap ((normalizedMooreComplex
          (ModuleCat.{u} Circle.Zl.{u})).map (eps (intKG B (n + 2)))) (n + 2)) := by
      rw [hw]
      exact hψ
    exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap ((normalizedMooreComplex
      (ModuleCat.{u} Circle.Zl.{u})).map (eps (intKG B (n + 2)))) (n + 2))
  have hH := isIso_homologyMap_of_isIso_moore_V Circle.Zl.{u} (intKillMap B b₀ (n + 2)) b₀
    (zeroV _) (n + 2) (by omega) hVk
  have hL0 : Subsingleton (UU (intKG B (n + 2))).π₀ := by
    have := hconc 0 (by omega)
    exact (piZeroEquiv _).subsingleton
  exact bijective_mapπ_of_isIso_homology_Z (intKillMap B b₀ (n + 2)) b₀ n h0 hL0
    (fun j hj => hc j hj b₀) (fun j hj => Killing.subsingleton_π_U_of _ j (hconc (j + 1) (by omega)) _) hH

end Kill

end StableAdams.ArithmeticFractureSquare.ModP
