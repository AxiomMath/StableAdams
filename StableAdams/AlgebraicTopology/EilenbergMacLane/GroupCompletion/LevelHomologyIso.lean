module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.UnreducedComparison
public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.ConeAcyclic
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Shift
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.FirstLevelNerve
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every level of `H ℕ → H ℤ` is an integral homology isomorphism in every degree

* `quasiIso_redChainsMap_of_quasiIso`: a pointed map which is an integral quasi-isomorphism of simplicial chains
  is one on reduced chains (the short exact sequences `C(*) → C(X) → C̃(X)`);
* **`quasiIso_redChains_nablaLevelMap_succ`**: if every shift `φ⟨q⟩` is a reduced quasi-isomorphism on level `m`,
  then `φ` is one on level `m + 1` (rows of the bisimplicial object `a ↦ ∇(B⟨a⟩)_m`, shuffle map, row theorem);
* `IsConeMap φ`: `φ` is isomorphic to `H f` for the inclusion `f : N ≅ G₊ ⊂ G` of the positive cone of a
  lattice-ordered abelian group; closed under every shift (`IsConeMap.shift`) and a reduced quasi-isomorphism on
  level one (`IsConeMap.quasiIso_one`, from `quasiIso_L1map`);
* **`quasiIso_redChains_natToInt`**: `ℕ → ℤ` induces quasi-isomorphisms `C̃(∇(Hℕ)_{n+1}; ℤ) → C̃(∇(Hℤ)_{n+1}; ℤ)`,
  i.e. isomorphisms on reduced integral homology **in every degree**, for every `n`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom
  SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- The short complex `C(*) → C(X) → C̃(X)`. -/
abbrev redSC (X : PtSSet.{0}) : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (SSet.chainComplexMap (ptToSSet X) Cone.Zc) (redπ Cone.Zc X) (redπ_condition Cone.Zc X)

theorem redSC_shortExact (X : PtSSet.{0}) : (redSC X).ShortExact := by
  have hepi : Epi (redπ Cone.Zc X) := Cofork.IsColimit.epi (redCofork_isColimit Cone.Zc X)
  have hmono : Mono (SSet.chainComplexMap (ptToSSet X) Cone.Zc) := (ptPair X).shortExact_chainComplexShortComplex Cone.Zc |>.mono_f
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (redCofork_isColimit Cone.Zc X) }

/-- The map of short complexes induced by a pointed map. -/
def redSCMap {X Y : PtSSet.{0}} (f : X ⟶ Y) : redSC X ⟶ redSC Y where
  τ₁ := 𝟙 _
  τ₂ := SSet.chainComplexMap (PtSSet.toSSet.map f) Cone.Zc
  τ₃ := redChainsMap Cone.Zc f
  comm₁₂ := by
    have e : ptToSSet X ≫ PtSSet.toSSet.map f = ptToSSet Y := by
      ext K x
      exact (f.app K).map_point
    rw [Category.id_comp, ← Functor.map_comp, e]
  comm₂₃ := by
    ext n : 1
    exact (π_ZT_map Cone.Zc (f.app (op ⦋n⦌))).symm

/-- **Unreduced quasi-isomorphisms are reduced quasi-isomorphisms.** -/
theorem quasiIso_redChainsMap_of_quasiIso {X Y : PtSSet.{0}} (f : X ⟶ Y)
    (h : QuasiIso (SSet.chainComplexMap (PtSSet.toSSet.map f) Cone.Zc)) : QuasiIso (redChainsMap Cone.Zc f) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (redSCMap f) (redSC_shortExact X) (redSC_shortExact Y)
    (by change QuasiIso (𝟙 _); infer_instance) h

/-- **The all-degree inductive step.** -/
theorem quasiIso_redChains_nablaLevelMap_succ (m : ℕ) {B B' : GammaSpace.{0}} (φ : B ⟶ B')
    (hrow : ∀ q : ℕ, QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap (gammaShiftHom φ (op ⦋q⦌)) m))) :
    QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ (m + 1))) := by
  let Φ := nablaBisZMap Cone.Zc φ m
  have hF₂ : QuasiIso (F₂.map Φ) := quasiIso_diag_of_rows Φ fun q => hrow q
  have hsq := congrArg (fun f => (alternatingFaceMapComplex _).map f) (diag_nablaBisZMap_square Cone.Zc φ m)
  simp only [Functor.map_comp] at hsq
  have hiso : IsIso ((alternatingFaceMapComplex _).map (nablaBisZDiagIso Cone.Zc B m).hom) := inferInstance
  have hiso' : IsIso ((alternatingFaceMapComplex _).map (nablaBisZDiagIso Cone.Zc B' m).hom) := inferInstance
  have : QuasiIso ((alternatingFaceMapComplex _).map (nablaBisZDiagIso Cone.Zc B m).hom ≫
      redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ (m + 1))) := by
    change QuasiIso ((alternatingFaceMapComplex _).map (nablaBisZDiagIso Cone.Zc B m).hom ≫
      (alternatingFaceMapComplex _).map (Functor.whiskerRight (GammaSpace.nablaLevelMap φ (m + 1)) (ZT Cone.Zc)))
    rw [← hsq]
    change QuasiIso (F₂.map Φ ≫ _)
    infer_instance
  exact quasiIso_of_comp_left ((alternatingFaceMapComplex _).map (nablaBisZDiagIso Cone.Zc B m).hom) _

/-- Γ-maps isomorphic to `H f` for a positive-cone embedding `f`. -/
def IsConeMap {B B' : GammaSpace.{0}} (φ : B ⟶ B') : Prop :=
  ∃ (N G : Type) (_ : AddCommMonoid N) (_ : AddCommGroup G) (_ : Lattice G) (_ : IsOrderedAddMonoid G)
    (f : N →+ G), (∀ n, 0 ≤ f n) ∧ Function.Injective f ∧ (∀ g : G, 0 ≤ g → ∃ n, f n = g) ∧
    ∃ (e : B ≅ gammaSpace N) (e' : B' ≅ gammaSpace G), e.hom ≫ gammaMonoidMap f = φ ≫ e'.hom

theorem IsConeMap.shift {B B' : GammaSpace.{0}} (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ) (h : IsConeMap φ) :
    IsConeMap (gammaShiftHom φ a) := by
  obtain ⟨N, G, _, _, _, _, f, hpos, hinj, hcone, e, e', he⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    AddMonoidHom.compLeft f (Fin (circle.obj a).n), fun n i => hpos (n i),
    fun x y hxy => funext fun i => hinj (congrFun hxy i), fun g hg => ?_,
    gammaShiftIso e a ≪≫ gammaShiftMonoidIso N a, gammaShiftIso e' a ≪≫ gammaShiftMonoidIso G a, ?_⟩
  · choose n hn using fun i => hcone (g i) (hg i)
    exact ⟨n, funext hn⟩
  · simp only [Iso.trans_hom, gammaShiftIso, Category.assoc]
    rw [← gammaShiftHom_monoidMap, ← Category.assoc, ← gammaShiftHom_comp, he, gammaShiftHom_comp, Category.assoc]

/-- Reduced quasi-isomorphisms are invariant under isomorphisms of Γ-maps. -/
theorem quasiIso_redChains_of_square (n : ℕ) {B B' C C' : GammaSpace.{0}} (φ : B ⟶ B') (ψ : C ⟶ C')
    (e : B ≅ C) (e' : B' ≅ C') (h : e.hom ≫ ψ = φ ≫ e'.hom)
    (hψ : QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap ψ n))) :
    QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ n)) := by
  have sq := congrArg (fun χ => redChainsMap Cone.Zc (GammaSpace.nablaLevelMap χ n)) h
  simp only [nablaLevelMap_comp, redChainsMap_comp] at sq
  have he : IsIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap e.hom n)) := by
    change IsIso (redChainsMap Cone.Zc (nablaLevelIso e n).hom); infer_instance
  have he' : IsIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap e'.hom n)) := by
    change IsIso (redChainsMap Cone.Zc (nablaLevelIso e' n).hom); infer_instance
  have : QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ n) ≫
      redChainsMap Cone.Zc (GammaSpace.nablaLevelMap e'.hom n)) := by
    rw [← sq]; infer_instance
  exact quasiIso_of_comp_right _ (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap e'.hom n))

theorem IsConeMap.quasiIso_one {B B' : GammaSpace.{0}} (φ : B ⟶ B') (h : IsConeMap φ) :
    QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ 1)) := by
  obtain ⟨N, G, _, _, _, _, f, hpos, hinj, hcone, e, e', he⟩ := h
  exact quasiIso_redChains_of_square 1 φ (gammaMonoidMap f) e e' he
    (quasiIso_redChainsMap_of_quasiIso _ (ConeBar.quasiIso_L1map f hpos hinj hcone))

/-- **All levels, all degrees**, for positive-cone maps. -/
theorem quasiIso_redChains_nablaLevelMap_of_isConeMap :
    ∀ (n : ℕ) {B B' : GammaSpace.{0}} (φ : B ⟶ B'), IsConeMap φ →
      QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap φ (n + 1))) := by
  intro n
  induction n with
  | zero => exact fun φ h => h.quasiIso_one
  | succ n ih =>
    intro B B' φ hφ
    exact quasiIso_redChains_nablaLevelMap_succ (n + 1) φ fun q => ih _ (hφ.shift φ _)

theorem isConeMap_natToInt : IsConeMap natToInt :=
  ⟨ℕ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, Nat.castAddMonoidHom ℤ,
    fun n => Int.natCast_nonneg n, fun _ _ h => Int.ofNat_inj.1 h,
    fun g hg => ⟨g.toNat, by simp [Int.toNat_of_nonneg hg]⟩, Iso.refl _, Iso.refl _, by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl⟩

/-- **`ℕ → ℤ` induces isomorphisms on the reduced integral homology of every positive level, in every
degree.** -/
theorem quasiIso_redChains_natToInt (n : ℕ) :
    QuasiIso (redChainsMap Cone.Zc (GammaSpace.nablaLevelMap natToInt (n + 1))) :=
  quasiIso_redChains_nablaLevelMap_of_isConeMap n natToInt isConeMap_natToInt

end StableAdams.ConnectiveComplexKTheory.HZ
