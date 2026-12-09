module

public import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.HighHorn
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Section
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonDescent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.BijectiveInLowDegrees
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization connectivity

**`realizationConnectivity : HyperDescent.RealizationConnectivity.{u}`**: for every map
`f : K ⟶ L` of simplicial sets bijective in all degrees `≤ N`, the realization `|f|` is bijective on
`π₀` when `N ≥ 1`, and on `π_{j+1}` at every point of `|K|` when `j + 2 ≤ N`.

Proof (a Kan replacement preserving the `N`-truncation):

1. `i : K ⟶ R K` is the anodyne map into a Kan complex (`fibR`, `iR`);
2. the pushout `P = R K ⊔_K L` has `L ⟶ P` anodyne and `R K ⟶ P` bijective in degrees `≤ N`
   (pushouts are degreewise);
3. the small object argument for the horns of dimension `≥ N + 2` (`JHi N`) factors `P ⟶ *` as
   `j : P ⟶ Z` followed by a map with the right lifting property against `JHi N`; `j` is anodyne and
   bijective in degrees `≤ N` (`llp_rlp_JHi_le_bijAt`);
4. `Z` is a Kan complex: horns of dimension `≥ N + 2` are filled by construction, and a horn of
   dimension `≤ N + 1` has faces of degree `≤ N`, where `g = R K ⟶ P ⟶ Z` is bijective, so it lifts
   to the Kan complex `R K`, is filled there, and the filler is pushed back;
5. `g` is a map of Kan complexes bijective in degrees `≤ N`, so it is bijective on low homotopy
   groups at vertices (`bijective_piTop_of_bijective`), hence at every point (paths to vertices);
6. the square `|i| ≫ |g| = |f| ≫ |L ⟶ Z|` with `|i|`, `|L ⟶ Z|` weak equivalences gives the claim for
   `|f|` at every basepoint.
-/

noncomputable section

universe u

open CategoryTheory Limits MorphismProperty Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen

namespace StableAdams.EtaleHomotopyType

namespace RealConn

open RealizationPiZero CoskTest Postnikov

variable {K L : SSet.{u}} (f : K ⟶ L) (N : ℕ)

/-- The factorization of `P ⟶ *` by the small object argument for high horns. -/
abbrev fac : MapFactorizationData (JHi.{u} N).rlp.llp (JHi.{u} N).rlp
    (terminal.from (pushout (iR.app K) f)) :=
  MorphismProperty.factorizationData _ _ _

/-- The Kan target `Z`. -/
abbrev Zt : SSet.{u} := (fac f N).Z

/-- `g : R K ⟶ Z`. -/
abbrev gt : fibR.obj K ⟶ Zt f N := pushout.inl _ _ ≫ (fac f N).i

/-- `L ⟶ Z`. -/
abbrev vt : L ⟶ Zt f N := pushout.inr _ _ ≫ (fac f N).i

lemma sq_comm : iR.app K ≫ gt f N = f ≫ vt f N := by
  rw [← Category.assoc, pushout.condition, Category.assoc]

lemma vt_anodyne : anodyneExtensions (vt f N) := by
  refine MorphismProperty.comp_mem _ _ _ ?_ (llp_rlp_JHi_le_anodyne N _ (fac f N).hi)
  exact anodyneExtensions.of_isPushout (IsPushout.of_hasPushout (iR.app K) f).flip (iR_anodyne K)

variable {f N} (hf : ∀ n ≤ N, Function.Bijective (f.app (op ⦋n⦌)))

include hf in
lemma gt_bijective {n : ℕ} (hn : n ≤ N) : Function.Bijective ((gt f N).app (op ⦋n⦌)) := by
  have h1 : bijAt.{u} n (pushout.inl (iR.app K) f) :=
    (bijAt n).of_isPushout (IsPushout.of_hasPushout (iR.app K) f) ((bijAt_iff n f).2 (hf n hn))
  have h2 : bijAt.{u} n (fac f N).i := llp_rlp_JHi_le_bijAt hn _ (fac f N).hi
  rw [bijAt_iff] at h1 h2
  change Function.Bijective ((fac f N).i.app _ ∘ (pushout.inl (iR.app K) f).app _)
  exact h2.comp h1

include hf in
/-- **The target is a Kan complex.** -/
theorem kanComplex_Zt : KanComplex (Zt f N) := by
  rw [KanComplex.iff]
  intro n i t ht
  by_cases hn : n ≤ N
  · -- lift the faces to the Kan complex `R K`
    have hb : ∀ k ≤ N, LiftBij (gt f N) k := fun k hk => liftBij_of_bijective _ (gt_bijective hf hk)
    choose t' ht'0 using fun (j : Fin (n + 2)) (hj : j ≠ i) => (hb n hn).2 (t j hj)
    have ht' : ∀ j hj, t' j hj ≫ gt f N = t j hj := ht'0
    have hc : horn.IsCompatible t' := by
      obtain _ | n := n
      · trivial
      · intro j k hj hk hjk
        apply (hb n (by omega)).1
        change (stdSimplex.δ _ ≫ t' j hj) ≫ gt f N = (stdSimplex.δ _ ≫ t' k hk) ≫ gt f N
        rw [Category.assoc, Category.assoc, ht', ht']
        exact ht j k hj hk hjk
    obtain ⟨φ, hφ⟩ := (KanComplex.iff.1 inferInstance) t' hc
    exact ⟨φ ≫ gt f N, fun j hj => by rw [← Category.assoc, hφ, ht']⟩
  · -- a horn of dimension `≥ N + 2`
    obtain ⟨m, rfl⟩ : ∃ m, n = m + N + 1 := ⟨n - (N + 1), by omega⟩
    have hp := (fac f N).hp
    have hmem : JHi.{u} N (Λ[m + N + 2, i].ι) := by
      simp only [JHi, iSup_iff]
      exact ⟨m, ⟨i⟩⟩
    have hl := hp _ hmem
    have sq : CommSq ht.desc (Λ[m + N + 2, i].ι) (fac f N).p (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, fun j hj => by
      rw [← horn.ι_ι i j hj, Category.assoc, sq.fac_left, horn.IsCompatible.ι_desc]⟩

include hf in
/-- `g` is bijective on `π_m`, `m + 1 ≤ N`, at every point. -/
lemma gt_pi {m : ℕ} (hm : m + 1 ≤ N) (y : |fibR.obj K|) :
    Function.Bijective (homotopyGroupMap (Fin m) (SSet.toTop.map (gt f N)).hom y) := by
  have := kanComplex_Zt hf
  obtain ⟨z, hz⟩ := exists_joined_vertex y
  exact bijective_homotopyGroupMap_of_path m _ hz.somePath.symm
    (bijective_piTop_of_bijective (fun k hk => gt_bijective hf (hk.trans hm)) z)

lemma hcomp : (SSet.toTop.map (vt f N)).hom.comp (SSet.toTop.map f).hom =
    (SSet.toTop.map (gt f N)).hom.comp (SSet.toTop.map (iR.app K)).hom := by
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, sq_comm]

/-- **Realization connectivity.** -/
theorem realizationConnectivity : HyperDescent.RealizationConnectivity.{u} := by
  intro K L f N hf
  have hvt : SSetW.IsWeakEquivalence (vt f N) :=
    anodyneExtensions_le_weakEquivalences _ (vt_anodyne f N)
  have hiR : SSetW.IsWeakEquivalence (iR.app K) := iR_weq K
  refine ⟨fun hN => ?_, fun j hj x => ?_⟩
  · have := kanComplex_Zt hf
    have hg := bijective_mapπ₀_of_bijective (g := gt f N) (fun k hk => gt_bijective hf (hk.trans hN))
    rw [mapπ₀_eq_comp] at hg
    have hg' : Function.Bijective (zerothMap (SSet.toTop.map (gt f N)).hom) := by
      have e : zerothMap (SSet.toTop.map (gt f N)).hom = (piZeroRealizationEquiv _).symm ∘
          (piZeroRealizationEquiv _ ∘ zerothMap (SSet.toTop.map (gt f N)).hom ∘
            (piZeroRealizationEquiv _).symm) ∘ piZeroRealizationEquiv _ := by
        funext a
        simp
      rw [e]
      exact (Equiv.bijective _).comp (hg.comp (Equiv.bijective _))
    have hc : Function.Bijective (zerothMap ((SSet.toTop.map (vt f N)).hom.comp
        (SSet.toTop.map f).hom)) := by
      rw [hcomp, zerothMap_comp]
      exact hg'.comp hiR.1
    rw [zerothMap_comp] at hc
    exact (Function.Bijective.of_comp_iff' hvt.1 _).1 hc
  · have h1 := gt_pi hf (m := j + 1) hj ((SSet.toTop.map (iR.app K)) x)
    have hc : Function.Bijective (homotopyGroupMap (Fin (j + 1))
        ((SSet.toTop.map (vt f N)).hom.comp (SSet.toTop.map f).hom) x) := by
      rw [hcomp, homotopyGroupMap_comp]
      exact h1.comp (hiR.2 j x)
    rw [homotopyGroupMap_comp] at hc
    exact (Function.Bijective.of_comp_iff' (hvt.2 j _) _).1 hc

end RealConn

end StableAdams.EtaleHomotopyType
