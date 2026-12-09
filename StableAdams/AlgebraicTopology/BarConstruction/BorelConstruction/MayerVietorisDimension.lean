module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.MayerVietoris
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transitive
import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.RationalHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mayer–Vietoris surjectivity and dimension count for action bars

For open invariant `U, V` covering `X`, with `j : B(G, U ∩ V) → B(G, V)` injective on rational
homology in degree `N - 1`, every class of `H_N(B(G, X))` is a sum of classes from `B(G, U)` and
`B(G, V)` (`mv_surj`); if `j` is also injective in degree `N`,
`dim H_N(B(G,X)) + dim H_N(B(G,U∩V)) = dim H_N(B(G,U)) + dim H_N(B(G,V))` (`mv_finrank`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Pushout squares -/

section Square

variable {X₁ X₂ X₃ X₄ : SSet.{0}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
  (sq : IsPushout t l r b) [Mono t]

theorem mono_toBiprod_of (n : ℕ) (hl : Mono (SSet.homologyMap l ratCoeff n)) :
    Mono (SSet.mayerVietorisToBiprod ratCoeff t l n) := by
  have : SSet.mayerVietorisToBiprod ratCoeff t l n ≫ (biprod.snd ≫ (-𝟙 _)) =
      SSet.homologyMap l ratCoeff n := by
    rw [← Category.assoc, SSet.mayerVietorisToBiprod_snd]
    simp
  exact mono_of_mono_fac this

include sq in
theorem epi_fromBiprod_succ (m : ℕ) (hl : Mono (SSet.homologyMap l ratCoeff m)) :
    Epi (SSet.mayerVietorisFromBiprod ratCoeff r b (m + 1)) := by
  have hex := SSet.mayerVietoris_exact₃ ratCoeff sq (m + 1) m rfl
  have hto := mono_toBiprod_of (t := t) m hl
  have hzero : SSet.mayerVietorisδ ratCoeff sq (m + 1) m rfl = 0 := by
    rw [← cancel_mono (SSet.mayerVietorisToBiprod ratCoeff t l m), zero_comp]
    exact SSet.mayerVietorisδ_toBiprod ratCoeff sq (m + 1) m rfl
  exact hex.epi_f hzero

include sq in
theorem epi_fromBiprod (N : ℕ) (hl : ∀ m, N = m + 1 → Mono (SSet.homologyMap l ratCoeff m)) :
    Epi (SSet.mayerVietorisFromBiprod ratCoeff r b N) := by
  cases N with
  | zero => exact SSet.epi_mayerVietorisFromBiprod_zero ratCoeff sq
  | succ m => exact epi_fromBiprod_succ sq m (hl m rfl)

include sq in
theorem finrank_square (N : ℕ) (hlN : Mono (SSet.homologyMap l ratCoeff N))
    (hl : ∀ m, N = m + 1 → Mono (SSet.homologyMap l ratCoeff m))
    [FiniteDimensional ℚ (ratH X₂ N)] [FiniteDimensional ℚ (ratH X₃ N)] :
    Module.finrank ℚ (ratH X₄ N) + Module.finrank ℚ (ratH X₁ N) =
      Module.finrank ℚ (ratH X₂ N) + Module.finrank ℚ (ratH X₃ N) := by
  have hex := SSet.mayerVietoris_exact₂ ratCoeff sq N
  have hmono := mono_toBiprod_of (t := t) N hlN
  have hepi := epi_fromBiprod sq N hl
  let f := (SSet.mayerVietorisToBiprod ratCoeff t l N).hom
  let g := (SSet.mayerVietorisFromBiprod ratCoeff r b N).hom
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective _).1 hmono
  have hg : Function.Surjective g := (ModuleCat.epi_iff_surjective _).1 hepi
  have hfg : LinearMap.range f = LinearMap.ker g := by
    have := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hex
    exact this
  haveI : FiniteDimensional ℚ ((ratH X₂ N ⊞ ratH X₃ N : ModuleCat.{0} ℚ)) :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd (ratH X₂ N) (ratH X₃ N)).toLinearEquiv.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top, ← hfg, LinearMap.finrank_range_of_inj hf] at h1
  have hb : Module.finrank ℚ ((ratH X₂ N ⊞ ratH X₃ N : ModuleCat.{0} ℚ)) =
      Module.finrank ℚ (ratH X₂ N) + Module.finrank ℚ (ratH X₃ N) := by
    rw [(ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq, Module.finrank_prod]
  have h1' : Module.finrank ℚ (ratH X₄ N) + Module.finrank ℚ (ratH X₁ N) =
      Module.finrank ℚ ((ratH X₂ N ⊞ ratH X₃ N : ModuleCat.{0} ℚ)) := h1
  omega

include sq in
/-- Every class of the corner is a sum from the two sides. -/
theorem exists_sum_of_epi (N : ℕ) (hl : ∀ m, N = m + 1 → Mono (SSet.homologyMap l ratCoeff m))
    (z : ratH X₄ N) :
    ∃ a b', z = SSet.homologyMap r ratCoeff N a + SSet.homologyMap b ratCoeff N b' := by
  have hepi := epi_fromBiprod sq N hl
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hepi z
  refine ⟨(biprod.fst : ratH X₂ N ⊞ ratH X₃ N ⟶ _) c,
    (biprod.snd : ratH X₂ N ⊞ ratH X₃ N ⟶ _) c, ?_⟩
  have htot := congrArg (fun φ => (SSet.mayerVietorisFromBiprod ratCoeff r b N).hom (φ.hom c))
    (biprod.total (X := ratH X₂ N) (Y := ratH X₃ N))
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, map_add] at htot
  rw [← htot]
  congr 1
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, SSet.inl_mayerVietorisFromBiprod]
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, SSet.inr_mayerVietorisFromBiprod]

end Square

/-! ### Action bars -/

section Bars

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]
variable {X : Type} [TopologicalSpace X] [T2Space X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)
  [TopologicalSpace.MetrizableSpace X] {U V : Set X} (hU : IsInvariant α U)
  (hV : IsInvariant α V) (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)

/-- The inclusion `B(G, W) ⟶ B(G, X)`. -/
abbrev inclBar (W : Set X) (hW : IsInvariant α W) :
    (restrAction α hact W hW).actionCat.singNerve ⟶ α.actionCat.singNerve :=
  (restrFunctor α hact W hW).singNerveMap

/-- The subcomplexes of the Mayer–Vietoris square. -/
abbrev mvA (W : Set X) (hW : IsInvariant α W) : α.actionCat.singNerve.Subcomplex :=
  SSet.Subcomplex.range (inclBar α hact W hW)

theorem mvSq : SSet.Subcomplex.BicartSq (mvA α hact (U ∩ V) (isInvariant_inter α hU hV))
    (mvA α hact U hU) (mvA α hact V hV) (SSet.Subcomplex.range (smallDiag α hU hV)) where
  sup_eq := by
    change SSet.Subcomplex.range _ ⊔ SSet.Subcomplex.range _ = SSet.Subcomplex.range _
    rw [range_restr, range_restr, range_diag_smallBisimpι]
  inf_eq := by
    change SSet.Subcomplex.range _ ⊓ SSet.Subcomplex.range _ = SSet.Subcomplex.range _
    rw [range_restr, range_restr, range_restr, pathSub_inter]

/-- `B(G, W) ≅ mvA W`. -/
abbrev mvIso (W : Set X) (hW : IsInvariant α W) :
    (restrAction α hact W hW).actionCat.singNerve ≅ (mvA α hact W hW : SSet) :=
  asIso (SSet.Subcomplex.toRange (inclBar α hact W hW))

theorem mvIso_ι (W : Set X) (hW : IsInvariant α W) :
    (mvIso α hact W hW).hom ≫ (mvA α hact W hW).ι = inclBar α hact W hW := rfl

theorem mv_l_eq :
    (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)).hom ≫
        SSet.Subcomplex.homOfLE (mvSq α hact hU hV).le₁₃ =
      interInclMap α hact hU hV ≫ (mvIso α hact V hV).hom := by
  rw [← cancel_mono (mvA α hact V hV).ι]
  rfl

theorem mono_mv_l (m : ℕ) (hl : Mono (SSet.homologyMap (interInclMap α hact hU hV) ratCoeff m)) :
    Mono (SSet.homologyMap (SSet.Subcomplex.homOfLE (mvSq α hact hU hV).le₁₃) ratCoeff m) := by
  have e := congrArg (fun f => SSet.homologyMap f ratCoeff m) (mv_l_eq α hact hU hV)
  simp only [SSet.homologyMap_comp] at e
  have hi1 := isIso_homologyMap_iso (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)) m
  have hi3 := isIso_homologyMap_iso (mvIso α hact V hV) m
  have hm : Mono (SSet.homologyMap (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)).hom ratCoeff m ≫
      SSet.homologyMap (SSet.Subcomplex.homOfLE (mvSq α hact hU hV).le₁₃) ratCoeff m) := by
    rw [e]; infer_instance
  rw [show SSet.homologyMap (SSet.Subcomplex.homOfLE (mvSq α hact hU hV).le₁₃) ratCoeff m =
      inv (SSet.homologyMap (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)).hom ratCoeff m) ≫
        (SSet.homologyMap (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)).hom ratCoeff m ≫
          SSet.homologyMap (SSet.Subcomplex.homOfLE (mvSq α hact hU hV).le₁₃) ratCoeff m) by simp]
  infer_instance

include hUo hVo hcov in
/-- **Mayer–Vietoris surjectivity.** -/
theorem mv_surj (N : ℕ)
    (hl : ∀ m, N = m + 1 → Mono (SSet.homologyMap (interInclMap α hact hU hV) ratCoeff m))
    (z : ratH α.actionCat.singNerve N) :
    ∃ (a : ratH (restrAction α hact U hU).actionCat.singNerve N)
      (b : ratH (restrAction α hact V hV).actionCat.singNerve N),
      z = SSet.homologyMap (inclBar α hact U hU) ratCoeff N a +
        SSet.homologyMap (inclBar α hact V hV) ratCoeff N b := by
  have hpush := (mvSq α hact hU hV).isPushout
  have h4 := isIso_homologyMap_smallι α hU hV hUo hVo hcov N
  obtain ⟨a', b', hab⟩ := exists_sum_of_epi hpush N (fun m hm => mono_mv_l α hact hU hV m (hl m hm))
    (inv (SSet.homologyMap (SSet.Subcomplex.range (smallDiag α hU hV)).ι ratCoeff N) z)
  have hz : z = SSet.homologyMap (SSet.Subcomplex.range (smallDiag α hU hV)).ι ratCoeff N
      (inv (SSet.homologyMap (SSet.Subcomplex.range (smallDiag α hU hV)).ι ratCoeff N) z) := by
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl
  have hiU := isIso_homologyMap_iso (mvIso α hact U hU) N
  have hiV := isIso_homologyMap_iso (mvIso α hact V hV) N
  refine ⟨inv (SSet.homologyMap (mvIso α hact U hU).hom ratCoeff N) a',
    inv (SSet.homologyMap (mvIso α hact V hV).hom ratCoeff N) b', ?_⟩
  rw [hz, hab, map_add]
  congr 1
  · rw [← ConcreteCategory.comp_apply, ← SSet.homologyMap_comp, SSet.Subcomplex.homOfLE_ι,
      ← mvIso_ι α hact U hU, SSet.homologyMap_comp, ← ConcreteCategory.comp_apply
        (inv (SSet.homologyMap (mvIso α hact U hU).hom ratCoeff N)), IsIso.inv_hom_id_assoc]
  · rw [← ConcreteCategory.comp_apply, ← SSet.homologyMap_comp, SSet.Subcomplex.homOfLE_ι,
      ← mvIso_ι α hact V hV, SSet.homologyMap_comp, ← ConcreteCategory.comp_apply
        (inv (SSet.homologyMap (mvIso α hact V hV).hom ratCoeff N)), IsIso.inv_hom_id_assoc]

include hUo hVo hcov in
/-- **Mayer–Vietoris dimension count.** -/
theorem mv_finrank (N : ℕ)
    (hlN : Mono (SSet.homologyMap (interInclMap α hact hU hV) ratCoeff N))
    (hl : ∀ m, N = m + 1 → Mono (SSet.homologyMap (interInclMap α hact hU hV) ratCoeff m))
    [FiniteDimensional ℚ (ratH (restrAction α hact U hU).actionCat.singNerve N)]
    [FiniteDimensional ℚ (ratH (restrAction α hact V hV).actionCat.singNerve N)] :
    Module.finrank ℚ (ratH α.actionCat.singNerve N) +
        Module.finrank ℚ (ratH (restrAction α hact (U ∩ V)
          (isInvariant_inter α hU hV)).actionCat.singNerve N) =
      Module.finrank ℚ (ratH (restrAction α hact U hU).actionCat.singNerve N) +
        Module.finrank ℚ (ratH (restrAction α hact V hV).actionCat.singNerve N) := by
  have hpush := (mvSq α hact hU hV).isPushout
  have h4 := isIso_homologyMap_smallι α hU hV hUo hVo hcov N
  have e2 := (ratHMapIso (mvIso α hact U hU) N).toLinearEquiv
  have e3 := (ratHMapIso (mvIso α hact V hV) N).toLinearEquiv
  have e1 := (ratHMapIso (mvIso α hact (U ∩ V) (isInvariant_inter α hU hV)) N).toLinearEquiv
  have e4 := (asIso (SSet.homologyMap (SSet.Subcomplex.range (smallDiag α hU hV)).ι ratCoeff
    N)).toLinearEquiv
  haveI : FiniteDimensional ℚ (ratH (mvA α hact U hU : SSet) N) := Module.Finite.equiv e2
  haveI : FiniteDimensional ℚ (ratH (mvA α hact V hV : SSet) N) := Module.Finite.equiv e3
  have h := finrank_square hpush N (mono_mv_l α hact hU hV N hlN)
    (fun m hm => mono_mv_l α hact hU hV m (hl m hm))
  rw [← e2.finrank_eq, ← e3.finrank_eq, ← e1.finrank_eq, e4.finrank_eq] at h
  exact h

end Bars

end StableAdams.ConnectiveComplexKTheory
