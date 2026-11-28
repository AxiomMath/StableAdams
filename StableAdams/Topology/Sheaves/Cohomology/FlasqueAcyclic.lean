module

public import StableAdams.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.RepresentableCochains
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Flasque abelian sheaves are acyclic

This is the first step of the analytic sheaf / singular comparison.
For a topological space `X` and an open `U`, write `ℤ_U = a(ℤ[y U])` (`freeSh`) on the site of opens,
so that `Ext^n(ℤ_U, F)` is the sheaf cohomology `Hⁿ(U, F)` in Mathlib's `Ext` model (`Sheaf.H'`).

* `secEquiv U F : (ℤ_U ⟶ F) ≃+ F(U)`, natural in `F` (`secEquiv_comp`) and in `U` (`secEquiv_restr`);
* `freeOpenMap h : ℤ_V ⟶ ℤ_U` for `V ≤ U`, a monomorphism;
* **`isFlasque_of_injective`**: injective abelian sheaves are flasque;
* **`ext_succ_eq_zero_of_isFlasque`**: for a flasque `F`, `Ext^{n+1}(ℤ_U, F) = 0` for every open `U` (dimension
  shifting along an injective embedding, Mathlib `epi_of_shortExact` and `of_shortExact_of_isFlasque₁₂`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

local notation "J" => Opens.grothendieckTopology X

/-- The free abelian sheaf `ℤ_U`. -/
abbrev freeOpen (U : Opens X) : Sheaf J AddCommGrpCat.{u} := freeSh J (yoneda.obj U)

/-- `ℤ_V ⟶ ℤ_U` for `V ≤ U`. -/
abbrev freeOpenMap {V U : Opens X} (h : V ⟶ U) : freeOpen V ⟶ freeOpen U :=
  (presheafToSheaf J AddCommGrpCat.{u}).map (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)

/-- **Sections**: `(ℤ_U ⟶ F) ≃+ F(U)`. -/
def secEquiv (U : Opens X) (F : Sheaf J AddCommGrpCat.{u}) : (freeOpen U ⟶ F) ≃+ F.obj.obj (op U) :=
  (homFreeShEquiv J (yoneda.obj U) F).trans (homFreeYonedaEquiv U F.obj)

lemma secEquiv_comp (U : Opens X) {F G : Sheaf J AddCommGrpCat.{u}} (φ : F ⟶ G) (a : freeOpen U ⟶ F) :
    secEquiv U G (a ≫ φ) = φ.hom.app (op U) (secEquiv U F a) := by
  change homFreeYonedaEquiv U G.obj (homFreeShEquiv J _ G (a ≫ φ)) =
    φ.hom.app (op U) (homFreeYonedaEquiv U F.obj (homFreeShEquiv J _ F a))
  rw [homFreeShEquiv_apply, homFreeShEquiv_apply, homFreeYonedaEquiv_apply, homFreeYonedaEquiv_apply]
  rfl

lemma secEquiv_restr {V U : Opens X} (h : V ⟶ U) (F : Sheaf J AddCommGrpCat.{u}) (a : freeOpen U ⟶ F) :
    secEquiv V F (freeOpenMap h ≫ a) = F.obj.map h.op (secEquiv U F a) := by
  change homFreeYonedaEquiv V F.obj (homFreeShEquiv J _ F (freeOpenMap h ≫ a)) =
    F.obj.map h.op (homFreeYonedaEquiv U F.obj (homFreeShEquiv J _ F a))
  rw [homFreeShEquiv_naturality, homFreeYonedaEquiv_naturality]

instance mono_freeOpenMap {V U : Opens X} (h : V ⟶ U) : Mono (freeOpenMap h) := by
  have hw : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun W => ?_
    have : Mono ((yoneda.map h).app W) := by
      rw [mono_iff_injective]
      exact fun a b _ => Subsingleton.elim (α := W.unop ⟶ V) a b
    exact Functor.map_mono AddCommGrpCat.free _
  exact Functor.map_mono _ _

/-- **Injective abelian sheaves are flasque.** -/
theorem isFlasque_of_injective (I : Sheaf J AddCommGrpCat.{u}) [Injective I] :
    TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) I where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let a := (secEquiv V.unop I).symm s
    let b := Injective.factorThru a (freeOpenMap i.unop)
    refine ⟨secEquiv U.unop I b, ?_⟩
    have := secEquiv_restr i.unop I b
    rw [Injective.comp_factorThru, AddEquiv.apply_symm_apply] at this
    exact this.symm

/-- **Flasque abelian sheaves are acyclic**: `Ext^{n+1}(ℤ_U, F) = 0`. -/
theorem ext_succ_eq_zero_of_isFlasque (U : Opens X) :
    ∀ (n : ℕ) (F : Sheaf J AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) F]
      (x : Ext.{u} (freeOpen U) F (n + 1)), x = 0 := by
  intro n
  induction n with
  | zero =>
    intro F _ x
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    haveI := isFlasque_of_injective (Injective.under F)
    have h1 : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (freeOpen U) hS x h1 (zero_add 1)
    obtain ⟨φ, rfl⟩ := Ext.mk₀_bijective (freeOpen U) S.X₃ |>.2 x₃
    have hsurj := (AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) hS)
    obtain ⟨t, ht⟩ := hsurj (secEquiv U S.X₃ φ)
    let ψ := (secEquiv U S.X₂).symm t
    have hψ : ψ ≫ S.g = φ := by
      apply (secEquiv U S.X₃).injective
      rw [secEquiv_comp, AddEquiv.apply_symm_apply]
      exact ht
    rw [← hx₃, ← hψ, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ m ih =>
    intro F _ x
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    haveI := isFlasque_of_injective (Injective.under F)
    haveI hQ : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) S.X₃ :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    have h1 : x.comp (Ext.mk₀ S.f) (add_zero _) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (freeOpen U) hS x h1 rfl
    rw [← hx₃, ih S.X₃ x₃, Ext.zero_comp]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
