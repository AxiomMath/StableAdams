/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.Stalk
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cokernels of local systems are local systems

Let `Bs` be a basis of preconnected opens of an open `O`, and `φ : A ⟶ B` a morphism of abelian sheaves whose germ
maps are bijective on every member of `Bs`.

* `stalk_cokernel_exact` (generic): `A_y ⟶ B_y ⟶ (coker φ)_y` is exact.
* `range_iff_germ_range`: on `U ∈ Bs`, a section of `B` lies in the image of `A(U)` iff its germ at a point lies in
  the image of `A_y`.
* **`cokernel_germ_bijective`**: the germ maps of `coker φ` are bijective on every member of `Bs`. Surjectivity
  comes from the stalk epimorphism. For injectivity, the zero locus of the germs of a section is open and closed in
  each preconnected member.

This is the local-system property needed for the cokernel of the frame embedding over `{δ ≠ 0}`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X : TopCat.{0}} {A B : OSh X} (φ : A ⟶ B)

/-- **Stalks of a cokernel sequence are exact.** -/
lemma stalk_cokernel_exact (y : X) :
    Function.Exact ((stalkG y).map φ) ((stalkG y).map (cokernel.π φ)) := by
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
    ShortComplex.mk (φ : (A : TopCat.Sheaf _ X) ⟶ B) (cokernel.π φ) (cokernel.condition φ)
  have hS : S.Exact := ShortComplex.exact_cokernel φ
  have h := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS y
  exact (ShortComplex.ab_exact_iff_function_exact _).1 h

variable (Bs : Set (Opens X))
  (hA : ∀ U ∈ Bs, ∀ (y : X) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ A.obj U y hy))
  (hB : ∀ U ∈ Bs, ∀ (y : X) (hy : y ∈ U), Function.Bijective (TopCat.Presheaf.germ B.obj U y hy))

include hA hB in
/-- **Images are detected on germs over the basis.** -/
lemma range_iff_germ_range (U : Opens X) (hU : U ∈ Bs) (b : ToType (B.obj.obj (op U))) (y : X) (hy : y ∈ U) :
    TopCat.Presheaf.germ B.obj U y hy b ∈ Set.range ((stalkG y).map φ) ↔ b ∈ Set.range (φ.hom.app (op U)) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨ã, rfl⟩ := (hA U hU y hy).2 a
    refine ⟨ã, (hB U hU y hy).1 ?_⟩
    rw [← ha]
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy φ.hom ã).symm
  · rintro ⟨ã, rfl⟩
    exact ⟨TopCat.Presheaf.germ A.obj U y hy ã, TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy φ.hom ã⟩


/-- The germ of `π(b)` is the stalk image of the germ of `b`. -/
lemma germ_coker_pi (U : Opens X) (y : X) (hy : y ∈ U) (b : ToType (B.obj.obj (op U))) :
    TopCat.Presheaf.germ (cokernel φ).obj U y hy ((cokernel.π φ).hom.app (op U) b) =
      (stalkG y).map (cokernel.π φ) (TopCat.Presheaf.germ B.obj U y hy b) :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy (cokernel.π φ).hom b).symm

/-- Every section of `coker φ` is locally the image of a section of `B`. -/
lemma coker_local_lift (U : Opens X) (q : ToType ((cokernel φ).obj.obj (op U))) (z : X) (hz : z ∈ U) :
    ∃ (W : Opens X) (_ : z ∈ W) (hWU : W ≤ U) (b : ToType (B.obj.obj (op W))),
      (cokernel φ).obj.map (homOfLE hWU).op q = (cokernel.π φ).hom.app (op W) b := by
  have he : Epi (cokernel.π φ) := inferInstance
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (cokernel.π φ).hom) :=
    @epi_stalk_of_epi _ (B : TopCat.Sheaf AddCommGrpCat.{0} X) (cokernel φ : TopCat.Sheaf _ X) (cokernel.π φ) he z
  obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hepi (TopCat.Presheaf.germ (cokernel φ).obj U z hz q)
  obtain ⟨W₀, hzW₀, b₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq B.obj s
  have h1 : TopCat.Presheaf.germ (cokernel φ).obj U z hz q =
      TopCat.Presheaf.germ (cokernel φ).obj W₀ z hzW₀ ((cokernel.π φ).hom.app (op W₀) b₀) := by
    rw [germ_coker_pi]
    exact hs.symm
  obtain ⟨W, hzW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq (cokernel φ).obj z hz hzW₀ q _ h1
  refine ⟨W, hzW, leOfHom iU, B.obj.map iV.op b₀, ?_⟩
  rw [show homOfLE (leOfHom iU) = iU from rfl, e]
  exact (NatTrans.naturality_apply (cokernel.π φ).hom iV.op b₀).symm


variable {O : Opens X} (hbasis : ∀ y ∈ O, ∀ W : Opens X, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ IsPreconnected (U : Set X))

include hA hB hbasis in
/-- The germs of a section of `coker φ` vanish on a whole basis neighbourhood or nowhere on it. -/
lemma coker_germ_locally_const (U : Opens X) (hUO : U ≤ O) (q : ToType ((cokernel φ).obj.obj (op U)))
    (z : X) (hz : z ∈ U) :
    ∃ U' ∈ Bs, z ∈ U' ∧ ∃ hU'U : U' ≤ U, ∀ (z' : X) (hz' : z' ∈ U'),
      (TopCat.Presheaf.germ (cokernel φ).obj U z' (hU'U hz') q = 0 ↔
        TopCat.Presheaf.germ (cokernel φ).obj U z hz q = 0) := by
  obtain ⟨W, hzW, hWU, b, hb⟩ := coker_local_lift φ U q z hz
  obtain ⟨U', hU', hzU', hU'W⟩ := hbasis z (hUO hz) W hzW
  refine ⟨U', hU', hzU', hU'W.trans hWU, fun z' hz' => ?_⟩
  let b' := B.obj.map (homOfLE hU'W).op b
  have hq : ∀ (x : X) (hx : x ∈ U'), TopCat.Presheaf.germ (cokernel φ).obj U x (hWU (hU'W hx)) q =
      (stalkG x).map (cokernel.π φ) (TopCat.Presheaf.germ B.obj U' x hx b') := fun x hx => by
    rw [← TopCat.Presheaf.germ_res_apply (cokernel φ).obj (homOfLE hWU) x (hU'W hx) q, hb,
      ← TopCat.Presheaf.germ_res_apply (cokernel φ).obj (homOfLE hU'W) x hx,
      ← NatTrans.naturality_apply (cokernel.π φ).hom (homOfLE hU'W).op b, germ_coker_pi]
  have key : ∀ (x : X) (hx : x ∈ U'), TopCat.Presheaf.germ (cokernel φ).obj U x (hWU (hU'W hx)) q = 0 ↔
      b' ∈ Set.range (φ.hom.app (op U')) := fun x hx => by
    rw [hq x hx, ← range_iff_germ_range φ Bs hA hB U' hU' b' x hx]
    exact ⟨fun h => (stalk_cokernel_exact φ x _).1 h, fun h => (stalk_cokernel_exact φ x _).2 h⟩
  rw [key z' hz', ← key z hzU']

include hA hB hbasis hBs in
/-- **The germ maps of the cokernel are bijective on the basis.** -/
theorem cokernel_germ_bijective (U : Opens X) (hU : U ∈ Bs) (y : X) (hy : y ∈ U) :
    Function.Bijective (TopCat.Presheaf.germ (cokernel φ).obj U y hy) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq0
    have hUO := (hBs U hU).1
    let u : Set X := {z | ∃ U' ∈ Bs, z ∈ U' ∧ ∃ hU'U : U' ≤ U,
      ∀ (z' : X) (hz' : z' ∈ U'), TopCat.Presheaf.germ (cokernel φ).obj U z' (hU'U hz') q = 0}
    let v : Set X := {z | ∃ U' ∈ Bs, z ∈ U' ∧ ∃ hU'U : U' ≤ U,
      ∀ (z' : X) (hz' : z' ∈ U'), TopCat.Presheaf.germ (cokernel φ).obj U z' (hU'U hz') q ≠ 0}
    have hu : IsOpen u := isOpen_iff_forall_mem_open.2 fun z ⟨U', hU', hzU', hU'U, h⟩ =>
      ⟨U', fun z' hz' => ⟨U', hU', hz', hU'U, h⟩, U'.isOpen, hzU'⟩
    have hv : IsOpen v := isOpen_iff_forall_mem_open.2 fun z ⟨U', hU', hzU', hU'U, h⟩ =>
      ⟨U', fun z' hz' => ⟨U', hU', hz', hU'U, h⟩, U'.isOpen, hzU'⟩
    have hcov : (U : Set X) ⊆ u ∪ v := fun z hz => by
      obtain ⟨U', hU', hzU', hU'U, h⟩ := coker_germ_locally_const φ Bs hA hB hbasis U hUO q z hz
      by_cases h0 : TopCat.Presheaf.germ (cokernel φ).obj U z hz q = 0
      · exact Or.inl ⟨U', hU', hzU', hU'U, fun z' hz' => (h z' hz').2 h0⟩
      · exact Or.inr ⟨U', hU', hzU', hU'U, fun z' hz' h' => h0 ((h z' hz').1 h')⟩
    have hall : ∀ (z : X) (hz : z ∈ U), TopCat.Presheaf.germ (cokernel φ).obj U z hz q = 0 := by
      intro z hz
      by_contra hne
      obtain ⟨w, hwU, hwu, hwv⟩ := (hBs U hU).2 u v hu hv hcov ⟨y, hy, (hcov hy).resolve_right fun ⟨U', _, hyU', hU'U, h⟩ =>
        h y hyU' hq0⟩ ⟨z, hz, (hcov hz).resolve_left fun ⟨U', _, hzU', hU'U, h⟩ => hne (h z hzU')⟩
      obtain ⟨U₁, _, hw₁, h₁, e₁⟩ := hwu
      obtain ⟨U₂, _, hw₂, h₂, e₂⟩ := hwv
      exact e₂ w hw₂ (e₁ w hw₁)
    exact TopCat.Presheaf.section_ext (cokernel φ : TopCat.Sheaf AddCommGrpCat.{0} X) U q 0 fun z hz =>
      (hall z hz).trans (map_zero _).symm
  · intro t
    have he : Epi (cokernel.π φ) := inferInstance
    have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π φ).hom) :=
      @epi_stalk_of_epi _ (B : TopCat.Sheaf AddCommGrpCat.{0} X) (cokernel φ : TopCat.Sheaf _ X) (cokernel.π φ)
        he y
    obtain ⟨s, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hepi t
    obtain ⟨b, rfl⟩ := (hB U hU y hy).2 s
    exact ⟨(cokernel.π φ).hom.app (op U) b, germ_coker_pi φ U y hy b⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
