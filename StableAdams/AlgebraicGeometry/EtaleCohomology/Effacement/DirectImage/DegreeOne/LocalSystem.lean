/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Covering.LocallyConstantFamily
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Sheaves.Leray.R1AbelianSheaf
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocallyConstant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Germ bijectivity of `R¹ π_*(j_! k)` over a common Serre locus

* `presheafLocSys`: a presheaf `P` of abelian groups on `Y`, an open `O`, a family `Bs` of nonempty opens inside
  `O` forming a basis at the points of `O`, and section groups `S U` mapping naturally to `P(U)` with every germ
  map `S U ⟶ P_y` (`y ∈ U ∈ Bs`) bijective, give a locally constant family (`LocSys`) on `O` with
  stalks `P_y`. Its total space is therefore a covering of `O` (`LocSys.isCoveringMap_proj`).
* `germ_comp_bijective`: a map `φ : S →+ P(U)` whose germs at `y ∈ U` detect zero and locally
  generate every section near `y` induces a bijection `S → P_y`.
* `contrOpens O`, `contrOpens_basis`: the nonempty contractible opens inside an open `O ⊆ ℂ^m` form
  a basis at the points of `O`.
* **`germ_genClassToR_bijective`**: for `π : AffPt A ⟶ ℂ^m` and the stratum `i ≫ π` Serre over `D`,
  and `O ⊆ D` open, the germ map `H¹(π⁻¹U; j_! k) ⟶ (R¹ π_*(j_! k))_y` (`genClassToR`, `genR`) is
  bijective for every contractible `U ⊆ O` and `y ∈ U` (`r1_jShriek_germ_zero_iff`,
  `r1_jShriek_germ_surj`). This is the germ hypothesis of `presheafLocSys` for the actual sheaf
  `R¹ π_*(j_! k)` on `O`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

section generic

variable {Y : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) (φ : ∀ U, S U → P.obj (op U)) (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = P.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => P.germ U y hy (φ U s)))

/-- The basic sets of `O`: preimages of members of `Bs`. -/
def preBasis : Set (Set O) := {N | ∃ U ∈ Bs, N = Subtype.val ⁻¹' (U : Set Y)}

/-- The member of `Bs` underlying a basic set. -/
def preOpen (N : preBasis O Bs) : Opens Y := Classical.choose N.2

lemma preOpen_mem (N : preBasis O Bs) : preOpen O Bs N ∈ Bs := (Classical.choose_spec N.2).1

lemma preOpen_eq (N : preBasis O Bs) : N.1 = Subtype.val ⁻¹' (preOpen O Bs N : Set Y) :=
  (Classical.choose_spec N.2).2

include hBs in
lemma preOpen_le {N N' : preBasis O Bs} (h : N'.1 ⊆ N.1) : preOpen O Bs N' ≤ preOpen O Bs N := by
  intro y hy
  have hyO : y ∈ O := (hBs _ (preOpen_mem O Bs N')).1 hy
  have h1 : (⟨y, hyO⟩ : O) ∈ N'.1 := by rw [preOpen_eq O Bs N']; exact hy
  have h2 := h h1
  rw [preOpen_eq O Bs N] at h2
  exact h2

lemma mem_preOpen {N : preBasis O Bs} {v : O} (hv : v ∈ N.1) : v.1 ∈ preOpen O Bs N := by
  rw [preOpen_eq O Bs N] at hv
  exact hv

/-- **The locally constant family of germs of a presheaf with bijective germ maps on a basis.** -/
def presheafLocSys : LocSys O where
  F v := P.stalk v.1
  B := preBasis O Bs
  isOpen_of_mem N hN := by
    obtain ⟨U, -, rfl⟩ := hN
    exact continuous_subtype_val.isOpen_preimage _ U.isOpen
  nonempty_of_mem N hN := by
    obtain ⟨U, hU, rfl⟩ := hN
    obtain ⟨y, hy⟩ := (hBs U hU).2
    exact ⟨⟨y, (hBs U hU).1 hy⟩, hy⟩
  basis v O' hO' hv := by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO'
    obtain ⟨U, hU, hvU, hUW⟩ := hbasis v.1 v.2 ⟨W, hW⟩ hv
    exact ⟨_, ⟨U, hU, rfl⟩, hvU, fun x hx => hUW hx⟩
  S N := S (preOpen O Bs N)
  ρ N v hv := Equiv.ofBijective _ (hbij _ (preOpen_mem O Bs N) v.1 (mem_preOpen O Bs hv))
  r N N' h := res (preOpen_le O Bs hBs h)
  compat N N' h v hv s := by
    change P.germ _ v.1 _ (φ _ (res (preOpen_le O Bs hBs h) s)) = P.germ _ v.1 _ (φ _ s)
    rw [hnat, TopCat.Presheaf.germ_res_apply]

/-- **Germ bijectivity from local detection and local generation.** -/
theorem germ_comp_bijective {S : Type} [AddCommGroup S] (U : Opens Y) (φ : S →+ P.obj (op U)) (y : Y)
    (hy : y ∈ U)
    (hdet : ∀ c : S, (∃ (W : Opens Y) (h : W ≤ U), y ∈ W ∧ P.map (homOfLE h).op (φ c) = 0) → c = 0)
    (hgen : ∀ (W : Opens Y), y ∈ W → ∀ r : P.obj (op W), ∃ (c : S) (B : Opens Y) (hBW : B ≤ W) (hBU : B ≤ U),
      y ∈ B ∧ P.map (homOfLE hBW).op r = P.map (homOfLE hBU).op (φ c)) :
    Function.Bijective (fun c => P.germ U y hy (φ c)) := by
  constructor
  · intro c c' hcc'
    have hd : P.germ U y hy (φ (c - c')) = P.germ U y hy (0 : P.obj (op U)) := by
      rw [map_sub, map_sub, map_zero]
      exact sub_eq_zero.2 hcc'
    obtain ⟨W, hyW, i, j, e⟩ := TopCat.Presheaf.germ_eq P y hy hy _ _ hd
    rw [map_zero] at e
    exact sub_eq_zero.1 (hdet _ ⟨W, leOfHom i, hyW, e⟩)
  · intro t
    obtain ⟨W, hyW, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq P t
    obtain ⟨c, B, hBW, hBU, hyB, hc⟩ := hgen W hyW r
    refine ⟨c, ?_⟩
    change P.germ U y hy (φ c) = P.germ W y hyW r
    rw [← TopCat.Presheaf.germ_res_apply P (homOfLE hBU) y hyB, ← hc, TopCat.Presheaf.germ_res_apply]

end generic

section jShriek

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (J : Ideal A)
  {m : ℕ} (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (hSZ : IsSerreFibration (⟨D.restrictPreimage (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π),
    (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π).hom.continuous.restrictPreimage⟩ :
      C((comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) ⁻¹' D, D)))
  (O : Opens (TopCat.of (Fin m → ℂ))) (hOD : (O : Set (Fin m → ℂ)) ⊆ D)

/-- The basis: nonempty contractible opens inside `O`. -/
def contrOpens : Set (Opens (TopCat.of (Fin m → ℂ))) :=
  {U | U ≤ O ∧ (U : Set (Fin m → ℂ)).Nonempty ∧ ContractibleSpace (U : Set (Fin m → ℂ))}

lemma contrOpens_basis (y : Fin m → ℂ) (hy : y ∈ O) (W : Opens (TopCat.of (Fin m → ℂ))) (hyW : y ∈ W) :
    ∃ U ∈ contrOpens O, y ∈ U ∧ U ≤ W := by
  obtain ⟨ε, hε, hB⟩ := exists_ball_le (O ⊓ W) ⟨hy, hyW⟩
  refine ⟨⟨Metric.ball y ε, Metric.isOpen_ball⟩, ⟨hB.trans inf_le_left, ⟨y, Metric.mem_ball_self hε⟩,
    (convex_ball y ε).contractibleSpace ⟨y, Metric.mem_ball_self hε⟩⟩, Metric.mem_ball_self hε,
    hB.trans inf_le_right⟩

include hS hSZ hOD in
/-- Germ maps of `R¹ π_*(j_! k)` on classes over a contractible `U ⊆ O` are bijective. -/
theorem germ_genClassToR_bijective (U : Opens (TopCat.of (Fin m → ℂ))) (hU : U ∈ contrOpens O)
    (y : Fin m → ℂ) (hy : y ∈ U) :
    Function.Bijective (fun c : Ext.{0} (freeOpen ((Opens.map π).obj U))
        (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) 1 =>
      TopCat.Presheaf.germ (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj U y hy
        (genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) U c)) := by
  have : ContractibleSpace (U : Set (Fin m → ℂ)) := hU.2.2
  have hUD : (U : Set (Fin m → ℂ)) ⊆ D := fun z hz => hOD (hU.1 hz)
  exact germ_comp_bijective (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))).obj U (genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) U) y hy
    (fun c hc => (r1_jShriek_germ_zero_iff k J π hS hSZ U hUD y hy c).1 hc)
    (fun W hyW r => r1_jShriek_germ_surj k J π hS hSZ U hUD y hy W hyW r)

end jShriek

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
