module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.HomotopyClassQuotient
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Riou's `π 0`, `π 1` and the fundamental groupoid

Identifications used for the homotopy-set test of Riou's predicate `W`
(cf. Riou `6c0c356`, `TopCatModelCategory/SSet/FundamentalGroupoidPiOne.lean`):
* `piZeroEquiv`: `π 0 X x ≃ π₀ X`, natural (`piZeroEquiv_naturality`);
* `π₀_mk_eq_iff`: for a Kan complex, two vertices have the same component iff there is a morphism
  between them in `FundamentalGroupoid X`;
* `piOneEquiv`: `π 1 X x ≃ (⟨x⟩ ⟶ ⟨x⟩)` in `FundamentalGroupoid X`, natural
  (`piOneEquiv_naturality`).
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Riou

open SSet FundamentalGroupoid

variable {X Y : SSet.{u}}

lemma ι₀_snd_eq_δ_one : (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

lemma ι₁_snd_eq_δ_zero : (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ = stdSimplex.δ 0 := by
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

/-- The section `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
noncomputable def kΔ : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (𝟙 _)

lemma δ_one_kΔ : stdSimplex.δ 1 ≫ kΔ.{u} = ι₀ :=
  PrismRel.hom_ext_prod (n := 0) (fun t => Fin.ext (by
    have h1 := ((SSet.yonedaEquiv (stdSimplex.δ 1 ≫ kΔ.{u})).1 t).isLt
    have h2 := ((SSet.yonedaEquiv (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])).1 t).isLt
    simp at h1 h2; omega)) (fun t => by fin_cases t; rfl)

lemma δ_zero_kΔ : stdSimplex.δ 0 ≫ kΔ.{u} = ι₁ :=
  PrismRel.hom_ext_prod (n := 0) (fun t => Fin.ext (by
    have h1 := ((SSet.yonedaEquiv (stdSimplex.δ 0 ≫ kΔ.{u})).1 t).isLt
    have h2 := ((SSet.yonedaEquiv (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])).1 t).isLt
    simp at h1 h2; omega)) (fun t => by fin_cases t; rfl)

/-! ### `π 0` -/

/-- Pointed `0`-simplices are vertices. -/
noncomputable def ptSimplexZeroEquiv (x : X _⦋0⦌) : X.PtSimplex 0 x ≃ X _⦋0⦌ where
  toFun p := SSet.yonedaEquiv p.map
  invFun y := ⟨SSet.yonedaEquiv.symm y, boundary.hom_ext₀⟩
  left_inv p := by ext : 1; simp
  right_inv y := by simp [SSet.yonedaEquiv_const]

lemma nonempty_homotopy_zero_iff {x : X _⦋0⦌} (p q : X.PtSimplex 0 x) :
    Nonempty (RelativeMorphism.Homotopy p q) ↔
      π₀Rel (ptSimplexZeroEquiv x p) (ptSimplexZeroEquiv x q) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨Edge.mk (SSet.yonedaEquiv (kΔ ≫ h.h)) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_kΔ, h.h₀]; rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_kΔ, h.h₁]; rfl
  · rintro ⟨e⟩
    refine ⟨{ h := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
              h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · rw [← Category.assoc, ι₀_snd_eq_δ_one, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      exact (ptSimplexZeroEquiv x).symm_apply_apply p |> congrArg RelativeMorphism.map
    · rw [← Category.assoc, ι₁_snd_eq_δ_zero, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      exact (ptSimplexZeroEquiv x).symm_apply_apply q |> congrArg RelativeMorphism.map
    · ext U ⟨⟨a, ha⟩, b⟩
      simp at ha

/-- Bijectivity is invariant under conjugation by bijections. -/
lemma bijective_iff_of_conj {A B A' B' : Type*} (e₁ : A ≃ A') (e₂ : B ≃ B') {g : A → B}
    {g' : A' → B'} (h : ∀ a, e₂ (g a) = g' (e₁ a)) :
    Function.Bijective g ↔ Function.Bijective g' := by
  have hg : g = e₂.symm ∘ g' ∘ e₁ := by
    funext a; simp [← h]
  rw [hg]
  constructor
  · intro hb
    have := (e₂.bijective.comp hb).comp e₁.symm.bijective
    simpa [Function.comp_def] using this
  · intro hb
    exact e₂.symm.bijective.comp (hb.comp e₁.bijective)

/-- `π 0 X x ≃ π₀ X`. -/
noncomputable def piZeroEquiv (x : X _⦋0⦌) : π 0 X x ≃ π₀ X where
  toFun := Quot.lift (fun p => π₀.mk (ptSimplexZeroEquiv x p)) (fun p q h => by
    obtain ⟨e⟩ := (nonempty_homotopy_zero_iff p q).1 h
    exact π₀.sound e)
  invFun := π₀.lift (fun y => π.mk ((ptSimplexZeroEquiv x).symm y)) (fun y y' e => by
    apply Quot.sound
    rw [nonempty_homotopy_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨e⟩)
  left_inv a := by
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    change π.mk ((ptSimplexZeroEquiv x).symm (ptSimplexZeroEquiv x p)) = π.mk p
    rw [Equiv.symm_apply_apply]
  right_inv b := by
    induction b with
    | mk y =>
      change π₀.mk (ptSimplexZeroEquiv x ((ptSimplexZeroEquiv x).symm y)) = π₀.mk y
      rw [Equiv.apply_symm_apply]

lemma piZeroEquiv_mk (x : X _⦋0⦌) (p : X.PtSimplex 0 x) :
    piZeroEquiv x (π.mk p) = π₀.mk (SSet.yonedaEquiv p.map) := rfl

lemma piZeroEquiv_naturality (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y)
    (a : π 0 X x) : piZeroEquiv y (mapπ f 0 x y h a) = mapπ₀ f (piZeroEquiv x a) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rw [mapπ_mk, piZeroEquiv_mk, piZeroEquiv_mk, mapπ₀_mk]
  congr 1

/-- Riou's `bijective_mapπ₀_iff_bijective_mapπ_zero`. -/
lemma bijective_mapπ_zero_iff (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y) :
    Function.Bijective (mapπ f 0 x y h) ↔ Function.Bijective (mapπ₀ f) :=
  bijective_iff_of_conj (piZeroEquiv x) (piZeroEquiv y) (piZeroEquiv_naturality f x y h)

/-! ### Edges -/

/-- A Mathlib edge gives a Riou edge. -/
noncomputable def riouEdgeOfEdge {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    FundamentalGroupoid.Edge (⟨x⟩ : FundamentalGroupoid X) ⟨y⟩ :=
  Edge.mk (SSet.yonedaEquiv.symm e.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero])

/-- A Riou edge gives a Mathlib edge. -/
noncomputable def edgeOfRiouEdge {x y : FundamentalGroupoid X} (p : FundamentalGroupoid.Edge x y) :
    SSet.Edge x.pt y.pt :=
  SSet.Edge.mk (SSet.yonedaEquiv p.map)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, p.comm₀, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, p.comm₁, SSet.yonedaEquiv_const])

/-- In a Kan complex, two vertices lie in the same component iff there is a morphism between
them in Riou's fundamental groupoid. -/
lemma π₀_mk_eq_iff [KanComplex X] (x y : X _⦋0⦌) :
    π₀.mk x = π₀.mk y ↔ Nonempty ((⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩) := by
  constructor
  · intro h
    rw [π₀.mk_eq_mk_iff] at h
    induction h with
    | rel a b hab => exact ⟨homMk (riouEdgeOfEdge hab.some)⟩
    | refl a => exact ⟨𝟙 _⟩
    | symm a b _ ih => exact ⟨inv ih.some⟩
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩
  · rintro ⟨φ⟩
    obtain ⟨p, rfl⟩ := homMk_surjective φ
    exact π₀.sound (edgeOfRiouEdge p)

/-! ### `π 1` -/

section RelEquiv

variable {X' Y' : SSet.{u}} {A : X'.Subcomplex} {B B' : Y'.Subcomplex}
  {φ : (A : SSet) ⟶ (B : SSet)} {φ' : (A : SSet) ⟶ (B' : SSet)}

/-- Relative morphisms with the same restriction to `A` (seen in `Y'`). -/
def relEquiv (hφ : φ ≫ B.ι = φ' ≫ B'.ι) :
    RelativeMorphism A B φ ≃ RelativeMorphism A B' φ' where
  toFun f := ⟨f.map, f.comm.trans hφ⟩
  invFun f := ⟨f.map, f.comm.trans hφ.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Homotopies correspond. -/
def homotopyEquiv (hφ : φ ≫ B.ι = φ' ≫ B'.ι) (f g : RelativeMorphism A B φ) :
    RelativeMorphism.Homotopy f g ≃ RelativeMorphism.Homotopy (relEquiv hφ f) (relEquiv hφ g) where
  toFun h := ⟨h.h, h.h₀, h.h₁, by rw [h.rel, hφ]⟩
  invFun h := ⟨h.h, h.h₀, h.h₁, by rw [h.rel, ← hφ]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The induced equivalence of homotopy classes. -/
def classEquiv (hφ : φ ≫ B.ι = φ' ≫ B'.ι) :
    RelativeMorphism.HomotopyClass A B φ ≃ RelativeMorphism.HomotopyClass A B' φ' :=
  Quot.congr (relEquiv hφ) (fun f g =>
    ⟨fun ⟨h⟩ => ⟨homotopyEquiv hφ f g h⟩, fun ⟨h⟩ => ⟨(homotopyEquiv hφ f g).symm h⟩⟩)

@[simp]
lemma classEquiv_homotopyClass (hφ : φ ≫ B.ι = φ' ≫ B'.ι) (f : RelativeMorphism A B φ) :
    classEquiv hφ f.homotopyClass = (relEquiv hφ f).homotopyClass := rfl

end RelEquiv

lemma piOne_hφ (x : X _⦋0⦌) :
    (SSet.const (⟨x, Subcomplex.mem_ofSimplex_obj x⟩ : (Subcomplex.ofSimplex x : SSet.{u}) _⦋0⦌) :
      (∂Δ[1] : SSet) ⟶ _) ≫
        (Subcomplex.ofSimplex x).ι =
      (boundary₁.desc x x ≫ (Subcomplex.topIso X).inv) ≫ (⊤ : X.Subcomplex).ι := by
  rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id, boundary₁.desc_self,
    Subcomplex.ofSimplex_ι, comp_const]

/-- `π 1 X x ≃ End(x)` in Riou's fundamental groupoid. -/
noncomputable def piOneEquiv [KanComplex X] (x : X _⦋0⦌) :
    π 1 X x ≃ ((⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨x⟩) :=
  classEquiv (piOne_hφ x)

lemma piOneEquiv_naturality [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x : X _⦋0⦌)
    (a : π 1 X x) :
    piOneEquiv (f.app _ x) (mapπ f 1 x _ rfl a) =
      (mapFundamentalGroupoid f).map (piOneEquiv x a) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rfl

end StableAdams.GammaSpaceHomotopyTheory.Models.Riou
