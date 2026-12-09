module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Descent of finite algebraic data along filtered colimits of rings

For a small filtered diagram `D : J ⥤ CommRingCat.{u}` with colimit `colimit D`:

* `exists_stage`, `exists_stage_fun`: elements, and finite families, come from a stage;
* `exists_map_eq`: finitely many equalities holding in the colimit hold at a later stage;
* `exists_stage_poly`, `exists_stage_monic`: polynomials (and monic polynomials) come from a stage;
* `exists_stage_pair`: a standard étale pair over `colimit D` comes from a standard étale pair at a
  stage, its two polynomials mapping exactly to the given ones (`StandardEtalePair.map`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Polynomial

namespace StableAdams.EtaleHomotopyType

namespace ColimitDescent

variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{u})

/-- The colimit ring. -/
abbrev Col : CommRingCat.{u} := colimit D

/-- The stage maps. -/
abbrev ιc (j : J) : D.obj j →+* Col D := (colimit.ι D j).hom

lemma ιc_map {i j : J} (f : i ⟶ j) (x : D.obj i) : ιc D j ((D.map f).hom x) = ιc D i x :=
  congrArg (fun g => g.hom x) (colimit.w D f)

lemma ιc_comp {i j : J} (f : i ⟶ j) : (ιc D j).comp (D.map f).hom = ιc D i :=
  RingHom.ext (ιc_map D f)

lemma map_map_apply {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x : D.obj i) :
    (D.map g).hom ((D.map f).hom x) = (D.map (f ≫ g)).hom x := by
  rw [D.map_comp]; rfl

def isColimit_forget : IsColimit ((forget CommRingCat).mapCocone (colimit.cocone D)) :=
  isColimitOfPreserves (forget CommRingCat) (colimit.isColimit _)

theorem exists_stage (x : Col D) : ∃ (j : J) (y : D.obj j), ιc D j y = x :=
  Types.jointly_surjective_of_isColimit (isColimit_forget D) x

theorem exists_eq_of_eq {j : J} {x y : D.obj j} (h : ιc D j x = ιc D j y) :
    ∃ (k : J) (f : j ⟶ k), (D.map f).hom x = (D.map f).hom y := by
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (isColimit_forget D)).mp h
  obtain ⟨l, h', hh⟩ := IsFilteredOrEmpty.cocone_maps f g
  have hfg' : (D.map f).hom x = (D.map g).hom y := hfg
  refine ⟨l, f ≫ h', ?_⟩
  rw [← map_map_apply, hfg', map_map_apply, hh]

/-- Finite families of elements come from one stage. -/
theorem exists_stage_fun {ι : Type*} [Finite ι] (c : ι → Col D) :
    ∃ (j : J) (y : ι → D.obj j), ∀ i, ιc D j (y i) = c i := by
  classical
  have := Fintype.ofFinite ι
  choose N y hy using fun i => exists_stage D (c i)
  obtain ⟨L, hL⟩ := IsFiltered.sup_objs_exists (Finset.univ.image N)
  have h : ∀ i, Nonempty (N i ⟶ L) := fun i => hL (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨L, fun i => (D.map (h i).some).hom (y i), fun i => by rw [ιc_map, hy]⟩

/-- Finitely many equalities in the colimit hold at a later stage (indexed by `Fin m`). -/
theorem exists_map_eq_fin {j : J} : ∀ (m : ℕ) (x y : Fin m → D.obj j),
    (∀ i, ιc D j (x i) = ιc D j (y i)) →
    ∃ (k : J) (f : j ⟶ k), ∀ i, (D.map f).hom (x i) = (D.map f).hom (y i)
  | 0, _, _, _ => ⟨j, 𝟙 j, fun i => i.elim0⟩
  | m + 1, x, y, h => by
    obtain ⟨k₁, f₁, h₁⟩ := exists_map_eq_fin m (fun i => x i.castSucc) (fun i => y i.castSucc)
      fun i => h _
    have hl : ιc D k₁ ((D.map f₁).hom (x (Fin.last m))) = ιc D k₁ ((D.map f₁).hom (y (Fin.last m))) := by
      rw [ιc_map, ιc_map]; exact h _
    obtain ⟨k₂, f₂, h₂⟩ := exists_eq_of_eq D hl
    refine ⟨k₂, f₁ ≫ f₂, fun i => ?_⟩
    rw [← map_map_apply, ← map_map_apply]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact h₂
    · rw [h₁ i]

/-- Finitely many equalities in the colimit hold at a later stage. -/
theorem exists_map_eq {ι : Type*} [Finite ι] {j : J} (x y : ι → D.obj j)
    (h : ∀ i, ιc D j (x i) = ιc D j (y i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, (D.map f).hom (x i) = (D.map f).hom (y i) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨k, f, hf⟩ := exists_map_eq_fin D m (x ∘ e.symm) (y ∘ e.symm) fun i => h _
  exact ⟨k, f, fun i => by simpa using hf (e i)⟩

/-- Polynomials come from a stage. -/
theorem exists_stage_poly (q : (Col D)[X]) :
    ∃ (j : J) (qj : (D.obj j)[X]), qj.map (ιc D j) = q := by
  obtain ⟨j, y, hy⟩ := exists_stage_fun D fun i : Fin (q.natDegree + 1) => q.coeff i
  refine ⟨j, ∑ i : Fin (q.natDegree + 1), C (y i) * X ^ (i : ℕ), ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hy]
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_range (fun i => C (q.coeff i) * X ^ i)]

/-- Equal images of polynomials become equal at a later stage. -/
theorem exists_map_poly_eq {j : J} (a b : (D.obj j)[X]) (h : a.map (ιc D j) = b.map (ιc D j)) :
    ∃ (k : J) (f : j ⟶ k), a.map (D.map f).hom = b.map (D.map f).hom := by
  set d := max a.natDegree b.natDegree
  obtain ⟨k, f, hf⟩ := exists_map_eq D (fun i : Fin (d + 1) => a.coeff i)
    (fun i : Fin (d + 1) => b.coeff i) fun i => by
      rw [← coeff_map, ← coeff_map, h]
  refine ⟨k, f, Polynomial.ext fun n => ?_⟩
  rw [coeff_map, coeff_map]
  by_cases hn : n ≤ d
  · exact hf ⟨n, Nat.lt_succ_of_le hn⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma map_comp_map {i j : J} (f : i ⟶ j) (q : (D.obj i)[X]) :
    (q.map (D.map f).hom).map (ιc D j) = q.map (ιc D i) := by
  rw [Polynomial.map_map, ιc_comp]

/-- **Standard étale pairs come from a stage.** -/
theorem exists_stage_pair (P : StandardEtalePair (Col D)) :
    ∃ (j : J) (Pj : StandardEtalePair (D.obj j)), Pj.f.map (ιc D j) = P.f ∧
      Pj.g.map (ιc D j) = P.g := by
  classical
  obtain ⟨p₁, p₂, n, hcond⟩ := P.cond
  -- monic lift of `f`
  set d := P.f.natDegree
  obtain ⟨j₀, y, hy⟩ := exists_stage_fun D fun i : Fin d => P.f.coeff i
  let f₀ : (D.obj j₀)[X] := X ^ d + ∑ i : Fin d, C (y i) * X ^ (i : ℕ)
  have hf₀ : f₀.Monic := monic_X_pow_add (degree_sum_fin_lt y)
  have hf₀m : f₀.map (ιc D j₀) = P.f := by
    simp only [f₀, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, hy]
    conv_rhs => rw [P.monic_f.as_sum]
    rw [Finset.sum_range (fun i => C (P.f.coeff i) * X ^ i)]
  -- lifts of `g`, `p₁`, `p₂` at stages, combined
  obtain ⟨jg, g₀, hg₀⟩ := exists_stage_poly D P.g
  obtain ⟨j₁, q₁, hq₁⟩ := exists_stage_poly D p₁
  obtain ⟨j₂, q₂, hq₂⟩ := exists_stage_poly D p₂
  obtain ⟨L, hL⟩ := IsFiltered.sup_objs_exists ({j₀, jg, j₁, j₂} : Finset J)
  have a₀ : j₀ ⟶ L := (hL (by simp)).some
  have ag : jg ⟶ L := (hL (by simp)).some
  have a₁ : j₁ ⟶ L := (hL (by simp)).some
  have a₂ : j₂ ⟶ L := (hL (by simp)).some
  let fL := f₀.map (D.map a₀).hom
  let gL := g₀.map (D.map ag).hom
  let pL₁ := q₁.map (D.map a₁).hom
  let pL₂ := q₂.map (D.map a₂).hom
  have hcondL : (derivative fL * pL₁ + fL * pL₂).map (ιc D L) = (gL ^ n).map (ιc D L) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, fL,
      gL, pL₁, pL₂, map_comp_map, hf₀m, hg₀, hq₁, hq₂]
    exact hcond
  obtain ⟨k, e, he⟩ := exists_map_poly_eq D _ _ hcondL
  refine ⟨k, ⟨fL.map (D.map e).hom, hf₀.map _ |>.map _, gL.map (D.map e).hom,
    ⟨pL₁.map (D.map e).hom, pL₂.map (D.map e).hom, n, ?_⟩⟩, ?_, ?_⟩
  · simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, derivative_map] using he
  · simp only [fL, map_comp_map, hf₀m]
  · simp only [gL, map_comp_map, hg₀]

end ColimitDescent

end StableAdams.EtaleHomotopyType
