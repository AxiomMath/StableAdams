module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
public import Mathlib.Tactic.Linter.Style
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singleton-product diagram `K` and the comparison `r : E → K`

Here `E_i = E({0, i})`, `K({0}) = B`,
`K(S) = ∏_{i ∈ S \ {0}, B} E_i`, coordinate maps projecting or inserting sections, and `r : E → K`
with coordinates the retractions.

* `sing i = {0, i + 1}`; `retrS S j : S ⟶ {0, j}`.
* `KSet E S ⊆ B × ∏_{j} E_j`: tuples over a common base point; `Kobj E S = k(KSet E S)` (the CGWH
  fibred product).
* `Kmap f`: keep the coordinates in the support, insert section values elsewhere; **`Kfun E`**.
* **`rfun E : E ⟶ Kfun E`**, `e ↦ (pr e, (E(S ⟶ {0, j}) e)_j)`, natural (`rSet_natural`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ}

/-- The singleton object `{0, i + 1}`. -/
def sing (i : Fin n) : Rig n := ⟨{0, i.succ}, Finset.mem_insert_self _ _⟩

theorem sing_subset {S : Rig n} (j : Crd S) : (sing j.1).carrier ⊆ S.carrier := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact S.base_mem
  · rw [Finset.mem_singleton.1 hx]; exact j.2

/-- The retraction `S ⟶ {0, j}`. -/
def retrS (S : Rig n) (j : Crd S) : S ⟶ sing j.1 := RigidSubset.retr (sing_subset j)

variable (E : Rig n ⥤ TopCat.{u})

/-- Tuples of points of the singleton values over a common base point. -/
def KSet (S : Rig n) : Set (Bse E × ∀ j : Crd S, E.obj (sing j.1)) :=
  {z | ∀ j, pr E (sing j.1) (z.2 j) = z.1}

/-- **`K(S) = ∏_{i ∈ S \ {0}, B} E_i`**, the CGWH fibred product. -/
abbrev Kobj (S : Rig n) : Type u := kify.{u} (KSet E S)

variable {E}

/-- The underlying tuple of a point of `K(S)`. -/
def kt {S : Rig n} (z : Kobj E S) : KSet E S := WithGeneratedByTopology.equiv z

/-- The coordinate formula for a rigid map. -/
def KmapSet {S T : Rig n} (f : S ⟶ T) (z : KSet E S) : KSet E T :=
  ⟨(z.1.1, fun j => if h : j.1.succ ∈ f.supp then z.1.2 ⟨j.1, f.le_src h⟩ else sec E (sing j.1) z.1.1),
    fun j => by
      show pr E (sing j.1) (if h : j.1.succ ∈ f.supp then _ else _) = z.1.1
      split_ifs with h
      · exact z.2 ⟨j.1, f.le_src h⟩
      · exact pr_sec E _ _⟩

theorem continuous_KmapSet {S T : Rig n} (f : S ⟶ T) : Continuous (KmapSet (E := E) f) := by
  refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_pi fun j => ?_)) _
  show Continuous fun z : KSet E S => if h : j.1.succ ∈ f.supp then z.1.2 ⟨j.1, f.le_src h⟩
    else sec E (sing j.1) z.1.1
  split_ifs
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
  · exact (sec E (sing j.1)).continuous.comp (continuous_fst.comp continuous_subtype_val)

theorem KmapSet_id (S : Rig n) (z : KSet E S) : KmapSet (𝟙 S) z = z := by
  apply Subtype.ext; refine Prod.ext rfl (funext fun j => ?_)
  show (if h : j.1.succ ∈ (𝟙 S : S ⟶ S).supp then _ else _) = _
  rw [dite_eq_left (by exact j.2)]

theorem KmapSet_comp {S T W : Rig n} (f : S ⟶ T) (g : T ⟶ W) (z : KSet E S) :
    KmapSet (f ≫ g) z = KmapSet g (KmapSet f z) := by
  apply Subtype.ext; refine Prod.ext rfl (funext fun j => ?_)
  show (if h : j.1.succ ∈ (f ≫ g).supp then _ else _) =
    (if h : j.1.succ ∈ g.supp then (if h' : j.1.succ ∈ f.supp then _ else _) else _)
  simp only [RigidSubset.comp_supp, Finset.mem_inter]
  by_cases h1 : j.1.succ ∈ g.supp
  · by_cases h2 : j.1.succ ∈ f.supp
    · rw [dite_eq_left ⟨h2, h1⟩, dite_eq_left h1, dite_eq_left h2]
    · rw [dite_eq_right (fun h => h2 h.1), dite_eq_left h1, dite_eq_right h2]
  · rw [dite_eq_right (fun h => h1 h.2), dite_eq_right h1]; rfl

variable (E)

/-- **The singleton-product diagram `K`.** -/
def Kfun : Rig n ⥤ TopCat.{u} where
  obj S := TopCat.of (Kobj E S)
  map f := TopCat.ofHom (kifyMap.{u} ⟨KmapSet f, continuous_KmapSet f⟩)
  map_id S := by
    ext z
    exact congrArg WithGeneratedByTopology.equiv.symm (KmapSet_id S (WithGeneratedByTopology.equiv z))
  map_comp f g := by
    ext z
    exact congrArg WithGeneratedByTopology.equiv.symm
      (KmapSet_comp f g (WithGeneratedByTopology.equiv z))

theorem kt_Kmap {S T : Rig n} (f : S ⟶ T) (z : Kobj E S) :
    kt ((Kfun E).map f z) = KmapSet f (kt z) := rfl

/-! ### The comparison `r : E → K` -/

theorem retrS_comp {S T : Rig n} (f : S ⟶ T) (j : Crd T) (h : j.1.succ ∈ f.supp) :
    f ≫ retrS T j = retrS S ⟨j.1, f.le_src h⟩ :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, retrS, RigidSubset.retr, sing]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨f.base_mem, Or.inl rfl⟩
      · exact ⟨h, Or.inr rfl⟩)

theorem retrS_comp_out {S T : Rig n} (f : S ⟶ T) (j : Crd T) (h : j.1.succ ∉ f.supp) :
    f ≫ retrS T j = retr0 S ≫ incl0 (sing j.1) :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, retrS, RigidSubset.retr, sing, retr0, incl0, RigidSubset.incl,
      zero]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (h hx).elim
    · rintro ⟨rfl, -⟩
      exact ⟨f.base_mem, Or.inl rfl⟩)

/-- The tuple of a point of `E(S)`. -/
def rSet (S : Rig n) (e : E.obj S) : KSet E S :=
  ⟨(pr E S e, fun j => E.map (retrS S j) e), fun j => pr_map E (retrS S j) e⟩

variable [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

/-- **`r_S : E(S) → K(S)`.** -/
def rmap (S : Rig n) : C(E.obj S, Kobj E S) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ rSet E S, StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
    (Continuous.subtype_mk ((pr E S).continuous.prodMk (continuous_pi fun j =>
      (E.map (retrS S j)).hom.continuous)) _)⟩

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem rSet_natural {S T : Rig n} (f : S ⟶ T) (e : E.obj S) :
    KmapSet f (rSet E S e) = rSet E T (E.map f e) := by
  apply Subtype.ext; refine Prod.ext (pr_map E f e).symm (funext fun j => ?_)
  show (if h : j.1.succ ∈ f.supp then E.map (retrS S ⟨j.1, f.le_src h⟩) e
    else sec E (sing j.1) (pr E S e)) = E.map (retrS T j) (E.map f e)
  rw [← ConcreteCategory.comp_apply, ← E.map_comp]
  split_ifs with h
  · rw [retrS_comp f j h]
  · rw [retrS_comp_out f j h, E.map_comp]; rfl

/-- **`r : E ⟶ K`**, natural in all rigid maps. -/
def rfun : E ⟶ Kfun E where
  app S := TopCat.ofHom (rmap E S)
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact (congrArg (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E T)).symm
      (rSet_natural E f e)).symm

theorem kt_rmap (S : Rig n) (e : E.obj S) : kt (rmap E S e) = rSet E S e := rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
