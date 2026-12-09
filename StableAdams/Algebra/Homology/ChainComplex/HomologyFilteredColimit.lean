module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Homology of modules commutes with filtered colimits

For a ring `R` and a filtered category `J`:

* elementwise helpers for short complexes of `R`-modules: cycles of `S` are the kernel of `g`
  (`sc_exists_cycles`), `homologyπ` is surjective and a cycle has zero class iff it is a boundary
  (`sc_π_eq_zero_iff`);
* **`homology_isColimit_of_components`**: if a cocone of short complexes of modules is a colimit in each
  of its three components, then its homology cocone is a colimit;
* **`hc_homology_isColimit`**: homology in every degree of a filtered colimit of homological complexes of
  modules is the filtered colimit of the homologies.
-/

noncomputable section

open CategoryTheory Limits ShortComplex

namespace StableAdams.ConnectiveComplexKTheory.KGeom.HomFilt

variable {R : Type} [Ring R]

/-! ### Elementwise short complexes of modules -/

section SC

variable (S : ShortComplex (ModuleCat.{0} R))

theorem sc_exists_cycles (x : S.X₂) (hx : S.g x = 0) : ∃ z : S.cycles, S.iCycles z = x :=
  ⟨S.moduleCatCyclesIso.inv (⟨x, hx⟩ : LinearMap.ker S.g.hom), by
    have := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles (⟨x, hx⟩ : LinearMap.ker S.g.hom)
    exact this⟩

theorem sc_iCycles_injective : Function.Injective S.iCycles :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem sc_π_surjective : Function.Surjective S.homologyπ :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem sc_iCycles_g (z : S.cycles) : S.g (S.iCycles z) = 0 := by
  have := ConcreteCategory.congr_hom S.iCycles_g z
  rw [ConcreteCategory.comp_apply] at this
  exact this

theorem sc_π_eq_zero_iff (z : S.cycles) : S.homologyπ z = 0 ↔ ∃ x₁, S.f x₁ = S.iCycles z := by
  constructor
  · intro h
    have h' := congrArg S.moduleCatHomologyIso.hom h
    rw [π_moduleCatCyclesIso_hom_apply, map_zero] at h'
    change Submodule.Quotient.mk _ = 0 at h'
    have h'' : (S.moduleCatCyclesIso.hom z : LinearMap.ker S.g.hom) ∈ LinearMap.range S.moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero _).1 h'
    obtain ⟨x₁, hx₁⟩ := h''
    refine ⟨x₁, ?_⟩
    have e := congrArg Subtype.val hx₁
    rw [← moduleCatCyclesIso_hom_i_apply]
    exact e
  · rintro ⟨x₁, h⟩
    have e : S.toCycles x₁ = z := sc_iCycles_injective S (by
      have := ConcreteCategory.congr_hom S.toCycles_i x₁
      rw [ConcreteCategory.comp_apply] at this
      rw [this, h])
    rw [← e]
    have := ConcreteCategory.congr_hom S.toCycles_comp_homologyπ x₁
    rw [ConcreteCategory.comp_apply] at this
    exact this

variable {S} {S' : ShortComplex (ModuleCat.{0} R)} (φ : S ⟶ S')

theorem hπ_nat (z : S.cycles) : homologyMap φ (S.homologyπ z) = S'.homologyπ (cyclesMap φ z) := by
  have := ConcreteCategory.congr_hom (homologyπ_naturality φ) z
  simp only [ConcreteCategory.comp_apply] at this
  exact this

theorem ci_nat (z : S.cycles) : S'.iCycles (cyclesMap φ z) = φ.τ₂ (S.iCycles z) := by
  have := ConcreteCategory.congr_hom (cyclesMap_i φ) z
  simp only [ConcreteCategory.comp_apply] at this
  exact this

theorem comm₂₃_apply (x : S.X₂) : S'.g (φ.τ₂ x) = φ.τ₃ (S.g x) := by
  have := ConcreteCategory.congr_hom φ.comm₂₃ x
  simp only [ConcreteCategory.comp_apply] at this
  exact this

theorem comm₁₂_apply (x : S.X₁) : S'.f (φ.τ₁ x) = φ.τ₂ (S.f x) := by
  have := ConcreteCategory.congr_hom φ.comm₁₂ x
  simp only [ConcreteCategory.comp_apply] at this
  exact this

end SC

/-! ### Filtered colimits of modules, elementwise -/

variable {J : Type} [SmallCategory J]

section Filt

variable [IsFiltered J]

theorem mc_surj {G : J ⥤ ModuleCat.{0} R} {c : Cocone G} (hc : IsColimit c) (x : c.pt) :
    ∃ j, ∃ y : G.obj j, c.ι.app j y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget _) hc)
    (show ((forget (ModuleCat.{0} R)).mapCocone c).pt from x)

theorem mc_eq {G : J ⥤ ModuleCat.{0} R} {c : Cocone G} (hc : IsColimit c) {i : J} (a b : G.obj i)
    (h : c.ι.app i a = c.ι.app i b) : ∃ j, ∃ f : i ⟶ j, G.map f a = G.map f b :=
  (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves (forget _) hc)
    (show (G ⋙ forget (ModuleCat.{0} R)).obj i from a) b).1 h

end Filt

theorem cocone_τ₂ {G : J ⥤ ShortComplex (ModuleCat.{0} R)} (c : Cocone G) {i j : J} (f : i ⟶ j)
    (x : (G.obj i).X₂) : (c.ι.app j).τ₂ ((G.map f).τ₂ x) = (c.ι.app i).τ₂ x := by
  have := c.w f
  rw [← this]; rfl

theorem map_τ₂_comp {G : J ⥤ ShortComplex (ModuleCat.{0} R)} {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (x : (G.obj i).X₂) : (G.map (f ≫ g)).τ₂ x = (G.map g).τ₂ ((G.map f).τ₂ x) := by
  rw [G.map_comp]; rfl

/-! ### Homology of a filtered colimit of short complexes -/

section Main

variable [IsFiltered J] {G : J ⥤ ShortComplex (ModuleCat.{0} R)}

omit [IsFiltered J] in
theorem cocone_iCycles (c : Cocone G) {k : J} (z : (G.obj k).cycles) :
    c.pt.iCycles (cyclesMap (c.ι.app k) z) = (c.ι.app k).τ₂ ((G.obj k).iCycles z) := ci_nat _ z

/-- **Homology of a filtered colimit of short complexes of modules is the colimit of the homologies**,
assuming only that the cocone is a colimit in each of its three components. -/
def homology_isColimit_of_components (c : Cocone G) (h₁ : IsColimit (π₁.mapCocone c))
    (h₂ : IsColimit (π₂.mapCocone c)) (h₃ : IsColimit (π₃.mapCocone c)) :
    IsColimit ((ShortComplex.homologyFunctor (ModuleCat.{0} R)).mapCocone c) := by
  haveI : ReflectsColimitsOfShape J (forget (ModuleCat.{0} R)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf _ _ ?_ ?_)
  · intro y
    change c.pt.homology at y
    obtain ⟨z, rfl⟩ := sc_π_surjective c.pt y
    obtain ⟨j, (xj : (G.obj j).X₂), hxj⟩ := mc_surj h₂ (c.pt.iCycles z)
    change (c.ι.app j).τ₂ xj = _ at hxj
    have hg : (c.ι.app j).τ₃ ((G.obj j).g xj) = (c.ι.app j).τ₃ 0 := by
      rw [← comm₂₃_apply, hxj]
      change c.pt.g (c.pt.iCycles z) = _
      rw [sc_iCycles_g, map_zero]
    obtain ⟨k, f, hk⟩ := mc_eq h₃ _ _ hg
    change (G.map f).τ₃ ((G.obj j).g xj) = (G.map f).τ₃ 0 at hk
    rw [map_zero, ← comm₂₃_apply] at hk
    obtain ⟨zk, hzk⟩ := sc_exists_cycles _ _ hk
    refine ⟨k, (G.obj k).homologyπ zk, ?_⟩
    change c.pt.homologyπ z = homologyMap (c.ι.app k) ((G.obj k).homologyπ zk)
    rw [hπ_nat]
    congr 1
    apply sc_iCycles_injective
    rw [cocone_iCycles, hzk, cocone_τ₂, hxj]
  · intro i j a b hab
    change (G.obj i).homology at a
    change (G.obj j).homology at b
    obtain ⟨za, rfl⟩ := sc_π_surjective _ a
    obtain ⟨zb, rfl⟩ := sc_π_surjective _ b
    change homologyMap (c.ι.app i) _ = homologyMap (c.ι.app j) _ at hab
    rw [hπ_nat, hπ_nat, ← sub_eq_zero] at hab
    change c.pt.homologyπ _ - c.pt.homologyπ _ = 0 at hab
    rw [← map_sub] at hab
    obtain ⟨w, hw⟩ := (sc_π_eq_zero_iff _ _).1 hab
    rw [map_sub, cocone_iCycles, cocone_iCycles] at hw
    obtain ⟨k, (wk : (G.obj k).X₁), rfl⟩ := mc_surj h₁ w
    change c.pt.f ((c.ι.app k).τ₁ wk) = _ at hw
    rw [comm₁₂_apply] at hw
    let m := IsFiltered.max (IsFiltered.max i j) k
    let fi : i ⟶ m := IsFiltered.leftToMax i j ≫ IsFiltered.leftToMax _ k
    let fj : j ⟶ m := IsFiltered.rightToMax i j ≫ IsFiltered.leftToMax _ k
    let fk : k ⟶ m := IsFiltered.rightToMax _ k
    clear_value m fi fj fk
    rw [← cocone_τ₂ c fk, ← cocone_τ₂ c fi, ← cocone_τ₂ c fj, ← map_sub] at hw
    obtain ⟨n, g, hn⟩ := mc_eq h₂ _ _ hw
    change (G.map g).τ₂ _ = (G.map g).τ₂ _ at hn
    refine ⟨n, fi ≫ g, fj ≫ g, ?_⟩
    change homologyMap (G.map (fi ≫ g)) _ = homologyMap (G.map (fj ≫ g)) _
    rw [hπ_nat, hπ_nat, ← sub_eq_zero, ← map_sub]
    refine (sc_π_eq_zero_iff _ _).2 ⟨(G.map (fk ≫ g)).τ₁ wk, ?_⟩
    rw [map_sub, ci_nat, ci_nat, comm₁₂_apply, map_τ₂_comp, map_τ₂_comp, map_τ₂_comp, hn, map_sub]

end Main

/-! ### Homological complexes -/

/-- **Homology in every degree commutes with filtered colimits of complexes of modules.** -/
def hc_homology_isColimit [IsFiltered J] {ι : Type} {c : ComplexShape ι}
    {K : J ⥤ HomologicalComplex (ModuleCat.{0} R) c} {cc : Cocone K} (hcc : IsColimit cc) (i : ι) :
    IsColimit ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) c i).mapCocone cc) :=
  homology_isColimit_of_components ((HomologicalComplex.shortComplexFunctor _ c i).mapCocone cc)
    (isColimitOfPreserves (HomologicalComplex.eval _ c (c.prev i)) hcc)
    (isColimitOfPreserves (HomologicalComplex.eval _ c i) hcc)
    (isColimitOfPreserves (HomologicalComplex.eval _ c (c.next i)) hcc)

end StableAdams.ConnectiveComplexKTheory.KGeom.HomFilt
