module

public import StableAdams.CategoryTheory.Sites.Hypercover.CoveringPermanence
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Existence
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Skeleton

@[expose] public section

/-!
# Restriction of `Hom` objects along finite inclusions, for a general class of coverings

Let `D` be a category with finite limits and let `P` be a class of morphisms of `D` that contains
the isomorphisms and is stable under composition and base change. Call a simplicial object `K` of
`D` a *`P`-hypercovering* if `K₀ ⟶ ⊤` and every matching map `K_{k+1} ⟶ (cosk_k sk_k K)_{k+1}` lie
in `P`. For finite nonempty simplicial sets `U ⊆ V`, restriction `Hom(V, K)₀ ⟶ Hom(U, K)₀` lies in
`P` (`homRestr_mem`).

This is Stacks Tags 01GM and 01GN with the covering morphisms of `SR(C, X)` replaced by an
arbitrary such class `P`. The proofs are those of the Stacks Project Lean formalization
(AxiomMath/stacks-project, revision cb8adde2807a287278af6fc53e566f57d64789a2,
`StacksDraft/CategoryTheory/Sites/CoveringPermanence.lean`), adapted by replacing
`IsCoveringOver J` by `P` and the Stacks permanence lemmas (Tag 01G4) by the corresponding
stability of `P`. The simplicial-set and representability lemmas are reused from
`StableAdams.CategoryTheory.Sites.Hypercover.CoveringPermanence`.

In `Sch/X` with `P` = étale and surjective on underlying schemes, a `P`-hypercovering is a
simplicial object with étale surjective `K₀ ⟶ X` and matching maps.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

namespace HomRestriction

variable {D : Type u} [Category.{v} D] [HasFiniteLimits D]

attribute [local instance] SimplicialObject.Truncated.hasPointwiseRightKanExtension_of_hasFiniteLimits

/-! ### Chosen `Hom` objects -/

/-- A chosen simplicial object representing `Hom(U, K)`, for a finite simplicial set `U`. -/
def homObj (U : SSet.{v}) [U.Finite] (K : SimplicialObject D) :
    SimplicialObject D :=
  Classical.choose (SimplicialObject.exists_representableBy_sHom U K)

/-- The representing datum of `homObj U K`. -/
def homObjIsHom (U : SSet.{v}) [U.Finite] (K : SimplicialObject D) :
    SimplicialObject.IsHomFromSSet U K (homObj U K) :=
  Classical.choice (Classical.choose_spec (SimplicialObject.exists_representableBy_sHom U K)).1

/-- Restriction `Hom(V, K) ⟶ Hom(U, K)` along `U ⟶ V`. -/
def homRestr {U V : SSet.{v}} [U.Finite] [V.Finite] (i : U ⟶ V) (K : SimplicialObject D) :
    homObj V K ⟶ homObj U K :=
  homFromSSetMap (homObjIsHom V K) (homObjIsHom U K) i

theorem homRestr_comp {A B E : SSet.{v}} [A.Finite] [B.Finite] [E.Finite] (f : A ⟶ B)
    (g : B ⟶ E) (K : SimplicialObject D) :
    homRestr g K ≫ homRestr f K = homRestr (f ≫ g) K := by
  apply (homObjIsHom A K).homEquiv.injective
  rw [(homObjIsHom A K).homEquiv_comp]
  let F := (SimplicialCategory.sHomFunctor (SimplicialObject D)).flip.obj K ⋙ coyoneda.obj (op B)
  have hB := (homObjIsHom B K).homEquiv_comp (homRestr g K) (𝟙 _)
  have hB' : (F.map (homRestr g K).op) ((homObjIsHom B K).homEquiv (𝟙 _)) =
      g ≫ (homObjIsHom E K).homEquiv (𝟙 _) := by
    refine hB.symm.trans ?_
    simp [homRestr, homFromSSetMap]
  have hfa : (homObjIsHom A K).homEquiv (homRestr f K) =
      f ≫ (homObjIsHom B K).homEquiv (𝟙 _) := by
    simp [homRestr, homFromSSetMap]
  rw [hfa]
  change f ≫ (F.map (homRestr g K).op ((homObjIsHom B K).homEquiv (𝟙 _))) = _
  rw [hB']
  symm
  simp [homRestr, homFromSSetMap]

theorem homRestr_id {A : SSet.{v}} [A.Finite] (K : SimplicialObject D) :
    homRestr (𝟙 A) K = 𝟙 (homObj A K) := by
  apply (homObjIsHom A K).homEquiv.injective
  simp [homRestr, homFromSSetMap]

theorem homRestr_isIso {A B : SSet.{v}} [A.Finite] [B.Finite] (e : A ≅ B)
    (K : SimplicialObject D) : IsIso (homRestr e.hom K) := by
  refine ⟨⟨homRestr e.inv K, ?_, ?_⟩⟩
  · rw [homRestr_comp]
    simpa using homRestr_id K (A := B)
  · rw [homRestr_comp]
    simpa using homRestr_id K (A := A)

/-- Transport of a representing datum along an isomorphism of simplicial sets. -/
def transportIsHom {A B : SSet.{v}} (e : A ≅ B) (K : SimplicialObject D) {H : SimplicialObject D}
    (hB : SimplicialObject.IsHomFromSSet B K H) : SimplicialObject.IsHomFromSSet A K H := by
  let G := (SimplicialCategory.sHomFunctor (SimplicialObject D)).flip.obj K
  have hIso : (G ⋙ coyoneda.obj (op B)) ≅ (G ⋙ coyoneda.obj (op A)) :=
    NatIso.ofComponents (fun Y ↦ (coyoneda.mapIso e.op).app (G.obj Y))
      (fun {Y Y'} f ↦ (coyoneda.mapIso e.op).hom.naturality (G.map f))
  exact Functor.RepresentableBy.ofIso hB hIso

omit [HasFiniteLimits D] in
theorem transportIsHom_homEquiv {A B : SSet.{v}} (e : A ≅ B) (K : SimplicialObject D)
    {H H' : SimplicialObject D} (hB : SimplicialObject.IsHomFromSSet B K H) (g : H' ⟶ H) :
    (transportIsHom e K hB).homEquiv g = e.hom ≫ hB.homEquiv g := by
  simp [transportIsHom, Functor.RepresentableBy.ofIso]

variable (P : MorphismProperty D)

/-- A *`P`-hypercovering*: `K₀ ⟶ ⊤` and all matching maps lie in `P`. -/
def IsPHyper (K : SimplicialObject D) : Prop :=
  P (terminal.from (K.obj (op ⦋0⦌))) ∧
    ∀ k : ℕ, P (((SimplicialObject.coskAdj k).unit.app K).app (op ⦋k + 1⦌))

variable [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] [P.RespectsIso]
  [P.ContainsIdentities]

omit [P.IsStableUnderComposition] [P.RespectsIso] [P.ContainsIdentities] in
/-- **Tag 01GM**, for a class `P`: restriction along the adjunction of a single simplex. -/
theorem homFromSSetMap_mem_of_oneMoreSimplex (K : SimplicialObject D) (hK : IsPHyper P K)
    (V : SSet.{v}) (U : V.Subcomplex) (n : ℕ) (x : V.obj (op ⦋n⦌))
    (hx : x ∉ Set.range (U.ι.app (op ⦋n⦌)))
    (hbelow : ∀ m < n, Function.Bijective (U.ι.app (op ⦋m⦌)))
    (hat : ∀ y : V.obj (op ⦋n⦌), y ∈ Set.range (U.ι.app (op ⦋n⦌)) ∨ y = x)
    (habove : ∀ m, n < m → ∀ y : V.obj (op ⦋m⦌),
      y ∉ Set.range (U.ι.app (op ⦋m⦌)) → y ∈ V.degenerate m)
    (HV HU : SimplicialObject D)
    (hV : SimplicialObject.IsHomFromSSet V K HV)
    (hU : SimplicialObject.IsHomFromSSet U K HU) :
    P ((homFromSSetMap hV hU U.ι).app (op ⦋0⦌)) := by
  have hrange (m : ℕ) (y : V.obj (op ⦋m⦌)) :
      y ∈ Set.range (U.ι.app (op ⦋m⦌)) ↔ y ∈ U.obj (op ⦋m⦌) := by
    refine ⟨?_, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    rintro ⟨⟨z, hz⟩, rfl⟩
    exact hz
  have hx' : x ∉ U.obj (op ⦋n⦌) := (hrange n x).not.mp hx
  have hlt : V.skeleton n ≤ U := skeleton_le_of_bijective_below U n hbelow
  have hat' : ∀ y : V.obj (op ⦋n⦌), y ∈ U.obj (op ⦋n⦌) ∨ y = x :=
    fun y ↦ (hat y).imp (hrange n y).mp id
  have habove' : ∀ m, n < m → ∀ y : V.obj (op ⦋m⦌),
      y ∉ U.obj (op ⦋m⦌) → y ∈ V.degenerate m :=
    fun m hm y hy ↦ habove m hm y ((hrange m y).not.mpr hy)
  have hbd : SSet.Subcomplex.range (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x) ≤ U :=
    (range_boundary_le_skeleton n x).trans hlt
  have hp := U.isPushout_boundary_ι x hx' hlt hat' habove' hbd
  cases n with
  | zero =>
    have hp' : IsPushout
        (SSet.Subcomplex.lift (∂Δ[0].ι ≫ SSet.yonedaEquiv.symm x) hbd)
        ∂Δ[0].ι U.ι (SSet.yonedaEquiv.symm x) := hp
    have hpb := SimplicialObject.isPullback_hom_of_isPushout K hp'
      (representableByBoundaryZero K) (representableByAppZero U K HU hU)
      (representableByStdSimplex K 0) (representableByAppZero V K HV hV)
    have hc : P ((representableByBoundaryZero K).homEquiv.symm
          (∂Δ[0].ι ≫ (representableByStdSimplex K 0).homEquiv
            (𝟙 (K.obj (op ⦋0⦌))))) := by
      have he : (representableByBoundaryZero K).homEquiv.symm
          (∂Δ[0].ι ≫ (representableByStdSimplex K 0).homEquiv
            (𝟙 (K.obj (op ⦋0⦌)))) = terminal.from (K.obj (op ⦋0⦌)) :=
        terminal.hom_ext _ _
      rw [he]
      exact hK.1
    rw [homFromSSetMap_app_zero]
    exact P.of_isPullback hpb.flip hc
  | succ k =>
    have hp' : IsPushout
        (SSet.Subcomplex.lift (∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm x) hbd)
        ∂Δ[k + 1].ι U.ι (SSet.yonedaEquiv.symm x) := hp
    have hpb := SimplicialObject.isPullback_hom_of_isPushout K hp'
      (representableByBoundarySucc K k) (representableByAppZero U K HU hU)
      (representableByStdSimplex K (k + 1)) (representableByAppZero V K HV hV)
    have hc : P ((representableByBoundarySucc K k).homEquiv.symm
          (∂Δ[k + 1].ι ≫ (representableByStdSimplex K (k + 1)).homEquiv
            (𝟙 (K.obj (op ⦋k + 1⦌))))) := by
      rw [boundarySucc_induced_eq_coskAdj_unit]
      exact hK.2 k
    rw [homFromSSetMap_app_zero]
    exact P.of_isPullback hpb.flip hc

/-! ### Tag 01GN -/

omit [P.IsStableUnderComposition] [P.RespectsIso] [P.ContainsIdentities] in
/-- Restriction along a one-cell attachment of subcomplexes lies in `P`. -/
theorem homRestr_mem_of_oneCell (K : SimplicialObject D) (hK : IsPHyper P K)
    {V : SSet.{v}} [V.Finite] {A B : V.Subcomplex} (hAB : A ≤ B) (n : ℕ) (x : V _⦋n⦌)
    (hx : x ∉ A.obj (op ⦋n⦌)) (hadd : B = A ⊔ SSet.Subcomplex.ofSimplex x)
    (hlt : V.skeleton n ≤ A) :
    P ((homRestr (SSet.Subcomplex.homOfLE hAB) K).app (op ⦋0⦌)) := by
  classical
  let f : (A : SSet) ⟶ (B : SSet) := SSet.Subcomplex.homOfLE hAB
  have _ : Mono f := SSet.Subcomplex.mono_homOfLE hAB
  let E : (B : SSet).Subcomplex := SSet.Subcomplex.range f
  let e : (A : SSet) ≅ (E : SSet) := asIso (SSet.Subcomplex.toRange f)
  let hA := homObjIsHom (A : SSet) K
  let hB := homObjIsHom (B : SSet) K
  let hE : SimplicialObject.IsHomFromSSet (E : SSet) K (homObj (A : SSet) K) :=
    transportIsHom e.symm K hA
  have memRange (m : ℕ) (y : (B : SSet) _⦋m⦌) (hyA : y.val ∈ A.obj (op ⦋m⦌)) :
      y ∈ Set.range (E.ι.app (op ⦋m⦌)) := by
    refine ⟨⟨y, ⟨⟨y.val, hyA⟩, ?_⟩⟩, rfl⟩
    change (SSet.Subcomplex.homOfLE hAB).app (op ⦋m⦌) ⟨y.val, hyA⟩ = y
    exact Subtype.ext rfl
  have hbelow : ∀ m < n, Function.Bijective (E.ι.app (op ⦋m⦌)) := by
    intro m hm
    refine ⟨injective_of_mono (E.ι.app (op ⦋m⦌)), fun y ↦ memRange m y ?_⟩
    have hyB : y.val ∈ (A ⊔ SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌) := hadd ▸ y.property
    rcases hyB with hyA | _
    · exact hyA
    · exact hlt _ (V.mem_skeleton y.val hm)
  have hxB : x ∈ B.obj (op ⦋n⦌) := by
    rw [hadd]
    exact Or.inr (SSet.Subcomplex.mem_ofSimplex_obj x)
  let xB : (B : SSet) _⦋n⦌ := ⟨x, hxB⟩
  have hxE : xB ∉ Set.range (E.ι.app (op ⦋n⦌)) := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := y.property
    have hy' : y.val = xB := by simpa using hy
    have hfval : (f.app (op ⦋n⦌) a).val = a.val := rfl
    have hv := congrArg (fun z : (B : SSet) _⦋n⦌ ↦ z.val) (ha.trans hy')
    have hax : a.val = x := hfval.symm.trans (by simpa [xB] using hv)
    exact hx (hax ▸ a.property)
  have hat : ∀ y : (B : SSet) _⦋n⦌, y ∈ Set.range (E.ι.app (op ⦋n⦌)) ∨ y = xB := by
    intro y
    have hyB : y.val ∈ (A ⊔ SSet.Subcomplex.ofSimplex x).obj (op ⦋n⦌) := hadd ▸ y.property
    rcases hyB with hyA | hygen
    · exact Or.inl (memRange n y hyA)
    · obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff x y.val).mp hygen
      by_cases hgepi : Epi g
      · refine Or.inr (Subtype.ext ?_)
        simpa [SimplexCategory.eq_id_of_epi g] using hg.symm
      · refine Or.inl (memRange n y (hlt _ ?_))
        simpa [hg] using mem_skeleton_of_degenerate
          (degenerate_map_of_simplex_of_not_epi x g hgepi)
  have habove : ∀ m, n < m → ∀ y : (B : SSet) _⦋m⦌,
      y ∉ Set.range (E.ι.app (op ⦋m⦌)) → y ∈ (B : SSet).degenerate m := by
    intro m hm y hy
    have hyB : y.val ∈ (A ⊔ SSet.Subcomplex.ofSimplex x).obj (op ⦋m⦌) := hadd ▸ y.property
    rcases hyB with hyA | hygen
    · exact absurd (memRange m y hyA) hy
    · obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff x y.val).mp hygen
      exact (SSet.Subcomplex.mem_degenerate_iff B y).2
        (by simpa [hg] using degenerate_map_of_simplex_of_dim_lt x g hm)
  have hmap : homFromSSetMap hB hE E.ι = homRestr f K := by
    apply hE.homEquiv.injective
    rw [homFromSSetMap, Equiv.apply_symm_apply, transportIsHom_homEquiv,
      homRestr, homFromSSetMap, Equiv.apply_symm_apply]
    have hRange : e.symm.hom ≫ f = E.ι := by
      rw [show f = SSet.Subcomplex.toRange f ≫ E.ι from (SSet.Subcomplex.toRange_ι f).symm]
      simp [e]
    rw [← hRange, Category.assoc]
  rw [← hmap]
  exact homFromSSetMap_mem_of_oneMoreSimplex P K hK (B : SSet) E n xB hxE hbelow hat habove _ _
    hB hE

omit [P.IsStableUnderBaseChange] [P.RespectsIso] in
/-- Restriction along a finite chain of inclusions lies in `P` as soon as each step does. -/
theorem homRestr_mem_of_chain (K : SimplicialObject D) {V : SSet.{v}} [V.Finite]
    (W : ℕ → V.Subcomplex) (hmono : Monotone W) :
    ∀ r : ℕ, (∀ i < r, P ((homRestr (SSet.Subcomplex.homOfLE (hmono (Nat.le_succ i))) K).app
        (op ⦋0⦌))) →
      P ((homRestr (SSet.Subcomplex.homOfLE (hmono (Nat.zero_le r))) K).app (op ⦋0⦌)) := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [SSet.Subcomplex.homOfLE_refl, homRestr_id]
    exact P.id_mem _
  | succ r ih =>
    intro hsteps
    let a : (W 0 : SSet) ⟶ (W r : SSet) := SSet.Subcomplex.homOfLE (hmono (Nat.zero_le r))
    let b : (W r : SSet) ⟶ (W (r + 1) : SSet) :=
      SSet.Subcomplex.homOfLE (hmono (Nat.le_succ r))
    have hcomp := P.comp_mem ((homRestr b K).app (op ⦋0⦌)) ((homRestr a K).app (op ⦋0⦌))
      (hsteps r (by omega)) (ih (fun i hi ↦ hsteps i (by omega)))
    have hfac : (homRestr (SSet.Subcomplex.homOfLE (hmono (Nat.zero_le (r + 1)))) K).app
        (op ⦋0⦌) = (homRestr b K).app (op ⦋0⦌) ≫ (homRestr a K).app (op ⦋0⦌) :=
      (congrArg (fun t ↦ t.app (op ⦋0⦌)) (homRestr_comp a b K)).symm
    rw [hfac]
    exact hcomp

/-- **Tag 01GN**, for a class `P`: for a `P`-hypercovering `K` and finite simplicial sets
`U ⊆ V`, restriction `Hom(V, K)₀ ⟶ Hom(U, K)₀` lies in `P`. -/
theorem homRestr_mem (K : SimplicialObject D) (hK : IsPHyper P K) (V : SSet.{v}) [V.Finite]
    (U : V.Subcomplex) [SSet.Finite (U : SSet)] :
    P ((homRestr U.ι K).app (op ⦋0⦌)) := by
  classical
  have hUN : Finite (U : V.Subcomplex).N := by
    refine Finite.of_injective (fun t : (U : V.Subcomplex).N ↦ t.toN) fun a b hab ↦ ?_
    exact (SSet.Subcomplex.N.ext_iff _ _).2 hab
  obtain ⟨r, W, hmono, hW0, hWr, hstep⟩ :=
    exists_ordered_filtration (Nat.card (U : V.Subcomplex).N) (U : V.Subcomplex) hUN le_rfl
  have hsteps : ∀ i < r, P ((homRestr (SSet.Subcomplex.homOfLE (hmono (Nat.le_succ i))) K).app
      (op ⦋0⦌)) := by
    intro i hi
    obtain ⟨n, x, hx, _, hadd, hlt⟩ := hstep i hi
    exact homRestr_mem_of_oneCell P K hK (A := W i) (B := W (i + 1)) (hmono (Nat.le_succ i))
      n x hx hadd hlt
  have hchain := homRestr_mem_of_chain P K W hmono r hsteps
  let e : (W r : SSet.{v}) ≅ (V : SSet.{v}) :=
    eqToIso (congrArg (fun A : V.Subcomplex ↦ (A : SSet.{v})) hWr) ≪≫
      SSet.Subcomplex.topIso (V : SSet.{v})
  have _ : IsIso (homRestr e.hom K) := homRestr_isIso e K
  have htop : P ((homRestr e.hom K).app (op ⦋0⦌)) := P.of_isIso _
  cases hW0
  have hfactor : SSet.Subcomplex.homOfLE (hmono (Nat.zero_le r)) ≫ e.hom = (W 0).ι := by
    rw [topSubcomplexIso_hom hWr]
    exact SSet.Subcomplex.homOfLE_ι _
  have hrestr : homRestr e.hom K ≫ homRestr (SSet.Subcomplex.homOfLE (hmono (Nat.zero_le r))) K =
      homRestr (W 0).ι K := by
    rw [← hfactor, homRestr_comp (f := SSet.Subcomplex.homOfLE (hmono (Nat.zero_le r)))
      (g := e.hom)]
  rw [← congrArg (fun t ↦ t.app (op ⦋0⦌)) hrestr]
  exact P.comp_mem _ _ htop hchain

end HomRestriction

end StableAdams.EtaleHomotopyType
