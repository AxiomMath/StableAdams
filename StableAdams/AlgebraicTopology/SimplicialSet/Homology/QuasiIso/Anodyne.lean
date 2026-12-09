module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.HornAttachment
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-!
# Anodyne extensions induce quasi-isomorphisms on chains

For a commutative ring `R` and an anodyne extension `i : X ⟶ Y` of simplicial sets, the
induced map `C_*(X; R) ⟶ C_*(Y; R)` of unnormalized chain complexes is a quasi-isomorphism.

The proof uses Mathlib's small object argument description of anodyne extensions as retracts
of `ℕ`-indexed transfinite compositions of pushouts of coproducts of horn inclusions
`Λ[n + 1, i] ⟶ Δ[n + 1]`. Each step is identified with a horn attachment (see
`StableAdams.ArithmeticFractureSquare.SimplicialFiltration.attachInl`); a monomorphism of chain
complexes of modules is a quasi-isomorphism iff it is relatively acyclic
(`quasiIso_iff_relAcyclic`), and relative
acyclicity passes to the colimit of an `ℕ`-indexed chain of monomorphisms because every chain
of the colimit lives in a stage.
-/

open CategoryTheory Limits Opposite MorphismProperty

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

section UnnormalizedBasis

variable (R : Type u) [CommRing R]

/-- The unnormalized `k`-chain of a simplex `x`. -/
noncomputable abbrev uchain {Z : SSet.{u}} {k : ℕ} (x : Z _⦋k⦌) :
    (Z.chainComplex (ModuleCat.of R R)).X k :=
  (Z.ιChainComplex (R := ModuleCat.of R R) x).hom (1 : R)

theorem uchain_map {Z W : SSet.{u}} (g : Z ⟶ W) {k : ℕ} (z : Z _⦋k⦌) :
    ((chainComplexMap g (ModuleCat.of R R)).f k).hom (uchain R z) = uchain R (g.app _ z) := by
  rw [uchain, ← ModuleCat.comp_apply, ι_chainComplexMap_f]

theorem span_uchain (Z : SSet.{u}) (k : ℕ) :
    Submodule.span R (Set.range fun x : Z _⦋k⦌ => uchain R x) = ⊤ := by
  set S := Submodule.span R (Set.range fun x : Z _⦋k⦌ => uchain R x)
  have h : (ModuleCat.ofHom S.mkQ :
      (Z.chainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R (_ ⧸ S)) = 0 := by
    refine chainComplex_hom_ext (fun x => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Submodule.Quotient.mk (uchain R x) = (0 : _ ⧸ S)
    exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨x, rfl⟩)
  rw [eq_top_iff]
  intro c _
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c
  exact (Submodule.Quotient.mk_eq_zero S).1 this

open Classical in
/-- The coordinate functional of a simplex on unnormalized chains. -/
noncomputable def uchainCoord (Z : SSet.{u}) (k : ℕ) (x : Z _⦋k⦌) :
    (Z.chainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R R :=
  Cofan.IsColimit.desc (Z.isColimitChainComplexXCofan (ModuleCat.of R R) k)
    (fun y => if y = x then 𝟙 _ else 0)

open Classical in
theorem uchainCoord_uchain (Z : SSet.{u}) (k : ℕ) (x y : Z _⦋k⦌) :
    (uchainCoord R Z k x).hom (uchain R y) = if y = x then 1 else 0 := by
  have := Cofan.IsColimit.fac (Z.isColimitChainComplexXCofan (ModuleCat.of R R) k)
    (fun y => if y = x then 𝟙 _ else 0) y
  rw [uchain, ← ModuleCat.comp_apply]
  change Z.ιChainComplex y ≫ _ = _ at this
  rw [uchainCoord, this]
  split_ifs <;> simp

theorem uchain_linearIndependent (Z : SSet.{u}) (k : ℕ) :
    LinearIndependent R fun x : Z _⦋k⦌ => uchain R x := by
  rw [linearIndependent_iff']
  intro s g hg x hx
  have := congrArg (uchainCoord R Z k x).hom hg
  rw [map_sum, Finset.sum_eq_single x] at this
  · rw [map_smul, uchainCoord_uchain, ite_eq_left rfl, smul_eq_mul, mul_one] at this
    simpa using this
  · intro y _ hy
    rw [map_smul, uchainCoord_uchain, ite_eq_right hy, smul_zero]
  · intro h; exact absurd hx h

/-- The simplices form a basis of the unnormalized chains. -/
noncomputable def uchainBasis (Z : SSet.{u}) (k : ℕ) :
    Module.Basis (Z _⦋k⦌) R ((Z.chainComplex (ModuleCat.of R R)).X k) :=
  Module.Basis.mk (uchain_linearIndependent R Z k) (span_uchain R Z k).ge

/-- A monomorphism of simplicial sets induces injective maps on unnormalized chains. -/
theorem chainComplexMap_f_injective {Z W : SSet.{u}} (g : Z ⟶ W) [Mono g] (k : ℕ) :
    Function.Injective ((chainComplexMap g (ModuleCat.of R R)).f k).hom := by
  have hg : Function.Injective (g.app (op ⦋k⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance _)
  refine LinearMap.injective_of_linearIndependent (span_uchain R Z k) ?_
  have : (((chainComplexMap g (ModuleCat.of R R)).f k).hom ∘ fun x : Z _⦋k⦌ => uchain R x) =
      (fun y : W _⦋k⦌ => uchain R y) ∘ g.app _ := funext fun x => uchain_map R g x
  rw [this]
  exact (uchain_linearIndependent R W k).comp _ hg

end UnnormalizedBasis

section RelAcyclic

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Relative acyclicity of a chain map `f : K ⟶ L`: every relative cycle of `L` modulo `K`
is a boundary modulo `K`. -/
def RelAcyclic (f : K ⟶ L) : Prop :=
  ∀ (k : ℕ) (z : L.X k), (∃ y, (L.d k (k - 1)).hom z = (f.f (k - 1)).hom y) →
    ∃ (w : L.X (k + 1)) (y' : K.X k), z = (L.d (k + 1) k).hom w + (f.f k).hom y'

theorem down_nat_next (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

theorem hom_comm_apply {M N : ChainComplex (ModuleCat.{u} R) ℕ} (φ : M ⟶ N) (i j : ℕ)
    (x : M.X i) : (φ.f j).hom ((M.d i j).hom x) = (N.d i j).hom ((φ.f i).hom x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.comm]

/-- A degreewise injective chain map of complexes of modules is a quasi-isomorphism iff it is
relatively acyclic. -/
theorem quasiIso_iff_relAcyclic (f : K ⟶ L) (hf : ∀ k, Function.Injective (f.f k).hom) :
    QuasiIso f ↔ RelAcyclic f := by
  have : ∀ k, Mono (f.f k) := fun k => (ModuleCat.mono_iff_injective _).2 (hf k)
  have : Mono f := HomologicalComplex.mono_of_mono_f f inferInstance
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f) }
  have hSk : ∀ k, (S.map (HomologicalComplex.eval _ _ k)).ShortExact := fun k =>
    hS.map_of_exact (HomologicalComplex.eval _ _ k)
  set Q := cokernel f
  set π := cokernel.π f
  have gsurj : ∀ k, Function.Surjective (π.f k).hom := fun k => (hSk k).moduleCat_surjective_g
  have gker : ∀ k (x : L.X k), (π.f k).hom x = 0 ↔ ∃ y, (f.f k).hom y = x := fun k x => by
    have h := SetLike.ext_iff.1 (hSk k).exact.moduleCat_range_eq_ker x
    exact (LinearMap.mem_ker.symm.trans h.symm).trans LinearMap.mem_range
  have hacyc : QuasiIso f ↔ Q.Acyclic := by
    constructor
    · intro h
      exact hS.acyclic_X₃ h
    · intro h0'
      have h0 : ∀ k, IsZero (S.X₃.homology k) := fun k =>
        (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h0' k)
      rw [quasiIso_iff]
      intro k
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have : Mono (HomologicalComplex.homologyMap S.f k) :=
        (hS.homology_exact₁ (k + 1) k rfl).mono_g ((h0 _).eq_of_src _ _)
      have : Epi (HomologicalComplex.homologyMap S.f k) :=
        (hS.homology_exact₂ k).epi_f ((h0 _).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f k)
  have hexact : Q.Acyclic ↔ ∀ (k : ℕ) (q : Q.X k), (Q.d k (k - 1)).hom q = 0 →
      ∃ q' : Q.X (k + 1), (Q.d (k + 1) k).hom q' = q := by
    refine forall_congr' fun k => ?_
    rw [HomologicalComplex.exactAt_iff' Q (k + 1) k (k - 1) (ChainComplex.prev ℕ k)
      (down_nat_next k), ShortComplex.moduleCat_exact_iff]
    rfl
  rw [hacyc, hexact]
  constructor
  · rintro hQ k z ⟨y, hy⟩
    have h1 : (Q.d k (k - 1)).hom ((π.f k).hom z) = 0 := by
      rw [← hom_comm_apply, hy, gker]
      exact ⟨y, rfl⟩
    obtain ⟨q', hq'⟩ := hQ k _ h1
    obtain ⟨w, rfl⟩ := gsurj (k + 1) q'
    have h2 : (π.f k).hom (z - (L.d (k + 1) k).hom w) = 0 := by
      rw [map_sub, hom_comm_apply, hq', sub_self]
    obtain ⟨y', hy'⟩ := (gker k _).1 h2
    exact ⟨w, y', by rw [hy']; abel⟩
  · intro hR k q hq
    obtain ⟨z, rfl⟩ := gsurj k q
    rw [← hom_comm_apply, gker] at hq
    obtain ⟨y, hy⟩ := hq
    obtain ⟨w, y', hw⟩ := hR k z ⟨y, hy.symm⟩
    refine ⟨(π.f (k + 1)).hom w, ?_⟩
    rw [← hom_comm_apply, hw, map_add, (gker k _).2 ⟨y', rfl⟩, add_zero]

end RelAcyclic

section Colimit

variable (R : Type u) [CommRing R]

/-- The class of monomorphisms of simplicial sets inducing quasi-isomorphisms on
unnormalized `R`-chains. -/
def monoQuasiIso : MorphismProperty SSet.{u} := fun _ _ g =>
  Mono g ∧ QuasiIso (chainComplexMap g (ModuleCat.of R R))

theorem chainComplexMap_id' (Z : SSet.{u}) :
    chainComplexMap (𝟙 Z) (ModuleCat.of R R) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

theorem chainComplexMap_comp' {Z₁ Z₂ Z₃ : SSet.{u}} (g₁ : Z₁ ⟶ Z₂) (g₂ : Z₂ ⟶ Z₃) :
    chainComplexMap (g₁ ≫ g₂) (ModuleCat.of R R) =
      chainComplexMap g₁ (ModuleCat.of R R) ≫ chainComplexMap g₂ (ModuleCat.of R R) :=
  CategoryTheory.Functor.map_comp _ _ _

theorem monoQuasiIso_id (Z : SSet.{u}) : monoQuasiIso R (𝟙 Z) := by
  refine ⟨inferInstance, ?_⟩
  rw [chainComplexMap_id']
  infer_instance

theorem monoQuasiIso_comp {Z₁ Z₂ Z₃ : SSet.{u}} {g₁ : Z₁ ⟶ Z₂} {g₂ : Z₂ ⟶ Z₃}
    (h₁ : monoQuasiIso R g₁) (h₂ : monoQuasiIso R g₂) : monoQuasiIso R (g₁ ≫ g₂) := by
  obtain ⟨_, _⟩ := h₁
  obtain ⟨_, _⟩ := h₂
  refine ⟨mono_comp _ _, ?_⟩
  rw [chainComplexMap_comp']
  infer_instance

variable {R}

theorem relAcyclic_of_monoQuasiIso {Z W : SSet.{u}} {g : Z ⟶ W} (h : monoQuasiIso R g) :
    RelAcyclic (chainComplexMap g (ModuleCat.of R R)) := by
  obtain ⟨_, _⟩ := h
  exact (quasiIso_iff_relAcyclic _ (chainComplexMap_f_injective R g)).1 inferInstance

variable (F : ℕ ⥤ SSet.{u})

theorem monoQuasiIso_map_of_succ
    (hF : ∀ j, monoQuasiIso R (F.map (homOfLE (Nat.le_succ j)))) {j j' : ℕ} (h : j ≤ j') :
    monoQuasiIso R (F.map (homOfLE h)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    have : homOfLE h = 𝟙 j := Subsingleton.elim _ _
    rw [this, F.map_id]
    exact monoQuasiIso_id R _
  | succ d ih =>
    have : homOfLE h = homOfLE (Nat.le_add_right j d) ≫ homOfLE (Nat.le_succ (j + d)) :=
      Subsingleton.elim _ _
    rw [this, F.map_comp]
    exact monoQuasiIso_comp R (ih _) (hF _)

variable {F} {c : Cocone F} (hc : IsColimit c)

include hc in
theorem mono_ι_app_of_isColimit (hF : ∀ {j j' : ℕ} (h : j ≤ j'), Mono (F.map (homOfLE h)))
    (j : ℕ) : Mono (c.ι.app j) := by
  rw [NatTrans.mono_iff_mono_app]
  intro X
  rw [mono_iff_injective]
  intro x y hxy
  have hc' := isColimitOfPreserves ((evaluation _ _).obj X) hc
  obtain ⟨j', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc' x y).1 hxy
  have := hF (leOfHom f)
  have hinj : Function.Injective ((F.map f).app X) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this X)
  exact hinj hf

include hc in
theorem exists_stage_chain (k : ℕ) (z : (c.pt.chainComplex (ModuleCat.of R R)).X k) :
    ∃ (j : ℕ) (z' : ((F.obj j).chainComplex (ModuleCat.of R R)).X k),
      ((chainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom z' = z := by
  let rng : ℕ → Submodule R ((c.pt.chainComplex (ModuleCat.of R R)).X k) := fun j =>
    LinearMap.range ((chainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom
  have hmono : Monotone rng := by
    intro j j' h
    have hw : c.ι.app j = F.map (homOfLE h) ≫ c.ι.app j' := (c.w (homOfLE h)).symm
    change LinearMap.range ((chainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom ≤ _
    rw [hw, chainComplexMap_comp', HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  have htop : (⊤ : Submodule R _) ≤ ⨆ j, rng j := by
    rw [← span_uchain R c.pt k, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have hc' := isColimitOfPreserves ((evaluation _ _).obj (op ⦋k⦌)) hc
    obtain ⟨j, y', hy'⟩ := Types.jointly_surjective_of_isColimit hc' y
    refine Submodule.mem_iSup_of_mem j ⟨uchain R y', ?_⟩
    rw [uchain_map]
    exact congrArg (uchain R) hy'
  have hz := htop (Submodule.mem_top (x := z))
  rw [Submodule.mem_iSup_of_directed rng hmono.directed_le] at hz
  obtain ⟨j, z', hz'⟩ := hz
  exact ⟨j, z', hz'⟩

include hc in
/-- For an `ℕ`-indexed sequence of monomorphisms inducing quasi-isomorphisms on chains, the
map from the initial stage to the colimit induces a quasi-isomorphism on chains. -/
theorem monoQuasiIso_ι_app_zero (hF : ∀ j, monoQuasiIso R (F.map (homOfLE (Nat.le_succ j)))) :
    monoQuasiIso R (c.ι.app 0) := by
  have hF' : ∀ {j j' : ℕ} (h : j ≤ j'), monoQuasiIso R (F.map (homOfLE h)) := fun h =>
    monoQuasiIso_map_of_succ F hF h
  have hmono : ∀ j, Mono (c.ι.app j) := mono_ι_app_of_isColimit hc (fun h => (hF' h).1)
  refine ⟨hmono 0, ?_⟩
  refine (quasiIso_iff_relAcyclic _ (chainComplexMap_f_injective R _)).2 ?_
  rintro k z ⟨y, hy⟩
  obtain ⟨j, z', rfl⟩ := exists_stage_chain hc k z
  set ι := chainComplexMap (c.ι.app j) (ModuleCat.of R R)
  set φ := chainComplexMap (F.map (homOfLE (Nat.zero_le j))) (ModuleCat.of R R)
  have hw : chainComplexMap (c.ι.app 0) (ModuleCat.of R R) = φ ≫ ι := by
    rw [← chainComplexMap_comp']
    exact congrArg (fun g => chainComplexMap g (ModuleCat.of R R))
      (c.w (homOfLE (Nat.zero_le j))).symm
  have hwf : ∀ i (x : ((F.obj 0).chainComplex (ModuleCat.of R R)).X i),
      ((chainComplexMap (c.ι.app 0) (ModuleCat.of R R)).f i).hom x =
        (ι.f i).hom ((φ.f i).hom x) := fun i x => by
    rw [hw, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have := hmono j
  have hinj := chainComplexMap_f_injective R (c.ι.app j) (k - 1)
  have hd : (((F.obj j).chainComplex (ModuleCat.of R R)).d k (k - 1)).hom z' =
      (φ.f (k - 1)).hom y := by
    apply hinj
    change (ι.f (k - 1)).hom _ = _
    rw [hom_comm_apply]
    exact hy.trans (hwf _ y)
  obtain ⟨w', y', hw'⟩ := relAcyclic_of_monoQuasiIso (hF' (Nat.zero_le j)) k z' ⟨y, hd⟩
  refine ⟨(ι.f (k + 1)).hom w', y', ?_⟩
  rw [hw', map_add, hom_comm_apply, hwf]
  rfl

end Colimit

section Generation

variable (R : Type u) [CommRing R]

/-- A coproduct of horn inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]` (a coproduct of morphisms in
`modelCategoryQuillen.J`) is isomorphic, as an arrow, to some `hornCoprodInc n i` with all
`n a ≥ 1`. -/
theorem exists_arrowIso_hornCoprodInc {A : Type u} {A' B' : SSet.{u}} (p : A' ⟶ B')
    (hp : modelCategoryQuillen.J.{u}.colimitsOfShape (Discrete A) p) :
    ∃ (n : A → ℕ) (i : ∀ a, Fin (n a + 1)), (∀ a, 1 ≤ n a) ∧
      Nonempty (Arrow.mk p ≅ Arrow.mk (hornCoprodInc n i)) := by
  obtain ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩ := hp
  have hJ : ∀ a : A, ∃ (m : ℕ) (i : Fin (m + 2)),
      Arrow.mk (f.app ⟨a⟩) = Arrow.mk (Λ[m + 1, i].ι) := by
    intro a
    have := hf ⟨a⟩
    simp only [modelCategoryQuillen.J, iSup_iff] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).1 hm
    exact ⟨m, i, hi⟩
  choose m i hmi using hJ
  let E : ∀ a, Arrow.mk (f.app ⟨a⟩) ≅ Arrow.mk (Λ[m a + 1, i a].ι) := fun a => eqToIso (hmi a)
  let eL : X₁ ≅ Discrete.functor (fun a => (Λ[m a + 1, i a] : SSet.{u})) :=
    Discrete.natIso (fun a => Arrow.leftFunc.mapIso (E a.as))
  let eR : X₂ ≅ Discrete.functor (fun a => (Δ[m a + 1] : SSet.{u})) :=
    Discrete.natIso (fun a => Arrow.rightFunc.mapIso (E a.as))
  let ptL := h₁.coconePointsIsoOfNatIso (coproductIsCoproduct _) eL
  let ptR := h₂.coconePointsIsoOfNatIso (coproductIsCoproduct _) eR
  refine ⟨fun a => m a + 1, i, fun a => Nat.le_add_left 1 (m a), ⟨Arrow.isoMk ptL ptR ?_⟩⟩
  refine h₁.hom_ext fun ⟨a⟩ => ?_
  dsimp
  rw [h₁.fac_assoc, IsColimit.comp_coconePointsIsoOfNatIso_hom_assoc]
  change eL.hom.app ⟨a⟩ ≫ Sigma.ι (fun a => (Λ[m a + 1, i a] : SSet.{u})) a ≫
      Limits.Sigma.map (fun a => Λ[m a + 1, i a].ι) = f.app ⟨a⟩ ≫ c₂.ι.app ⟨a⟩ ≫ ptR.hom
  rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
  change eL.hom.app ⟨a⟩ ≫ Sigma.ι (fun a => (Λ[m a + 1, i a] : SSet.{u})) a ≫
      Limits.Sigma.map (fun a => Λ[m a + 1, i a].ι) =
    f.app ⟨a⟩ ≫ eR.hom.app ⟨a⟩ ≫ Sigma.ι (fun a => (Δ[m a + 1] : SSet.{u})) a
  rw [Limits.Sigma.ι_map, ← Category.assoc, ← Category.assoc]
  congr 1
  exact Arrow.w (E a).hom

/-- A pushout of a coproduct of morphisms in `modelCategoryQuillen.J` (horn inclusions
`Λ[n + 1, i] ⟶ Δ[n + 1]`) is a monomorphism inducing a quasi-isomorphism on unnormalized
`R`-chains. -/
theorem pushouts_coproducts_J_le_monoQuasiIso :
    (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ≤ monoQuasiIso R := by
  intro X Y q ⟨A', B', p, t, b, hp, sq⟩
  obtain ⟨A, hA⟩ := (coproducts_iff _ p).1 hp
  obtain ⟨n, i, hn, ⟨e⟩⟩ := exists_arrowIso_hornCoprodInc p hA
  have sq' : IsPushout (e.inv.left ≫ t) (hornCoprodInc n i) q (e.inv.right ≫ b) :=
    sq.of_iso (Arrow.leftFunc.mapIso e) (Iso.refl _) (Arrow.rightFunc.mapIso e) (Iso.refl _)
      (by change t ≫ 𝟙 _ = e.hom.left ≫ e.inv.left ≫ t; simp)
      (by change p ≫ e.hom.right = e.hom.left ≫ hornCoprodInc n i; exact (Arrow.w e.hom).symm)
      (by simp) (by change b ≫ 𝟙 _ = e.hom.right ≫ e.inv.right ≫ b; simp)
  have hq : q = attachInl n i (e.inv.left ≫ t) ≫ sq'.isoPushout.inv :=
    sq'.inl_isoPushout_inv.symm
  rw [hq]
  refine ⟨mono_comp _ _, ?_⟩
  rw [chainComplexMap_comp']
  have := quasiIso_chainComplexMap_attachInl n i (e.inv.left ≫ t) R hn
  infer_instance

/-- An `ℕ`-indexed transfinite composition of pushouts of coproducts of horn inclusions is a
monomorphism inducing a quasi-isomorphism on unnormalized `R`-chains. -/
theorem transfiniteCompositionsOfShape_le_monoQuasiIso :
    ((coproducts.{u} modelCategoryQuillen.J.{u}).pushouts).transfiniteCompositionsOfShape ℕ ≤
      monoQuasiIso R := by
  rintro X Y f ⟨h⟩
  have hF : ∀ j, monoQuasiIso R (h.F.map (homOfLE (Nat.le_succ j))) := fun j =>
    pushouts_coproducts_J_le_monoQuasiIso R _ (h.map_mem j (not_isMax j))
  have h0 := monoQuasiIso_ι_app_zero h.isColimit hF
  rw [← h.fac]
  exact monoQuasiIso_comp R ⟨inferInstance, inferInstance⟩ h0

/-- **Anodyne extensions induce chain quasi-isomorphisms.** For every commutative ring `R`
and every anodyne extension `i : X ⟶ Y` of simplicial sets, the induced map
`C_*(X; R) ⟶ C_*(Y; R)` of unnormalized chain complexes is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_of_anodyneExtensions {X Y : SSet.{u}} (i : X ⟶ Y)
    (hi : anodyneExtensions i) : QuasiIso (chainComplexMap i (ModuleCat.of R R)) := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
  obtain ⟨Z, W, g, r, hg⟩ := hi
  have := (transfiniteCompositionsOfShape_le_monoQuasiIso R _ hg).2
  exact quasiIso_of_retractArrow
    (r.map ((chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)))

end Generation

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
