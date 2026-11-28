module

public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.Completion.StableRange.HomogeneousBarCover
public import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chain complexes with homology in one degree, over any commutative ring

For a chain complex `C` of `S`-modules (`S` any commutative ring):

* `Zc`, `Bc`, `HcR`, `Hmapc`: concrete cycles, boundaries and homology `ker / im`;
  `homologyLEquiv : C.homology n ≃ₗ HcR C n`, and **`isIso_homologyMap_iff`**: Mathlib's homology
  map is an isomorphism iff the concrete one is bijective;
* `toShiftI C k`: when `iCycles k` is an isomorphism, the chain map `C ⟶ H_k(C)[k]`; it is an
  isomorphism on `H_k` (`isIso_homologyMap_toShiftI`);
* `trunc C m`, `truncι C m`: the truncation `0 ← Z_m ← C_{m+1} ← C_{m+2} ← ⋯`; the inclusion is an
  isomorphism on `H_k` for `k ≥ m`, and for `k < m` when `H_k(C) = 0`
  (`isIso_homologyMap_truncι`).
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.EMC

open StableAdams.ArithmeticFractureSquare.BKCompleteness

variable {S : Type u} [CommRing S]

/-! ### Concrete homology -/

section Concrete

variable (C : ChainComplex (ModuleCat.{u} S) ℕ)

/-- Cycles `ker (d : C_n → C_{n-1})`. -/
abbrev Zc (n : ℕ) : Submodule S (C.X n) := LinearMap.ker (C.d n (n - 1)).hom

/-- Boundaries, as a submodule of the cycles. -/
abbrev Bc (n : ℕ) : Submodule S (Zc C n) :=
  Submodule.comap (Zc C n).subtype (LinearMap.range (C.d (n + 1) n).hom)

/-- Concrete homology `Z_n / B_n`. -/
abbrev HcR (n : ℕ) : Type u := Zc C n ⧸ Bc C n

variable {C} {D : ChainComplex (ModuleCat.{u} S) ℕ} (f : C ⟶ D)

lemma comm_applyR (i j : ℕ) (x : C.X i) :
    (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ x) (f.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

/-- The map on cycles. -/
def Zmapc (n : ℕ) : Zc C n →ₗ[S] Zc D n :=
  (f.f n).hom.restrict fun x hx => by
    simp only [LinearMap.mem_ker] at hx ⊢
    rw [comm_applyR, hx, map_zero]

/-- The map on concrete homology. -/
def Hmapc (n : ℕ) : HcR C n →ₗ[S] HcR D n :=
  Submodule.mapQ _ _ (Zmapc f n) (by
    rintro z ⟨y, hy⟩
    exact ⟨(f.f (n + 1)).hom y, (comm_applyR f (n + 1) n y).trans (congrArg _ hy)⟩)

lemma Hmapc_mk (n : ℕ) (z : Zc C n) :
    Hmapc f n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (Zmapc f n z) := rfl

lemma comap_range_eqR (T : ShortComplex (ModuleCat.{u} S)) :
    Submodule.comap (LinearMap.ker T.g.hom).subtype (LinearMap.range T.f.hom) =
      LinearMap.range T.moduleCatToCycles := by
  ext ⟨x, hx⟩
  simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩

variable (C) in
/-- **Mathlib's homology versus the concrete one.** -/
def homologyLEquiv (n : ℕ) : C.homology n ≃ₗ[S] HcR C n :=
  ((C.homologyIsoSc' (n + 1) n (n - 1) (by simp) (BKModP.down_next n)) ≪≫
    (C.sc' (n + 1) n (n - 1)).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (comap_range_eqR (C.sc' (n + 1) n (n - 1)))).symm

variable (C) in
lemma subsingleton_homology_iff (n : ℕ) : Subsingleton (C.homology n) ↔ Subsingleton (HcR C n) :=
  (homologyLEquiv C n).toEquiv.subsingleton_congr

/-- **Mathlib's homology map versus the concrete one.** -/
theorem isIso_homologyMap_iff (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap f n) ↔ Function.Bijective (Hmapc f n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (BKModP.down_next n)]
  let S₁ := C.sc' (n + 1) n (n - 1)
  let S₂ := D.sc' (n + 1) n (n - 1)
  let φ : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} S) (ComplexShape.down ℕ)
      (n + 1) n (n - 1)).map f
  let h₁ := S₁.moduleCatLeftHomologyData
  let h₂ := S₂.moduleCatLeftHomologyData
  let e₁ : HcR C n ≃ₗ[S] (LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) :=
    Submodule.quotEquivOfEq _ _ (comap_range_eqR S₁)
  let e₂ : HcR D n ≃ₗ[S] (LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) :=
    Submodule.quotEquivOfEq _ _ (comap_range_eqR S₂)
  let L := e₂.toLinearMap ∘ₗ Hmapc f n ∘ₗ e₁.symm.toLinearMap
  let γ : ShortComplex.LeftHomologyMapData φ h₁ h₂ :=
    { φK := ModuleCat.ofHom (Zmapc f n)
      φH := ModuleCat.ofHom L
      commi := by ext; rfl
      commf' := by
        ext x
        exact Subtype.ext (comm_applyR f (n + 1) n x).symm
      commπ := by ext; rfl }
  rw [γ.quasiIso_iff]
  change IsIso (ModuleCat.ofHom L) ↔ _
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (e₂ ∘ Hmapc f n ∘ e₁.symm) ↔ _
  rw [Function.Bijective.of_comp_iff' e₂.bijective, Function.Bijective.of_comp_iff _
    e₁.symm.bijective]

/-- A map between complexes with zero homology in degree `n` is an isomorphism there. -/
lemma isIso_homologyMap_of_isZeros (n : ℕ) (hC : IsZero (C.homology n))
    (hD : IsZero (D.homology n)) : IsIso (HomologicalComplex.homologyMap f n) :=
  ⟨⟨0, hC.eq_of_src _ _, hD.eq_of_src _ _⟩⟩

end Concrete

/-! ### The projection onto `H_k[k]` when the cycles are everything -/

section Shift

variable (C : ChainComplex (ModuleCat.{u} S) ℕ) (k : ℕ) [IsIso (C.iCycles k)]

/-- `C_k ≅ Z_k ⟶ H_k`. -/
def homProjI : C.X k ⟶ C.homology k := inv (C.iCycles k) ≫ C.homologyπ k

lemma iCycles_homProjI : C.iCycles k ≫ homProjI C k = C.homologyπ k := by
  simp [homProjI]

lemma d_homProjI : C.d (k + 1) k ≫ homProjI C k = 0 := by
  rw [← C.toCycles_i (k + 1) k, Category.assoc, iCycles_homProjI, C.toCycles_comp_homologyπ]

/-- The chain map `C ⟶ H_k(C)[k]`. -/
def toShiftI : C ⟶ shiftV (C.homology k) k :=
  HomologicalComplex.mkHomToSingle (homProjI C k) fun i hi => by
    obtain rfl : i = k + 1 := hi.symm
    exact d_homProjI C k

lemma toShiftI_homology :
    HomologicalComplex.homologyMap (toShiftI C k) k ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)).hom =
        𝟙 _ := by
  rw [← cancel_epi (C.homologyπ k), HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc, toShiftI,
    HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    iCycles_homProjI, Category.comp_id]

/-- **`toShiftI` is an isomorphism on `H_k`.** -/
theorem isIso_homologyMap_toShiftI :
    IsIso (HomologicalComplex.homologyMap (toShiftI C k) k) := by
  have h : HomologicalComplex.homologyMap (toShiftI C k) k =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)).inv := by
    rw [← Category.comp_id (HomologicalComplex.homologyMap (toShiftI C k) k), ← Iso.hom_inv_id
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)),
      ← Category.assoc, toShiftI_homology, Category.id_comp]
  rw [h]
  infer_instance

/-- **`toShiftI` is an isomorphism on `H_j`, `j ≠ k`, when `H_j(C) = 0`.** -/
theorem isIso_homologyMap_toShiftI_of_ne {j : ℕ} (hj : j ≠ k) (hC : IsZero (C.homology j)) :
    IsIso (HomologicalComplex.homologyMap (toShiftI C k) j) :=
  isIso_homologyMap_of_isZeros _ j hC
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) k _ j hj)

end Shift

/-! ### The truncation `Z_m ← C_{m+1} ← ⋯` -/

section Trunc

variable (C : ChainComplex (ModuleCat.{u} S) ℕ) (m : ℕ)

/-- The degree-`k` term of the truncation, as a submodule of `C_k`. -/
def tS (k : ℕ) : Submodule S (C.X k) :=
  if k < m then ⊥ else if k = m then LinearMap.ker (C.d k (k - 1)).hom else ⊤

lemma mem_tS_lt {k : ℕ} (hk : k < m) (x : C.X k) : x ∈ tS C m k ↔ x = 0 := by
  simp [tS, hk]

lemma mem_tS_self (x : C.X m) : x ∈ tS C m m ↔ (C.d m (m - 1)).hom x = 0 := by
  simp [tS]

lemma mem_tS_gt {k : ℕ} (hk : m < k) (x : C.X k) : x ∈ tS C m k := by
  simp [tS, not_lt.2 hk.le, hk.ne']

lemma d_mem_tS (i j : ℕ) (x : C.X i) (hx : x ∈ tS C m i) : (C.d i j).hom x ∈ tS C m j := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : i = j + 1 := hij.symm
    rcases lt_trichotomy (j + 1) m with h | h | h
    · rw [(mem_tS_lt C m h x).1 hx, map_zero]
      exact zero_mem _
    · subst h
      rw [mem_tS_lt C (j + 1) (Nat.lt_succ_self j)]
      simpa using (mem_tS_self C (j + 1) x).1 hx
    · rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      · exact mem_tS_gt C m h' _
      · subst h'
        rw [mem_tS_self]
        have := congrArg (fun φ => ModuleCat.Hom.hom φ x) (C.d_comp_d (m + 1) m (m - 1))
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at this
        exact this
  · rw [C.shape i j hij, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- **The truncation** `0 ← Z_m ← C_{m+1} ← C_{m+2} ← ⋯`. -/
def trunc : ChainComplex (ModuleCat.{u} S) ℕ where
  X k := ModuleCat.of S (tS C m k)
  d i j := ModuleCat.ofHom ((C.d i j).hom.restrict (d_mem_tS C m i j))
  shape i j h := by
    ext x
    change (C.d i j).hom x.1 = 0
    rw [C.shape i j h, ModuleCat.hom_zero, LinearMap.zero_apply]
  d_comp_d' i j k _ _ := by
    ext x
    change (C.d j k).hom ((C.d i j).hom x.1) = 0
    have := congrArg (fun φ => ModuleCat.Hom.hom φ x.1) (C.d_comp_d i j k)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    exact this

/-- The inclusion of the truncation. -/
def truncι : trunc C m ⟶ C where
  f k := ModuleCat.ofHom (tS C m k).subtype
  comm' i j _ := by
    ext x
    rfl

variable {C m}

lemma truncX_eq_zero {k : ℕ} (hk : k < m) (x : (trunc C m).X k) : x = 0 :=
  Subtype.ext ((mem_tS_lt C m hk x.1).1 x.2)

lemma subsingleton_HcR_of_X {D : ChainComplex (ModuleCat.{u} S) ℕ} {k : ℕ}
    (h : Subsingleton (D.X k)) : Subsingleton (HcR D k) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  congr 1
  exact Subtype.ext (Subsingleton.elim _ _)

lemma bijective_of_subsingletons {α β : Type*} [Zero α] [Subsingleton α] [Subsingleton β]
    (f : α → β) : Function.Bijective f :=
  ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable (C m) in
/-- **The inclusion of the truncation is bijective on `H_k` for `k ≥ m`.** -/
theorem bijective_Hmapc_truncι_of_le {k : ℕ} (hk : m ≤ k) :
    Function.Bijective (Hmapc (truncι C m) k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Hmapc_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨⟨y, mem_tS_gt C m (by omega) y⟩, Subtype.ext hy⟩
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hmem : w.1 ∈ tS C m k := by
      rcases hk.lt_or_eq with h | rfl
      · exact mem_tS_gt C m h _
      · exact (mem_tS_self C m _).2 w.2
    refine ⟨Submodule.Quotient.mk ⟨⟨w.1, hmem⟩, Subtype.ext w.2⟩, ?_⟩
    rw [Hmapc_mk]
    rfl

variable (C m) in
/-- **The inclusion of the truncation is an isomorphism on `H_k` for `k ≥ m`, and for `k < m`
when `H_k(C) = 0`.** -/
theorem isIso_homologyMap_truncι (k : ℕ) (hk : k < m → Subsingleton (C.homology k)) :
    IsIso (HomologicalComplex.homologyMap (truncι C m) k) := by
  rw [isIso_homologyMap_iff]
  rcases lt_or_ge k m with h | h
  · have : Subsingleton ((trunc C m).X k) := ⟨fun a b =>
      (truncX_eq_zero h a).trans (truncX_eq_zero h b).symm⟩
    have := subsingleton_HcR_of_X this
    have := (subsingleton_homology_iff C k).1 (hk h)
    exact bijective_of_subsingletons _
  · exact bijective_Hmapc_truncι_of_le C m h

variable (C m) in
lemma truncD_out_eq_zero : (trunc C m).d m (m - 1) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (trunc C 0).shape 0 (0 - 1) (by simp)
  · ext x
    exact (truncX_eq_zero (C := C) (m := m) (by omega) _).trans
      (truncX_eq_zero (C := C) (m := m) (by omega) _).symm

instance isIso_iCycles_trunc : IsIso ((trunc C m).iCycles m) :=
  (trunc C m).isIso_iCycles m (m - 1) (BKModP.down_next m) (truncD_out_eq_zero C m)

end Trunc

/-! ### The Dold–Kan zigzag to `K(H_m, m)` -/

section Zigzag

open StableAdams.ArithmeticFractureSquare.SimplicialModel CategoryTheory.Abelian

variable (G : SimplicialObject (ModuleCat.{u} S)) (m : ℕ)

/-- `Γ (τ_{≥ m} N G)`. -/
abbrev truncG : SimplicialObject (ModuleCat.{u} S) := DoldKan.Γ.obj (trunc (moore G) m)

/-- `N Γ T ≅ T`. -/
def truncCounit : moore (truncG G m) ≅ trunc (moore G) m :=
  DoldKan.equivalence.counitIso.app (trunc (moore G) m)

/-- The first leg `Γ (τ_{≥ m} N G) ⟶ G`. -/
def truncLeg : truncG G m ⟶ G :=
  Base.dkLift ((truncCounit G m).hom ≫ truncι (moore G) m)

/-- The second leg `Γ (τ_{≥ m} N G) ⟶ K(H_m(τ_{≥ m} N G), m)`. -/
def projLeg : truncG G m ⟶ emModule ((trunc (moore G) m).homology m) m :=
  DoldKan.Γ.map (toShiftI (trunc (moore G) m) m)

variable {G m}

/-- **The first leg is a weak equivalence** when `H_k(N G) = 0` for `k < m`. -/
theorem isWeakEquivalence_truncLeg (hG : ∀ k < m, Subsingleton ((moore G).homology k)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Umap (truncLeg G m)) := by
  refine isWeakEquivalence_of_isIso_homologyMap _ fun n => ?_
  rw [truncLeg, Base.map_dkLift, HomologicalComplex.homologyMap_comp]
  have := isIso_homologyMap_truncι (moore G) m n (hG n)
  infer_instance

lemma isZero_trunc_homology (hG : ∀ k ≠ m, Subsingleton ((moore G).homology k)) {k : ℕ}
    (hk : k ≠ m) : IsZero ((trunc (moore G) m).homology k) := by
  have := isIso_homologyMap_truncι (moore G) m k fun _ => hG k hk
  have h2 : Subsingleton ((trunc (moore G) m).homology k) :=
    (asIso (HomologicalComplex.homologyMap (truncι (moore G) m) k)).toLinearEquiv.toEquiv
      |>.subsingleton_congr.2 (hG k hk)
  exact ModuleCat.isZero_of_subsingleton _

/-- **The second leg is a weak equivalence** when `H_k(N G) = 0` for `k ≠ m`. -/
theorem isWeakEquivalence_projLeg (hG : ∀ k ≠ m, Subsingleton ((moore G).homology k)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Umap (projLeg G m)) := by
  refine isWeakEquivalence_of_isIso_homologyMap _ fun n => ?_
  have hnat := DoldKan.equivalence.counitIso.hom.naturality (toShiftI (trunc (moore G) m) m)
  have hsq := congrArg (fun φ => HomologicalComplex.homologyMap φ n) hnat
  simp only [HomologicalComplex.homologyMap_comp, Functor.id_map] at hsq
  have h1 : IsIso (HomologicalComplex.homologyMap (toShiftI (trunc (moore G) m) m) n) := by
    rcases eq_or_ne n m with rfl | hn
    · exact isIso_homologyMap_toShiftI _ _
    · exact isIso_homologyMap_toShiftI_of_ne _ _ hn (isZero_trunc_homology hG hn)
  have h2 : IsIso (HomologicalComplex.homologyMap
      ((DoldKan.equivalence.inverse ⋙ DoldKan.equivalence.functor).map
        (toShiftI (trunc (moore G) m) m)) n ≫
      HomologicalComplex.homologyMap (DoldKan.equivalence.counitIso.hom.app
        (shiftV ((trunc (moore G) m).homology m) m)) n) := by
    rw [hsq]
    infer_instance
  change IsIso (HomologicalComplex.homologyMap
    ((DoldKan.equivalence.inverse ⋙ DoldKan.equivalence.functor).map
      (toShiftI (trunc (moore G) m) m)) n)
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap
    (DoldKan.equivalence.counitIso.hom.app (shiftV ((trunc (moore G) m).homology m) m)) n)

end Zigzag


end StableAdams.ArithmeticFractureSquare.ModP.EMC
