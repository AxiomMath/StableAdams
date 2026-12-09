module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.RelativeArrows
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.GluedFactorization
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.Factorization
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClass
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two functorial BF factorizations

Record `bf-gamma-degreewise-lifting-and-factorization`, factorization clauses: every map of
reduced Γ-diagrams factors functorially (on the ordinary arrow category) as

* a BF cofibration followed by a weak BF fibration (`bfFactCof`), and
* a weak BF cofibration followed by a BF fibration (`bfFactTriv`),

built rank by rank (record's proof): at rank `n` the equivariant canonical map
`A(n₊) ⨿_{L_n A} L_n Z → B(n₊) ×_{M_n B} M_n Z` is factored with the chosen functorial group
factorization (`GroupModel.gFactCof`, resp. `gFactTriv`), the one-degree extension theorem
constructs the next stage, and the stages are assembled. The relative arrows of the result are
the chosen group factors (`lamArrowIso`, `muArrowIso`), so the trivial-class identification gives
the global classes. Rank zero is `A(0₊)` (the point).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open OneDeg Asm PointedSimplicialSetModel.PointedModel

section General

variable {C : Type (u + 1)} [Category.{u} C] (LA LB : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}))
  (F : LA ⟶ LB) {P₁ P₂ : ∀ n : ℕ, MorphismProperty (Action PtSSet.{u} (Sym n))}
  (GF : ∀ n, MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n))

/-- The counit isomorphism at a stage. -/
noncomputable def epsIso {n : ℕ} (S : StIn LA LB F n)
    (G : MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n)) (c : C) :
    (extRes.{u} n).obj ((T' S G).obj c) ≅ exObj S G c where
  hom := epsHom S G c
  inv := epsInv S G c
  hom_inv_id := epsHom_inv S G c
  inv_hom_id := epsInv_hom S G c

/-- The extension data of `Z|_{≤ k+1}` is that of the `(k+1)`-st stage. -/
noncomputable def Ψ (k : ℕ) (c : C) :
    (extRes.{u} (k + 1)).obj ((resLT (k + 2)).obj ((Zfun LA LB F GF).obj c)) ≅
      exObj (stage LA LB F GF k) (GF (k + 1)) c :=
  (extRes.{u} (k + 1)).mapIso (ZresIso LA LB F GF (k + 1) c) ≪≫
    epsIso LA LB F (stage LA LB F GF k) (GF (k + 1)) c

lemma Ψ_α (k : ℕ) (c : C) :
    (extRes.{u} (k + 1)).map ((resLT (k + 2)).map ((αfun LA LB F GF).app c)) ≫
      (Ψ LA LB F GF k c).hom = mA (stage LA LB F GF k) (GF (k + 1)) c := by
  have h1 : (extRes.{u} (k + 1)).map ((resLT (k + 2)).map ((αfun LA LB F GF).app c)) ≫
      (extRes.{u} (k + 1)).map (ZresIso LA LB F GF (k + 1) c).hom =
      (extRes.{u} (k + 1)).map ((stage LA LB F GF (k + 1)).α.app c) :=
    ((extRes.{u} (k + 1)).map_comp _ _).symm.trans
      (congrArg (extRes.{u} (k + 1)).map (ZresIso_α LA LB F GF (k + 1) c))
  have h2 : (extRes.{u} (k + 1)).map ((stage LA LB F GF (k + 1)).α.app c) =
      mA (stage LA LB F GF k) (GF (k + 1)) c ≫ epsInv _ _ c :=
    extRes_α' (stage LA LB F GF k) (GF (k + 1)) c
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ epsHom _ _ c) (h1.trans h2)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (epsInv_hom _ _ c)).trans
      (Category.comp_id _))))

lemma Ψ_β (k : ℕ) (c : C) :
    (Ψ LA LB F GF k c).hom ≫ mB (stage LA LB F GF k) (GF (k + 1)) c =
      (extRes.{u} (k + 1)).map ((resLT (k + 2)).map ((βfun LA LB F GF).app c)) := by
  have h2 : (extRes.{u} (k + 1)).map ((stage LA LB F GF (k + 1)).β.app c) =
      epsHom (stage LA LB F GF k) (GF (k + 1)) c ≫ mB _ _ c :=
    extRes_β' (stage LA LB F GF k) (GF (k + 1)) c
  have h1 : (extRes.{u} (k + 1)).map (ZresIso LA LB F GF (k + 1) c).hom ≫
      (extRes.{u} (k + 1)).map ((stage LA LB F GF (k + 1)).β.app c) =
      (extRes.{u} (k + 1)).map ((resLT (k + 2)).map ((βfun LA LB F GF).app c)) :=
    ((extRes.{u} (k + 1)).map_comp _ _).symm.trans
      (congrArg (extRes.{u} (k + 1)).map (ZresIso_β LA LB F GF (k + 1) c))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2.symm).trans h1)

lemma relLAct_mA {n : ℕ} (S : StIn LA LB F n)
    (G : MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n)) (c : C) :
    relLAct (mA S G c) = iZ S G c :=
  aDesc_hom_ext _ _ (relLAct_inl _) (relLAct_inr _)

lemma relMAct_mB {n : ℕ} (S : StIn LA LB F n)
    (G : MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n)) (c : C) :
    relMAct (mB S G c) = pZ S G c :=
  aLift_hom_ext _ _ (relMAct_fst _) (relMAct_snd _)

/-- **`λ_{k+1}(A → Z)` is the chosen group factor `ι`.** -/
noncomputable def lamArrowIso (k : ℕ) (c : C) :
    CategoryTheory.Arrow.mk (lamAct (k + 1) ((αfun LA LB F GF).app c)) ≅
      CategoryTheory.Arrow.mk (iZ (stage LA LB F GF k) (GF (k + 1)) c) :=
  lamIso _ ≪≫ relLIso _ _ (Ψ LA LB F GF k c) (Ψ_α LA LB F GF k c) ≪≫
    eqToIso (congrArg CategoryTheory.Arrow.mk (relLAct_mA LA LB F _ _ c))

/-- **`μ_{k+1}(Z → B)` is the chosen group factor `π`.** -/
noncomputable def muArrowIso (k : ℕ) (c : C) :
    CategoryTheory.Arrow.mk (muAct (k + 1) ((βfun LA LB F GF).app c)) ≅
      CategoryTheory.Arrow.mk (pZ (stage LA LB F GF k) (GF (k + 1)) c) :=
  muIso _ ≪≫ (relMIso _ _ (Ψ LA LB F GF k c) (Ψ_β LA LB F GF k c)) ≪≫
    eqToIso (congrArg CategoryTheory.Arrow.mk (relMAct_mB LA LB F _ _ c))

end General

/-! ### Specialization to reduced Γ-diagrams -/

section Gamma

/-- Arrows of reduced Γ-diagrams: source. -/
abbrev LAΓ : CategoryTheory.Arrow GammaSpace.{u} ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :=
  CategoryTheory.Arrow.leftFunc ⋙ ObjectProperty.ι _

/-- Arrows of reduced Γ-diagrams: target. -/
abbrev LBΓ : CategoryTheory.Arrow GammaSpace.{u} ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :=
  CategoryTheory.Arrow.rightFunc ⋙ ObjectProperty.ι _

/-- The arrow itself. -/
abbrev FΓ : LAΓ.{u} ⟶ LBΓ.{u} := Functor.whiskerRight CategoryTheory.Arrow.leftToRight _

variable {P₁ P₂ : ∀ n : ℕ, MorphismProperty (Action PtSSet.{u} (Sym n))}
  (GF : ∀ n, MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n))

/-- The middle reduced Γ-diagram. -/
noncomputable def bfZ : CategoryTheory.Arrow GammaSpace.{u} ⥤ GammaSpace.{u} :=
  ObjectProperty.lift _ (Zfun LAΓ LBΓ FΓ GF) (fun f K => f.left.property K)

/-- The first factor. -/
noncomputable def bfi : CategoryTheory.Arrow.leftFunc ⟶ bfZ GF where
  app f := ObjectProperty.homMk ((αfun LAΓ LBΓ FΓ GF).app f)
  naturality _ _ s := ObjectProperty.hom_ext _ ((αfun LAΓ LBΓ FΓ GF).naturality s)

/-- The second factor. -/
noncomputable def bfp : bfZ GF ⟶ CategoryTheory.Arrow.rightFunc where
  app f := ObjectProperty.homMk ((βfun LAΓ LBΓ FΓ GF).app f)
  naturality _ _ s := ObjectProperty.hom_ext _ ((βfun LAΓ LBΓ FΓ GF).naturality s)

lemma bf_fac : bfi GF ≫ bfp GF = CategoryTheory.Arrow.leftToRight := by
  ext f : 2
  exact ObjectProperty.hom_ext _ (αfun_βfun LAΓ LBΓ FΓ GF f)

end Gamma

open GroupModel

/-- **Functorial (BF cofibration, weak BF fibration) factorizations.** -/
noncomputable def bfFactCof :
    MorphismProperty.FunctorialFactorizationData (BFCof.{u}) (BFFib.{u} ⊓ BFWeak.{u}) where
  Z := bfZ (fun n => gFactCof (G := Sym n))
  i := bfi (fun n => gFactCof (G := Sym n))
  p := bfp (fun n => gFactCof (G := Sym n))
  fac := bf_fac _
  hi f n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact isPtGCof_of_arrowIso (lamArrowIso LAΓ LBΓ FΓ (fun n => gFactCof (G := Sym n)) k f).symm
      ((gFactCof (G := Sym (k + 1))).hi _)
  hp f := (trivClass_fib _).2 fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := tfibP_of_actArrowIso (muArrowIso LAΓ LBΓ FΓ (fun n => gFactCof (G := Sym n)) k f).symm
      ((gFactCof (G := Sym (k + 1))).hp _)
    exact (tfibP_iff _).1 h

/-- **Functorial (weak BF cofibration, BF fibration) factorizations.** -/
noncomputable def bfFactTriv :
    MorphismProperty.FunctorialFactorizationData (BFCof.{u} ⊓ BFWeak.{u}) (BFFib.{u}) where
  Z := bfZ (fun n => gFactTriv (G := Sym n))
  i := bfi (fun n => gFactTriv (G := Sym n))
  p := bfp (fun n => gFactTriv (G := Sym n))
  fac := bf_fac _
  hi f := (trivClass_cof _).2 fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e := (lamArrowIso LAΓ LBΓ FΓ (fun n => gFactTriv (G := Sym n)) k f).symm
    have h := (gFactTriv (G := Sym (k + 1))).hi
      ((Rel (stage LAΓ LBΓ FΓ (fun n => gFactTriv (G := Sym n)) k)).obj f)
    exact ⟨isPtGCof_of_arrowIso e h.1, weP_of_actArrowIso e h.2⟩
  hp f n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fibP_relMatch_zero ((bfZ (fun n => gFactTriv (G := Sym n))).obj f).property
        f.right.property _
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact fibP_of_actArrowIso (muArrowIso LAΓ LBΓ FΓ (fun n => gFactTriv (G := Sym n)) k f).symm
        ((gFactTriv (G := Sym (k + 1))).hp _)

end StableAdams.SectionedFibrationClassification.BFGamma
