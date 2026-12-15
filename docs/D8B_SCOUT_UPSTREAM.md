# D8b : repérage amont (scout 2, lecture seule)

Date : 14 déc. 2026. Rien n'a été compilé ni modifié ; tout vient de lectures de fichiers et de `grep`.
Chemins amont relatifs à `/mnt/data/xdev-cache/openai-math-src/repo/lean/OAI/Analysis/Triangular/` (noté `U/`).
Chemins Mathlib relatifs à `/mnt/data/xdev-cache/lean-env/qfenv/.lake/packages/mathlib/` (noté `M/`).
Étiquettes : [Tier C] lu dans le texte par un agent ; [Tier L] affirmation citée, non recompilée ici.

## (a) Construction de f_alpha et théorèmes de signe

Convention amont : `gaussian α x = exp(-π α ‖x‖²)` (`U/Basic.lean:24`), `Radial` (`U/Basic.lean:26`), `realFourier f w = 𝓕 (fun x => (f x : ℂ)) w` (`U/Basic.lean:28`),
`A = Set.range triangularPoint` (`U/Basic.lean:20`), `dualA = {w | ∀ a ∈ A, ∃ n : ℤ, ⟪a,w⟫ = n}` (`U/Basic.lean:22`). Cela correspond à Λ*₂ du papier (Faulhuber-Petersen, `a2.txt` ligne 363 pour la transformée, lignes 372-376 pour Prop. 4.1).

Structure centrale : `structure GaussianPair (α : ℝ)` à `U/Schwartz/GaussianPair.lean:49-59`. Champs lus :
- `first second : 𝓢(Plane,ℝ)` (l. 50-51) : f_α et sa transformée, toutes deux de Schwartz ;
- `first_radial`, `second_radial` (l. 52-53) ;
- `fourier_first : ∀ w, realFourier first w = (second w : ℂ)` (l. 54) ; `fourier_second` (l. 55) ;
- `minorant : ∀ x, first x ≤ gaussian α x` (l. 56) : inégalité LARGE ;
- `positive : ∀ x, 0 ≤ second x` (l. 57) : donc f̂_α ≥ 0 (partie réelle, partie imaginaire nulle par `fourier_first` + coercion) ;
- `contact : ∀ x (n : Node), radial x = n.val → first x = gaussian α x` (l. 58) ; `zeros : ... → second x = 0` (l. 59). Ici `radial x = b‖x‖²` (`U/Basic.lean:113`, deuxième espace de noms) et `Node` = `{n : ℤ // 0 < n ∧ n % 36 ∈ residues}` (`U/Basic.lean:48`).

Construction (définitions, pas des hypothèses) :
- `largeGaussianPair {α} (hα : 1 ≤ α) : GaussianPair α` (`U/Schwartz/GaussianPair.lean:61-71`) : `first := actualSchwartz 0 (gaussianZ α) ...`, `second := actualSchwartz 1 ...`. Les champs viennent de `Construction/Normalization.lean` : `actualSchwartz_radial` (l. 42), `actualSchwartz_fourier` (l. 58-59), `actualSchwartz_fourier_side` (l. 49-50), `actualSchwartz_signs` (l. 75-77 : `≤ gaussian α x ∧ 0 ≤ ...`), `actualSchwartz_node` (l. 82-84 : contact et zéros), et `actualSchwartz` lui-même (l. 36). Les signes viennent de `global_signs` (cité dans `Normalization.lean:78`).
- `reciprocalGaussianPair {α} (hα : 0 < α) (p : GaussianPair α⁻¹) : GaussianPair α` (l. 73-109) : `first := gaussian α - α⁻¹ • p.second`, `second := α⁻¹ • (gaussian α⁻¹ - p.first)`.
- `gaussianPair (α) (hα : 0 < α) : GaussianPair α` (l. 111-113) : `if 1 ≤ α then largeGaussianPair else reciprocalGaussianPair`. Donc la paire existe pour TOUT α > 0, comme définition calculable-en-principe (noncomputable).

Réponse aux deux questions :
- Théorème d'existence au sens de l'énoncé du scout : `theorem sharp_gaussian_minorants (α : ℝ) (hα : 0 < α)` à `U/Schwartz/GaussianPair.lean:115-120`. Énoncé lu : `∃ f : SchwartzMap Plane ℝ, Radial f ∧ (∀ x, f x ≤ gaussian α x) ∧ (∀ w, (realFourier f w).im = 0 ∧ 0 ≤ (realFourier f w).re) ∧ (∀ a ∈ A, a ≠ 0 → f a = gaussian α a) ∧ (∀ w ∈ dualA, w ≠ 0 → realFourier f w = 0)`. Preuve l. 121-131 via `gaussianPair`, `A_radial_node` et `dualA_radial_node` (`U/Lattice/LatticeGeometry.lean:43`, `:72`). Donc OUI : f = gaussienne sur A \ {0} et f̂ = 0 sur dualA \ {0} sont des déclarations prouvées (en ∃, sans le nom de f ; la version avec nom est `p.contact`/`p.zeros` + `GaussianPair.lattice_contact` et `lattice_zeros`, `U/Energy/Gaussian.lean:24-31`, pour `triangularPoint v`, v ≠ 0).
- Valeur de l'énergie du réseau : `GaussianPair.sharp_value` (`U/Energy/Gaussian.lean:35-36`) : `latticeEnergy (gaussPot α) = ENNReal.ofReal (p.second 0 - p.first 0)` sous l'hypothèse `GaussianLatticePoisson p`. C'est l'équation (10) du papier (f̂_t(0) - f_t(0) = E_t(Λ₂)). Cette hypothèse est PROUVÉE pour `gaussianPair α hα` : `gaussianPair_poisson` (`U/Energy/GaussianPoisson.lean:94`).
- Borne LP : `GaussianPair.energy_bound` (`U/Energy/Gaussian.lean:60-61`) et `gaussian_energy_bound` (l. 78-80) : `latticeEnergy (gaussPot α) ≤ energy (gaussPot α) C` pour `DensityOne C`. Théorème final : `universal_energy_minimum` (`U/Energy/Universal.lean:9-11`).

Ce qui MANQUE (confirme G3, `docs/UPSTREAM_CERTIFICATE_AND_ADEQUACY_AUDIT.md` section 3) : aucune borne STRICTE `gaussian α x - first x > 0` pour 0 < ‖x‖ < d, et aucun `f̂ > 0` près de 0. `minorant` (l. 56) et `actualSchwartz_signs` (`Normalization.lean:75-77`) sont larges. C'est le Lemme 4.2 du papier (`a2.txt` lignes 387-396, estimation (11)), qui s'appuie sur [23, Lemme 6.2] et des estimations quantitatives. Pour D8b il faut donc soit une hypothèse explicite [Tier L] (« Q_t > 0 sur 0 < ‖x‖ < d, pour α dans un ensemble non borné »), soit une preuve venue de zéro non couverte par l'amont. Remarque : le papier n'a besoin de cette stricte que pour la partie (B) ; l'identité de déficit elle-même ne l'utilise pas.

Points d'attention :
- `contact` ne vaut qu'aux x de rayon-nœud (`radial x = n.val`, `Node`), pas partout sur le cercle de rayon d : la première couche de A est le nœud 1 (rayon² = 2/√3 puisque `radial = b‖x‖²` = 1) ; je n'ai pas relu la valeur de `triMinDist` ici, elle est dans `PeriodicTriangular.lean` de l'arbre de travail.
- `f` n'est pas unique et `gaussianPair` choisit une construction précise : tout énoncé D8b sur f_α doit passer par `gaussianPair α hα` (ou la structure `GaussianPair`), pas par un « f_α » abstrait.

## (b) Modules amont préconstruits

`/mnt/data/xdev-cache/openai-math-src/build/OAI/Analysis/Triangular/` contient 227 `.olean` ; `progress.log` : 227 lignes `ok`, 0 `FAIL` (`grep -c`), ligne finale `DONE`. C'est exactement la fermeture d'import de `Energy.Universal` (`build.sh`). Détail (oleans présents / sources) :

| dossier | oleans / sources |
|---|---|
| Auxiliary | 5 / 5 |
| Construction | 40 / 40 |
| Energy | 15 / 15 |
| Envelope | 17 / 17 |
| Lattice | 1 / 1 |
| Schwartz | 10 / 10 |
| Signs | 56 / 56 |
| Taylor | 65 / 65 |
| Certificate | 17 / 64 (les 47 manquants sont `Atomic*`, `Residual{Plus,Minus}00..19`, `InverseEnclosure` ; hors cône) |
| racine | `Basic.olean` seul (`Main.lean`, `GaussianMinorants.lean` ne sont pas construits) |

Importables, avec leurs `.olean` vérifiés : `OAI.Analysis.Triangular.Energy.Basic` (51344 octets), `Energy.Definitions`, `Energy.Gaussian`, `Energy.GaussianPoisson`, `Energy.Universal`, `Schwartz.GaussianPair`, `Lattice.LatticeGeometry`, `Construction.Normalization`.

Correction d'un point du dépôt : `lean/Triangular/PeriodicDensity.lean:9` (et le README D8a, dernière ligne) disent que `OAI.Analysis.Triangular.Energy.Basic` « n'est pas construit ici ». C'est FAUX : son `.olean` existe, il est déjà dans le chemin que `lean_tri.sh` met dans `LEAN_PATH` (`$B/build`), et `lean/Triangular/Riesz.lean:1` importe déjà `OAI.Analysis.Triangular.Energy.Universal` (olean `Riesz.olean` présent dans `tri-olean-out/Triangular`), donc l'import amont compile dans cet environnement. Les copies `Up*` pourraient être remplacées par les vraies `OAI.TriangularUniversal.{LocallyFinite, DensityOne, diskEnergy, energy}` (`U/Energy/Basic.lean:14-37`), sous réserve de vérifier l'égalité de définitions (les `Up*` sont dites « mot pour mot » ; `U/Energy/Basic.lean` utilise `open Classical`, ce qui peut changer des instances de décision : à vérifier par `rfl` ou `Iff.rfl` avant de remplacer).

Note : `PeriodicTriangular.lean:2` importe déjà `OAI.Analysis.Triangular.Basic`.

## (c) Mathlib : sommation de Poisson

Recherche : `grep -rln "tsum_eq_tsum_fourierIntegral|Poisson summation" M/Mathlib` donne seulement `Analysis/Fourier/PoissonSummation.lean` et `Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`. Le nom `tsum_eq_tsum_fourierIntegral` n'existe PAS.

- `M/Mathlib/Analysis/Fourier/PoissonSummation.lean` : uniquement en dimension 1, sur ℤ. `Real.tsum_eq_tsum_fourier` (l. 102, f : C(ℝ,ℂ)), `Real.tsum_eq_tsum_fourier_of_rpow_decay` (l. 205), `SchwartzMap.tsum_eq_tsum_fourier (f : 𝓢(ℝ,ℂ)) (x : ℝ) : ∑' n : ℤ, f (x+n) = ∑' n : ℤ, 𝓕 f n * fourier n x` (l. 219-220). Il y a donc un décalage x (utile pour les cosets) mais seulement pour ℝ.
- `Gaussian/PoissonSummation.lean` : `Complex.tsum_exp_neg_quadratic` (l. 86), `Complex.tsum_exp_neg_mul_int_sq` (l. 117) : thêta en dimension 1.
- Aucun fichier de `Mathlib/Algebra/Module/ZLattice/` ne mentionne Fourier (`grep -il fourier` sur tous les fichiers contenant `ZLattice` : vide). Pas de `ZLattice.dual` : `grep dual` dans `ZLattice/*.lean` : vide. `ZLattice/Summable.lean` donne seulement la sommabilité : `summable_norm_rpow` (l. 226, r < -finrank), `summable_norm_sub_rpow` (l. 237), `tsum_norm_rpow_le` (l. 231). D8a-3 l'utilise déjà.
- Série de Fourier multidimensionnelle sur le tore : `Analysis/Fourier/AddCircleMulti.lean` : `mFourierCoeff_eq_integral` (l. 251), `integral_preimage` (l. 194), `hasSum_mFourier_series_apply_of_summable` (l. 329-330 : série de Fourier convergente ponctuellement si coefficients sommables, continue sur `UnitAddTorus d`). C'est la brique pour redémontrer Poisson sur ℤ^d, mais il n'y a pas de théorème de Poisson sur ℤ^d dans Mathlib (`grep Poisson` ne trouve rien d'autre).
- Changement de variable linéaire pour 𝓕 : seulement `fourier_comp_linearIsometry` (`M/Mathlib/Analysis/Fourier/FourierTransform.lean:455`) ; pas de version pour une équivalence linéaire quelconque (grep `comp_linearEquiv` : vide). Passer de ℤ² à un Λ de plan quelconque exige donc le facteur |det| à la main.
- Conclusion : version pour un ℤ-réseau de rang 2 de `EuclideanSpace ℝ (Fin 2)` avec décalage : NON, ni dans Mathlib ni dans l'amont.
- Côté amont : la formule de Poisson est spécifique à A, en 0, sans décalage. `Energy/Theta.lean` (`theta_transform`, l. 171) utilise l'itération de Poisson 1D deux fois (`first_step` l. 69, `second_step` l. 94) pour la forme quadratique de A ; `Energy/LatticePoisson.lean` (`scalar_lattice_poisson` l. 72, `atom_lattice_poisson` l. 107) étend aux « atomes » gaussiens puis `Energy/PairPoisson.lean` (`pairSchwartz_lattice_poisson`) à la paire ; l'énoncé final réutilisable est la structure `GaussianLatticePoisson p` (`U/Energy/GaussianPoisson.lean:68-71`) : `∑' v : ℤ×ℤ, p.first (triangularPoint v) = ∑' v, p.second (triangularPoint v)`. C'est la somme sur A seul (cosets : un seul, v = 0), d'où l'énergie de A, mais RIEN pour un coset décalé ou un réseau Λ ≠ A. Dans `U/Analysis/PlanarPacking/LatticePoisson.lean:10-15` il existe `HasLatticePoisson` (structure d'hypothèses, même idée, Plane → ℂ) ; c'est un autre développement (pas importé par Triangular).

## (d) Estimation honnête du travail pour l'identité de déficit périodique exacte

Énoncé visé (papier, éq. (13)-(14), `a2.txt` ~l. 520-545) : pour C = ⋃ (vⱼ + Λ), covol(Λ) = N,
`E_t(C) - E_t(Λ₂) = (1/N) Σ_{i,j} Σ_{λ ∈ Λ\{vᵢ-vⱼ}} Q_t(vᵢ-vⱼ+λ) + (1/N²) Σ_{ξ ∈ Λ*\{0}} f̂_t(ξ) |S(ξ)|²`, avec Q = G - f et S(ξ) = Σⱼ e^{2πi ξ·vⱼ}.

Briques et ce qui existe :
1. Poisson décalé pour un Λ ⊂ ℝ² quelconque, f Schwartz : `Σ_{λ∈Λ} f(x+λ) = (1/covol Λ) Σ_{ξ∈Λ*} f̂(ξ) e^{2πi ξ·x}`. Inexistant (voir (c)). À construire : réseau dual Λ* (pas de `ZLattice.dual` dans Mathlib : le construire via la base duale et le produit scalaire, montrer que c'est un ℤ-réseau, covol Λ* = 1/covol Λ), périodisation F(x) = Σ f(x+λ) continue sur le tore, coefficients de Fourier = f̂/covol (déroulement de l'intégrale par domaine fondamental), sommabilité des coefficients de Fourier (Schwartz + `ZLattice.summable_norm_rpow` sur Λ*), puis `hasSum_mFourier_series_apply_of_summable`. Estimation : 500 à 900 lignes de Lean, c'est le morceau dur. Je n'ai pas mesuré ; c'est mon jugement d'après la liste des lemmes manquants (dual, changement de variable avec |det|, tore).
   Option de repli explicite (règle « résultats externes en hypothèse ») : prendre cette formule comme hypothèse nommée de type structure (`HasShiftedLatticePoisson Λ f`, à la manière de `GaussianLatticePoisson`), [Tier L] (Stein-Weiss, cor. VII.2.6, cité dans le papier `a2.txt` ~l. 513). Le papier lui-même ne la redémontre pas. Cela réduit le coût de D8b à ce qui suit.
2. Algèbre finie : somme sur (i,j), `Σ_{i,j} e^{2πi ξ·(vᵢ-vⱼ)} = |S(ξ)|²` (réel, positivité), séparation de ξ = 0 (S(0) = N), retrait des N termes diagonaux (λ = 0, i = j), échange de sommes `tsum`/`Finset.sum` avec sommabilité (f et f̂ sommables sur cosets, Q sommable car G l'est — `summable_gauss_coset`/`summable_gauss_pairs` existent dans `PeriodicEnergy.lean` — et f est Schwartz). Estimation : 200 à 350 lignes.
3. Lien avec l'énergie : `upEnergy_gauss_eq` (G4, `PeriodicEnergyBridge.lean`) donne déjà E_α(C) = (1/n) Σ cosets gaussiens pour toute α > 0, et `covolume_latticeA = 1`. Pour E_α(A), `GaussianPair.sharp_value` (`U/Energy/Gaussian.lean:35`) donne `latticeEnergy = ofReal (second 0 - first 0)` et `universal_energy_minimum` (`U/Energy/Universal.lean:9-11`) donne `latticeEnergy g = energy g A`. Il faut relier la somme `ENNReal` d'upstream à la somme réelle de G4 (conversion `ofReal_tsum_of_nonneg`, comme l. 56 de `Energy/Gaussian.lean`). Estimation : 100 à 200 lignes.
4. Contact de f sur Λ₂ \ {0} et f̂ = 0 sur dual : fournis par `GaussianPair.lattice_contact`/`lattice_zeros` ; pas de travail, sauf pour l'identité Λ₂* ~ Λ₂ (déjà utilisée en amont via `dualA_radial_node`, `Lattice/LatticeGeometry.lean:72`).
5. Strict first shell (Lemme 4.2) : NON dans l'amont. Hypothèse explicite [Tier L] ou travail énorme (le certificat amont est plusieurs milliers de lignes, p. ex. `Certificate/WaveIntervals.lean` 3988 lignes, et couvre ≤ non <).

Totaux (estimations, non mesurées) :
- Identité de déficit AVEC Poisson décalé démontré : environ 900 à 1500 lignes, 3 à 5 tours opus avec vérificateur ; risque principal = changement de variable lin. avec |det| et déroulement tore → ℝ².
- Identité de déficit avec Poisson décalé en HYPOTHÈSE structurée : environ 300 à 550 lignes, 1 à 2 tours. L'identité est alors un théorème conditionnel (Tier A pour le raisonnement, Tier L pour l'hypothèse).
- Avec la strictness en hypothèse en plus : le théorème D8b « égalité d'énergie en un α₀ ⇒ séparation ≥ d » devient un corollaire de longueur modeste (50 à 120 lignes) en réutilisant `periodic_minSep_eq_of_upEnergy`/`periodic_unique_of_packing` ; D8c (`h_pack`) reste hors périmètre.
- Si la stricte est aussi à démontrer : hors de portée à court terme ; ne pas promettre.

Recommandation pour G5 : (1) importer l'amont réel (Energy.Basic est construit) et supprimer le prétexte « non construit » ; (2) poser deux hypothèses nommées, `HasShiftedLatticePoisson` et `FirstShellStrict` (borne stricte sur ]0,d[ pour une suite α_k → ∞), toutes deux étiquetées [Tier L] ; (3) prouver l'identité de déficit en dessous ; (4) viser en tour suivant la démonstration de `HasShiftedLatticePoisson` pour ℤ-réseaux de rang 2 par `AddCircleMulti`. Aucune promotion de tier par une IA seule.

## Limites de ce repérage

- Je n'ai compilé rien : les affirmations « les oleans existent » se fondent sur `ls` et `progress.log`, pas sur un `import` testé dans ce scout (mais `Riesz.olean` compilé par le lead importe déjà `Energy.Universal`).
- Les estimations de lignes sont des jugements, sans mesure.
- La valeur numérique de `triMinDist` n'a pas été relue ici.
