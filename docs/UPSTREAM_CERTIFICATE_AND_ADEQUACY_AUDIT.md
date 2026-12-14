# Audit amont : cône de dépendances, certificats et adéquation des énoncés (G3)

Source amont lue : `/mnt/data/xdev-cache/openai-math-src/repo/lean` (chemins ci-dessous relatifs à ce dossier, sauf mention).
Script : `scripts/audit_upstream_cone.py` (Python 3, `-I`, stdlib). Sortie brute : `docs/audit_upstream_cone_output.txt`.

Étiquettes : [Tier A] vérifié par le noyau Lean ; [Tier C] lecture humaine (ici : lecture par un agent, à relire par un humain) ; [Tier L] cité (affirmation de l'amont, non recompilée ici).
Aucun module amont n'a été recompilé dans cette tâche : seul `OAI.Analysis.Triangular.Basic` est préconstruit. Donc aucune affirmation ci-dessous n'est [Tier A] ; tout ce qui concerne « le noyau a vérifié » est [Tier L] (amont) ou [Tier C] (lecture du texte).

## 1. Module racine et cône de dépendances

- `OAI.AtomicTriangular.universal_energy_minimum` est déclaré dans `OAI/Analysis/Triangular/Energy/Universal.lean:9` (énoncé lignes 9-11, `namespace AtomicTriangular`). Seul module sous `Triangular` qui le déclare. [Tier C]
- La preuve (`Universal.lean:12-22`) enchaîne `gaussian_energy_bound` (`Energy/Gaussian.lean:78`) puis `TriangularUniversal.universal_from_gaussian_bounds`. [Tier C]
- Cône (imports `OAI.*` transitifs, script) : 227 modules sur 276 sous `OAI/Analysis/Triangular` ; imports externes : `Mathlib`, `Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`, `Mathlib.Tactic.{FieldSimp,Linarith,NormNum,Positivity,Ring}`. [Tier C, calcul par script]
- Classement par chemin et mots-clés (heuristique, voir le script) : 163 numérique-certificat, 27 Fourier-Poisson, 37 structurel. Répartition : Taylor 65, Signs 56, Construction 40, Certificate 17, Envelope 17, Energy 15, Schwartz 10, Auxiliary 5, Lattice 1, Basic 1.
- Déclarations de haut niveau dans le cône : 4785 `lemma`, 37 `theorem`, 3361 `def`, 19 `abbrev`, 6 `structure`.
- Marqueurs de confiance dans le cône (commentaires retirés) : 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 3236 occurrences de `decide +kernel`. [Tier C]
- Observation de structure : 49 modules de `Triangular` sont hors cône, dont `Certificate/AtomicFiniteCertificate.lean`, `AtomicMatrix`, `AtomicResidual*`, `Residual{Plus,Minus}00..19`, `InverseEnclosure`, `GaussianMinorants.lean`, `Main.lean`. Le chemin des minorants utilisé par l'énergie passe par `Schwartz/GaussianPair.lean:1-2` -> `Construction/Normalization.lean:1-2` -> `Signs/FarSigns.lean` (signes) et les modules `Certificate/{Inverse,JetMatrix,Param*,Polytope*,TargetInterval,Wave*}` du cône. Les modules `Atomic*`/`Residual*` forment une présentation séparée (matricielle) du certificat fini, importée seulement par `GaussianMinorants.lean`/`Main.lean`. [Tier C, d'après le DAG d'imports]

## 2. Ce qui est vérifié dans Lean et ce qui est externe

- Dans le cône, les bornes numériques sont des termes Lean (intervalles à entiers exacts) fermés par `decide +kernel`, p. ex. `Certificate/Inverse.lean:41,73,101`. `decide +kernel` fait évaluer la proposition décidable par le noyau, sans `ofReduceBool`. [Tier C pour la lecture ; si la bibliothèque compile, [Tier A] côté amont : [Tier L]]
- Un script Python existe côté préprint : `preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/verification/check_certificate.py` (entiers à échelle fixe `G=10**60`, ligne 3 ; intervalles sortants), lancé par `python3 -I verification/check_certificate.py` (`verification/README.md`). [Tier C]
- `verification/CERTIFICATE.json` : « static metadata, not an execution receipt » (`verification/README.md`, dernier paragraphe) ; sa portée déclarée : constantes finies, deux blocs 20x20, polytope de paramètres, enveloppes, tables de Bernstein ; « Infinite interpolation, continuous sign propagation and energy transfer are proved in the article ». [Tier L]
- Aucune référence au script Python ni à `check_certificate` dans `lean/OAI/Analysis/Triangular` (grep `check_certificate\|python` : vide) ; aucun `flint`/`mpmath`/`sympy` dans le Lean du cône ni dans le dossier du préprint (grep : vide). Donc le Lean ne dépend d'aucune sortie externe ; le script est un second contrôle indépendant de données que le Lean contient aussi (mêmes types de blocs), pas une entrée du noyau. [Tier C]
- Pas de fichier `python-flint` ni de certificat externe lu par Lean trouvé. [Tier C : absence constatée par grep, non prouvée]
- Axiomes autorisés par le comparateur : `propext`, `Quot.sound`, `Classical.choice`, `enable_nanoda: false` (`ComparatorChallenges/TriangularEnergy.json`). Le comparateur n'a pas été exécuté ici. [Tier L]

## 3. Borne stricte de première couche G_alpha(x) > f_alpha(x) (besoin D8b, FP Lemme 4.2)

Question : l'amont contient-il G_alpha(x) > f_alpha(x) pour 0 < ||x|| < sqrt(2/sqrt 3) ? Réponse : **non, aucune telle déclaration n'existe** dans l'amont lu. [Tier C, recherche par grep, absence non prouvée au sens formel]

Ce qui existe, tous en inégalité large ou sans rapport :
- `Schwartz/GaussianPair.lean:56` : `minorant : ∀ x, first x ≤ gaussian α x` (large). Contact : `GaussianPair.contact`, ligne 58, égalité seulement aux x avec `radial x = n.val` pour un `Node`.
- `Construction/Normalization.lean:75-77` : `actualSchwartz_signs`, `... ≤ AtomicTriangular.gaussian α x ∧ 0 ≤ ...` (large) ; construit à partir de `Signs/FarSigns.lean:92-93` `global_signs`, `actualJ 0 z hz hzB s ≤ gaussianG z s ∧ 0 ≤ actualJ 1 ...` (large), via `Signs/NearSigns.lean:118-119` `near_signs` (large). Ces énoncés couvrent s ≥ 0 sans inégalité stricte.
- `Energy/Gaussian.lean:78` `gaussian_energy_bound` : `latticeEnergy (gaussPot α) ≤ energy (gaussPot α) C` (inégalité d'énergie, pas de borne ponctuelle stricte).
- Occurrences de « strict » : `Auxiliary/Bernstein.lean:107` `strict_bernstein_bound` (borne stricte de polynôme de Bernstein, sans lien avec G et f) ; `Signs/SineGlobal.lean:11-13` `realP_local_strict` (minoration stricte d'un polynôme auxiliaire `realP`, non de G - f). Aucune des deux ne donne G_alpha > f_alpha. [Tier C]
- Recherche de « first shell / first layer / première couche » dans `OAI/Analysis/Triangular` : aucune déclaration correspondante. Le seuil geométrique existe seulement comme échelle du réseau : `Lattice/LatticeGeometry.lean:9` (`triangular_scale_eq : (Real.sqrt b)⁻¹ = Real.sqrt (2/Real.sqrt 3)`) et `Energy/Mixtures.lean:17`. Le rayon `radial x = b * ||x||^2` est défini à `Basic.lean:113`; les points de A non nuls sont des nœuds (`Lattice/LatticeGeometry.lean:43`, `A_radial_node`).
- Conséquence : D8b (G5) devra obtenir la stricte depuis zéro, ou en hypothèse explicite. [Tier C]

## 4. Adéquation de l'énoncé dans `ComparatorChallenges/TriangularEnergy.lean`

Le fichier du défi (74 lignes) a `sorry` à la ligne 69 : c'est un énoncé à prouver ; la solution est `Energy/Universal.lean` (`TriangularEnergy.json`). Les définitions de `ComparatorChallenges/TriangularEnergy.lean:13-36` sont identiques à `OAI/Analysis/Triangular/Energy/Basic.lean:14-37` (lecture comparée, y compris `diskPoints`, `energy`). [Tier C]

1. `diskPoints` sur ensemble infini : `TriangularEnergy.lean:16-17` donne `∅` si `C ∩ closedBall 0 R` est infini. Alors `diskCount = 0` (ligne 19) et le quotient de la ligne 22 vaut 0. L'hypothèse `LocallyFinite C` (lignes 13-14, hypothèse `hC` ligne 67) exclut le cas ; en outre `DensityOne` (lignes 21-23) force un quotient -> 1, donc des disques finis pour R grand. Remarque : la preuve amont n'utilise pas `hC` (binder `_hC`, `Energy/Universal.lean:10`). [Tier C] Un ensemble C vérifiant DensityOne mais infini dans de petits disques n'est pas exclu par l'énoncé, mais ces disques n'influent que sur la `liminf`. [Tier C, raisonnement à confirmer]
2. `ENNReal.ofReal` tronque les valeurs négatives : `TriangularEnergy.lean:33` (et `:63` pour `latticeEnergy`). Pour x ≠ y de C, `‖x-y‖^2 > 0`, et `AdmissiblePotential` (lignes 25-28) donne `0 ≤ g t` pour t > 0 (ligne 27), donc la troncature est inactive pour les paires considérées. En revanche, pour `g` non admissible la définition est trompeuse, mais le théorème suppose `hg`. [Tier C]
3. Boule fermée centrée en 0 : `TriangularEnergy.lean:14,17` (`Metric.closedBall (0 : Plane) R`). `DensityOne` et `energy` sont donc définis par des disques centrés à l'origine. Pour le réseau `A` (contient 0, `triangularPoint (0,0) = 0`) c'est naturel ; pour une configuration translatée la densité et l'énergie « limite » ne sont pas automatiquement égales à celles de la configuration centrée : l'énoncé quantifie sur tout C, donc couvre les translatés, mais la limite d'énergie dépend du centre choisi (point à relire par un humain). Pour D8 : le pont G4 `energy` = somme de cosets doit gérer ce choix de centre. [Tier C]
4. `iteratedDeriv` seulement sur `Ioi 0` : `TriangularEnergy.lean:26-28`, `ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)` et `iteratedDeriv r g t` pour `0 < t`. Comme `Ioi 0` est ouvert, `iteratedDeriv r g t` en t > 0 ne dépend que du comportement de g près de t, donc la condition est bien posée ; g(0) et g(t), t ≤ 0 sont sans effet (les distances entre points distincts sont strictement positives). Le sens de `(⊤ : ℕ∞)` dans `ContDiffOn` (lisse, non analytique) est à vérifier contre la version de Mathlib. [Tier C]
5. `latticeEnergy` est une `tsum` ENNReal sur `{x // x ∈ A ∧ x ≠ 0}` (`TriangularEnergy.lean:62-63`), « allowing a divergent series » (docstring ligne 61) ; elle vaut ⊤ si la somme diverge, ce qui est cohérent avec la borne `latticeEnergy g ≤ energy g C`. [Tier C]
6. Normalisation : `b = sqrt 3 / 2` (ligne 44), `triangularPoint` avec facteur `(sqrt b)⁻¹` (lignes 46-49) donne la densité 1 (covolume 1) ; équivalence avec `TriangularUniversal.triangularPoint` (échelle `sqrt(2/sqrt 3)`, `Energy/Basic.lean:39-42`) par `Lattice/LatticeGeometry.lean:9`. [Tier C]
7. Le défi affirme `latticeEnergy g = energy g A` (ligne 68) : égalité d'attainment pour le réseau avec disques centrés en 0 ; non réexaminée ici. [Tier L]

## 5. Limites de cet audit

- Aucun module amont n'a été compilé ni les axiomes imprimés (`#print axioms`) ici ; tout statut « noyau » est celui annoncé par l'amont. [Tier L]
- La classification du script est heuristique (chemin + mots-clés) ; elle ne remplace pas une lecture.
- La recherche de la borne stricte est une recherche textuelle (grep) ; une borne stricte déguisée sous un autre nom ne peut être exclue formellement.
