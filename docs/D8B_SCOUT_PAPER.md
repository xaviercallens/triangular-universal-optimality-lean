# D8b, repérage du papier (Faulhuber-Petersen, arXiv:2611.06278) : identité de déficit LP et première couche stricte

Source lue : `/home/xavkal/.claude/jobs/f03577c1/tmp/refs.z89d/a2.txt` (656 lignes, extraction PDF ; « p. N » = page du PDF d'après les en-têtes courants aux lignes 70, 187, 316, 431, 568 ; p. 7 = l. 376-430, p. 8 = l. 431-492, p. 9 = l. 493-567, p. 10 = l. 568-637). Notation : `a2:L` = ligne L du fichier texte. Étiquettes : [Tier C] lecture par agent, à relire par un humain.

Notation du papier : d = sqrt(2/sqrt 3) (a2:200-201), séparation sep(C), Λ2 réseau hexagonal, G_t(x) = exp(-π t ||x||²), Et(C) énergie gaussienne (4) (a2:219), configuration périodique C = ∪_{j=1..N}(v_j + Λ), v_j distincts modulo Λ, densité 1 ssi vol(R²/Λ) = N (3) (a2:207-209).

## 1. Énoncés extraits

### 1.1 Énergie (4), a2:219-222 (p. 5)
Et(C) = (1/N) Σ_{i,j=1..N} Σ_{λ ∈ Λ \ {v_i - v_j}} G_t(||v_i - v_j + λ||) ; le terme (i = j, λ = 0) est exclu. Le papier écrit « Λ \ {v_i - v_j} » ; c'est bien la convention « on omet les N termes diagonaux (i = j, λ = 0) » (explicitée a2:523-524).

### 1.2 Proposition 4.1 (a2:378-386, p. 7)
Pour tout t > 0 il existe une fonction ft réelle, radiale, de Schwartz, telle que
- (9) ft ≤ Gt et f̂t ≥ 0 (partout) ;
- (10) f̂t(0) - ft(0) = Et(Λ2) ;
- contacts [23, Lemme 6.2] : ft(x) = Gt(x) pour x ∈ Λ2 \ {0} ; f̂t(ξ) = 0 pour ξ ∈ Λ2* \ {0} (Λ2* = réseau dual, a2:385-386, définition a2:388-390).
Remarque : le papier écrit « ft ≤ Gt » sans « hors de 0 » ; en 0 on a G_t(0) = 1 et le papier ne dit rien de plus. Conventions : f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx (a2:361-362) ; Ĝt = (1/t) G_{1/t} (a2:365-366, citant Folland, Annexe A [17]). C'est une **citation** de [23] (OpenAI, Lemme 6.2 et éq. (6.5)), non démontrée ici.

### 1.3 Lemme 4.2 (a2:389-393, p. 7) : première couche stricte
Qt := Gt - ft. Alors (11) : Qt(x) > 0 et f̂t(x) > 0 pour tout 0 < ||x|| < d.

### 1.4 Identité de déficit (13)-(14) (preuve du théorème 1.2(B), a2:498-567, p. 9)
Avec S(ξ) = Σ_j e^{2πi ξ·v_j} (a2:508-509) :
- Poisson sur R²/Λ (a2:514-519), ft de Schwartz, vol(R²/Λ) = N : Σ_{λ∈Λ} ft(v_i - v_j + λ) = (1/N) Σ_{ξ∈Λ*} f̂t(ξ) e^{2πi ξ·(v_i - v_j)}.
- Sommation sur (i,j) avec Σ_{i,j} e^{2πi ξ·(v_i - v_j)} = |S(ξ)|² (a2:520-522) :
  (1/N) Σ_{i,j} Σ_λ ft(v_i - v_j + λ) = (1/N²) Σ_{ξ∈Λ*} f̂t(ξ)|S(ξ)|².
- Retrait de la diagonale (a2:523-525) : on retire ft(0) ; on utilise S(0) = N, donc le terme ξ = 0 vaut f̂t(0) ; avec (10) :
  **(13)** (1/N) Σ_{i,j} Σ_{λ∈Λ\{v_i - v_j}} ft(v_i - v_j + λ) = (1/N²) Σ_{ξ∈Λ*\{0}} f̂t(ξ)|S(ξ)|² + Et(Λ2)   (a2:526-531).
- Avec Gt = ft + Qt :
  **(14)** Et(C) - Et(Λ2) = (1/N) Σ_{i,j} Σ_{λ∈Λ\{v_i - v_j}} Qt(v_i - v_j + λ) + (1/N²) Σ_{ξ∈Λ*\{0}} f̂t(ξ)|S(ξ)|²   (a2:532-540).
C'est l'« identité de déficit LP exacte » (le papier ne lui donne pas ce nom, il écrit seulement (13) et (14)).

### 1.5 Deficit zéro => sep(C) >= d (a2:541-567, p. 9)
« Chaque terme de (14) est positif par (9) » (a2:542) ; si Et(C) = Et(Λ2), les deux sommes sont nulles ; donc chaque terme positif de la première s'annule : Qt(v_i - v_j + λ) = 0 pour tout i, j, λ avec (i ≠ j ou λ ≠ 0) (a2:543-546). Par (11), tout vecteur non nul v_i - v_j + λ de norme < d aurait Qt > 0 ; donc tout tel vecteur a une norme >= d, d'où sep(C) >= d (a2:547-548). Puis « l'argument d'empilement de la preuve du théorème 1.2(A) » donne C ≅ Λ2 (a2:548-549, voir a2:318-340).

## 2. Preuve du Lemme 4.2 : bornes numériques explicites (a2:394-492, p. 7-8)

Le papier prouve 4.2 en **réduisant à des estimations de [23]** (OpenAI), pas à partir de rien ; la remarque 4.3 (a2:495-497) : « Lemma 4.2 makes no new computer-assisted estimate ». Étapes :
- Notations h = 2/5, k = π d² t - h, s = ||x||²/d² ; 0 < ||x|| < d ssi 0 < s < 1 (a2:398-403). Pour t >= 1 : k >= π(2/sqrt 3 - 2/5) > 2.36 (a2:404-406), condition demandée en [23, Section 5].
- [23, Thm 2.1] : fonctions entières H1, H2 réelles sur R avec f(x) = e^{-πh s} H1(s), f̂(x) = e^{-πh s} H2(s) (a2:410-414) ; Tk(s) = e^{-k(s-1)}/k ; ft = k e^{-k} f (a2:416-418) ; k e^{-k} e^{-πh s} Tk(s) = Gt(x) (a2:419-422).
- F1 = Tk - H1, F2 = H2 (a2:430-435 ; Qt = k e^{-k} e^{-πh s} F1(s), f̂t = k e^{-k} e^{-πh s} F2(s)). Il suffit F1(s), F2(s) > 0 sur 0 < s < 1 (a2:449-451).
- [23, éq. (5.1)] : Fi(1) = Fi'(1) = 0 (a2:454-455), donc le quotient D_{1,2}Fi(s) = Fi(s)/(s-1)² (a2:455-460). Il suffit : Fi > 0 sur [0, 1/2] et D_{1,2}Fi > 0 sur [1/2, 1) (a2:461-463).
- Paramétrage s = m + y u, u ∈ [0,1], (m, y, ν) = (0, 1/2, 0) ou (1, -1/2, 2) (a2:464-468).
- **Chiffre** : ε = 0.001 - 0.00011 - 0.000001 - 0.000001 = 0.000888 > 0 (a2:470-472) ; l'estimation affichée à la fin de la preuve de [23, Lemme 5.2] donne Fi(s) > ε sur [0, 1/2] et D_{1,2}Fi(s) > ε sur [1/2, 1) (a2:473-478). Le papier précise qu'il utilise cette estimation intermédiaire « parce que l'énoncé du Lemme 5.2 n'affirme que la non-négativité » (a2:479-480).
- 0 < t < 1 : β = 1/t > 1 ; ft = β Q̂β, donc Qt = β f̂β, f̂t = β Qβ (Qβ radiale donc paire) ; positivité transférée du cas t >= 1 (a2:482-492).
Les bornes sont donc : ε = 0.000888 (strict), k > 2.36, h = 2/5, plus tout le certificat de [23] (intervalles de Bernstein, etc.). Aucun autre nombre n'est donné dans le papier ; ε est utilisé, k > 2.36 est utilisé pour entrer dans le cadre de [23, Section 5].

## 3. Ce qui demande Poisson sur le tore R²/Λ et ce qui est de l'algèbre inconditionnelle

**Poisson (analyse, pas de l'algèbre)** :
(a) l'égalité de Poisson sur R²/Λ pour une configuration à N cosets : Σ_λ ft(v_i - v_j + λ) = (1/N) Σ_{ξ∈Λ*} f̂t(ξ) e^{2πi ξ·(v_i - v_j)}, avec convergence absolue, valable pour ft de Schwartz (a2:514-519) ; vol(R²/Λ) = N est utilisé pour le facteur 1/N ;
(b) la propriété f̂ de Gt (a2:365-366) uniquement indirectement (Prop 4.1, Lemme 4.2, cas t < 1), pas dans (13)-(14).
Note : Mathlib a `Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation` (importé par l'amont, audit G3 §1) mais la formule de Poisson sur un réseau quelconque de R² (ZLattice) n'est pas supposée disponible : à vérifier par grep avant tout engagement (non fait ici, voir §4).

**Algèbre inconditionnelle (sans analyse)** :
1. Σ_{i,j} e^{2πi ξ·(v_i - v_j)} = |S(ξ)|² ; S(0) = N (a2:520-523). Algèbre de ℂ.
2. Retrait du terme diagonal ft(0) et du terme ξ = 0 de la somme duale (a2:523-527) ; usage de (10).
3. Gt = ft + Qt, soustraction : (13) => (14) (a2:532-540), qui est une identité de sommes sous réserve de sommabilité.
4. Nonnégativité : Qt >= 0 (de (9)), f̂t >= 0, |S|² >= 0 => les deux sommes de (14) sont >= 0 (a2:542).
5. Somme de termes >= 0 égale à 0 => chaque terme nul (somme dénombrable/finie de termes >= 0 sommable).
6. Qt(w) = 0 et (11) => ||w|| >= d pour w non nul (contraposée de la stricte), donc sep(C) >= d.
7. Passage de sep(C) >= d et densité 1 à C ≅ Λ2 : packing (hypothèse h_pack déjà posée dans `PeriodicUnique.lean`, D8c différé).

## 4. Jugement de formalisabilité en Lean 4 [Tier C]

Existant côté projet : `lean/Triangular/PeriodicConfig.lean` (cosets), `PeriodicEnergy.lean` (sommabilité gaussienne), `PeriodicEnergyBridge.lean` (`upEnergy_gauss_eq`), `PeriodicUnique.lean` (`periodic_unique_of_packing`). D'après le README D8a et le tableau GOAL-D8 (lus).

| Étape | Faisabilité | Raison |
|---|---|---|
| Étape algébrique (items 4-6 : somme de termes >= 0 nulle => chaque terme nul => pas de paire en première couche, sachant (11) en hypothèse) | **formalisable maintenant** | Pure arithmétique réelle : `tsum_eq_zero_iff` ou équivalent pour sommable positive, plus un choix d'hypothèse Q(w) > 0 pour 0 < ||w|| < d. Je n'ai pas recherché les noms Mathlib exacts (à grepper). À énoncer à l'aide d'une structure d'hypothèses : `Q_pos`, `Qhat_nonneg` ou `fhat_nonneg`, `deficit_eq`. |
| Identité (13)-(14) en supposant « la formule de Poisson pour les cosets » comme hypothèse explicite | **formalisable maintenant** (modulo le coût de sommabilités) | Items 1-3 sont de l'algèbre ; la seule entrée analytique est un énoncé hypothétique `poisson_coset` (égalité (a2:514-519)). On gagne : tout le reste devient un théorème. Coût : manier des tsums doubles sur Λ × Λ* avec produits de sommes finies (N²), ce qui est long mais routinier. |
| Poisson sur tore R²/Λ pour configuration à N cosets, démontré | **gros travail** | Il faut la formule de Poisson pour un ℤ-réseau quelconque de R² (changement de variables linéaire depuis le cas Z² ou depuis ce qui est dans Mathlib), pour des fonctions de Schwartz, avec convergence absolue côté dual. Je n'ai pas vérifié ce que Mathlib fournit (au-delà du Gaussien 1D dans le nom du module importé par l'amont). À grepper avant décision. |
| Prop 4.1 (existence de ft, contacts) | **hors portée** | C'est le coeur de [23] : l'amont fournit `GaussianPair` (`Schwartz/GaussianPair.lean:50-60`) avec `first_radial`, `fourier_first`, `minorant : first x ≤ gaussian α x`, `positive : 0 ≤ second x`, `contact`, `zeros` (lu dans l'amont). Cela correspond à (9) et aux contacts, mais *pas* à (10) tel quel (à vérifier) ni à l'indexation sur t < 1 : l'amont couvre α >= 1 via `actualSchwartz_signs` (`Construction/Normalization.lean:75-77`, hypothèse `1 ≤ α`). Le cas t < 1 passe par Fourier (papier a2:482-492). |
| Lemme 4.2 (première couche stricte) | **gros travail ou hypothèse** | Le papier le prouve par ε = 0.000888 à partir d'estimations internes de [23, Lemme 5.2] ; l'amont Lean n'a que des inégalités larges : `global_signs` (`Signs/FarSigns.lean:92-93`), `near_signs` (`Signs/NearSigns.lean:118-119`), `actualSchwartz_signs` (large). Il y a des minorations strictes de données intermédiaires (p. ex. `Signs/Signs03.lean:268` « 2800/1000000 < rowLower »; `Signs/SineGlobal.lean:11-13` `realP_local_strict`) mais aucune déclaration ne les réunit en `G - f > 0` pour 0 < s < 1 (cohérent avec G3, `docs/UPSTREAM_CERTIFICATE_AND_ADEQUACY_AUDIT.md` §3). Reconstruire 4.2 exigerait de relire/rejouer la preuve de [23, Lemme 5.2] dans l'amont : probablement très long. |

### Recommandation pour G5
1. Réaliser en Lean le **théorème conditionnel** « déficit nul => aucune paire en première couche » avec hypothèses explicites (jamais d'axiome) : (H1) `poisson_coset` ou directement l'identité (14) pour la ft donnée ; (H2) ft ≤ G, f̂ >= 0, contacts ; (H3) `first_shell_strict` : Q(w) > 0 pour 0 < ||w|| < d. Conclure `minSep C >= d` pour une `PeriodicConfig` avec `energy`/somme de cosets égale à celle de A. Cela se branche sur `periodic_unique_of_packing`.
2. Isoler H1 et H3 comme hypothèses nommées et étiquetées [Tier L] (citations de Poisson/Folland et de [23, Lemmes 5.2, 6.2]).
3. Option ultérieure : prouver H1 pour N = 1 (réseau pur) avec Mathlib si Poisson sur ZLattice est présent ; à grepper.

### Réserves
- Pas de grep Mathlib fait dans ce repérage (lecture seule du papier et de l'amont) : aucun nom de lemme Mathlib n'est donc affirmé.
- Les numéros de lignes de l'extraction PDF peuvent différer légèrement d'une copie à l'autre ; les numéros d'équations ((9), (10), (11), (13), (14)) sont ceux du papier.
- Le papier lui-même ne démontre pas Prop 4.1 ni les bornes de [23] : ce sont des citations.
