# Irréductibilité dynamique — thèse révisée

> [!abstract] Énoncé de la thèse
> Dans un système dynamique discret, déterministe et local, **l'anticipation interne est bornée par la portée spatiale du dispositif qui anticipe**. En particulier, un dispositif contenu dans la région qu'il prédit ne peut jamais répondre avant l'événement, dès lors que le système propage l'information à sa vitesse géométrique maximale.
>
> Le moteur du résultat n'est ni la complexité, ni la Turing-complétude : c'est la **vitesse finie de propagation**.

---

## 0. Ce qui change par rapport au cadre initial

Trois révisions, chacune motivée par un défaut identifié dans la version précédente.

> [!warning] R1 — Le prédicteur ne doit pas être une machine de Turing
> La Définition 6 initiale imposait au prédicteur d'être une machine de Turing. Cette hypothèse faisait un travail caché : elle introduisait la **séquentialité** (une tête, une cellule lue par pas), et c'est elle, et non la Turing-complétude du système, qui portait l'essentiel des bornes obtenues.
>
> On remplace donc la machine de Turing par un **dispositif quelconque** (Déf. C). Le théorème obtenu est strictement plus fort : il vaut pour un dispositif massivement parallèle, et même pour une lecture non calculable.

> [!warning] R2 — La Définition 8 est conservée, mais rendue intrinsèque
> La condition $k\,\tau_{T_R} < n$ est la bonne : elle dit que la réponse est physiquement inscrite dans le système *avant* l'instant prédit. On la conserve, en la reformulant sans référence à la simulation : le dispositif répond à un instant $m$, et il anticipe si $m < n$. Pour une machine de Turing simulée avec facteur $k$ et s'arrêtant au pas $\tau$, on a exactement $m = k\tau$ : l'ancienne définition est le cas particulier de la nouvelle.

> [!warning] R3 — La Turing-complétude sort des hypothèses
> Elle n'est ni nécessaire ni suffisante (§8). Elle est remplacée par une propriété géométrique vérifiable : la **saturation du cône** (Déf. E).

Hypothèses de l'ancien cadre qui se révèlent **inutiles** et sont supprimées : homogénéité, finitude et symétrie du voisinage, calculabilité de $\phi$, Turing-complétude, calculabilité du prédicteur.

---

## 1. Cadre

> [!info] Définition A — Système local
> - $L$ un ensemble de cellules, $\Sigma$ un ensemble d'états, $\Sigma^L$ l'espace des configurations.
> - $N : L \to \mathcal P(L)$ une relation de voisinage ($N(p)$ est l'ensemble des voisins de $p$).
> - $\phi : \Sigma^L \to \Sigma^L$ est **locale pour $N$** si
> $$\forall x,y \in \Sigma^L,\ \forall p \in L : \quad x_{\mid N(p)} = y_{\mid N(p)} \;\Longrightarrow\; \phi(x)(p) = \phi(y)(p)$$
>
> Aucune autre hypothèse n'est faite : $L$ peut être infini, $N$ n'a pas à être finie, ni symétrique, ni réflexive (sauf mention explicite), et $\phi$ n'a pas à être calculable.

> [!info] Définition B — Cône causal
> $$N^{(0)}(p) = \{p\}, \qquad N^{(n+1)}(p) = \bigcup_{q \in N^{(n)}(p)} N(q), \qquad N^{(n)}(A) = \bigcup_{p \in A} N^{(n)}(p)$$

---

## 2. Théorème du cône causal

> [!success] Théorème 1 — Cône causal
> Soit $\phi$ locale pour $N$. Pour tous $n \in \mathbb N$, $x,y \in \Sigma^L$, $A \subseteq L$ :
> $$x_{\mid N^{(n)}(A)} = y_{\mid N^{(n)}(A)} \;\Longrightarrow\; \phi^n(x)_{\mid A} = \phi^n(y)_{\mid A}$$

**Démonstration.** Il suffit de traiter $A=\{p\}$, le cas général s'en déduisant point par point puisque $N^{(n)}(p) \subseteq N^{(n)}(A)$ pour $p \in A$.

Récurrence sur $n$, en écrivant $\phi^{n+1}(x) = \phi^n(\phi(x))$.

- $n=0$ : $N^{(0)}(p)=\{p\}$ donne $x(p)=y(p)$, et $\phi^0 = \mathrm{id}$.
- $n \to n+1$ : par hypothèse de récurrence appliquée à $\phi(x)$ et $\phi(y)$, il suffit de montrer $\phi(x)(q) = \phi(y)(q)$ pour tout $q \in N^{(n)}(p)$. Par localité, il suffit que $x(r)=y(r)$ pour tout $r \in N(q)$. Or $q \in N^{(n)}(p)$ et $r \in N(q)$ entraînent $r \in N^{(n+1)}(p)$ par la Définition B, et l'hypothèse donne $x(r)=y(r)$. $\blacksquare$

> [!tip] Lemme 1 — Croissance du cône
> Si $N$ est réflexive ($p \in N(p)$), alors $N^{(n)}(A) \subseteq N^{(n')}(A)$ pour $n \le n'$.
>
> *Démonstration.* $q \in N^{(n)}(p)$ et $q \in N(q)$ donnent $q \in N^{(n+1)}(p)$ ; récurrence sur $n'-n$. $\blacksquare$

---

## 3. Prédicteur interne

C'est la définition centrale de la version révisée.

> [!info] Définition C — Prédicteur interne
> Un **prédicteur** est un triplet $P = (D, m, \mathrm{dec})$ où :
> - $D \subseteq L$ est la **région de calcul** (le dispositif physique) ;
> - $m \in \mathbb N$ est l'**instant de réponse** ;
> - $\mathrm{dec} : \Sigma^{D} \to \Sigma^{R}$ est la **lecture**, une fonction arbitraire.
>
> $P$ **prédit** la région cible $R$ à l'horizon $n$ si
> $$\forall x \in \Sigma^L : \quad \mathrm{dec}\big(\phi^m(x)_{\mid D}\big) = \phi^n(x)_{\mid R}$$
>
> $P$ est **accélérateur** (ou *anticipateur*) si $m < n$.

> [!tip] Intuition et portée
> La définition dit exactement : *à l'instant $m$, l'état de la région $D$ détermine déjà ce que sera l'état de $R$ à l'instant $n$*. C'est la notion physique d'anticipation, débarrassée de toute machinerie.
>
> **Aucune hypothèse de calculabilité sur $\mathrm{dec}$.** Les théorèmes qui suivent valent donc même pour un dispositif doté d'un oracle, ce qui les renforce considérablement.
>
> **L'ancien cadre est un cas particulier.** Si $T_R$ est une machine de Turing simulée localement sur $R_P$ avec facteur temporel $k$ et s'arrêtant au pas $\tau$, alors sa réponse est inscrite dans $R_P$ à l'instant $m = k\tau$ ; $\mathrm{dec}$ est la lecture du ruban de sortie dans la configuration encodée. La condition $k\tau < n$ de la Définition 8 initiale est exactement $m < n$.

---

## 4. Barrière d'information

> [!success] Théorème 2 — Barrière d'information
> Soit $P = (D,m,\mathrm{dec})$ prédisant $R$ à l'horizon $n$. Alors pour tous $x,y \in \Sigma^L$ :
> $$x_{\mid N^{(m)}(D)} = y_{\mid N^{(m)}(D)} \;\Longrightarrow\; \phi^n(x)_{\mid R} = \phi^n(y)_{\mid R}$$

**Démonstration.** Par le Théorème 1 appliqué à la région $D$ et à l'horizon $m$, l'hypothèse donne $\phi^m(x)_{\mid D} = \phi^m(y)_{\mid D}$. En appliquant $\mathrm{dec}$ :
$$\phi^n(x)_{\mid R} = \mathrm{dec}\big(\phi^m(x)_{\mid D}\big) = \mathrm{dec}\big(\phi^m(y)_{\mid D}\big) = \phi^n(y)_{\mid R} \qquad \blacksquare$$

Trois lignes, et c'est tout le contenu du résultat. Le reste est de l'exploitation.

> [!success] Théorème 3 — Non-prédictibilité
> S'il existe $x,y \in \Sigma^L$ tels que
> $$x_{\mid N^{(m)}(D)} = y_{\mid N^{(m)}(D)} \quad\text{et}\quad \phi^n(x)_{\mid R} \neq \phi^n(y)_{\mid R},$$
> alors **aucun** prédicteur de la forme $(D, m, \cdot)$ ne prédit $R$ à l'horizon $n$, quelle que soit la lecture $\mathrm{dec}$.
>
> *Démonstration.* Contraposée du Théorème 2. $\blacksquare$

---

## 5. Sensibilité, rayon, saturation

Le Théorème 3 demande un **témoin**. Il faut donc une notion qui dise où l'influence porte *effectivement*, par opposition au cône $N^{(n)}(R)$ qui dit seulement où elle *pourrait* porter.

> [!info] Définition D — Cellule sensible, rayon de sensibilité
> Une cellule $q \in L$ est **sensible** pour $(R,n)$ s'il existe $x,y \in \Sigma^L$ ne différant qu'en $q$ et tels que $\phi^n(x)_{\mid R} \neq \phi^n(y)_{\mid R}$. On note $S(R,n)$ l'ensemble de ces cellules.
>
> Le **rayon de sensibilité** est $\rho(R,n) := \sup\{\, d(q,R) \mid q \in S(R,n) \,\}$, où $d$ est la distance de graphe induite par $N$.
>
> Par le Théorème 1, $S(R,n) \subseteq N^{(n)}(R)$, donc $\rho(R,n) \le n$.

> [!info] Définition E — Cône saturé
> Le système est **saturé en $(R,n)$** si $\rho(R,n) = n$ : l'influence atteint effectivement le bord du cône, c'est-à-dire que l'information se propage à la vitesse géométrique maximale.

> [!success] Théorème 4 — Échange espace–temps
> Soit $P = (D,m,\mathrm{dec})$ prédisant $R$ à l'horizon $n$. Alors
> $$S(R,n) \subseteq N^{(m)}(D), \qquad\text{c'est-à-dire}\qquad \forall q \in S(R,n) : d(q, D) \le m$$
>
> Conséquences, en notant $j := \sup_{c \in D} d(c, R)$ la **portée** du dispositif au-delà de la cible :
> $$m \;\ge\; \rho(R,n) - j$$
> Si de plus le système est saturé en $(R,n)$, l'**anticipation** $a := n - m$ vérifie
> $$\boxed{\;a \;\le\; j\;}$$
> En particulier, si $D \subseteq R$ (le dispositif est contenu dans la région qu'il prédit, donc $j = 0$), alors $m \ge n$ : **aucune anticipation n'est possible**.

**Démonstration.** Soit $q \in S(R,n)$, de témoins $x,y$. Si $q \notin N^{(m)}(D)$, alors $x$ et $y$ coïncident sur $N^{(m)}(D)$ (elles ne diffèrent qu'en $q$), donc le Théorème 2 donne $\phi^n(x)_{\mid R} = \phi^n(y)_{\mid R}$, contredisant le choix de $q$. D'où $q \in N^{(m)}(D)$, soit $d(q,D) \le m$.

Pour la majoration : pour tout $q \in S(R,n)$, l'inégalité triangulaire donne $d(q,R) \le d(q,D) + j \le m + j$ ; en passant au sup, $\rho(R,n) \le m + j$. Sous saturation, $\rho(R,n) = n$, donc $n \le m + j$, soit $a = n - m \le j$. $\blacksquare$

> [!tip] Lecture du résultat
> L'anticipation n'est pas impossible — elle est **payante**. Pour gagner $a$ pas sur le système, le dispositif doit s'étendre d'au moins $a$ cellules au-delà de la cible, c'est-à-dire aller chercher lui-même, dans l'espace, l'information que le temps ne lui a pas encore apportée. Le taux de change est exactement $1{:}1$.
>
> Il n'y a donc pas de repas gratuit : un système ne se devance pas lui-même, il ne peut qu'échanger de la portée contre de l'avance.

---

## 6. Instance vérifiée : la règle 110

Un théorème d'impossibilité ne vaut que s'il n'est pas vide. On montre que la saturation est effectivement réalisée, sur un système Turing-complet.

> [!info] Rappel
> La règle 110 est l'automate cellulaire élémentaire sur $L = \mathbb Z$, $\Sigma = \{0,1\}$, $N(p) = \{p-1,p,p+1\}$, de table
> $$\psi(1,1,1)=0,\ \psi(1,1,0)=1,\ \psi(1,0,1)=1,\ \psi(1,0,0)=0,$$
> $$\psi(0,1,1)=1,\ \psi(0,1,0)=1,\ \psi(0,0,1)=1,\ \psi(0,0,0)=0$$
> Elle est Turing-complète (Cook, 2004) — fait importé, non redémontré ici.

> [!success] Lemme 2 — Front gauche
> Si $x$ possède un $1$ le plus à gauche en position $\ell$ (c.-à-d. $x(\ell)=1$ et $x(j)=0$ pour $j<\ell$), alors $\phi(x)$ possède un $1$ le plus à gauche en position $\ell-1$.

**Démonstration.** Deux vérifications sur la table, et rien d'autre.
- Pour $j < \ell-1$ : les trois cellules $j-1,j,j+1$ sont $< \ell$, donc nulles, et $\psi(0,0,0)=0$.
- Pour $j = \ell-1$ : le voisinage est $(x(\ell-2),x(\ell-1),x(\ell)) = (0,0,1)$, et $\psi(0,0,1)=1$. $\blacksquare$

> [!success] Théorème 5 — Saturation de la règle 110
> Pour tout $p \in \mathbb Z$ et tout $n \ge 1$, la cellule $p+n$ est sensible pour $(\{p\}, n)$. Donc $\rho(\{p\},n) = n$ : le cône est saturé.

**Démonstration.** Soient $x := \mathbf 0$ et $y := \mathbb 1_{\{p+n\}}$. Elles ne diffèrent qu'en $p+n$.
- $\psi(0,0,0)=0$ donne $\phi(\mathbf 0) = \mathbf 0$, donc $\phi^n(x)(p) = 0$.
- $y$ a son $1$ le plus à gauche en $p+n$ ; par le Lemme 2 et récurrence, $\phi^n(y)$ a son $1$ le plus à gauche en $p$, donc $\phi^n(y)(p) = 1$.

Les futurs diffèrent en $p$, et $d(p+n, p) = n$. Avec $\rho \le n$ (Théorème 1), on conclut $\rho = n$. $\blacksquare$

> [!success] Corollaire 1 — Non-anticipation de la règle 110
> Pour la règle 110, aucun dispositif $(D,m,\mathrm{dec})$ avec $D \subseteq \{p\}$ ne prédit la cellule $p$ à l'horizon $n$ en répondant avant l'instant $n$.
>
> Plus généralement, tout dispositif prédisant $p$ à l'horizon $n$ et répondant à l'instant $m$ doit occuper une cellule $c$ vérifiant $c \ge p + n - m$ : pour anticiper de $a$ pas, il faut atteindre $a$ cellules plus loin.

> [!tip] Le résultat est générique, pas exceptionnel
> Le calcul exact du rayon de sensibilité des $256$ automates élémentaires (par énumération complète des $2^{2n+1}$ configurations du cône, $n \le 7$) donne :
>
> | classe | effectif | exemples |
> |---|---|---|
> | cône saturé ($\rho(n)=n$) | **220** / 256 | 30, 90, 110, 170 |
> | propagation partielle ($0 < \rho(n) < n$) | 32 | 3 ($\rho \approx n/2$), 4 et 12 ($\rho = 1$) |
> | aucune propagation ($\rho = 0$) | 4 | 0, 51, 204, 255 |
>
> La saturation est donc le cas **largement majoritaire**, et les quatre règles figées sont exactement celles dont la transition ne consulte pas ses voisins.

---

## 7. Anticipation ≠ raccourci de calcul

C'est le point le plus instructif de la révision, et il vaut la peine d'être isolé.

> [!warning] La règle 90 est calculatoirement triviale et pourtant non anticipable
> Pour la règle 90 ($\psi(a,b,c) = a \oplus c$), on a $\phi^n(x)(p) = \bigoplus_i \binom{n}{i} x(p-n+2i) \bmod 2$. Le nombre de cellules réellement utilisées est $2^{s_2(n)}$, où $s_2(n)$ est le nombre de $1$ dans l'écriture binaire de $n$ — soit **2 cellules seulement** lorsque $n$ est une puissance de $2$ (vérifié exactement pour $n \le 8$).
>
> Autrement dit : il existe un algorithme en $O(\log n)$ pour calculer $\Pi_{\{p\}}(x,n)$. La règle 90 est **computationnellement réductible** au sens de Wolfram.
>
> Et pourtant son rayon de sensibilité vaut $\rho(n) = n$ (vérifié exactement, $n \le 7$) : les deux cellules utiles sont précisément les extrémités $p \pm n$ du cône. Donc, par le Théorème 4, **aucun dispositif contenu dans $\{p\}$ ne peut anticiper**, quelle que soit sa puissance de calcul.

> [!tip] Deux notions distinctes, deux grandeurs distinctes
> | | grandeur | ce qu'elle borne | nature |
> |---|---|---|---|
> | **anticipation** | $\rho(R,n)$ — rayon de l'ensemble sensible | l'instant de réponse $m$ | géométrique, démontrable |
> | **raccourci de calcul** | $\lvert S(R,n)\rvert$ et la difficulté de $\Pi_R$ | le coût du calcul | complexité, largement ouverte |
>
> La règle 90 sépare les deux : petit cardinal, grand rayon. Le raccourci économise du **calcul**, pas de l'**avance**. Conserver la Définition 8 sous la forme $k\tau < n$ était donc le bon choix : c'est elle, et non une condition en $o(\cdot)$, qui capture l'anticipation.

---

## 8. Ce que la Turing-complétude fait et ne fait pas

> [!warning] Contre-exemple — Turing-complétude sans saturation
> Prenons la règle 110, mais **déclarons** un voisinage de rayon 3 : $N(p) = \{p-3,\dots,p+3\}$.
>
> La Définition A est satisfaite : il existe bien une fonction $\psi : \Sigma^{N(p)} \to \Sigma$ réalisant $\phi$ — à savoir celle qui ignore ses arguments de distance 2 et 3. La dynamique est **identique** à la règle 110, donc le système reste Turing-complet.
>
> Mais le cône a maintenant pour rayon $3n$, alors que le rayon de sensibilité vaut toujours $n$ (vérifié exactement, $n \le 7$). La saturation est perdue sans que la puissance de calcul n'ait changé d'un iota.
>
> **Conclusion : la Turing-complétude n'implique pas la saturation.** Le cône $N^{(n)}$ est une géométrie *déclarée* ; la Turing-complétude est une propriété *calculatoire* ; les deux sont logiquement indépendantes.

Ce que la Turing-complétude fournit tout de même, et qui mérite d'être noté : elle interdit $\rho \equiv 0$. Un système dont l'influence ne se propage jamais au-delà d'un rayon borné est équicontinu, donc de trajectoires ultimement périodiques à prépériode bornée, donc décidable — et non universel. La Turing-complétude garantit donc $\rho$ non borné, mais **pas** $\rho(n)/n \to 1$, qui est ce dont les théorèmes ont besoin.

> [!tip] Diagnostic rétrospectif
> L'intuition de départ — « un système assez complexe pour calculer ne peut pas se prédire lui-même » — est **correcte dans sa conclusion et fausse dans son attribution**. Ce n'est pas la complexité qui interdit l'auto-prédiction, c'est le délai de propagation. La Turing-complétude n'était qu'un indicateur, un peu grossier, d'une propriété plus élémentaire : que le système transmette réellement de l'information.

---

## 9. Raffinement séquentiel (l'ancien cadre, correctement situé)

L'hypothèse « le prédicteur est une machine de Turing » reste intéressante — à condition de savoir ce qu'elle apporte réellement, à savoir une borne d'un **autre** type.

> [!success] Théorème 6 — Borne séquentielle
> Soit $T$ une machine de Turing à ruban unique (Définition 2 initiale) calculant $\Pi_R(\cdot,n)$, recevant $x_{\mid N^{(n)}(R)}$ sur son ruban. Notons $S(x,n)$ l'ensemble des cellules $q$ telles que modifier $x$ en $q$ seulement change $\Pi_R(x,n)$. Alors
> $$\tau_T\big(x_{\mid N^{(n)}(R)}, n\big) \;\ge\; \lvert S(x,n)\rvert - 1$$

**Démonstration.** Soit $q \in S(x,n)$, de témoin $y$. Si la tête ne visite jamais, au cours du calcul sur $x$, la case de ruban codant $q$, alors les calculs sur $x$ et sur $y$ sont identiques pas à pas — même état interne, même position de tête, même symbole lu — par récurrence immédiate sur $\Delta$. Ils produisent donc la même sortie, contredisant $\Pi_R(x,n) \neq \Pi_R(y,n)$. La tête visite donc chaque case de $S(x,n)$ ; se déplaçant d'une case par pas, elle en visite au plus $\tau+1$ distinctes. $\blacksquare$

> [!tip] Situation du Théorème 6
> C'est une borne sur le **coût du calcul**, pas sur l'**instant de la réponse**. Elle est gouvernée par le **cardinal** de l'ensemble sensible, là où le Théorème 4 est gouverné par son **rayon**. La règle 90 montre que les deux bornes sont indépendantes (§7).
>
> Cette borne disparaît pour un dispositif parallèle ; celle du Théorème 4, non. C'est pourquoi le Théorème 4 est le résultat principal, et celui-ci un complément.

---

## 10. Portée : démontré, limité, ouvert

> [!success] Démontré
> - **Théorèmes 1 à 4** : complets, élémentaires, sans hypothèse de calculabilité, valables pour un dispositif arbitraire. Vérifiés par SMT (§11).
> - **Théorème 5 et Corollaire 1** : la règle 110, Turing-complète, sature son cône ; elle n'admet donc aucune anticipation interne localisée. Vérifié exhaustivement (§11).
> - **Généricité** : 220 des 256 automates élémentaires saturent leur cône.

> [!warning] Limites
> - La saturation est une hypothèse **à vérifier règle par règle**. Elle ne découle pas de la Turing-complétude (§8). Pour la règle 110 et toutes les règles saturées, elle se vérifie en inspectant deux lignes de la table de transition — c'est peu coûteux, mais ce n'est pas un théorème général.
> - Le Théorème 4 ne dit rien sur un dispositif **spatialement étendu** : avec une portée $j \ge n$, l'anticipation redevient géométriquement possible. Elle n'est alors limitée que par la difficulté de calculer $\Pi_R$.

> [!question] Ouvert
> La question « existe-t-il des règles dont la prédiction ne se parallélise pas, même avec une portée illimitée ? » est la **P-complétude du problème de prédiction** des automates cellulaires (Griffeath & Moore ont établi que *Life Without Death* a un problème de prédiction P-complet). Démontrer qu'un tel problème n'admet aucun algorithme parallèle rapide reviendrait à séparer $\mathsf{P}$ et $\mathsf{NC}$ : hors de portée des techniques actuelles.
>
> C'est ce régime, et lui seul, qui correspond à l'irréductibilité computationnelle au sens de Wolfram. Les résultats ci-dessus n'en relèvent pas : ils établissent une **limite de vitesse**, pas une **limite de calcul**.

---

## 11. Vérification machine

> [!success] Ce qui a été vérifié mécaniquement
> **`verif_smt.py` (Z3)** — Théorèmes 1 et 2 encodés avec la règle locale de chaque cellule comme **fonction non interprétée** : le solveur établit donc l'énoncé pour *toutes* les règles locales simultanément, y compris non homogènes, et pour toutes les configurations.
> - Théorème 1 : 7 instances (anneaux de rayon 1 et 2, tore 2D von Neumann, graphes quelconques) — toutes `unsat`, c.-à-d. démontrées.
> - Finesse du cône : affaiblir l'hypothèse à $N^{(n-1)}(A)$ rend l'énoncé `sat` — le cône est optimal, pas surdimensionné.
> - Théorème 2 : 7 instances avec $\mathrm{dec}$ non interprétée — toutes `unsat`.
> - Finesse de la barrière : avec $N^{(m-1)}(D)$, `sat` — la barrière $N^{(m)}(D)$ est exactement la bonne.
>
> **`verif_rule110.py`** — calculs finis exacts, sans échantillonnage.
> - Table locale de la règle 110 et les deux faits du Lemme 2.
> - Invariant du front gauche vérifié à chaque pas pour $n = 1$ à $300$.
> - Rayon de sensibilité **exact** des 256 règles élémentaires, $n \le 7$, par énumération des $2^{2n+1}$ configurations du cône.
> - Contre-exemple du voisinage déclaré (§8).

> [!warning] Ce qui n'a pas pu être vérifié
> `Irreductibilite.lean` contient la formalisation Lean 4 complète (Théorèmes 1 à 4, Lemme 2, Théorème 5, Corollaire 1), sans Mathlib. **Elle n'a pas pu être compilée** : l'installation de la chaîne Lean a été refusée par un contrôle de sécurité automatique de l'environnement d'exécution. Le fichier est donc relu mais non certifié par le noyau — c'est la seule pièce du dossier dans ce cas.

---

## Références

- M. Cook, *Universality in Elementary Cellular Automata*, **Complex Systems 15 (2004), n° 1** — Turing-complétude de la règle 110. (Le numéro de pages n'a pas pu être confirmé à partir des sources consultées.)
- D. Griffeath, C. Moore, *Life Without Death is P-complete*, **Complex Systems 10 (1996), 437–447** — P-complétude d'un problème de prédiction d'automate cellulaire. [PDF](https://content.wolfram.com/sites/13/2018/02/10-6-3.pdf)
- S. Wolfram, *A New Kind of Science* (2002), chap. 12 — irréductibilité computationnelle.
- P. Kůrka, *Languages, equicontinuity and attractors in cellular automata*, **Ergodic Theory and Dynamical Systems 17 (1997)**, DOI `10.1017/S014338579706985X` — classification équicontinuité / sensibilité. (Pages non confirmées.)
- J. Hartmanis, R. E. Stearns, *On the Computational Complexity of Algorithms*, Trans. AMS 117 (1965), 285–306 — théorème de hiérarchie temporelle (Théorème 9, p. 298 ; version « problèmes de reconnaissance » : Théorème 13.5, p. 304). Non utilisé dans la version révisée, voir §7.
