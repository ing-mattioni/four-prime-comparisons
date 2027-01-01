# Linea B · Discesa dei proiettori · v1.19.0

Quaderno privato di Claudio Mattioni con OpenAI Codex. Gli enunciati sono nel namespace `Level23.LineB.Descent`. La questione nasce nel passaggio dalla semplicità di un motivo all'irriducibilità della sua realizzazione. Il [quaderno della v1.18.0](../lineaB118/README.md) descrive il problema di partenza e le convenzioni analitiche.

## Un esempio che determina l'enunciato corretto

Consideriamo due copie della rappresentazione banale. Per un'estensione di campi \(k\subset K\) e \(t\in K\setminus k\), la matrice

\[
P_t=\begin{pmatrix}1&0\\t&0\end{pmatrix}
\]

è un proiettore equivariante. La sua immagine è la retta generata da \((1,t)\). Se questa retta contenesse un vettore non nullo \((x,y)\) con coordinate in \(k\), avremmo \(x\ne0\) e \(t=y/x\in k\). Dunque né il proiettore né la retta nelle coordinate date scendono a \(k\). La matrice con righe \((1,0)\), \((-t,1)\) è invertibile e trasforma la retta nel primo asse. [DescentObstruction](../Level23/DescentObstruction.lean) formalizza le tre affermazioni.

## Un cambio di base comune per tutti gli addendi

Sia \(k\) algebricamente chiuso, con un'estensione \(K\) anche trascendente. Fissiamo una famiglia di matrici \(D_g\) su \(k\), con un insieme di indici anche infinito. Un sistema completo di proiettori è una famiglia finita di idempotenti \(p_i\) ortogonali a due a due, con somma uguale all'identità.

[DescentScalar](../Level23/DescentScalar.lean) prova che se tutti i \(p_i\) su \(K\) commutano con i \(D_g\), esistono proiettori \(q_i\) su \(k\) e una matrice invertibile comune \(u\) su \(K\), tutti equivarianti, con

\[
u p_i=(q_i\otimes_k K)u \qquad\text{per ogni }i.
\]

La dimostrazione specializza la sottoalgebra di tipo finito generata dai coefficienti rilevanti. L'invertibilità del cambio di base si rileva tramite il determinante. Per un proiettore centrale nel commutante, la coniugazione lo lascia fisso. In questo caso il proiettore discende letteralmente e in modo unico. Si vedano `system_over_base`, `central_projector` e `only_trivial_base_change`.

## Due applicazioni in grado zero

* Per **ogni insieme finito con azione di un gruppo**, in caratteristica zero, [DescentFinite](../Level23/DescentFinite.lean) costruisce una proiezione equivariante su ogni sottorappresentazione di \(K^X\). Basta fare la media sull'immagine finita del gruppo. Il teorema `finite_set_descent` ne deduce la discesa su \(k\) algebricamente chiuso a meno di coniugio equivariante.
* Per un'azione che realizza **tutte le permutazioni** di un insieme finito di almeno due punti, [FamGeomDescent](../Level23/FamGeomDescent.lean) prova la discesa esatta su \(\mathbb Q\). Gli unici proiettori sono zero, identità, media e complemento della media. Questo copre ogni cubica della famiglia con \(m\) dispari. [FamGeomAll](../Level23/FamGeomAll.lean) identifica le realizzazioni semplici in rango uno e due e verifica l'irriducibilità su \(\overline{\mathbb Q}_\ell\) per ogni \(\ell\).

## Come passare dalle matrici ai cicli

Sia \(T:\operatorname{End}(X)\to M_d(k)\) l'omomorfismo di realizzazione adottato. Il passaggio richiede ipotesi distinte.

| Ipotesi | Contenuto preciso |
|---|---|
| `NilKernel` | Ogni endomorfismo mandato in zero è nilpotente. L'esponente può dipendere dall'endomorfismo. |
| `CycleClasses` | Ogni idempotente su \(k\) che commuta con tutti i \(D_g\) ammette una controimmagine tramite \(T\). La controimmagine iniziale può essere un endomorfismo qualsiasi. |
| `ModelsCommutant` | Le equazioni di commutazione definite su \(k\), estese a \(K\), descrivono esattamente il commutante della realizzazione. |

[DescentNil](../Level23/DescentNil.lean) usa il sollevamento degli idempotenti di Mathlib e dimostra che due sollevamenti completi dello stesso sistema sono coniugati da un'unità che si realizza nell'identità. [DescentSummands](../Level23/DescentSummands.lean) costruisce gli oggetti, le inclusioni, le retrazioni e il biprodotto in una categoria preadditiva in cui gli idempotenti si spezzano.

[DescentCriterion](../Level23/DescentCriterion.lean) combina i due passaggi. Il teorema `descend_decomposition` realizza il sistema di proiettori mediante una decomposizione di \(X\) con un cambio di base comune a tutti gli indici. La matrice può essere scelta in più modi. Per una realizzazione non nulla e semisemplice, sotto le ipotesi indicate, con biprodotti binari ed equivarianza delle immagini di \(T\), `indecomposable_iff_irreducible` dà

\[
 X\text{ indecomponibile}\quad\Longleftrightarrow\quad
 \rho_X\text{ irriducibile}.
\]

## Portata della reciprocità

[DescentReciprocity](../Level23/DescentReciprocity.lean) sostituisce l'ipotesi diretta di discesa del [teorema della v1.18](../Level23/HZeroConditional.lean) con le condizioni precedenti. `reciprocity_from_cycles` deduce, per un oggetto semplice, un unico costituente unitario nel dato isobarico fornito e le uguaglianze con lo spostamento \(w/2\).

**Resta condizionale la conclusione per i motivi generali.** Per applicarla in coomologia di grado positivo occorre fondare il modello del commutante, la disponibilità dei cicli, la nilpotenza, la semisemplicità e i dati automorfi e analitici richiesti. La categoria e il predicato di unitarietà sono parametri dell'enunciato. La v1.19.0 non importa una dimostrazione generale da `gln`.

Le verifiche di questi sette moduli e dei moduli geometrici sono incluse nel [protocollo comune](README.md).
