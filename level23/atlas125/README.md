# Reciprocità di Artin–Tate e spazi proiettivi · v1.23.0–v1.25.0

Ricerca privata di Claudio Mattioni con OpenAI Codex. Base [v1.22.0](../splitting122/README.md), commit locale `778ed3d`. Lean 4.35.0 e Mathlib. La revisione matematica umana indipendente è in attesa.

## Dalla cubica ai punti proiettivi

Per ogni intero positivo dispari \(m\), fissiamo
\[
 f_m(t)=t^3-t-m,\qquad 4-27m^2=a^2D,\qquad D<0\ \text{privo di fattori quadrati}.
\]
Indichiamo con \(F=\mathbb Q[t]/(f_m)\) il campo cubico, con \(L\) il suo campo di spezzamento e con \(E=\mathbb Q(\sqrt D)\) il sottocampo quadratico. Scriviamo \(N=|D|\). Il gruppo \(\operatorname{Gal}(L/\mathbb Q)\) è isomorfo a \(S_3\).

Il nuovo oggetto di studio è lo spazio proiettivo di dimensione arbitraria \(r\ge0\) su questi campi. Usiamo il modello intero su \(\mathcal O_B\), con \(B=E,F,L\). Su un campo finito \(K=\mathbb F_{p^n}\) i punti considerati sono le coppie
\[
 \left(\operatorname{Hom}_{\rm anelli}(\mathcal O_B,K)\right)\times\mathbb P^r(K).
\]
Il numero di queste coppie è \(c_{B,r,p}(n)\). La costruzione conserva i primi ramificati e i primi divisori dell'indice dell'ordine cubico.

**Per il campo sestico \(L\) si ottiene la stessa funzione zeta locale con tre calcoli differenti.** Il primo conta i punti. Il secondo calcola un determinante sulla rappresentazione di Galois graduata. Il terzo usa i fattori delle forme automorfe della [v1.22.0](../splitting122/SplittingFamily.lean). La loro coincidenza è verificata in Lean per ogni \(m,r,p\) e per ogni primo ausiliario \(\ell\ne p\).

| Tappa privata | Risultato | Ingresso alle prove |
|---|---|---|
| v1.23.0 | Reciprocità per qualunque irriducibile che si fattorizzi per il quoziente \(S_3\) fissato | [UniversalFamily](UniversalFamily.lean) |
| v1.24.0 | Tutte le potenze ciclotomiche, determinanti locali e confronto automorfo traslato | [TateFamily](TateFamily.lean) |
| v1.25.0 | Separazione dei pesi, prodotti globali, equazione funzionale e poli | [ProjectiveFamily](ProjectiveFamily.lean) |
| v1.25.0 | Determinante sull'inerzia assoluta, purezza e formula delle tracce | [FibreFamily](FibreFamily.lean) e [TraceFamily](TraceFamily.lean) |
| Linea B | Compatibilità delle realizzazioni di Artin–Tate in rango arbitrario | [Relazione](LineaB.md) e [CellArtTheorem](../Level23/CellArtTheorem.lean) |

## v1.23.0 · Il ruolo del quoziente di Galois

Fissiamo il campo di spezzamento \(L_m\) di \(t^3-t-m\) per un intero positivo dispari \(m\). Sia \(\rho\) una rappresentazione irriducibile di \(G_{\mathbb Q}\) su uno spazio \(V\) a coefficienti in un campo \(k\) di caratteristica zero. L'unica restrizione sull'azione è che il nucleo della mappa di restrizione a \(L_m\) agisca banalmente. Non occorre supporre che \(k\) sia algebricamente chiuso, che \(V\) sia di dimensione finita o che sia già dato da un proiettore.

* In `UniqArtRegular` la mappa dei coefficienti di matrice per un funzionale non nullo immerge \(V\) nelle funzioni sui sei punti geometrici. In `UniqArtClass`, `classify` e `rational_classification` danno un'unica classe fra banale, segno e standard. Ognuna ha un rappresentante fissato da un proiettore razionale. La discesa su \(\mathbb Q\) vale a meno di isomorfismo. Il campo di definizione di una specifica copia immersa può essere più grande.
* `UniqArtScalar` identifica \(K\otimes_k U\) con lo spazio generato dalle immagini delle funzioni di \(U\) per qualunque estensione dei coefficienti. Il teorema `reciprocity` in `UniqArtMatch` (spazio dei nomi `Level23.Artin.CubicFamily.Split.ArtinExtension`) sceglie i fattori e la rappresentazione automorfa prima di scegliere un'immersione. Per ogni \(k\hookrightarrow\mathbb C\), la verifica su \(\mathbb C\otimes_k V\) riguarda il determinante del Frobenius sugli invarianti d'inerzia, il conduttore e la parità. Per campi privi di immersioni complesse rimane disponibile il confronto sul modello razionale.
* `UniqArtPermutation` comprende ogni insieme finito con azione che si fattorizza attraverso il quoziente, con molteplicità arbitrarie. `finite_set` costruisce per un sottospazio irriducibile a coefficienti algebrici anche il proiettore sullo spazio originario e la sua discesa a un campo di numeri.
* In `UniqArtTrace`, `single_trace` prova che per due irriducibili **dello stesso quoziente** basta confrontare la traccia di una coniugazione complessa. I tre valori \(1,-1,0\) distinguono rispettivamente il carattere banale, il segno e il piano standard. `reciprocity_by_trace` collega il criterio al confronto automorfo.

Il campo di spezzamento è fissato dal parametro \(m\). Per esempio il criterio mediante la sola traccia della coniugazione complessa non confronta le forme di due cubiche con campi di spezzamento diversi. La [prova del criterio](../Level23/UniqArtTrace.lean) usa la [classificazione](../Level23/UniqArtClass.lean) per questo quoziente.

## v1.24.0 · Un solo partner automorfo per tutti i pesi

Sia \(\rho\) come nella v1.23.0, ora a coefficienti algebrici. Per ogni \(\ell\), ogni immersione dei coefficienti in \(\overline{\mathbb Q}_\ell\) e ogni \(j\ge0\), consideriamo
\[
 \rho_{\ell,j}(g)=\chi_\ell(g)^j\rho_\ell(g).
\]
Qui \(\chi_\ell\) è il carattere ciclotomico continuo di Mathlib. Nella convenzione del **Frobenius aritmetico** il suo valore sul Frobenius a \(p\ne\ell\) è \(p\). Il passaggio alla convenzione coomologica del Frobenius geometrico richiede di invertire il verso dell'azione e del twist. Il peso di questo pezzo è \(2j\).

Il teorema [tate124](TateFamily.lean) associa a \(\rho\) un unico tipo fra i tre della tabella, con lo stesso partner \(\pi\) prima di variare \(\ell\), l'immersione e \(j\). L'unicità dimostrata riguarda il tipo entro questa classificazione.

| Tipo | Partner unitario | Rango | Conduttore | Fattore gamma al peso \(2j\) |
|---|---|---:|---:|---|
| Costanti | Carattere banale | 1 | 1 | \(\Gamma_{\mathbb R}(s-j)\) |
| Segno | Carattere quadratico \(\chi_D\) | 1 | \(N\) | \(\Gamma_{\mathbb R}(s-j+1)\) |
| Standard | Rappresentazione cuspidale \(\pi_m\) della forma theta | 2 | \(N\) | \(\Gamma_{\mathbb C}(s-j)\) |

Se \(D_{\rho,p}(T)\) è il determinante reciproco iniziale, il nuovo è \(D_{\rho,p}(p^jT)\). [CellAdic](../Level23/CellAdic.lean) forma questo determinante sullo spazio \(\ell\)-adico fissato dall'inerzia assoluta **prima** di applicare un'immersione complessa. Il [cambio di campo](../Level23/CellScalar.lean) si basa sulla media sull'inerzia del quoziente finito. [CellConductor](../Level23/CellConductor.lean) dimostra che la parte di Swan è nulla per questa famiglia. [CellUniform](../Level23/CellUniform.lean) dimostra che tutti gli esponenti locali individuano lo stesso conduttore intero.

In [CellShift](../Level23/CellShift.lean) e [CellComparison](../Level23/CellComparison.lean) la continuazione è individuata dal prodotto di Eulero per \(\Re(s)>j+1\) e dal fattore all'infinito. Per ogni continuazione che soddisfa questi dati, in forma normale meromorfa si ha
\[
 \boxed{L_j(s)=L(s-j,\pi),\qquad \Lambda_j(s)=\Lambda(s-j,\pi).}
\]
Il completamento usa il conduttore alla variabile unitaria \(N_\pi^{(s-j)/2}\). La convenzione \(N_\pi^{s/2}\) comporterebbe il fattore costante aggiuntivo \(N_\pi^{j/2}\). La traccia della coniugazione complessa è moltiplicata per \((-1)^j\). La parità impiegata nelle gamma traslate è quella iniziale, tenendo conto del tipo \((j,j)\).

## v1.25.0 · La rappresentazione graduata e la formula delle tracce

Sui sei punti geometrici di \(\operatorname{Spec}L\) usiamo la rappresentazione regolare \(H\) della v1.22.0. Il modello di Artin–Tate per lo spazio proiettivo su \(L\) è
\[
 V_{m,r,\ell}=\bigoplus_{j=0}^r H_{\overline{\mathbb Q}_\ell}\otimes\chi_\ell^j .
\]
La costruzione è esplicita sul prodotto finito di spazi vettoriali. [projective125](ProjectiveFamily.lean) attribuisce a **ogni** parte irriducibile un unico indice \(j\) e un unico tipo. [CellTransport](../Level23/CellTransport.lean) trasferisce il confronto al sottospazio dato. Il [risultato di purezza](../Level23/CellPurity.lean) dà \(|\sigma(\alpha)|=p^j\) per ogni autovalore di Frobenius sugli invarianti d'inerzia e ogni immersione complessa. Una potenza di Frobenius elimina l'azione a immagine finita, lasciando uno scalare.

## Separazione dei pesi di Tate

[CellGraded](../Level23/CellGraded.lean) considera una rappresentazione \(\rho\) di \(G_{\mathbb Q}\) a immagine finita, su un campo \(k\) di caratteristica zero con un omomorfismo \(\mathbb Z_\ell\to k\). Sul prodotto finito \(V^{r+1}\) l'azione sulla coordinata \(j\) è \(\rho\,\chi_\ell^j\), dove \(\chi_\ell\) è il carattere ciclotomico nella convenzione del Frobenius aritmetico. Non si richiede che \(\rho\) sia irriducibile.

Il teorema `scalar_frobenius` sceglie un primo \(p>\ell\) e un sollevamento \(g\) del Frobenius. Elevando \(g\) alla potenza \(n\) pari all'ordine dell'immagine di \(\rho\), l'azione sulla coordinata \(j\) diventa la moltiplicazione per \(p^{nj}\). Questi scalari sono distinti al variare di \(j\).

In [CellGradedSimple](../Level23/CellGradedSimple.lean) il teorema `graded_simple` dimostra che **ogni sottorappresentazione irriducibile è contenuta in una sola coordinata**. Una sua proiezione non nulla è iniettiva per irriducibilità. Su questa coordinata l'azione di \(g^n\) determina lo scalare per tutta la sottorappresentazione, dunque tutte le altre proiezioni sono nulle. Si ottiene un isomorfismo con la torsione \(\chi_\ell^j\) di una sottorappresentazione irriducibile di \(\rho\). Il peso \(2j\) è unico anche quando la stessa costituente di \(\rho\) ha molteplicità maggiore di uno.

[CellGradedSplit](../Level23/CellGradedSplit.lean) dimostra una proprietà di tutti i sottospazi stabili \(W\). Tramite interpolazione polinomiale nell'operatore \(g^n\), `isolate` annulla le coordinate diverse da \(j\) lasciando invariata la coordinata \(j\). Il vettore così ottenuto appartiene ancora a \(W\). Segue da `graded_split` che \(W\) è il prodotto delle sue proiezioni sui singoli pesi.

Per un primo \(Q\) di \(\overline{\mathbb Q}\) sopra \(p\) e qualunque sollevamento \(g\) del Frobenius aritmetico, sia \(T_g\) l'operatore su \(V_{m,r,\ell}^{I_Q}\). [CellRegular](../Level23/CellRegular.lean) ricompone le due rette e le due copie del piano. [CellDirectGraded](../Level23/CellDirectGraded.lean) passa al prodotto su tutti i pesi. I teoremi [point_determinant125](FibreFamily.lean) e [point_trace125](TraceFamily.lean) forniscono in particolare
\[
 \boxed{\operatorname{tr}(T_g^n)=c_{L,r,p}(n)\quad(n\ge1).}
\]
Questa uguaglianza vale nel campo \(\overline{\mathbb Q}_\ell\). La [dimostrazione](../Level23/CellDirectTrace.lean) usa la derivata logaritmica del determinante e la serie matriciale \(\sum_{n\ge0}T_g^{n+1}X^n\). Non richiede una base di autovettori.

## Il fattore locale dello spazio proiettivo

[CellProjCount](../Level23/CellProjCount.lean) usa lo spazio proiettivo di Mathlib, definito come l'insieme delle rette di \(K^{r+1}\). Per ogni campo finito \(K\) di cardinalità \(p^k\), il lemma `card_product` moltiplica il numero di punti del primo fattore per \(\sum_{j=0}^r p^{kj}\).

[CellProjSeries](../Level23/CellProjSeries.lean) definisce in \(\mathbb C[[T]]\) la funzione zeta locale di una successione di conteggi \(c\) mediante l'esponenziale formale
\[
 Z_c(T)=\exp\left(\sum_{k\ge1} c(k)T^k/k\right).
\]
Il teorema `Denominator.zeta` riconosce il denominatore \(D\) tramite le due condizioni \(D(0)=1\) e \(D'+D\sum_{k\ge1}c(k)T^{k-1}=0\). Infatti la derivata del prodotto \(Z_c D\) è nulla e il termine costante è uno.

[CellProjZeta](../Level23/CellProjZeta.lean) applica il criterio a \(g\) punti chiusi di grado \(f>0\). In grado di estensione \(k>0\) si ottengono \(gf\) punti se \(f\mid k\), zero altrimenti. Per il prodotto con lo spazio proiettivo il teorema `zeta` dà
\[
 Z(T)\prod_{j=0}^{r}\bigl(1-(p^jT)^f\bigr)^g=1.
\]
La prova usa espansione e riscalamento della serie geometrica. Vale a ogni ordine della serie formale.

[CellProjProduct](../Level23/CellProjProduct.lean) elimina l'ipotesi sui gradi dei punti chiusi. Per una successione arbitraria di insiemi finiti \(A_k\) e campi finiti di cardinalità \(p^k\) per \(k>0\), il teorema `zeta_arbitrary` dà
\[
 Z_{A\times\mathbb P^r}(T)=\prod_{j=0}^{r} Z_A(p^j T).
\]
Per convenzione la successione è definita anche in zero. Il lemma `localZeta_congr` garantisce che il valore scelto in zero è irrilevante. Questi teoremi riguardano il conteggio dei punti e le serie formali. Il confronto con la coomologia étale di un fibrato proiettivo richiederebbe un ulteriore teorema geometrico.

## Un criterio finito per ogni campo di numeri

Sia \(B\) un campo di numeri arbitrario. Indichiamo con \(f_I\) il grado residuo di un ideale primo \(I\) sopra \(p\). Il teorema `Level23.Cell.General.local_zeta` in [CellGeneral](../Level23/CellGeneral.lean) dimostra, anche ai primi ramificati,
\[
 Z_{\mathbb P^r_{\mathcal O_B},p}(T)
 \prod_{I\mid p}\prod_{j=0}^{r}\bigl(1-(p^jT)^{f_I}\bigr)=1 .
\]
I punti contati sono le coppie formate da un omomorfismo \(\mathcal O_B\to\mathbb F_{p^k}\) e da un punto dello spazio proiettivo su \(\mathbb F_{p^k}\).

[CellProjRecover](../Level23/CellProjRecover.lean) e [CellRecovery](../Level23/CellRecovery.lean) forniscono il converso. Fissati \(p\) ed \(r\), per due campi di numeri \(B,B'\) sono equivalenti

1. l'uguaglianza dei conteggi per \(1\le k\le \max([B:\mathbb Q],[B':\mathbb Q])\),
2. l'uguaglianza dei polinomi locali,
3. l'uguaglianza dei multinsiemi dei gradi residui sopra \(p\).

I teoremi si chiamano `finite_test`, `denominator_iff` e `finite_polynomial` nello spazio dei nomi `Level23.Cell.General`. Dividendo il conteggio per il fattore proiettivo positivo, si ricava \(\sum_{d\mid k} d\,m_d\), con \(m_d\) uguale alla molteplicità del grado \(d\). L'induzione sui gradi recupera ogni \(m_d\). L'identità \(\sum_I e_I f_I=[B:\mathbb Q]\) garantisce il limite finito indicato. Gli indici di ramificazione \(e_I\) non sono determinati individualmente da questo test.

## Semplicità dopo torsione

[CellTwistSimple](../Level23/CellTwistSimple.lean) tratta una suriezione di gruppi \(q:H\to G\), una rappresentazione \(\rho\) su un campo \(k\) e un carattere \(\chi:H\to k^\times\). Il teorema `twist_irreducible_iff` mostra che \(h\mapsto \chi(h)\rho(q(h))\) è irriducibile se e solo se lo è \(\rho\). La corrispondenza `twistLattice` identifica tutti i sottospazi stabili e `twist_commutes_iff` conserva gli operatori di intreccio tra due rappresentazioni sottoposte alla stessa torsione. Non occorre imporre la dimensione finita.

## Equazione funzionale e identità globali

Per \(B=E,F,L\), [CellGlobal](../Level23/CellGlobal.lean) parte dai denominatori dei conteggi. Per \(\Re(s)>r+1\) il prodotto di Eulero converge e dà
\[
 Z_{B,r}(s)=\prod_{j=0}^r\zeta_B(s-j),\qquad
 \widehat Z_{B,r}(s)=\prod_{j=0}^r\Lambda_B(s-j).
\]
Qui \(\Lambda_B\) è la zeta di Dedekind completata. [CellProduct](../Level23/CellProduct.lean) dimostra che la riflessione scambia gli indici \(j\) e \(r-j\). La continuazione meromorfa è unica e soddisfa
\[
 \widehat Z_{B,r}(r+1-s)=\widehat Z_{B,r}(s).
\]
Per il campo di spezzamento il prodotto è
\[
 Z_{L,r}(s)=
 \prod_{j=0}^r\zeta(s-j)L(s-j,\chi_D)L(s-j,\pi_m)^2 .
\]
[product125](ProjectiveFamily.lean) esprime l'uguaglianza ordinaria e quella completata attraverso i germi meromorfi in tutti i punti, inclusi i poli. Il quadrato conta le due copie del piano standard. Il teorema `brauer` verifica anche
\[
 Z_{L,r}(s)\left(\prod_{j=0}^{r}\zeta(s-j)\right)^2
    = Z_{E,r}(s)Z_{F,r}(s)^2
\]
e l'analoga relazione con le funzioni completate.

**Un esempio al primo ramificato.** Prendiamo \(m=1\), \(p=23\) e \(r=1\). Il campo \(L\) ha tre primi di grado residuo uno sopra 23, tutti con indice di ramificazione due. Le coppie di punti sono \(3(1+23^n)\) su \(\mathbb F_{23^n}\), dunque 72 su \(\mathbb F_{23}\). Il denominatore è \((1-T)^3(1-23T)^3\). Sul piano globale la completata è \(\Lambda_L(s)\Lambda_L(s-1)\) e ha un polo doppio in \(s=1\).

### Ordine dei poli e coefficienti principali

Scriviamo \(\Lambda_L(s)\) per la zeta completata del campo sestico, con la normalizzazione della v1.22.0, e
\[
 Z_r(s)=\prod_{j=0}^r\Lambda_L(s-j),\qquad
 A_r=4h_LR_L\prod_{n=2}^{r+1}\Lambda_L(n).
\]
Il prodotto vuoto vale uno. Il teorema `shifts_order` in `CellPoles` determina l'ordine meromorfo ad ogni intero naturale. `shifts_regular` esclude ulteriori poli in tutto il piano. I poli semplici sono \(0\) e \(r+1\), con residui rispettivamente \(-A_r\) e \(A_r\) per `residue_left` e `residue_right` in `CellPolesResidue`. Il teorema `outer_nonzero` verifica \(A_r\ne0\).

In ogni intero \(1\le i\le r\) il polo è doppio. `interior_leading` in `CellPolesInterior` dà
\[
 \lim_{s\to i}(s-i)^2 Z_r(s)=-A_{i-1}A_{r-i}\ne0.
\]
Il limite si ottiene dividendo il prodotto subito prima di \(j=i\). Il primo gruppo ha il suo polo destro e il secondo il suo polo sinistro in \(i\). La prova usa il residuo della zeta di Riemann completata, la formula delle classi e la non nullità di \(\Lambda_L(n)\) per \(n\ge2\), ricavata dalla serie degli ideali e dal contributo dell'ideale unità. Tutte le affermazioni ai poli riguardano il comportamento su intorni puntati.

## Portata rispetto al problema di Baez

Il passaggio dal grado zero ai pesi \(2j\) è provato nel **modello di Artin–Tate**. La corrispondenza si applica ai sottospazi irriducibili del modello e l'azione totale soddisfa la formula delle tracce ricavata dai punti del modello intero. Le componenti di peso positivo sono twist di rappresentazioni di Artin a immagine finita.

Il progetto non costruisce un funtore generale di coomologia étale né dimostra il teorema del fibrato proiettivo per tale funtore. L'identificazione canonica di questo modello con i gruppi di coomologia così costruiti rimane da formalizzare. Rimangono aperti il confronto cristallino quando \(p=\ell\), la costruzione automorfa generale in rango arbitrario e i motivi di peso positivo esterni alla classe di Artin–Tate. L'enunciato universale della [prima parte del problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/) rimane quindi aperto in questo progetto.

La [linea B](LineaB.md) tratta le potenze ciclotomiche delle rappresentazioni di Artin in ogni rango. I suoi risultati sono locali e di compatibilità. L'adattatore nativo di `constantterm/gln` resta separato. Come indicato nel [rapporto della v1.22.0](../splitting122/verifica.txt), richiede un ambiente Lean 4.34.1 e importazioni che qui non sono compilate. Le prove presentate non dipendono da quell'adattatore. La teoria dei campi di classe proviene dalla base HeckeArtin già verificata.

## Controlli numerici indipendenti

Lo [script Python](check_projective.py) usa aritmetica intera e la sola libreria standard. Riprende le basi integrali delle versioni 1.21 e 1.22. Per \(A=\mathcal O_B/p\mathcal O_B\), il numero degli omomorfismi in \(\mathbb F_{p^k}\) è calcolato come dimensione su \(\mathbb F_p\) del quoziente
\[
 A/(x^{p^k}-x\mid x\in A).
\]
In ogni componente locale l'ideale contiene i nilpotenti, poiché \(1-x^{p^k-1}\) è invertibile quando \(x\) è nilpotente. Sopravvivono esattamente i campi residui il cui grado divide \(k\). Si calcola la dimensione del quoziente con l'eliminazione di Gauss, senza usare i gradi residui come dati iniziali.

Il conteggio proiettivo utilizza le orbite dei vettori non nulli per moltiplicazione scalare. In 16 casi piccoli le orbite sono state enumerate direttamente. L'esponenziale formale \(Z=\exp(\sum_{k\ge1} c_k T^k/k)\) viene calcolato con la ricorrenza \(nZ_n=\sum_{k=1}^n c_k Z_{n-k}\), controllando che ogni divisione sia esatta. Il prodotto col polinomio di Eulero deve dare uno fino all'ordine 32, superiore al grado massimo 30 dei polinomi considerati.

I [risultati](numerics.txt) coprono 23 parametri e 349 coppie \((m,p)\) con \(p\le43\) oppure divisore del discriminante del polinomio. Le 39 coppie ramificate e le 8 con primo divisore dell'indice si sovrappongono per \((483,13)\). Sui tre campi \(E,F,L\) e per \(r=0,1,2,4\), sono riusciti tutti i 4.188 controlli di recupero dei gradi residui, di prodotto dei fattori di Eulero e di composizione delle torsioni di Tate. Sono stati inoltre confrontati 134.016 conteggi di punti, altrettanti coefficienti della serie formale e 1.396 identità locali di Brauer.

## Ripetere le verifiche

L'archivio dei sorgenti include le prove e i controlli del progetto. L'archivio completo aggiunge le due esportazioni storiche di prova conservate nel progetto. Per questo risultato si usa la parte di teoria dei campi di classe di HeckeArtin. L'esportazione separata sulla funzione zeta non serve per la v1.25.0. Lean e le dipendenze di Mathlib si installano separatamente. La versione nel manifesto Lake resta quella della base pubblica v1.9.0 per conservarne le impronte originali. La tappa privata v1.25.0 è identificata da `atlas125` e dal commit locale.

Usare Lean 4.35.0, Python 3 e le dipendenze fissate nel manifesto. La ricostruzione delle prove esterne richiede anche Zstandard, un compilatore C compatibile con Lean e spazio per i file temporanei. Dalla cartella estratta `level23`, per ricostruire la base da zero eseguire

```sh
set -e
for f in SHA256SUMS research/SHA256SUMS private23/SHA256SUMS unitary23/SHA256SUMS principal23/SHA256SUMS hzero23/SHA256SUMS family119/SHA256SUMS uniform120/SHA256SUMS geometric121/SHA256SUMS splitting122/SHA256SUMS atlas125/SHA256SUMS
do
  sha256sum --quiet -c "$f"
done
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
python3 -B private23/verify_native.py --jobs 2
python3 -B unitary23/verify.py --jobs 2
python3 -B principal23/verify.py --jobs 2
python3 -B hzero23/verify.py --jobs 2
python3 -B family119/verify.py --jobs 2
python3 -B uniform120/verify.py --jobs 3
python3 -B geometric121/verify.py --jobs 3
python3 -B splitting122/verify.py --jobs 3
```

Con la base v1.22.0 già compilata si inizia da qui.

```sh
python3 -B atlas125/verify.py --jobs 3
```

Lo [script](verify.py) ricompila i [57 moduli](modules.txt) e [l'aggregatore](../Level23ArtinTate.lean) trattando gli avvisi come errori. Esegue l'[audit delle dipendenze assiomatiche](Inspect.lean), il [secondo passaggio nel kernel](Replay.lean) e i test numerici. L'opzione `--audit-only` ripete i controlli con gli oggetti già compilati.

Per chiudere l'ipotesi di teoria dei campi di classe della famiglia usare cartelle di lavoro nuove. Con l'archivio completo eseguire

```sh
(cd ../exports && sha256sum --quiet -c SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst --work ../cft125
python3 -B family119/verify_external.py --cft ../cft125 --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft125 --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft125 --family ../family-proof --uniform ../uniform-proof --work ../geometric-proof
python3 -B splitting122/verify_external.py --cft ../cft125 --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
python3 -B atlas125/verify_external.py --cft ../cft125 --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
```

Con i soli sorgenti omettere il controllo di `exports` e l'opzione `--export` con il suo argomento. Lo script recupera dal MIT l'esportazione richiesta e ne verifica l'impronta. Con una directory HeckeArtin già verificata, il percorso alternativo è

```sh
python3 -B private23/verify_cft.py --reuse /percorso/HeckeArtin --work ../cft125
python3 -B family119/verify_external.py --cft ../cft125 --ha /percorso/HeckeArtin --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft125 --ha /percorso/HeckeArtin --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft125 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof --work ../geometric-proof
python3 -B splitting122/verify_external.py --cft ../cft125 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
python3 -B atlas125/verify_external.py --cft ../cft125 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
```

La teoria dei campi di classe deriva da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il [protocollo precedente](../research/README.md) descrive la ricostruzione di HeckeArtin. I controlli della v1.25.0 riusano questa base già verificata. Il [rapporto](verifica.txt) distingue i controlli ripetuti in questa versione e quelli ereditati.

## Esiti delle verifiche

L'[audit principale](audit.txt) elenca 451 dichiarazioni con nome nei 57 moduli. L'[audit conclusivo](audit_external.txt) aggiunge 13 teoremi della famiglia in cinque moduli. I **464 nomi distinti** dipendono al più da `propext`, `Classical.choice` e `Quot.sound`.

Il [secondo controllo nel kernel](replay.txt) comprende 732 costanti dei 57 moduli, incluse quelle private e ausiliarie. Il conteggio si sovrappone al primo audit. Lo [script per i cinque moduli conclusivi](verify_external.py) li ha ricompilati e verificati con `leanchecker`. I [test esatti](numerics.txt) hanno confrontato 134.016 conteggi di punti e altrettanti coefficienti della funzione zeta, senza discrepanze. Il [registro](verifica.txt) riporta i conteggi per versione, i controlli sulla base e i risultati delle singole esecuzioni.
