# Linea B · Dati locali e criterio di irriducibilità in ogni rango

Questo sviluppo privato della v1.22.0 comprende due risultati incondizionati e una deduzione automorfa condizionale. I 22 moduli sono riuniti in [SplBridge](../Level23/SplBridge.lean). La [v1.21.0](../geometric121/LineaB.md) aveva già costruito la discesa di una rappresentazione di Artin a un proiettore geometrico definito su un campo di numeri.

## I dati locali in ogni rango

[**artin_compatible**](../Level23/SplBridgePackage.lean) parte da una rappresentazione irriducibile, continua, a immagine finita di \(G_{\mathbb Q}\) su uno spazio non nullo a coefficienti in un campo algebricamente chiuso di caratteristica zero. La topologia dello spazio degli endomorfismi è \(T_1\). Si ottengono il campo galoisiano \(L\) fissato dal nucleo, un campo di coefficienti \(E\) e un proiettore assolutamente primitivo \(P\) sulle funzioni sui punti geometrici di \(\operatorname{Spec}L\). Una realizzazione di questo proiettore restituisce la rappresentazione iniziale a meno di isomorfismo equivariante. [onQuotient](../Level23/SplBridgeQuotient.lean) trasporta la matrice del proiettore al quoziente finito \(\operatorname{Gal}(L/\mathbb Q)\).

Per ogni primo razionale \(p\) si costruisce **un unico polinomio in \(E[T]\)**. Per ogni primo \(\mathfrak P\) di \(L\) sopra \(p\), ogni sollevamento \(g\) del Frobenius aritmetico e ogni immersione \(j:E\to K\) in un campo di caratteristica zero, [all_lifts](../Level23/SplBridgeNumberField.lean) identifica il polinomio esteso a \(K\) con
\[
  \det(1-T\,\rho_j(g)\mid V_j^{I_{\mathfrak P}}).
\]
Il risultato comprende i primi ramificati e le realizzazioni \(\ell\)-adiche. La prova usa [la media](../Level23/SplBridgeProjection.lean) sull'immagine finita dell'inerzia nel gruppo delle permutazioni. Composta con \(P\), essa proietta sugli invarianti effettivi. [L'identità di Sylvester](../Level23/SplBridgeSylvester.lean) consente di calcolare il determinante nella rappresentazione ambiente. [Il cambio dei coefficienti](../Level23/SplBridgeChange.lean) preserva il polinomio e le dimensioni fisse. La [coniugazione dei sottogruppi](../Level23/SplBridgeConjugate.lean) tratta il cambio di primo sopra \(p\).

[La terminazione della filtrazione inferiore](../Level23/SplBridgeRamification.lean) segue dall'intersezione di Krull e dalla finitezza del gruppo di Galois. [SplBridgeSwan](../Level23/SplBridgeSwan.lean) dimostra che la somma di Swan ha supporto finito, che l'esponente razionale di Artin è indipendente dai coefficienti e dal primo sopra \(p\), e che un dato intero è il conduttore per una realizzazione complessa se e solo se lo è per tutte. L'esistenza di un conduttore intero in piena generalità richiede ancora l'integralità degli esponenti.

[all_parities](../Level23/SplBridgeArch.lean) produce due interi \(a,b\), con \(a+b=n\), tali che il polinomio caratteristico della coniugazione complessa è \((T-1)^a(T+1)^b\) per ogni immersione archimedea di \(L\) e ogni realizzazione dei coefficienti. La prova identifica \(a\) con la dimensione degli invarianti del sottogruppo generato dall'involuzione.

## Un criterio finito sui caratteri

Per una funzione \(f:G\to k\), indichiamo con \(T(f)\) lo spazio generato dalle funzioni \(h\mapsto f(gh)\) per \(g\in G\). Se \(\rho\) è una rappresentazione di dimensione \(n>0\) su un campo algebricamente chiuso, il [criterio di irriducibilità](../Level23/SplBridgeConverse.lean) è
\[
  \rho\ \text{irriducibile}
  \quad\Longleftrightarrow\quad
  \dim_k T(\operatorname{tr}\rho)=n^2.
\]
Qui il gruppo può essere infinito. La [densità di Jacobson e il lemma di Schur](../Level23/SplBridgeDensity.lean) danno l'intera algebra degli endomorfismi come immagine dell'algebra del gruppo nel caso irriducibile. La [non degenerazione della forma traccia](../Level23/SplBridgeRank.lean) dà la dimensione esatta. Nel verso opposto la dimensione massima forza l'algebra generata ad agire come tutti gli endomorfismi.

Il risultato si applica a un multinsieme di contributi \(f_i\) di ranghi positivi \(r_i\) su un campo algebricamente chiuso di caratteristica zero. Si chiede \(f_i(1)=r_i\) e \(\dim T(f_i)\le r_i^2\), condizioni verificate per il carattere di qualunque rappresentazione di rango \(r_i\). Se \(\operatorname{tr}\rho=\sum_i f_i\), allora \(n=\sum_i r_i\) e
\[
  n^2\le\sum_i r_i^2\le\left(\sum_i r_i\right)^2=n^2.
\]
L'uguaglianza è possibile soltanto per [un singolo termine](../Level23/SplBridgeSingleton.lean), anche contando con molteplicità.

[finite_test](../Level23/SplBridgeCriterion.lean) mostra che basta verificare l'identità in \(1\) e nei prodotti \(s_i s_j\) di una famiglia di \(n^2\) elementi scelti una volta per tutte a partire da \(\rho\). Le [matrici delle sonde](../Level23/SplBridgeTests.lean) formano una base degli endomorfismi. Il limite \(n^4+1\) conta gli elementi del gruppo su cui valutare l'identità. Convertirli in un elenco di primi con Frobenius assegnato richiederebbe un ulteriore argomento aritmetico. Lo stesso modulo dimostra una variante per funzioni di classe continue con confronto su un insieme denso di classi di coniugio.

## L'estrazione automorfa resta condizionale

[**isobaric_euler**](../Level23/SplBridge.lean) applica il criterio finito alla realizzazione complessa di una parte assolutamente primitiva di grado zero. La verifica sui prodotti usa il coefficiente lineare di prodotti di polinomi con termine costante uno. Per i polinomi \(\det(1-T\rho_i(g))\), [determinant_bound](../Level23/SplBridgeEulerTest.lean) verifica le condizioni richieste usando il negativo del coefficiente lineare.

Rispetto all'interfaccia precedente, la [nuova deduzione](../Level23/SplBridgeWeight.lean) ricava il rango totale e la cardinalità uno dai dati di traccia. Non occorre più assumere l'equivalenza fra cardinalità uno e irriducibilità. Rimangono da produrre i contributi che soddisfano i vincoli sulle tracce e il confronto isobarico. Quest'ultimo richiede le forme e i loro dati analitici, il confronto dei fattori locali e del conduttore con tutte le realizzazioni, l'unitarietà dopo normalizzazione, la compatibilità del twist, i poli e i parametri gamma. I polinomi per il test sono dati espliciti del criterio. Il loro legame con contributi automorfi individuali in casi generali richiede una costruzione ulteriore.

Sotto queste ipotesi si ottiene [Common](../Level23/GeoWeight.lean), con una sola costituente per l'immersione scelta, tutti i posti dei coefficienti compatibili e le due identità meromorfe. La deduzione usa le firme parametriche locali. L'importazione nativa di `gln` richiede ancora l'ambiente e le dipendenze descritti nel [rapporto precedente](../geometric121/LineaB.md). La costruzione di forme automorfe in ogni rango e la coomologia di grado positivo rimangono aperte nel progetto.
