# Reciprocità nei campi di spezzamento delle cubiche · v1.22.0

Quaderno privato di Claudio Mattioni con OpenAI Codex. Dimostrazioni in Lean 4.35.0 e Mathlib. Revisione matematica umana indipendente in attesa.

## Che cosa cambia passando da tre a sei punti

Sia \(m\) un intero positivo dispari. Poniamo
\[
 f_m(t)=t^3-t-m,\qquad 4-27m^2=a^2D,\qquad D<0\text{ privo di fattori quadrati},\quad N=|D|.
\]
Indichiamo con \(F=\mathbb Q[t]/(f_m)\) il campo cubico, con \(L\) il suo campo di spezzamento e con \(E=\mathbb Q(\sqrt D)\) il sottocampo quadratico. Nel codice si chiamano rispettivamente `Geom.F m`, `L m` ed `E m`. Il gruppo \(\operatorname{Gal}(L/\mathbb Q)\) è isomorfo a \(S_3\).

La [v1.21.0](../geometric121/README.md) trattava le funzioni sui tre punti geometrici di \(\operatorname{Spec} F\). La nuova versione studia le funzioni sui **sei** punti geometrici di \(\operatorname{Spec} L\). Nel modello dei motivi di Artin questo è \(H^0\) con l'azione di Galois per trasporto degli argomenti. La [costruzione dello schema](../Level23/SplScheme.lean) include un’immersione chiusa nella retta proiettiva, ottenuta da un elemento primitivo. La mappa strutturale è finita, étale, propria e liscia di dimensione relativa zero.

Il teorema [**splitting_h0_reciprocity**](SplittingFamily.lean) parte da un qualsiasi sottospazio irriducibile \(W\) di questo \(H^0\) su \(\overline{\mathbb Q}\). Costruisce un proiettore, dati aritmetici e una rappresentazione automorfa cuspidale unitaria \(\pi_W\) di \(\mathrm{GL}_{\dim W}(\mathbb A_{\mathbb Q})\). Per ogni immersione \(\iota:\overline{\mathbb Q}\hookrightarrow\mathbb C\), con la stessa \(\pi_W\), valgono le identità meromorfe
\[
 \boxed{L(W_\iota,s)=L(s,\pi_W),\qquad \Lambda(W_\iota,s)=\Lambda(s,\pi_W).}
\]
Il grado coomologico è zero. Il parametro \(s\) rimane invariato anche quando il modello di rango due deriva da una forma modulare di peso uno.

La [decomposizione regolare](../Level23/SplIrrep.lean) è
\[
 H^0(\operatorname{Spec}L)\simeq \mathbf 1\oplus\mathrm{sgn}\oplus V\oplus V.
\]

| Tipo | Rango | Molteplicità | Rappresentazione automorfa | Conduttore | Fattore reale |
|---|---:|---:|---|---:|---|
| Costanti | 1 | 1 | Carattere banale | 1 | \(\Gamma_{\mathbb R}(s)\) |
| Segno | 1 | 1 | Carattere quadratico \(\omega_D\) | \(N\) | \(\Gamma_{\mathbb R}(s+1)\) |
| Piano standard \(V\) | 2 | 2 | Rappresentazione di Petersson \(\pi_m\) | \(N\) | \(\Gamma_{\mathbb C}(s)\) |

La molteplicità due ha una conseguenza concreta. Ogni grafico
\[
 V_t=\{(v,tv):v\in V\}\subset V\oplus V,\qquad
 V_\infty=\{(0,v):v\in V\}
\]
è un piano irriducibile. [all_simple](../Level23/SplParameter.lean) dimostra che **questi sono tutti i piani**, senza ripetizioni, per \(t\in\mathbb P^1(\overline{\mathbb Q})\). [all_planes](SplittingFamily.lean) sceglie una sola rappresentazione \(\pi_m\) per tutti loro. Il quadrato nella fattorizzazione della zeta conta la molteplicità nella somma diretta.

## Come funziona la prova geometrica

1. [SplPoints](../Level23/SplPoints.lean) identifica le immersioni di \(L\) nei numeri algebrici con le sei permutazioni mediante una numerazione delle radici. [SplBlocks](../Level23/SplBlocks.lean) dimostra l'inversione esplicita per mezzo dell'identità \(1+\mathrm{sgn}(g)+2\operatorname{tr}V(g)=6\mathbf1_{g=1}\). [SplFourier](../Level23/SplFourier.lean) trasporta la decomposizione alle funzioni sui punti geometrici e ne verifica la compatibilità con i coefficienti.
2. Ogni sottospazio semplice ha una proiezione non nulla su almeno uno dei quattro addendi. [SplProjection](../Level23/SplProjection.lean) prova che tale proiezione è un isomorfismo. Il [lemma di Schur](../Level23/SplClassify.lean) determina il rapporto delle due proiezioni standard. Il caso in cui la prima è nulla dà il punto all'infinito.
3. [SplProjector](../Level23/SplProjector.lean) sceglie per il grafico finito il proiettore \((x,y)\mapsto(x,tx)\), e per l'infinito \((x,y)\mapsto(0,y)\). Il parametro classifica le immagini. Proiettori differenti possono avere la stessa immagine. [splitting_cycles](SplittingFamily.lean) ammette qualunque proiettore primitivo equivariante nella descrizione per orbite di coppie.
4. [descends_iff](../Level23/SplSlope.lean) determina il campo di definizione del singolo piano. Lungo un’immersione \(i:k\to K\), il piano \(V_t\) su \(K\) proviene dall'immagine di un proiettore su \(k\) se e solo se \(t\in i(k)\). Per esempio \(V_{\mathrm i}\) non discende a \(\mathbb Q\) come sottospazio, anche se la sua classe di isomorfismo ha un modello razionale. Per un parametro algebrico finito il campo minimo è \(\mathbb Q(t)\).
5. [SplRealizations](../Level23/SplRealizations.lean) costruisce una discesa su un campo di numeri con un proiettore comune per le realizzazioni complesse e \(\ell\)-adiche. [Match](../Level23/SplMatch.lean) calcola il polinomio reciproco del Frobenius sugli invarianti d'inerzia della realizzazione complessa, la parità e il conduttore di Artin. La rappresentazione del quoziente finito su tale sottospazio è unica.

**Estensione ai sottocampi.** [subfield_reciprocity](SplittingFamily.lean) vale per ogni campo di numeri \(B\) dotato di un’immersione \(B\hookrightarrow L\). La [restrizione dei punti](../Level23/SplSubfield.lean) è suriettiva, quindi la composizione delle funzioni è iniettiva e commuta con Galois e con il cambio dei coefficienti. [SplTransfer](../Level23/SplTransfer.lean) ritrasporta i dati aritmetici sul sottospazio originario di \(H^0(\operatorname{Spec} B)\). Questo comprende \(\mathbb Q\), il campo quadratico, tutti i campi cubici coniugati e lo stesso \(L\).

## Il carattere segno

Il determinante del piano standard è il carattere segno. [SplSign](../Level23/SplSign.lean) ne determina l'azione sugli invarianti d'inerzia e il conduttore per tutti i primi. Sul lato automorfo [SplCharacter](../Level23/SplCharacter.lean) usa il vero carattere centrale idelico della forma theta della famiglia. Lo spazio è una retta e la condizione cuspidale per \(\mathrm{GL}_1\) è vacua. Il carattere è unitario, di ordine due, dispari al posto reale. Il livello è l'unico intero positivo rilevato dai suoi esponenti locali.

[SplOmega](../Level23/SplOmega.lean) identifica questo carattere con il carattere quadratico primitivo di Dirichlet \(\chi_D\) a livello dei fattori. [SplAnalytic](../Level23/SplAnalytic.lean) usa direttamente le funzioni di Dirichlet di Mathlib. La convenzione è
\[
 \Lambda(s,\chi_D)=N^{s/2}\Gamma_{\mathbb R}(s+1)L(s,\chi_D),\qquad
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2).
\]
Il [calcolo della somma di Gauss](../Level23/SplSignGauss.lean) fissa la fase \(i\sqrt N\). Ne seguono il [numero di radice \(+1\)](../Level23/SplSignReflection.lean) e la simmetria \(s\leftrightarrow1-s\). [SplSignEndpoint](../Level23/SplSignEndpoint.lean) e [SplZetaClass](../Level23/SplZetaClass.lean) danno
\[
 L(0,\chi_D)=\Lambda(0,\chi_D)=\Lambda(1,\chi_D)=h_E,
 \qquad L(1,\chi_D)=\frac{\pi h_E}{\sqrt N}.
\]
[SplSignBoundary](../Level23/SplSignBoundary.lean) tratta gli zeri banali e dimostra che tutti gli zeri della completata hanno \(0<\Re(s)<1\). La posizione sulla retta critica rimane fuori dalla portata di questo risultato.

## Gli ideali e le tre funzioni zeta

Siano \(a_m(n)\) i coefficienti della forma theta cubica normalizzata e \(\chi_D(n)\) il carattere quadratico. Per ogni intero \(n>0\), [splitting_count_convolution](../Level23/SplZetaCount.lean) dà
\[
 \#\{I\subseteq\mathcal O_L\text{ ideale}:\mathrm N I=n\}
 =(\mathbf 1*\chi_D*a_m*a_m)(n),
\]
dove \(*\) è la convoluzione di Dirichlet e \(\mathbf 1(n)=1\) per \(n>0\).

Il conteggio parte dagli ideali dell'anello degli interi del campo sestico. La [classificazione locale](../Level23/SplZetaLocal.lean) comprende i primi di indice dell'ordine cubico e tutti i primi ramificati. Nella tabella \(e\) è l'indice di ramificazione, \(f\) il grado residuo e \(g\) il numero di primi sopra \(p\). Il polinomio della colonna finale è il denominatore del fattore di Eulero per \(T=p^{-s}\).

| Situazione | \(e\) | \(f\) | \(g\) | Polinomio |
|---|---:|---:|---:|---|
| Frobenius identità | 1 | 1 | 6 | \((1-T)^6\) |
| Frobenius trasposizione | 1 | 2 | 3 | \((1-T^2)^3\) |
| Frobenius di ordine tre | 1 | 3 | 2 | \((1-T^3)^2\) |
| \(p\mid D\) | 2 | 1 | 3 | \((1-T)^3\) |

[SplProduct](../Level23/SplProduct.lean) confronta questi fattori con quelli estratti dai modelli automorfi. La serie degli ideali coincide per \(\Re(s)>1\) con
\[
 \boxed{\zeta_L(s)=\zeta(s)L(s,\chi_D)L(s,\pi_m)^2.}
\]
La segnatura di \(L\) è \((0,3)\), il discriminante assoluto è \(N^3\) e il fattore di completamento è \(N^{3s/2}\Gamma_{\mathbb C}(s)^3\), con \(\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)\). [SplZetaGlobal](../Level23/SplZetaGlobal.lean) costruisce la continuazione, ne verifica l'unicità e prova l'equazione funzionale \(\Lambda_L(1-s)=\Lambda_L(s)\). Per le identità globali individuali usiamo la forma normale meromorfa. Per i prodotti si confrontano i germi su intorni puntati di ciascun punto, inclusi i poli.

La [relazione di Brauer](../Level23/SplZeta.lean) viene verificata sui polinomi locali, sulle successioni di coefficienti e sulle continuazioni ordinarie e completate. Scriverla senza divisioni evita di introdurre restrizioni artificiali negli zeri della zeta di Riemann.
\[
 \zeta_L(s)\zeta(s)^2=\zeta_E(s)\zeta_F(s)^2,\qquad
 \Lambda_L(s)\Lambda_{\mathbb Q}(s)^2=\Lambda_E(s)\Lambda_F(s)^2.
\]

## Numeri di classi e regolatori

La [formula delle classi](../Level23/SplZetaClass.lean) ottenuta dai residui è
\[
 \boxed{h_L R_L=h_E(h_F R_F)^2,}
\]
dove \(h_K\) è il numero di classi e \(R_K\) il regolatore del campo \(K\). La prova verifica i fattori di torsione necessari. Il campo \(E\) ha regolatore uno e [le sole unità \(\pm1\)](../Level23/SplSignUnits.lean). Per \(F\) basta il grado dispari. Per \(L\), [la riduzione ai primi 3 e 5](../Level23/SplZetaTorsion.lean) impone che l'ordine del gruppo delle radici dell'unità divida 26 e uno fra 4, 24 e 124. Il suo ordine è quindi due.

## Portata della linea B

La [relazione separata](LineaB.md) presenta i risultati in rango arbitrario. La [compatibilità dei modelli di Artin](../Level23/SplBridgePackage.lean) e il [criterio di irriducibilità mediante il carattere](../Level23/SplBridgeConverse.lean) sono incondizionati. La [deduzione automorfa](../Level23/SplBridge.lean) ricava una costituente di rango corretto sotto ipotesi aritmetiche, isobariche e analitiche esplicite. Il test finito è su elementi del gruppo. Per applicarlo a una famiglia automorfa occorrono ancora i dati di confronto.

Le prove della famiglia cubica non utilizzano queste ipotesi. La reciprocità automorfa generale per tutte le rappresentazioni di Artin e il caso della coomologia di grado positivo del [problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/) rimangono aperti in questo progetto. L'adattatore nativo di `constantterm/gln` richiede una base esterna con Lean 4.34.1. Nel controllo effettuato mancano tre import compilati, con una chiusura di 73.329 moduli.

## Ripetere le verifiche

L'archivio dei sorgenti include le prove e i controlli del progetto. L'archivio completo aggiunge le due esportazioni storiche di prova conservate nel progetto. Per questo risultato si usa la parte di teoria dei campi di classe di HeckeArtin. L'esportazione separata sulla funzione zeta non serve per la v1.22.0. Lean e le dipendenze di Mathlib si installano separatamente. La versione nel manifesto Lake resta quella della base pubblica v1.9.0 per conservarne le impronte originali. La tappa privata v1.22.0 è identificata da `splitting122` e dal commit locale.

Usare Lean 4.35.0, Python 3 e le dipendenze fissate nel manifesto. La ricostruzione delle prove esterne richiede anche Zstandard, un compilatore C compatibile con Lean e spazio per i file temporanei. Dalla cartella estratta `level23`, per ricostruire la base da zero eseguire

```sh
set -e
for f in SHA256SUMS research/SHA256SUMS private23/SHA256SUMS unitary23/SHA256SUMS principal23/SHA256SUMS hzero23/SHA256SUMS family119/SHA256SUMS uniform120/SHA256SUMS geometric121/SHA256SUMS splitting122/SHA256SUMS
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
```

Con la base v1.21.0 già compilata si inizia da qui.

```sh
python3 -B splitting122/verify.py --jobs 3
```

Lo [script](verify.py) ricompila i [63 moduli](modules.txt) e [l'aggregatore](../Level23Splitting.lean) trattando gli avvisi come errori. Esegue l'[audit delle dipendenze assiomatiche](Inspect.lean), il [secondo passaggio nel kernel](Replay.lean) e i test numerici. L'opzione `--audit-only` ripete i controlli con gli oggetti già compilati.

Per chiudere l'ipotesi di teoria dei campi di classe della famiglia usare cartelle di lavoro nuove. Con l'archivio completo eseguire

```sh
(cd ../exports && sha256sum --quiet -c SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst --work ../cft122
python3 -B family119/verify_external.py --cft ../cft122 --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft122 --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft122 --family ../family-proof --uniform ../uniform-proof --work ../geometric-proof
python3 -B splitting122/verify_external.py --cft ../cft122 --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
```

Con i soli sorgenti omettere il controllo di `exports` e l'opzione `--export` con il suo argomento. Lo script recupera dal MIT l'esportazione richiesta e ne verifica l'impronta. Con una directory HeckeArtin già verificata, il percorso alternativo è

```sh
python3 -B private23/verify_cft.py --reuse /percorso/HeckeArtin --work ../cft122
python3 -B family119/verify_external.py --cft ../cft122 --ha /percorso/HeckeArtin --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft122 --ha /percorso/HeckeArtin --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft122 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof --work ../geometric-proof
python3 -B splitting122/verify_external.py --cft ../cft122 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
```

La teoria dei campi di classe deriva da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il [protocollo precedente](../research/README.md) descrive la ricostruzione di HeckeArtin. I controlli della v1.22.0 riusano questa base già verificata. Il [rapporto](verifica.txt) distingue i controlli ripetuti in questa versione e quelli ereditati.

## Esiti delle verifiche

L'[audit dei 63 moduli](audit.txt) comprende 627 dichiarazioni con nome. L'[audit del modulo conclusivo](audit_external.txt) aggiunge 7 teoremi. In totale sono **634 dichiarazioni** e le sole dipendenze assiomatiche ammesse sono `propext`, `Classical.choice` e `Quot.sound`. Il [secondo controllo nel kernel](replay.txt) comprende 922 costanti distinte dei 63 moduli, incluse quelle ausiliarie. Questo conteggio si sovrappone al precedente. Il modulo conclusivo è passato separatamente attraverso `leanchecker`.

Lo [script indipendente in Python](check_splitting.py) usa aritmetica esatta. I [risultati](numerics.txt) su 23 valori di \(m\) comprendono 2.242 fattori locali del campo sestico e 5.888 coefficienti per \(1\le n\le 256\), tutti concordi. Le 39 coppie ramificate e le 8 coppie con primo divisore dell'indice si sovrappongono per \((m,p)=(483,13)\). Lo stesso script controlla 72 proiettori di rango due con 24 rette razionali distinte nello spazio delle molteplicità. Le prove in Lean coprono tutti i parametri dispari positivi.
