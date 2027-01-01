# Linea B · Proiettori di Artin in grado zero

Studio privato per la v1.21.0. Il risultato incondizionato di questa linea riguarda il **lato galoisiano in peso zero**, senza vincoli sul rango o sulle molteplicità. Per ogni campo di numeri $F$ si considera il modello
$$
 X_F=\operatorname{Hom}_{\operatorname{Spec}\mathbb Q}
 (\operatorname{Spec}\overline{\mathbb Q},\operatorname{Spec} F),
 \qquad H^0_F(K)=\{f:X_F\to K\}.
$$
Il gruppo $G_{\mathbb Q}$ agisce sui punti e sulle funzioni per trasporto inverso. La [costruzione geometrica](../Level23/HZeroScheme.lean) identifica i punti con le immersioni di $F$ e verifica che la mappa strutturale è finita, étale, liscia di dimensione relativa zero e propria.

## Un unico proiettore per tutte le realizzazioni

[**geometric_degree_zero**](../Level23/GeoBridgeGeometry.lean) parte da una sottorappresentazione irriducibile $W\subset H^0_F(\overline{\mathbb Q})$. Produce un campo di numeri $E\subset\overline{\mathbb Q}$ e un proiettore equivariante $p$ a coefficienti in $E$. Per l'inclusione fissata, l'immagine del proiettore esteso è proprio $W$. Per ogni immersione di $E$ in $\mathbb C$ o in $\overline{\mathbb Q}_\ell$, **per ogni primo** $\ell$, la rappresentazione ottenuta è irriducibile, di immagine finita, continua e di rango $\dim W$. Il teorema include l'esistenza di un'immersione in ciascuna chiusura algebrica $\ell$-adica. Immersioni diverse possono dare rappresentazioni coniugate.

Le dichiarazioni seguenti appartengono allo spazio di nomi `Level23.LineB.Corner`.

1. Per un insieme finito $X$ con azione di un gruppo $G$, un ciclo sul prodotto è modellato dai coefficienti sulle orbite diagonali di $X\times X$. La matrice ha entrate $a_{xy}=c([x,y])$. [realizes_equivariant, full e faithful](../Level23/GeoBridgeCycle.lean) dimostrano che queste matrici sono precisamente quelle che commutano con $G$ e che la scrittura è unica. L'unicità riguarda i coefficienti del proiettore scelto. Uno stesso sottospazio può ammettere più proiettori.
2. Un proiettore $p$ è primitivo quando è non nullo e ogni idempotente equivariante $q$ con $pq=qp=q$ è $0$ oppure $p$. In caratteristica zero [simple_iff](../Level23/GeoBridgeSimple.lean) e [Piece.irreducible](../Level23/GeoBridgeReal.lean) identificano questa condizione con l'irriducibilità dell'immagine. Per un sottospazio stabile nella parte si media una proiezione sull'immagine finita del gruppo e si compone con $p$. Il risultato è un idempotente interno alla parte. [primitive_realization](../Level23/GeoBridgeReal.lean) costruisce in senso inverso un proiettore primitivo per ogni sottorappresentazione irriducibile.
3. [invariant](../Level23/GeoBridgeCorner.lean) dimostra che la primitività si conserva e si riflette lungo ogni estensione di un campo algebricamente chiuso. L'idea è aggiungere $p$ alla famiglia di matrici usata nella [discesa della v1.19.0](../family119/LineaB.md). Così anche il cambio di base che coniuga l'idempotente commuta con $p$.
4. [realization](../Level23/GeoBridgeDescent.lean) parte da un sottospazio stabile sul campo esteso. La discesa in questo caso è **a meno di isomorfismo equivariante**. [Piece.over_number_field e Piece.absolute](../Level23/GeoBridgeCoefficients.lean) permettono poi di scendere dalle matrici algebriche al campo generato dalle loro entrate e di trasferire la primitività assoluta a tutte le immersioni. [Piece.rank_extend](../Level23/GeoBridgeArtin.lean) conserva il rango.
5. [regular_descent](../Level23/GeoBridgeRegular.lean) vale anche per un gruppo astratto arbitrario e una rappresentazione irriducibile a immagine finita su un campo algebricamente chiuso di caratteristica zero. Sia $H$ l'immagine. La mappa dei coefficienti $v\mapsto(h\mapsto\lambda(h^{-1}v))$ per un funzionale non nullo è equivariante e iniettiva per irriducibilità. La rappresentazione è quindi isomorfa alla realizzazione di un proiettore definito su un campo di numeri, primitivo su $\overline{\mathbb Q}$, nell'azione regolare di $H$.

## Dal gruppo di Galois a uno schema finito

[**artin_iff**](../Level23/GeoBridgeGalois.lean) caratterizza, fino a isomorfismo, tutte le rappresentazioni irriducibili continue a immagine finita di $G_{\mathbb Q}$ in questo modello. Il campo dei coefficienti $K$ è algebricamente chiuso di caratteristica zero, lo spazio vettoriale è non nullo e lo spazio degli endomorfismi è dotato di una topologia $T_1$.

Nel verso costruttivo, `artin_descent` ricava l'apertura del nucleo dalla continuità e dalla finitezza dell'immagine. A `galois_descent` bastano già l'irriducibilità e il nucleo aperto. Si prende $F=\overline{\mathbb Q}^{\ker \rho}$. La corrispondenza di Galois infinita dà un'estensione finita galoisiana con sottogruppo fissatore esattamente $\ker \rho$. Per $x:F\to\overline{\mathbb Q}$ si prolunga $x$ a un automorfismo $\widetilde x$ e si usa
$$
 v\longmapsto\bigl(x\longmapsto\lambda(\rho(\widetilde x^{-1})v)\bigr).
$$
La scelta del prolungamento è ininfluente perché due prolungamenti differiscono per un elemento del nucleo. La mappa è equivariante e iniettiva per un funzionale non nullo. Si ottiene così un proiettore assolutamente primitivo su $H^0_F$, definito su un campo di numeri $E$, con un'immersione $E\to K$ che recupera $\rho$ a meno di isomorfismo. Il campo aritmetico $F$ e il campo dei coefficienti $E$ svolgono ruoli diversi. Il verso inverso segue dalla continuità e finitezza dell'azione sui punti e dal criterio di primitività.

## Che cosa richiede ancora la reciprocità

[Piece.matrix_simple](../Level23/GeoBridgeMatrix.lean) fornisce il rango positivo e l'irriducibilità in coordinate matriciali, con l'immersione equivariante nella rappresentazione ambiente. [single_constituent e reciprocity_from_isobaric](../Level23/GeoBridgeAnalytic.lean) collegano questa conclusione al [criterio analitico della v1.18.0](../lineaB118/README.md). Il risultato condizionale identifica un'unica costituente unitaria del rango previsto, confronta i fattori finiti e archimedei e dà le identità meromorfe globali per $L$ e per la funzione completata. Il parametro analitico è $s-w/2$, con $w=0$ nel modello qui costruito.

Rimangono esplicite le ipotesi sul dato isobarico, inclusa l'implicazione dall'irriducibilità matriciale alla cardinalità uno, sul rango e sull'unitarietà dopo il twist, sui fattori locali, sui poli, sul completamento e sull'unicità dei parametri gamma. La classe delle costituenti e il predicato di unitarietà sono parametri. Per rango arbitrario manca quindi la costruzione automorfa generale. Inoltre il modello dei cicli su orbite riguarda il grado zero. La coomologia superiore, le corrispondenze di Chow in dimensione positiva e le rispettive proprietà di realizzazione restano da costruire per affrontare il [problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/).

## Un'immersione prefissata e tutti i posti dei coefficienti

Per ogni campo di numeri \(E\), ogni primo \(\ell\) e ogni coppia di immersioni
\(j:E\to\overline{\mathbb Q}_\ell\) e \(\tau:E\to\mathbb C\), [exists_padicAlgCl_equiv](../Level23/GeoChoice.lean) produce
\[
  \sigma:\overline{\mathbb Q}_\ell\xrightarrow{\sim}\mathbb C,\qquad
  \sigma\circ j=\tau .
\]
Si tratta di un isomorfismo astratto di campi. [GeoPadic](../Level23/GeoPadic.lean) calcola il cardinale di \(\mathbb Q_\ell\) e della sua chiusura algebrica. Si confrontano poi le basi di trascendenza su \(E\), con le due strutture di algebra prescritte. Il risultato copre anche il confronto fra la chiusura algebrica di \(\mathbb Q\) e quella di un suo campo intermedio, fissando tale campo. La clausola di scelta delle immersioni ha così una prova autonoma.

## Il confronto condizionale per una parte di peso

[GeoWeight](../Level23/GeoWeight.lean) riprende le firme ridotte dell'adattatore e restringe le ipotesi a **un solo oggetto, un peso e una immersione**. La struttura denominata `Weight.Motive` registra i dati di realizzazione necessari alla deduzione. Non costituisce una costruzione della categoria dei motivi di Chow. I parametri `Forms` e `Data` specificano le forme e i fattori con cui si lavora.

[GeoOfPiece](../Level23/GeoOfPiece.lean) costruisce in questa interfaccia il grado zero di un insieme finito con azione galoisiana, tagliato da un proiettore. Per ogni posto dei coefficienti si ha una presentazione matriciale equivariante dell'immagine. Se il proiettore è assolutamente primitivo, **ogni** presentazione della parte è irriducibile e ha il rango del proiettore. Le ipotesi sulla semplicità, sulla presentazione matriciale e sulla scelta delle immersioni sono quindi scaricate nel [teorema primitive_weight_zero](../Level23/GeoAllPlaces.lean).

Resta l'ipotesi `Comparison`. Essa richiede il confronto isobarico per l'oggetto scelto, con i fattori di Serre, il conduttore, la compatibilità tra cardinalità uno e irriducibilità, la normalizzazione unitaria del twist e i dati analitici su prodotti, poli, completamento e parametri gamma. Sotto queste ipotesi si estrae una sola costituente per \(\tau\), comune a tutti i posti con isomorfismo compatibile. Le due identità in [ExactShift](../Level23/HZeroNumerators.lean) sono meromorfe. Dai numeratori interi \(L,\Lambda\) si ricavano le funzioni dividendo rispettivamente per \((s-w/2-1)^t\) e \(((s-w/2)(s-w/2-1))^t\) prima di applicare la traslazione. L'interfaccia dimostra anche l'esistenza delle funzioni unitarie a cui si applica il confronto.

In grado zero la traslazione è nulla. Per le cubiche della famiglia la [dimostrazione diretta](GeometricFamily.lean) è autonoma da questa ipotesi e non utilizza le firme ridotte.

## Verifiche e dipendenze esterne

I moduli locali sono compilati con Lean 4.35.0 e gli avvisi trattati come errori. Rientrano nel [protocollo di verifica della v1.21.0](verify.py). Nessuna dimostrazione di questi moduli importa `gln`.

Il controllo dell'adattatore [Weight.lean.in](../lineaB118/gln/Weight.lean.in) sulla revisione [constantterm/gln 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) ha un esito separato. [verify_native.py](../lineaB118/gln/verify_native.py) ha validato le impronte dei 17 file selezionati e si è fermato per l'assenza degli import compilati

- `Results.AllFields.TensorMotives.Main`
- `Results.Clauses.NumberFields.HasseWeilTransport.Assembly`
- `Results.Clauses.LFunctions.SerreFactors.Main`

La [ricognizione delle dipendenze](../lineaB118/sources.txt) registra 73.329 moduli raggiungibili da questi import, per 839.076.286 byte di soli sorgenti. La revisione esterna richiede Lean 4.34.1. L'elaborazione nativa dell'adattatore con tali dipendenze rimane da eseguire. Il [registro dei controlli indipendenti del MIT](https://math.mit.edu/~drew/gln/) riguarda il progetto esterno e ha portata distinta dall'audit locale.
