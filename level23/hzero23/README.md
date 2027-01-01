# Due addendi, due funzioni L

**Livello 23 · v1.18.0 privata · 31 dicembre 2026**

Direzione della ricerca di Claudio Mattioni. Formalizzazione e verifiche con OpenAI Codex. Base v1.17.0, commit locale `203dd2a`. La revisione matematica umana indipendente resta aperta.

## Il risultato

Sia \(E=\mathbb Q[t]/(t^3-t-1)\). Lo schema \(X=\operatorname{Spec} E\) è liscio e proiettivo su \(\mathbb Q\). Dopo il passaggio a \(\overline{\mathbb Q}\) ha tre punti. Per lo studio dei motivi di Artin in grado zero si usa lo spazio delle funzioni su questi tre punti, con l'azione naturale del gruppo di Galois assoluto. Il problema diventa molto concreto. Quali sottospazi irriducibili ci sono? Quali rappresentazioni automorfe hanno le loro stesse funzioni L?

Il [teorema geometrico finale](../Level23/HZeroTheorem.lean), `Level23.ArtinMotive.Geometry.level23_h0`, riguarda **ogni** sottorappresentazione irriducibile di questo spazio a coefficienti in \(\overline{\mathbb Q}\). Per ciascuna produce un modello automorfo cuspidale unitario dello stesso rango. I dati funzionano simultaneamente per tutte le immersioni dei coefficienti in \(\mathbb C\). Si ottengono entrambe le identità

\[
L(M,s)=L(s,\pi),\qquad \Lambda(M,s)=\Lambda(s,\pi).
\]

Lo spostamento \(k/2\) del [problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/) vale zero perché \(k=0\). Il peso uno della forma modulare è un'altra grandezza.

| Sottospazio | Rango | Modello automorfo | Funzione ordinaria |
|---|---:|---|---|
| Funzioni costanti | 1 | Carattere idelico banale di \(\mathrm{GL}_1\) | \(\zeta(s)\) |
| Funzioni la cui somma è zero | 2 | Rappresentazione di \(\mathrm{GL}_2\) generata da \(\eta(z)\eta(23z)\) | \(L(s,f)\) |

Il modello di \(H^0\) è quello classico dei motivi di Artin per schemi finiti étali. La formalizzazione costruisce i punti con veri morfismi di schemi. Non sviluppa il funtore derivato della coomologia étale generale. I due modelli automorfi sono quelli concreti della tabella, senza una classificazione di tutte le rappresentazioni automorfe. Il risultato riguarda questa cubica. La novità scientifica e la priorità della formalizzazione richiedono un esame indipendente.

## Perché bastano due casi

Su una chiusura algebrica le tre radici vengono permutate da tutto \(S_3\). Se una matrice commuta con tutte le permutazioni, ha lo stesso elemento su tutta la diagonale e un altro fuori diagonale. Si può anche vedere la decomposizione direttamente sulle funzioni. L'operatore di media è

\[
P_1(a,b,c)=((a+b+c)/3,(a+b+c)/3,(a+b+c)/3).
\]

Il complemento \(P_2=I-P_1\) cancella le costanti. Un vettore non costante e una sua trasposizione hanno differenza proporzionale alla differenza di due vettori della base canonica. Permutando queste differenze si genera l'intero piano delle funzioni a somma nulla. Lean verifica che gli unici proiettori equivarianti sono \(0,I,P_1,P_2\). Ogni sottospazio stabile è immagine di esattamente uno di questi proiettori. Il risultato vale in caratteristica zero ed è compatibile con l'estensione degli scalari.

Per la geometria, il rapporto di coordinate \(X_1/X_0\) sulla carta standard della retta proiettiva viene mandato nella classe di \(t\) in \(E\). Si dimostra che il morfismo risultante è un'immersione chiusa sopra \(\mathbb Q\). La piena fedeltà di Spec identifica le immersioni di campi con i punti geometrici. Questo confronto rispetta l'azione galoisiana.

## Come si ottengono le due identità analitiche

1. Sul lato aritmetico si usa il quoziente finito del gruppo di Galois dato dal campo di spezzamento. Il certificato `Realizes` richiede un'equivalenza con la rappresentazione sull'immagine del proiettore. I dati `ArtinData` comprendono i determinanti del Frobenius sugli invarianti d'inerzia, il conduttore calcolato con i gruppi di ramificazione e le parità della coniugazione complessa.
2. In rango uno si valuta il carattere del gruppo delle classi ideliche di \(\mathbb Q\) sulle immersioni locali. La rappresentazione è unitaria, irriducibile e banale sugli ideli principali. La condizione cuspidale è vuota poiché non ci sono bandiere proprie non banali in dimensione uno.
3. In rango due la prova costruisce le traslazioni unitarie sullo spazio cuspidale \(L^2\) a carattere centrale fissato. L'immersione della rappresentazione di Petersson è equivarante per tutti i vettori e ha immagine chiusa irriducibile. L'immagine del vettore ciclico è il sollevamento adelico della forma eta. Questa normalizzazione determina univocamente l'immersione.
4. Si estraggono i polinomi automorfi dalle due serie principali locali, ammettendo l'inversione dei caratteri anche a 23. Il modello reale di Hardy e le parità sui due tipi estremi danno i fattori gamma. Il confronto con il lato di Artin vale per ogni primo. A 23 il piano perde una dimensione passando agli invarianti e dà il polinomio \(1-T\).
5. Ciascuna serie di dati determina un prodotto per \(\Re s>1\). Si dimostra l'esistenza della continuazione e la sua unicità per il principio di identità meromorfo. La funzione è rappresentata con la forma normale di Mathlib. Presso un polo l'identità si legge anche su un intorno privato del polo. Questo evita di attribuire significato analitico al valore assegnato dalla divisione totale di Lean.

Per il piano la convenzione scelta è

\[
\Lambda(M_{23},s)=23^{s/2}\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)L(s,f)
=23^{s/2}\Gamma_{\mathbb C}(s)L(s,f).
\]

Con le convenzioni di Mathlib è il doppio dell'integrale di Mellin normalizzato delle tappe iniziali. Lo stesso fattore 2 compare passando dalla precedente `completedCubicZeta` alla nuova `completedField`. Il prodotto dei due completamenti ricostruisce

\[
\Lambda_E(s)=23^{s/2}\Gamma_{\mathbb R}(s)\Gamma_{\mathbb C}(s)\,\zeta_E(s).
\]

La formula con la serie degli ideali è provata nel semipiano di convergenza. Le funzioni prolungate coincidono come funzioni meromorfe su tutto il piano. I poli si trattano esplicitamente in [HZeroZeta](../Level23/HZeroZeta.lean).

## Dove controllare la prova

| Parte | File ed enunciati |
|---|---|
| Schema e punti | [HZeroScheme](../Level23/HZeroScheme.lean), [HZeroSchemeProjective](../Level23/HZeroSchemeProjective.lean), [HZeroSchemeImages](../Level23/HZeroSchemeImages.lean) |
| Proiettori e sottospazi | [HZeroProjectors](../Level23/HZeroProjectors.lean) con `classify`, `simple_iff`, `extend_simple` e [HZeroAlgebraImages](../Level23/HZeroAlgebraImages.lean) con `unique_projector` |
| Fattori e continuazione | [HZeroArtin](../Level23/HZeroArtin.lean), [HZeroLine](../Level23/HZeroLine.lean), [HZeroPlane](../Level23/HZeroPlane.lean), [HZeroContinuation](../Level23/HZeroContinuation.lean) |
| Azione e comparsa nello spettro cuspidale | [HZeroCusp](../Level23/HZeroCusp.lean) con `cusp_occurrence` e `cuspImage_irreducible` |
| Definizioni dei modelli | [HZeroModels](../Level23/HZeroModels.lean) con `TwoAutomorphic`, `Model.CuspidalUnitary` e `Realizes` |
| Reciprocità in grado zero | [HZeroReciprocity](../Level23/HZeroReciprocity.lean) con `Corresponds`, `cubic_h0_reciprocity` e [HZeroTheorem](../Level23/HZeroTheorem.lean) con `level23_h0` |

## Linea B e confini della prova

La [relazione separata sulla linea B](../lineaB118/README.md) documenta la lettura del progetto esterno `constantterm/gln`. La dimostrazione di livello 23 non ne importa le prove.

Nel file [HZeroConditional](../Level23/HZeroConditional.lean), `Level23.LineB.conditional_reciprocity` è un **teorema condizionale** in peso intero arbitrario. Le ipotesi comprendono la semisemplicità di una realizzazione non nulla, la discesa dei proiettori equivarianti e i dati galoisiani, automorfi e analitici specificati nell'enunciato. Da questi dati si ottiene un singolo costituente unitario del rango giusto e si ricavano le identità meromorfe con lo spostamento \(w/2\). I tipi che indicizzano i costituenti e il predicato di unitarietà sono parametri in questo argomento astratto.

Una seconda via alla semplicità usa la suriettività del confronto sugli endomorfismi dopo estensione dei coefficienti. Sotto le ipotesi del [criterio di equivalenza](../Level23/HZeroRealizationTensor.lean) tale suriettività equivale all'irriducibilità della realizzazione. È quindi un'ipotesi sostanziale da dimostrare per la categoria motivica considerata.

Abbiamo verificato due punti della linea B sulla cubica stessa.

- [HZeroAdic](../Level23/HZeroAdic.lean) prova che, per ogni primo ausiliario ℓ, l'immagine semplice rimane irriducibile su una chiusura algebrica di \(\mathbb Q_\ell\). L'azione è continua e ha immagine finita.
- [HZeroConvention](../Level23/HZeroConvention.lean) dimostra che entrambi gli addendi soddisfano la convenzione analitica con numeratore intero. Per la retta si moltiplica la zeta completata per \(s(s-1)\), ottenendo una funzione intera che vale 1 in entrambi i punti. Si recupera il completamento meromorfo dividendo e passando alla forma normale. Per il piano non occorre togliere poli.

Resta aperta nel progetto la deduzione incondizionata per tutti i motivi. La verifica del codice esterno completo e il collegamento nativo con le sue definizioni richiedono risorse ulteriori. Il teorema su questa cubica non comporta una conclusione generale sugli zeri.

## Come ripetere la verifica

Dalla directory `level23` estratta dall'archivio, con Python 3, Lean 4.35.0 e le dipendenze fissate nel manifesto, questi comandi controllano i sorgenti e ricostruiscono le tappe in ordine.

```sh
set -e
sha256sum --check SHA256SUMS
sha256sum --check research/SHA256SUMS
sha256sum --check private23/SHA256SUMS
sha256sum --check unitary23/SHA256SUMS
sha256sum --check principal23/SHA256SUMS
sha256sum --check hzero23/SHA256SUMS
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
python3 -B private23/verify_native.py --jobs 2
python3 -B unitary23/verify.py --jobs 2
python3 -B principal23/verify.py --jobs 2
python3 -B hzero23/verify.py --jobs 2
```

L'ultimo comando compila i 26 moduli nuovi e [l'aggregatore](../Level23HZero.lean), trattando ogni avviso come errore. Con la base v1.17.0 già compilata si può partire direttamente da questo comando. Con la v1.18.0 già compilata si può ripetere la sola fase di controllo con `python3 -B hzero23/verify.py --audit-only`.

[Inspect.lean](Inspect.lean) controlla gli assiomi e produce il [registro delle dichiarazioni](audit.txt). [Replay.lean](Replay.lean) rilegge i dati compilati dei 26 moduli, comprese le parti private. Carica in un nuovo ambiente solo le dipendenze esterne al gruppo e sottopone di nuovo le costanti al kernel di Lean. Si tratta di una seconda verifica con lo stesso kernel. Il [rapporto](verifica.txt) riporta i risultati, compresi quelli del controllo condizionale della linea B.

Per i soli test numerici basta Python 3 con la libreria standard.

```sh
python3 -B hzero23/check_h0.py
```

Il programma cerca gli idempotenti in una griglia di 169 matrici. Poi confronta i fattori locali calcolati dalla cubica con quelli ottenuti dal prodotto eta per tutti i primi fino a 100.000. Per i primi fino a 5.000 riconta anche le radici per enumerazione. Infine confronta i primi 100.000 coefficienti della zeta del campo con la convoluzione di Dirichlet e verifica numericamente le normalizzazioni gamma e del conduttore. I risultati attesi sono in [numerics.txt](numerics.txt).

I due archivi hanno gli stessi sorgenti del progetto. L'archivio completo conserva anche le due esportazioni di prova usate nelle tappe precedenti. Lean, Mathlib e il progetto esterno `gln` si procurano separatamente. Per il risultato di livello 23 e i controlli locali della linea B non occorre installare `gln`.
