# Reciprocità in grado zero per le cubiche \(t^3-t-m\) · v1.21.0

Quaderno privato di Claudio Mattioni con OpenAI Codex. Lean 4.35.0 e Mathlib. Revisione matematica umana indipendente in attesa.

## Il risultato

Per ogni intero positivo dispari \(m\), poniamo
\[
 F_m=\mathbb Q[t]/(t^3-t-m),\qquad X_m=\operatorname{Spec} F_m,\qquad
 4-27m^2=a^2 D,\quad D<0\text{ privo di fattori quadrati},\quad N=|D|.
\]
Nel codice \(F_m\) si chiama `Geom.F m`, il campo di spezzamento è `L m` e il sottocampo quadratico è `E m`. La famiglia di parametri è il sottotipo dei naturali dispari. L'irriducibilità della cubica si vede già riducendo modulo 2.

I tre punti geometrici di \(X_m\) sono le tre immersioni \(F_m\hookrightarrow\overline{\mathbb Q}\). Nel modello dei motivi di Artin, \(H^0\) è lo spazio delle funzioni su questi punti. Galois permuta gli argomenti. La [costruzione dello schema](../Level23/FamGeomScheme.lean) include un’immersione chiusa nella retta proiettiva, la liscezza e la dimensione relativa zero.

Il teorema [**family_h0_reciprocity**](GeometricFamily.lean) parte da una qualunque sottorappresentazione irriducibile \(W\) di questo \(H^0\) a coefficienti in \(\overline{\mathbb Q}\). Restituisce un proiettore razionale \(P\), dati aritmetici e una rappresentazione automorfa cuspidale unitaria \(\pi_W\) di \(\mathrm{GL}_{\dim W}(\mathbb A_{\mathbb Q})\). Per **ogni** immersione \(\iota:\overline{\mathbb Q}\hookrightarrow\mathbb C\) si ha
\[
 L(W_\iota,s)=L(s,\pi_W),\qquad
 \Lambda(W_\iota,s)=\Lambda(s,\pi_W).
\]
Il proiettore e il modello automorfo sono scelti prima di \(\iota\). Il grado coomologico è zero, quindi manca qualsiasi traslazione di \(s\). Il peso della forma modulare che realizza il piano è uno.

| Funzioni sui tre punti | Proiettore | Modello automorfo | Conduttore | Fattore reale |
|---|---|---|---|---|
| Costanti | \(J/3\) | Carattere banale di \(\mathrm{GL}_1\) | \(1\) | \(\Gamma_{\mathbb R}(s)\) |
| Somma nulla | \(I-J/3\) | Rappresentazione di Petersson \(\pi_m\) di \(\mathrm{GL}_2\) | \(N\) | \(\Gamma_{\mathbb C}(s)\) |

Qui \(J\) è la matrice con tutte le entrate uguali a uno. Il gruppo di Galois della chiusura normale agisce come \(S_3\). La rappresentazione di permutazione contiene le due parti della tabella, ciascuna con molteplicità uno. [both](../Level23/GeoGeometry.lean) dimostra che entrambe compaiono per ciascun \(m\). La convenzione automorfa in rango uno rende automatica la cuspidalità. La [rappresentazione di rango due](../uniform120/README.md) è la chiusura in norma di Petersson delle traslate del sollevamento adelico della forma theta della famiglia.

## Dal sottospazio ai fattori locali

1. [GeoScalars](../Level23/GeoScalars.lean) costruisce \(W_\iota\) come spazio generato dalle funzioni \(\iota\circ f\), per \(f\in W\). Il cambio dei coefficienti commuta con il proiettore. [GeoPacket](../Level23/GeoPacket.lean) conserva il rango e la semplicità in ogni estensione dei coefficienti di caratteristica zero, incluse le realizzazioni \(\ell\)-adiche.
2. [GeoTransport](../Level23/GeoTransport.lean) e [GeoArtin](../Level23/GeoArtin.lean) trasportano l'azione al sottospazio concreto. L'azione del quoziente finito è unica. Per ogni primo e ogni sollevamento del Frobenius aritmetico si calcola il polinomio caratteristico reciproco sugli invarianti d'inerzia. Il conduttore di Artin tiene conto della filtrazione di ramificazione.
3. [GeoFactors](../Level23/GeoFactors.lean) costruisce indipendentemente i fattori automorfi. Se la componente in \(p\) ha modello di serie principale normalizzata \(I_p(\alpha,\beta)\), il polinomio è il prodotto dei polinomi dei due caratteri. Si può scegliere un modello qualsiasi a ogni primo. L'intero conduttore è rilevato dai vettori fissi. [GeoArch](../Level23/GeoArch.lean) confronta la coniugazione complessa con l'azione sui due vettori estremi del modello di Hardy. Le parità sono zero e uno.
4. [Match](../Level23/GeoPacket.lean) riunisce i confronti. [Match.unique](../Level23/GeoGeometry.lean) rende unici il proiettore razionale, i fattori e le funzioni. L'unicità enunciata riguarda questi dati e non una presentazione scelta del modello. [family_cycles](GeometricFamily.lean) tratta anche un proiettore primitivo dato tramite corrispondenze sulle orbite di coppie. [GeoInterface](../Level23/GeoInterface.lean) identifica esattamente il sottospazio esteso con l'immagine del proiettore esteso.

Le funzioni si confrontano nella [forma normale meromorfa](../Level23/HZeroContinuation.lean). Questo consente di confrontare le continuazioni anche in presenza dei poli di \(\zeta\) e della sua completata. Per i prodotti si usano i germi su intorni puntati di ciascun punto. La convenzione è
\[
 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),\qquad
 \Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)
 =\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1).
\]
La completata del piano è \(N^{s/2}\Gamma_{\mathbb C}(s)L(s,\pi_m)\).

## Gli ideali del campo cubico

Sia \(a_m(n)\) il coefficiente di Fourier di indice \(n\) della forma theta normalizzata. [cubic_ideal_count](../Level23/GeoZetaFinish.lean) dimostra per ogni \(n\ge1\)
\[
 \#\{I\subseteq\mathcal O_{F_m}\text{ ideale}:\mathrm N I=n\}
 =\sum_{d\mid n}a_m(d).
\]
La prova di questa formula è aritmetica. [cubic_ideal_factor](../Level23/GeoPrimeMain.lean) calcola il prodotto dei fattori \(1-T^{f_{\mathfrak p}}\) su tutti i primi di \(\mathcal O_{F_m}\) sopra \(p\). Il risultato è \((1-T)P_{m,p}(T)\), dove \(P_{m,p}\) è il polinomio di grado al più due del piano. Si usano le orbite di Frobenius e i gradi residui effettivi. [GeoZetaCount](../Level23/GeoZetaCount.lean) passa dalle potenze dei primi a tutti gli indici. I primi che dividono l'indice dell'ordine \(\mathbb Z[t]/(t^3-t-m)\) richiedono attenzione perché la semplice fattorizzazione del polinomio modulo \(p\) può dare una risposta errata.

[GeoZetaDiscr](../Level23/GeoZetaDiscr.lean) dimostra che il discriminante di \(F_m\) è \(D\), la segnatura è \((1,1)\) e il discriminante assoluto della chiusura normale è \(N^3\). [family_dedekind](GeometricFamily.lean) e [DedekindProduct](../Level23/GeoProduct.lean) danno
\[
 \zeta_{F_m}(s)=\zeta(s)L(s,\pi_m),\qquad
 \Lambda_{F_m}(s)=\Lambda_{\mathbb Q}(s)\Lambda(s,\pi_m).
\]
La serie degli ideali e la funzione di Dedekind di Mathlib intervengono per \(\Re(s)>1\). [GeoZetaMain](../Level23/GeoZetaMain.lean) costruisce le continuazioni e la simmetria \(s\leftrightarrow1-s\) della completata. [GeoZetaField](../Level23/GeoZetaField.lean) ne dimostra l'unicità meromorfa. Il fattore di completamento del campo è \(N^{s/2}\Gamma_{\mathbb R}(s)\Gamma_{\mathbb C}(s)\).

Infine, il residuo in \(s=1\) e la formula del numero di classi di Mathlib danno il [valore speciale](GeometricFamily.lean)
\[
 \boxed{L(1,\pi_m)=\frac{2\pi\,h_{F_m} R_{F_m}}{\sqrt N}>0.}
\]
Qui \(h_{F_m}\) è il numero di classi e \(R_{F_m}\) il regolatore. Il campo cubico ha esattamente due radici dell'unità.

## Portata

[GeometricReciprocity](../Level23/GeoTheorem.lean) organizza il risultato a partire da un sistema della famiglia. [geometric121](GeometricFamily.lean) istanzia il sistema mediante la teoria dei campi di classe già verificata. Non restano ipotesi di automorfia o di confronto analitico negli enunciati conclusivi della famiglia.

La [linea B](LineaB.md) dà una caratterizzazione galoisiana in ogni rango, estende le immersioni dei coefficienti e formalizza una deduzione analitica condizionale. La parte automorfa incondizionata qui dimostrata riguarda le due componenti di questa famiglia cubica in grado zero. Il caso generale del [primo problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/) rimane aperto in questo progetto. La verifica nativa dell'adattatore esterno richiede ancora gli import compilati di `gln` con Lean 4.34.1.

## Ripetere le verifiche

L'archivio dei sorgenti include le prove e i controlli del progetto. L'archivio completo aggiunge le due esportazioni storiche di prova conservate nel progetto. Per questo risultato si usa la parte di teoria dei campi di classe di HeckeArtin. L'esportazione separata sulla funzione zeta non serve per la v1.21.0. Lean e le dipendenze di Mathlib si installano separatamente. La versione nel manifesto Lake resta quella della base pubblica v1.9.0 per conservarne le impronte originali. La tappa privata v1.21.0 è identificata da `geometric121` e dal commit locale.

Usare Lean 4.35.0, Python 3 e le dipendenze fissate nel manifesto. La ricostruzione delle prove esterne richiede anche Zstandard, un compilatore C compatibile con Lean e spazio per i file temporanei. Dalla cartella estratta `level23`, per ricostruire la base da zero eseguire

```sh
set -e
for f in SHA256SUMS research/SHA256SUMS private23/SHA256SUMS unitary23/SHA256SUMS principal23/SHA256SUMS hzero23/SHA256SUMS family119/SHA256SUMS uniform120/SHA256SUMS geometric121/SHA256SUMS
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
```

Con la base v1.20.0 già compilata si inizia da qui.

```sh
python3 -B geometric121/verify.py --jobs 3
```

Lo [script](verify.py) ricompila i [36 moduli](modules.txt) e [l'aggregatore](../Level23Geometric.lean) trattando gli avvisi come errori. Esegue l'[audit delle dipendenze assiomatiche](Inspect.lean), il [secondo passaggio nel kernel](Replay.lean) e i test numerici. L'opzione `--audit-only` ripete i controlli con gli oggetti già compilati.

Per chiudere l'ipotesi di teoria dei campi di classe della famiglia usare cartelle di lavoro nuove. Con l'archivio completo eseguire

```sh
(cd ../exports && sha256sum --quiet -c SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst --work ../cft121
python3 -B family119/verify_external.py --cft ../cft121 --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft121 --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft121 --family ../family-proof --uniform ../uniform-proof
```

Con i soli sorgenti omettere il controllo di `exports` e l'opzione `--export` con il suo argomento. Lo script recupera dal MIT l'esportazione richiesta e ne verifica l'impronta. Con una directory HeckeArtin già verificata, il percorso alternativo è

```sh
python3 -B private23/verify_cft.py --reuse /percorso/HeckeArtin --work ../cft121
python3 -B family119/verify_external.py --cft ../cft121 --ha /percorso/HeckeArtin --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft121 --ha /percorso/HeckeArtin --family ../family-proof --work ../uniform-proof
python3 -B geometric121/verify_external.py --cft ../cft121 --ha /percorso/HeckeArtin --family ../family-proof --uniform ../uniform-proof
```

La teoria dei campi di classe deriva da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il [protocollo precedente](../research/README.md) descrive la ricostruzione di HeckeArtin. I controlli della v1.21.0 riusano questa base già verificata. Il [rapporto](verifica.txt) distingue i controlli ripetuti in questa versione e quelli ereditati.

## Esiti

L'[audit principale](audit.txt) controlla le dipendenze assiomatiche e registra 485 dichiarazioni con nome. Il [replay](replay.txt) comprende 764 costanti distinte, incluse le dichiarazioni private e ausiliarie. L'[audit del modulo conclusivo](audit_external.txt) aggiunge cinque enunciati, ricontrollati anche con `leanchecker`. Le sole dipendenze assiomatiche dei teoremi conclusivi sono `propext`, `Classical.choice` e `Quot.sound`. Questi controlli usano il kernel di Lean.

Il [test indipendente](check_geometric.py) lavora con aritmetica esatta nella libreria standard di Python. Il [registro](numerics.txt) copre i 16 dispari da 1 a 31 e i sette parametri 115, 127, 193, 461, 483, 7629 e 13921. Si ricostruiscono basi integrali, si calcolano i gradi residui mediante Frobenius sull'anello degli interi modulo \(p\) e si enumerano i reticoli in forma normale di Hermite. Per essere contato come ideale, un reticolo deve essere stabile sotto la moltiplicazione per gli elementi della base dell'anello. Su 4.543.765 reticoli sono stati riconosciuti 1.029 ideali. Tutti i 2.242 fattori locali e i 1.481 conteggi di norma concordano. Il test copre anche tutti i sei elementi di \(S_3\) sui due proiettori. I quantificatori universali sono verificati nelle prove Lean.

| \(m\) | \(D\) | Indice | Caso di controllo |
|---:|---:|---:|---|
| 1 | −23 | 1 | Famiglia originaria di livello 23 |
| 5 | −671 | 1 | Ramificazione in 11 e 61 |
| 115 | −2951 | 11 | Il primo di indice è non ramificato |
| 127 | −3599 | 11 | Il primo di indice si spezza completamente |
| 483 | −37271 | 13 | Il primo di indice è anche ramificato |
| 7629 | −76847 | 143 | Due primi di indice, con comportamenti differenti |
| 13921 | −357383 | 121 | L'indice contiene il quadrato di 11 |
