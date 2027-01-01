# Ideli, forma adelica e modello di Whittaker al livello 23

**Quaderno privato · 30 dicembre 2026 · Lean 4.35.0 e Mathlib v4.35.0**

Direzione della ricerca di Claudio Mattioni. Formalizzazione e verifiche con OpenAI Codex. Il punto di partenza è il lavoro privato delle tappe 1.10–1.12, commit locale `ecbde37`. Revisione umana indipendente in attesa.

## Come leggere il risultato

Sia \(K\) il campo di spezzamento di \(X^3-X-1\) e sia \(D=\mathbb Q(\sqrt{-23})\). Ci sono due modi particolarmente diversi di calcolare lo stesso fattore di Eulero. Dal lato galoisiano si considera il Frobenius aritmetico sugli invarianti d'inerzia della rappresentazione standard di \(S_3\). Dal lato adelico si integra una funzione su un doppio laterale di Hecke e si misura l'azione del centro. C'è anche una terza descrizione, come prodotto su tutti gli ideali primi di \(D\) sopra \(p\).

Per ogni primo \(p\) e ogni \(g\in\mathrm{GL}_2(\mathbb A_{\mathbb Q})\), Lean identifica i tre polinomi

\[
 \det(1-T\,\rho(\mathrm{Frob}_p)\mid V^{I_p})
 = 1-A_p(g)T+B_pT^2
 = \prod_{v\mid p}\bigl(1-\xi_v(\varpi_v)T^{f_v}\bigr).
\]

Qui \(f_v\) è il grado residuo e \(\xi\) è uno dei due caratteri induttori. Il termine \(A_p(g)\) è il rapporto tra l'integrale di Hecke e \(\sqrt p\,\Phi(g)\). Questo denominatore è sempre diverso da zero. Il termine \(B_p\) è il valore del carattere centrale su un'uniformizzante se tale carattere è banale sulle unità locali, e zero altrimenti.

Il calcolo dà \(A_p(g)=a_p=\#\{x\in\mathbb F_p:x^3-x-1=0\}-1\) e \(B_p=\chi_{-23}(p)\). In particolare a \(2\) si ottiene \(1+T+T^2\), a \(23\) si ottiene \(1-T\). Il grado scende a uno proprio dove il carattere centrale è ramificato.

Le prove principali si trovano nei moduli `AdelicPolynomial`, `AdelicCorrespondence` e `IdelicResults`. I primi due si appoggiano alla base del progetto e a Mathlib. Il terzo usa anche la prova esterna di reciprocità per identificare **quale** dei due caratteri induttori agisce su ciascun ideale primo.

## Dai caratteri galoisiani agli ideli

Per un campo di numeri \(E\), il gruppo delle classi ideliche è \(C_E=\mathbb A_E^\times/E^\times\). La mappa all'ordinario gruppo delle classi associa all'idelo \(u\) la classe di \(\prod_v\mathfrak p_v^{\operatorname{ord}_v(u_v)}\). Il prodotto è finito fuori dalle unità. La costruzione passa al quoziente, è continua e suriettiva. Il teorema `Level23.Idelic.unramifiedEquiv` identifica i caratteri del gruppo delle classi con quelli di \(C_E\) banali sulle unità finite e sull'intera parte archimedea.

Per \(D\) il numero di classi è tre. La classe di \(\mathfrak p=(2,w)\), con \(w=(1+\sqrt{-23})/2\), fissa l'orientamento mediante il suo Frobenius aritmetico. I due caratteri \(\xi,\xi^2\) scambiati dalla coniugazione danno lo stesso prodotto sui primi razionali. Questa uguaglianza, presa da sola, lascia indeterminato quale carattere si debba associare alla retta galoisiana scelta.

Il passaggio decisivo è `Level23.Inductor.oriented_reciprocity`. Dopo avere trasportato le immersioni locali e il Frobenius dal modello usato nella prova di teoria dei campi di classe, si dimostra per **ogni** ideale primo del campo quadratico che

\[
 \operatorname{oriented}([\mathfrak p_v])=\operatorname{Frob}_{v}(K/D).
\]

`local_oriented` e `local_opposite` lo traducono nei valori sulle uniformizzanti arbitrarie. `oriented_unique` dà l'unicità fra i caratteri idelici non ramificati nel senso precisato sopra. Il teorema `arithmetic_correspondence` riunisce l'ordine tre, i valori locali, le equivalenze delle due induzioni assolute e i prodotti di Hecke. A \(23\) è ramificata l'estensione quadratica di \(\mathbb Q\). L'estensione \(K/D\) resta non ramificata anche in quel posto.

### Le due famiglie già studiate

- `Level23.Inductor.realized` costruisce, per un'estensione finita galoisiana \(L/\mathbb Q\), un sottocampo \(E\) e un carattere del sottogruppo che lo fissa, il carattere di Hecke nel modello idelico della prova esterna. Sono verificati corrispondenza, unicità, ordine, dati locali finiti, criterio d'inerzia e parità archimedea. Il campo \(E\) viene identificato con una sua copia in \(\mathbb C\).
- `cubic_family` applica il trasferimento al gruppo delle classi ideliche di Mathlib alla famiglia \(X^3-X-m\) per i parametri dispari della ricerca precedente. `hecke_strip` ottiene per i prodotti di Hecke dei caratteri di classe, anche dopo aver tolto un insieme finito di posti, continuazione meromorfa, olomorfia nella striscia aperta e la condizione \(\Re(s)=1/2\) sugli zeri nella striscia. Questa parte applica il risultato analitico importato.
- `Kummer.kummer_order` conserva l'ordine \(p\) del carattere induttore della famiglia \(X^p-2\). La costruzione adelica esplicita di rango due qui descritta riguarda il solo livello 23.

## La forma su GL₂ degli adeli

`Adelic.decomposition` permette di ridurre ogni punto adelico a un rappresentante con determinante reale positivo e parte finita in \(K_1(23)\). L'indipendenza dalla scelta rende ben definita \(\Phi\). La funzione è continua, limitata, mai nulla, invariante a sinistra per \(\mathrm{GL}_2(\mathbb Q)\) e a destra per il sottogruppo compatto aperto di livello. Sulla sezione \(g_z\) del semipiano superiore si ha esattamente

\[
 \Phi(g_z)=\sqrt{\Im z}\,\eta(z)\eta(23z).
\]

Il comportamento per rotazioni è quello del peso uno. Il carattere centrale `Adelic.omega` è un carattere continuo unitario di \(C_\mathbb Q\) di ordine due. Ha componente segno all'infinito. Al posto sopra 23 è banale su \(1+23\mathbb Z_{23}\) e vale \(-1\) su \(-1\).

Per il sottogruppo unipotente superiore \(u(t)\), `Adelic.cuspidal` dimostra

\[
   \int_{\mathbb A_{\mathbb Q}/\mathbb Q}\Phi(u(t)g)\,dt=0
   \qquad\text{per ogni }g.
\]

Il teorema `Adelic.Orbit.haar_eigen` integra sulla doppia classe \(K_1(23)\operatorname{diag}(1,p)^{-1}K_1(23)\) agli adeli finiti, con volume del sottogruppo uguale a uno. L'autovalore è \(\sqrt p\,a_p\), anche a 23. Il teorema `Adelic.completed_product` dà il prodotto convergente per \(\Re(s)>1\), con la stessa funzione completata intera del progetto

\[
 \Lambda(s)=23^{s/2}\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)L(s),
 \qquad \Lambda(s)=\overline{\Lambda(1-\bar s)} .
\]

## Il modello di Whittaker e il punto ancora aperto

Sia \(\mathcal V\) lo spazio vettoriale delle combinazioni lineari finite dei traslati destri di \(\Phi\). Per ogni \(f\in\mathcal V\), Lean verifica continuità, limitatezza, invarianza razionale, liscezza ai posti finiti e annullamento di tutti i termini costanti.

La mappa di Whittaker sulla frequenza uno è

\[
 \mathcal W(f)(g)=
 \int_{\mathbb A_{\mathbb Q}/\mathbb Q}
 f(u(t)g)\overline{\psi(t)}\,dt.
\]

Nel namespace `Level23.Adelic.Automorphic`, `model_unipotent` verifica la trasformazione secondo il carattere additivo \(\psi\), `model_right` l'intreccio con le traslazioni destre e `model_injective` l'iniettività sull'intero spazio \(\mathcal V\). Il passaggio chiave è che le frequenze razionali separano i punti del quoziente compatto. La densità di Stone–Weierstrass dà l'unicità dei coefficienti di Fourier. Le traslazioni diagonali razionali recuperano tutte le frequenze non nulle dalla frequenza uno. La cuspidalità controlla la frequenza zero.

Per \(r\in\mathbb Q^\times\), i tre teoremi `index_positive`, `index_negative` e `index_nonintegral` calcolano

\[
 \mathcal W(\Phi)(\operatorname{diag}(r,1)g_z)
 =\begin{cases}
  \operatorname{vol}(\mathbb A/\mathbb Q)\sqrt{\Im z}\,a_n e^{2\pi i n z}
     & r=n\in\mathbb Z_{>0},\\
  0 & \text{altrimenti}.
 \end{cases}
\]

La prova esprime \(a_n\) come prodotto dei termini locali sulle potenze dei primi che dividono \(n\). Il volume compare esplicitamente per rendere trasparente la scelta della misura.

**Limite della formalizzazione.** Esiste anche un quoziente algebrico irriducibile di dimensione infinita di \(\mathcal V\), che conserva un vettore non nullo di livello \(K_1(23)\), peso uno, il carattere centrale e gli autovalori di Hecke. L'iniezione di Whittaker riguarda lo spazio ciclico prima del quoziente. Rimangono da costruire una realizzazione unitaria irriducibile nello spazio cuspidale \(L^2\) modulo il centro e la corrispondenza locale completa delle rappresentazioni. L'uguaglianza dei polinomi e l'equazione funzionale non bastano da sole a ottenere queste conclusioni. L'obiettivo generale di reciprocità di Langlands resta aperto in questo progetto.

## Verifiche e riproduzione

| Verifica | Esito |
|---|---|
| 51 moduli Lean sulla base precedente | 680 dichiarazioni con nome |
| 7 moduli con la prova esterna di reciprocità e dei prodotti di Hecke | 79 dichiarazioni con nome e ricontrollo con `leanchecker` |
| Assiomi rilevati | Solo `propext`, `Classical.choice` e `Quot.sound` |
| Test aritmetico indipendente | 1.229 primi fino a 10.000, primi 10.000 coefficienti, zero discrepanze |

I totali comprendono definizioni, lemmi e dichiarazioni generate con nome. I due audit esaminano anche gli ausiliari privati. La verifica numerica riduce forme quadratiche di discriminante \(-23\) e confronta i fattori con le radici della cubica, il carattere quadratico e l'espansione del prodotto eta mediante il teorema pentagonale.

Tutti i percorsi che seguono sono relativi a `level23` nell'archivio. Usare Elan, Git, Python 3.10 o successivo, `zstd` e gli strumenti GNU per SHA-256. Servono le dipendenze del manifesto Lake. Dalla cartella `level23`, su una copia nuova, eseguire in ordine

```sh
sha256sum --check SHA256SUMS
sha256sum --check research/SHA256SUMS
sha256sum --check private23/SHA256SUMS
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
python3 -B private23/verify_native.py --jobs 2
```

Il file `Level23Idelic.lean` raccoglie i moduli nativi. Per ripetere soltanto l'audit dei moduli già compilati e il test numerico usare `python3 -B private23/verify_native.py --audit-only`. I rapporti sono `private23/audit.txt` e `private23/numerics.txt`.

Per la parte che usa HeckeArtin, con il pacchetto completo, eseguire

```sh
(cd ../exports && sha256sum --check SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst
```

Con il pacchetto dei sorgenti, `python3 -B private23/verify_cft.py` recupera l'export dal registro del MIT. Lo script ricostruisce la dipendenza e compila i sette moduli in `private23/cft.txt`, confronta `private23/audit_cft.txt` e li ricontrolla con `leanchecker`. Riservare diversi GB temporanei. In questa sessione si è usato `--reuse` con la cartella già verificata della tappa precedente, ricompilando tutti i nuovi moduli in una cartella separata. Il registro precedente `research/replay.txt` documenta le 22.907 dichiarazioni accettate nella ricostruzione dell'export. `private23/verifica.txt` registra i controlli di questa tappa.

La prova esterna proviene da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il digest SHA-256 del flusso HeckeArtin decompresso è `65330f4a561f611b2ae694fea647bb7bf1b84dab7fa06468d1b3395bf4acb100`. Il secondo export è incluso per riprodurre le verifiche storiche. Le prove del progetto `constantterm/gln` non sono importate. Per le attribuzioni della base si vedano `NOTICE`, `LICENSE` e `research/README.md`.
