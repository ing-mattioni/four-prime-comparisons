# Dalla cubica alla rappresentazione unitaria di livello 23

**Quaderno privato · v1.14.0, v1.15.0 e v1.16.0 · 30 dicembre 2026**

Direzione della ricerca di Claudio Mattioni. Formalizzazione e verifiche con OpenAI Codex. Il lavoro prosegue dal commit locale `0c46c83` sugli ideli e sui coefficienti di Whittaker. Revisione umana indipendente in attesa.

## Che cosa si ottiene

Poniamo \(G=\mathrm{GL}_2\), \(f(z)=\eta(z)\eta(23z)\) e chiamiamo \(\Phi\) il suo sollevamento adelico. Sia \(\pi\) la rappresentazione generata dalle traslate destre di \(\Phi\) e sia \(v=\Phi/\|\Phi\|\). La formula centrale di questo quaderno è

\[
 \langle v,\pi(g)v\rangle =
 C_\infty(g_\infty)\prod_p C_p(g_p)
 \qquad(g\in G(\mathbb A_{\mathbb Q})).
\]

I fattori si calcolano dalle coordinate locali di \(g\), dai numeri di radici della cubica \(X^3-X-1\) nei campi primi, dal carattere centrale e dal peso reale. Il prodotto ha solo un numero finito di termini diversi da 1. La formula determina **tutta la rappresentazione con il suo vettore ciclico** a meno di un'unica equivalenza unitaria che preserva quel vettore.

Il motivo è visibile già sulle traslate. Il prodotto scalare di \(\pi(g)v\) e \(\pi(h)v\) è il coefficiente calcolato in \(g^{-1}h\). Si conoscono così tutti i prodotti scalari su uno spazio denso. La corrispondenza fra due famiglie di traslate si estende per continuità a un'isometria suriettiva che intreccia le azioni. La dimostrazione comprende il passaggio al completamento e l'unicità.

I moduli di accesso sono `GlobalCoefficient.lean` e `UnitaryReconstruction.lean` nella cartella `Level23`. Gli enunciati da cercare sono `global_explicit`, `cyclic_coefficient`, `finite_reconstruction`, `real_reconstruction` e `global_reconstruction`.

## v1.14.0 · Una misura e uno spazio di Hilbert concreti

**17 moduli, commit locale `ee8cf1b`.** Si costruisce una misura invariante di massa finita e strettamente positiva sul quoziente per \(G(\mathbb Q)\) e per il centro \(Z(\mathbb A)\). Per la costruzione si aggiungono al gruppo razionale le potenze dello scalare reale 2 con componenti finite identiche. Questa scelta ausiliaria permette di controllare il determinante assoluto in una fascia di rapporto 4. Una copertura di Siegel di misura finita e una sezione misurabile danno la misura di partenza. La proiezione elimina il centro intero. Lean usa l'inversione per passare alla convenzione di quoziente della libreria.

Per il carattere centrale \(\omega\), il prodotto \(\overline{F}H\) scende al quoziente. L'integrale definisce il prodotto di Petersson, positivo definito sullo spazio delle traslate. La sua invarianza dà una rappresentazione unitaria con azione congiuntamente continua. Il completamento si immerge isometricamente in \(L^2\) sulla sezione, con immagine contenuta nella chiusura del sottospazio cuspidale a carattere centrale fissato. L'identità di traslazione quasi ovunque è provata sui rappresentanti dello spazio denso.

| Passaggio | File e dichiarazioni Lean |
|---|---|
| Copertura e dominio | `SiegelAdelic`, `LatticeDomain`, `LatticeUnimodular` |
| Misura sul quoziente | `LatticeQuotient.quotient_volume`, `quotient_invariant`, `petersson_quotient` |
| Modello in \(L^2\) | `PeterssonL2` con `realize`, `realize_cuspidal` e `realize_translate` |
| Azione unitaria | `UnitaryStrong` e `UnitaryEigen` con `joint`, `center` e `vector_spec` |

## v1.15.0 · Molteplicità uno e irriducibilità

**15 moduli, commit locale `818f124`.** Il sottospazio di peso uno e carattere \(\chi_{-23}\) ha dimensione complessa 1. Moltiplicare per \(f\) porta in peso due. Il vincolo sui primi due coefficienti in peso due e la normalizzazione di \(f\) determinano la forma di partenza.

Sul lato adelico occorre un passaggio analitico ulteriore. Le medie sul sottogruppo compatto e l'olomorfia debole dei coefficienti reali consentono di trasferire il vincolo al completamento. La proiezione ortogonale su un sottospazio chiuso invariante conserva il tipo prescritto. Manda quindi il vettore ciclico in un suo multiplo. Per idempotenza e ciclicità, il sottospazio è nullo oppure coincide con l'intero spazio.

I punti di controllo sono `Classical.dimension_one` e `normalized_unique` in `Dimension23`, poi `weak_holomorphic`, `unique_type` e `adelic_irreducible` in `PeterssonSimple`. L'irriducibilità è quella unitaria, rispetto ai sottospazi chiusi invarianti. La dimensione uno riguarda un tipo nello spazio di Hilbert di dimensione infinita.

## v1.16.0 · Dai fattori locali alla rappresentazione

**70 moduli.** A ogni posto si prende lo spazio ciclico chiuso del gruppo locale, immerso in \(G(\mathbb A)\). L'azione ristretta è continua e irriducibile. Per i posti finiti la retta fissata da \(K_p\) è esattamente quella del vettore di livello. Qui \(K_p=\mathrm{GL}_2(\mathbb Z_p)\) se \(p\ne23\), mentre \(K_{23}=K_1(23)\) impone l'ultima riga \((0,1)\) modulo 23. Il carattere del centro esclude un vettore sferico non nullo a 23.

### La parte finita

Normalizziamo la misura di Haar locale con \(\operatorname{vol}(K_p)=1\). Per il vettore di livello l'integrale sul doppio laterale di \(\mathrm{diag}(p,1)\) ha autovalore \(\sqrt p\,a_p\), con

\[
 r_p=\#\{x\in\mathbb F_p:x^3-x-1=0\},\qquad a_p=r_p-1.
\]

Poniamo \(\delta_p=1\) fuori da 23 e \(\delta_{23}=0\), \(\chi_p=\chi_{-23}(p)\) e \(u_n=C_p(\mathrm{diag}(p^n,1))\). L'integrale usa \(p+\delta_p\) classi laterali. Da qui si ricava

\[
 u_0=1,\quad u_1=\frac{\sqrt p\,a_p}{p+\delta_p},\qquad
 p\,u_{n+2}=\sqrt p\,a_p u_{n+1}-\chi_p u_n .
\]

Per \(n\ge2\) la soluzione è

\[
 \boxed{\quad u_n=\frac{p\,b_n-\delta_p\chi_p b_{n-2}}
 {(p+\delta_p)\,p^{n/2}}\quad}
 \qquad b_n=a_{p^n}.
\]

Si leggono i \(b_n\) direttamente dalla tabella.

| \(r_p\) | \(b_n\) per \(n=0,1,2,\ldots\) |
|---|---|
| 3 | \(n+1\) |
| 2 | Sempre 1, solo a 23 |
| 1 | Periodo \(1,0\) |
| 0 | Periodo \(1,-1,0\) |

A 23 si ottiene \(u_n=23^{-n/2}\) per ogni \(n\ge0\). Per una matrice arbitraria la decomposizione di Cartan o quella di Iwahori riduce il calcolo ai valori diagonali. Lo scalare centrale contribuisce attraverso \(\omega_p\), l'inversione coniuga il valore e le celle con il fattore di Weyl a 23 danno zero. La risposta è indipendente dalla scelta della decomposizione. L'esistenza delle coordinate locali in Lean usa scelta classica.

Il polinomio ricavato dall'integrale locale e dal centro soddisfa

\[
 1-a_p T+\chi_p T^2
  = \det(1-T\,\rho(\mathrm{Frob}_p)\mid V^{I_p})
  = \prod_{\mathfrak p\mid p}(1-\xi_{\mathfrak p}(\varpi_{\mathfrak p})T^{f_{\mathfrak p}}).
\]

Qui \(D=\mathbb Q(\sqrt{-23})\), \(\xi\) è uno dei due caratteri induttori non banali e \(f_{\mathfrak p}\) è il grado residuo del primo di \(D\). Alla prima uguaglianza si usa Frobenius aritmetico. Sopra 23 il gruppo di decomposizione del campo di spezzamento è l'inerzia, la sua azione si diagonalizza come \(1\oplus\det\rho\) e la prima coordinata è la retta fissa. Il polinomio è \(1-T\). Il prodotto dei fattori inversi a \(T=p^{-s}\) coincide, per \(\Re(s)>1\), con la funzione di Artin completata divisa per i fattori di conduttore e gamma.

### Il posto reale

Per \(g=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)\) a determinante positivo la formula è

\[
 C_\infty(g)=\frac{\sqrt{\det(g)}}{ci+d}\cdot\frac{2i}{g\cdot i+i}.
\]

Per determinante negativo vale zero. Il modello su due copie dello spazio di Hardy usa il nucleo di Szegő \(2i/(z-\bar w)\). Le due componenti sono ortogonali e una riflessione le scambia. Ogni carattere del sottogruppo delle rotazioni compare con molteplicità al più uno.

Al posto complesso di \(D\) entrambi i caratteri idelici si restringono al carattere banale. L'induzione da \(\mathbb C^\times\) al gruppo di Weil reale è realizzata con l'induzione di Mathlib. L'azione corrisponde alla coniugazione complessa sul lato di Artin e, attraverso il gruppo delle componenti, sui due tipi estremi del modello reale. Le parità danno \(\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)=\Gamma_{\mathbb C}(s)\).

### Il prodotto tensoriale ristretto

Si costruisce uno spazio di Hilbert a partire dai tensori di vettori locali arbitrari che coincidono con il vettore distinto quasi ovunque. Si verifica la positività della matrice dei prodotti scalari, si passa al quoziente per i vettori di norma nulla e si completa. L'isometria unitaria

\[
 \widehat{\bigotimes}'_v(\mathcal H_v,v_v)
 \ \xrightarrow{\ \sim\ }\ \mathcal H_\pi
\]

intreccia l'azione componente per componente, manda il tensore di riferimento in \(v\) e rispetta le singole inclusioni locali. La normalizzazione e l'equivarianza ne determinano l'unicità.

| Risultato | Dove verificarlo in `Level23` |
|---|---|
| Azioni e retta locale | `UnitaryComponents`, `LocalNewvector.fixed_line`, `PlaceCenter` |
| Integrale e polinomi | `LocalHaar.local_eigen`, `LocalPolynomial` con `local_artin`, `local_idele`, `local_product` |
| Formula su ogni matrice | `LocalRecurrence`, `LocalFormula`, `LocalCoefficient` con `radial_formula`, `bad_answer`, `coefficient_answer`, `answer_independent` |
| Ramificazione | `PlaceParameter` con `Artin.ramified_parameter` e `PlaceSpherical` con `coeff_weyl23` |
| Posto reale | `HardyPetersson`, `HardyFormulas`, `HardyCompact`, `HardyIdelic`, `HardyCorrespondence`, `HardyParameter` |
| Prodotto ristretto | `UnitaryFullAction` con `fullAction_pure` e `full_intertwining`, `UnitaryCanonical` con `decomposition_unique` |
| Ricostruzione | `GlobalCoefficient`, `UnitaryUniqueness`, `UnitaryReconstruction` |

Nelle tabelle i nomi di file seguiti da una dichiarazione indicano dove cercarla. I nomi Lean completi sono elencati in `unitary23/audit.txt`.

## Portata e limiti

Il risultato riguarda questa rappresentazione diedrale di dimensione due e questa specifica forma di peso uno. La ricostruzione richiede il coefficiente di matrice completo. Il solo polinomio di Eulero al primo ramificato perde l'azione sulla seconda coordinata. La prova tiene conto anche del carattere centrale, del livello e della decomposizione locale.

La costruzione individua il sottospazio ciclico in \(L^2\). Una classificazione di tutto lo spettro cuspidale, la corrispondenza locale generale di Langlands, un confronto separato con tutti i modelli di serie principali \(p\)-adiche e la reciprocità globale in rango arbitrario restano fuori dagli enunciati. Non si deduce alcuna ipotesi di Riemann. La novità rivendicata qui riguarda la realizzazione esplicita e verificata in Lean di questo esempio classico. La priorità della formalizzazione non è stata accertata da revisori indipendenti.

## Come ripetere le verifiche

Entrambi gli archivi contengono i sorgenti della base e di tutte le tappe private. L'archivio completo aggiunge le due esportazioni storiche compresse. Il nuovo blocco si appoggia alla parte nativa della tappa idelica. L'identificazione orientata precedente con la reciprocità di classe si riproduce separatamente seguendo `private23/README.md`. Le due esportazioni esterne non sono importate dai 102 moduli nuovi. Le dipendenze di Lean e Mathlib vanno installate anche usando l'archivio completo.

Dalla directory `level23`, con Python 3 e Lean 4.35.0, eseguire

```sh
sha256sum --check SHA256SUMS
sha256sum --check research/SHA256SUMS
sha256sum --check private23/SHA256SUMS
sha256sum --check unitary23/SHA256SUMS
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
python3 -B private23/verify_native.py --jobs 2
python3 -B unitary23/verify.py --jobs 2
```

Il comando finale ricompila i 102 moduli con gli avvisi come errori e compila l'aggregatore `Level23Unitary.lean`. Verifica gli assiomi, ripete il controllo delle costanti con il kernel e confronta i risultati numerici esatti. Per ripetere gli ultimi tre controlli a compilazione già avvenuta usare `python3 -B unitary23/verify.py --audit-only`. Per il solo esperimento aritmetico basta `python3 -B unitary23/radial.py`.

Il rapporto `unitary23/verifica.txt` distingue i nomi pubblici dalle costanti interne. Il secondo passaggio usa lo stesso kernel di Lean, caricando inizialmente solo gli import esterni al blocco. Le occorrenze duplicate sono accorpate dopo avere confrontato tipi, valori e parametri di universo. L'esperimento numerico usa lo sviluppo pentagonale, il grado del massimo comune divisore della cubica con \(X^p-X\) e la ricorrenza riscalata a coefficienti interi. Per \(p\le5000\) conta anche le radici per enumerazione diretta.

Il numero di versione del manifesto Lake resta quello della base pubblicata v1.9.0. Le tre versioni successive qui descritte sono tappe di ricerca private. Licenza e attribuzioni della base sono in `LICENSE`, `NOTICE` e nelle guide precedenti.
