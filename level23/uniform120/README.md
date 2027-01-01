# Le rappresentazioni automorfe delle cubiche \(t^3-t-m\) · v1.20.0

Quaderno privato di Claudio Mattioni con OpenAI Codex. Lean 4.35.0 e Mathlib. Revisione matematica umana indipendente in attesa.

## Il risultato

Per ogni intero positivo dispari \(m\) scriviamo

\[
4-27m^2=a^2D,\qquad D<0\ \text{privo di fattori quadrati},\qquad N=|D|.
\]

La [v1.19.0](../family119/README.md) associa a questa cubica una forma cuspidale normalizzata \(F_m\) di peso uno, livello \(N\) e carattere quadratico primitivo \(\chi_D\). La sua serie di Dirichlet coincide con la funzione \(L\) della rappresentazione standard bidimensionale del gruppo di Galois \(S_3\) del campo di spezzamento.

Il nuovo [teorema conclusivo](AutomorphicFamily.lean) identifica la rappresentazione generata da questa stessa forma. Denotiamo con \(\Phi_m\) il suo sollevamento adelico e con \(\pi_m\) la rappresentazione ottenuta chiudendo in norma di Petersson lo spazio generato dalle sue traslate a destra. Per ogni \(m\) della famiglia, Lean dimostra che **\(\pi_m\) è unitaria, continua, cuspidale e irriducibile**. In particolare, ogni sottospazio chiuso stabile è nullo oppure coincide con l'intero spazio di \(\pi_m\).

Sono identificati il fattore reale, tutti i fattori finiti e il prodotto tensoriale ristretto che li riunisce. Per una successione di parametri con livelli strettamente crescenti, **ogni operatore lineare di intreccio tra due membri distinti è nullo**, anche senza ipotesi di continuità. La conclusione di infinità usa questa successione. Per due parametri con lo stesso livello la prova di distinzione tramite il centro non dà una conclusione.

## Tutti i modelli ai posti finiti

Per \(p\) primo, sia \(\omega_p\) la componente locale del carattere centrale idelico. Sia \(a_p=a_p(m)\) il coefficiente di \(F_m\). Scriviamo \(I_p(\alpha,\beta)\) per la serie principale normalizzata. La convenzione sulle sezioni è

\[
 f\left(\begin{pmatrix}u&b\\0&w\end{pmatrix}g\right)
 =\alpha(u)\beta(w)\left|\frac{u}{w}\right|_p^{1/2} f(g).
\]

L'azione è per traslazione a destra. La norma è quella dell'integrale sul compatto \(\mathrm{GL}_2(\mathbb Z_p)\) con massa uno. Il [confronto unitario](../Level23/UniComparison.lean) manda il vettore nuovo normalizzato sul vettore ciclico locale e con questa normalizzazione è unico. L'[identificazione liscia](../Level23/UniPSTransport.lean) manda tutte le sezioni localmente costanti esattamente sui vettori fissati da un sottogruppo aperto.

| Posto | Coppia inducente a meno dello scambio | Esponente del conduttore |
|---|---|---:|
| \(p\nmid N\) | Entrambi i caratteri sono non ramificati. I valori su \(p\) sono le due radici di \(Y^2-a_pY+\chi_D(p)\). | 0 |
| \(p\mid N\) | \(1,\omega_p\), con \(\omega_p\) quadratico ramificato e \(\omega_p(p)=\left(\frac{p}{N/p}\right)\) di Jacobi. | 1 |

La [classificazione](../Level23/UniClassification.lean) vale in entrambe le direzioni. Dati due caratteri, poniamo \(E(\alpha,X)=1-\alpha(p)X\) se \(\alpha\) è banale sulle unità, altrimenti \(E(\alpha,X)=1\). Si ha un modello liscio isometrico come sopra se e solo se

\[
  \alpha\beta=\omega_p,\qquad
  E(\alpha,X)E(\beta,X)=1-a_pX+\chi_D(p)X^2.
\]

Il [verso inverso che recupera la coppia dal modello](../Level23/UniPSConverse.lean) parte dall'azione sul vettore nuovo. La prova usa i valori della sezione nell'identità e nell'elemento di Weyl. Tutti i caratteri così trovati sono localmente costanti e la loro sesta potenza è banale. Entrambi gli ordini sono ammessi, anche ai posti ramificati. Le due scritture coincidono quando i caratteri coincidono.

La corrispondenza dei [polinomi e dei conduttori di Artin](../Level23/UniPSEuler.lean) vale anche se \(p\) divide l'indice dell'ordine generato dalla radice della cubica. Il polinomio coincide con il determinante sugli invarianti d'inerzia. La somma degli esponenti dei caratteri coincide con l'esponente di Artin. C'è anche una verifica indipendente [sui vettori fissi](../Level23/UniNew.lean) per tutti gli \(n\geq 0\),

\[
  \pi_{m,p}^{K_1(p^n)}\ne0 \quad\Longleftrightarrow\quad n\geq v_p(N).
\]

Al minimo, lo spazio dei vettori fissi è la retta generata dal vettore nuovo. La formula del prodotto di Eulero per \(\Re(s)>1\) consente di scegliere l'ordine dei caratteri indipendentemente in ogni posto.

### Tre casi che distinguono i fenomeni

* **\(m=1\)** dà \(N=23\). Si ritrova la coppia \(1,\omega_{23}\) con \(\omega_{23}(23)=1\).
* **\(m=5\)** dà \(N=671=11\cdot61\). Entrambi i caratteri centrali ramificati valgono \(-1\) sull'uniformizzante corrispondente. In ciascuno dei due posti il polinomio è \(1-X\).
* **\(m=115,127\)** dà rispettivamente \(N=2951,3599\). Il primo 11 divide l'indice ed è non ramificato in entrambi i casi. Le due cubiche hanno entrambe due radici distinte modulo 11. I coefficienti corretti sono però \(0\) e \(2\). Le coppie di valori su 11 sono quindi \(\{1,-1\}\) e \(\{1,1\}\).

## Dalla singola forma alla rappresentazione

1. **Spazio cuspidale.** [Lo spazio delle traslate](../Level23/UniHilbOrbit.lean) è formato da funzioni automorfe continue con termine costante nullo e carattere centrale fissato. La [forma di Petersson](../Level23/UniHilbPetersson.lean) è definita integrando su una sezione misurabile di volume finito già costruita nel progetto. Per [l'immersione in \(L^2\)](../Level23/UniHilbL2.lean), lo spazio cuspidale è la chiusura delle funzioni cuspidali continue a quadrato integrabile con quel carattere. La traslazione sulla sezione realizza [l'azione unitaria](../Level23/UniHilbCusp.lean). L'uguaglianza con il sollevamento vale quasi ovunque.
2. **Equazioni simultanee.** Le [traslazioni locali](../Level23/UniHecke.lean) del generatore soddisfano le equazioni di Hecke per ogni primo, comprese le equazioni \(U_p\) del livello. Una [ricorrenza locale](../Level23/UniCellCoeff.lean) sui doppi laterali determina i coefficienti misti. Si usano sia l'equazione di Hecke sia la sua aggiunta.
3. **Irriducibilità.** Per un vettore \(x\) con gli stessi dati locali e lo stesso peso reale del vettore unitario \(e\), [la fattorizzazione](../Level23/UniFactor.lean) dà
   \[
   \langle x,\pi_m(g)e\rangle =
   \langle x,e\rangle\,\varphi_\infty(g_\infty)\prod_p \varphi_p(g_p).
   \]
   I fattori finiti sono uguali a uno fuori da un insieme finito. Sottraendo a \(x\) la sua proiezione su \(e\) si ottiene un vettore ortogonale a tutte le traslate di \(e\). La ciclicità lo annulla. Ogni proiezione ortogonale che commuta con l'azione conserva questa retta, e ciò implica [l'irriducibilità](../Level23/UniSimple.lean). La dimostrazione funziona anche quando lo spazio classico delle forme al livello \(N\) ha dimensione maggiore di uno.
4. **Posto reale e prodotto ristretto.** [Il modello di Hardy](../Level23/UniHilbHardy.lean) realizza la componente reale di peso uno. La riflessione scambia le due componenti. [Il prodotto tensoriale](../Level23/UniTensor.lean) usa vettori locali arbitrari in un numero finito di posti e il vettore nuovo normalizzato altrove. Il completamento è unitariamente equivalente a \(\pi_m\), con l'azione componente per componente. L'equivalenza è unica dopo aver fissato il vettore di riferimento.
5. **Infinità.** [La separazione dei livelli](../Level23/UniDistinct.lean) usa la ramificazione dei caratteri centrali. Un primo che divide uno solo dei livelli distingue i caratteri sulle unità locali e forza l'annullamento degli operatori di intreccio.

La serie principale è identificata a tutti i posti \(p\)-adici. Al posto reale l'enunciato formale usa il modello di Hardy. L'ambito della prova è la famiglia dispari della v1.19.0. Restano fuori dall'enunciato le cubiche generali, il programma di Langlands in rango arbitrario e le questioni sugli zeri. Il contributo del lavoro è la formalizzazione esplicita di questo caso della corrispondenza.

## Dove leggere gli enunciati in Lean

| Risultato | Dichiarazione e sorgente |
|---|---|
| Enunciato complessivo senza ipotesi di trasferimento | [`uniform120`](AutomorphicFamily.lean) |
| Tutte le proprietà della rappresentazione e dei fattori | [`AutomorphicReciprocity`, `UnitaryRealization`, `FiniteComponent`](../Level23/UniTheorem.lean) |
| Irriducibilità della rappresentazione e dell'immagine cuspidale | [`irreducible`, `cusp_simple`](../Level23/UniSimple.lean) |
| Modello unitario a ogni primo | [`Form.finite_match`, `Form.finite_irreducible`](../Level23/UniComparison.lean) |
| Irriducibilità algebrica e ammissibilità locale | [`Param.smoothRep_irreducible`, `Param.hilbert_admissible`](../Level23/UniPSSmooth.lean) |
| Recupero dei caratteri a partire dal modello | [`Form.good_models`, `Form.bad_models`, `System.all_models`](../Level23/UniClassification.lean) |
| Fattore reale | [`real_match`, `real_irreducible`](../Level23/UniHilbHardy.lean) |
| Prodotto tensoriale ristretto | [`Tensor.unique_decomposition`, `Tensor.action_irreducible`](../Level23/UniTensor.lean) |
| Infinità e separazione | [`infinite_disjoint`](../Level23/UniDistinct.lean) |

## Ripetere le verifiche

L'archivio dei sorgenti include le prove e i controlli del progetto. L'archivio completo aggiunge le due esportazioni storiche di prova conservate nel progetto. Per questo risultato si usa la parte di teoria dei campi di classe di HeckeArtin. L'esportazione separata sulla funzione zeta non serve per la v1.20.0. Lean e le dipendenze di Mathlib si installano separatamente. La versione nel manifesto Lake resta quella della base pubblica v1.9.0 per conservarne le impronte originali. La tappa privata v1.20.0 è identificata da `uniform120` e dal commit locale.

Usare Lean 4.35.0, Python 3 e le dipendenze fissate nel manifesto. La ricostruzione delle prove esterne richiede anche Zstandard, un compilatore C compatibile con Lean e spazio per i file temporanei. Dalla cartella estratta `level23`, per ricostruire la base da zero eseguire

```sh
set -e
for f in SHA256SUMS research/SHA256SUMS private23/SHA256SUMS unitary23/SHA256SUMS principal23/SHA256SUMS hzero23/SHA256SUMS family119/SHA256SUMS uniform120/SHA256SUMS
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
```

Con la base v1.19.0 già compilata si inizia da qui.

```sh
python3 -B uniform120/verify.py --jobs 3
```

Lo [script](verify.py) ricompila i [54 moduli](modules.txt) e [l'aggregatore](../Level23Uniform.lean) trattando gli avvisi come errori. Esegue l'[audit delle dipendenze assiomatiche](Inspect.lean), il [secondo passaggio nel kernel](Replay.lean) e i test numerici. L'opzione `--audit-only` ripete i controlli con gli oggetti già compilati.

Per chiudere l'ipotesi di teoria dei campi di classe della famiglia usare cartelle di lavoro nuove. Con l'archivio completo eseguire

```sh
(cd ../exports && sha256sum --quiet -c SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst --work ../cft120
python3 -B family119/verify_external.py --cft ../cft120 --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft120 --family ../family-proof
```

Con i soli sorgenti omettere il controllo di `exports` e l'opzione `--export` con il suo argomento. Lo script recupera dal MIT l'esportazione richiesta e ne verifica l'impronta. Con una directory HeckeArtin già verificata, il percorso alternativo è

```sh
python3 -B private23/verify_cft.py --reuse /percorso/HeckeArtin --work ../cft120
python3 -B family119/verify_external.py --cft ../cft120 --ha /percorso/HeckeArtin --work ../family-proof
python3 -B uniform120/verify_external.py --cft ../cft120 --ha /percorso/HeckeArtin --family ../family-proof
```

La teoria dei campi di classe deriva da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il [protocollo precedente](../research/README.md) descrive la ricostruzione di HeckeArtin. I controlli della v1.20.0 riusano questa base già verificata. Il [rapporto](verifica.txt) distingue i controlli ripetuti in questa versione e quelli ereditati.

## Risultati dei controlli

Il [registro principale](audit.txt) elenca 724 dichiarazioni pubbliche. Il [replay](replay.txt) comprende 1.090 costanti distinte, incluse quelle private e ausiliarie. L'[audit conclusivo](audit_external.txt) aggiunge quattro dichiarazioni pubbliche. Il modulo conclusivo è ricontrollato con `leanchecker`. Le sole dipendenze assiomatiche del teorema `uniform120` sono `propext`, `Classical.choice` e `Quot.sound`. Il replay usa nuovamente il kernel di Lean.

Il [controllo numerico indipendente](check_uniform.py) usa aritmetica esatta e la sola libreria standard di Python. Il comando `python3 -B uniform120/check_uniform.py` verifica 2.046 coppie di parametro e primo per 21 parametri, con 24.552 coefficienti di Eulero. Comprende conteggi di radici mediante sollevamento di Hensel, controlli dei caratteri ramificati e calcoli matriciali sui rappresentanti di Hecke. Tra i casi compare anche \(m=483\), per cui 13 divide sia l'indice sia il conduttore. Il [registro numerico](numerics.txt) riporta i conteggi, tra cui 27.796 permutazioni di rappresentanti. Questi test finiti affiancano la prova universale in Lean.
