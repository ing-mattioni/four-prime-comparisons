# Le forme di peso uno delle cubiche \(t^3-t-m\) · v1.19.0

Quaderno privato di Claudio Mattioni con OpenAI Codex. Lean 4.35.0 e Mathlib. Revisione matematica umana indipendente in attesa.

## Che cosa abbiamo dimostrato

Per ogni intero positivo dispari \(m\), scriviamo

\[
f_m(t)=t^3-t-m,\qquad \Delta_m=4-27m^2=a^2D,\qquad
D\text{ privo di fattori quadrati},\quad N=|D|.
\]

Il campo di spezzamento \(L_m\) ha gruppo \(S_3\). Il suo sottocampo quadratico \(E_m\) ha discriminante \(D<0\), con \(N\equiv7\pmod 8\). Sia \(\rho_m\) la rappresentazione di dimensione due sul piano a somma nulla. Il suo conduttore di Artin è \(N\).

Il teorema [family119](FamilyReciprocity.lean) dà una forma cuspidale normalizzata di peso uno e livello \(N\), con carattere quadratico primitivo \(\chi_D(d)=(d/N)\) di Jacobi. È una forma propria di Hecke, anche ai primi del livello, e sta fuori dallo spazio generato dalle forme vecchie. Le sue funzioni \(L\) ordinaria e completata coincidono con quelle definite dai determinanti della rappresentazione di Artin. La costruzione fornisce anche una funzione cuspidale esplicita su \(\mathrm{GL}_2(\mathbb A_{\mathbb Q})\).

La seconda conclusione sceglie una successione di parametri con livelli strettamente crescenti. Le forme sono linearmente indipendenti su \(\mathbb C\). A due a due si distinguono già per un coefficiente di indice primo. I campi cubici, i sottocampi quadratici e i campi di spezzamento sono, in ciascuna delle tre famiglie, a due a due non isomorfi su \(\mathbb Q\).

Le definizioni [ThetaReciprocity e InfiniteFamily](../Level23/FamTheorem.lean) precisano le conclusioni. Il quantificatore `Parameter` è il sottotipo dei naturali dispari. Il [passaggio di teoria dei campi di classe](FamilyTransfer.lean) chiude l'ipotesi `HasClassTransfer` del [sistema intermedio](../Level23/FamSystem.lean). L'enunciato finale non richiede al lettore alcun carattere, alcuna ipotesi di automorfia o alcuna esclusione di primi.

## Come si calcolano i coefficienti

Con \(q=e^{2\pi iz}\) e un carattere \(c\) di ordine tre del gruppo delle classi di \(E_m\), la forma è

\[
F_m(z)=\sum_{\mathfrak a\ne0}c([\mathfrak a])q^{\mathrm N\mathfrak a}
      =\sum_{n\ge1}a_n(m)q^n.
\]

La prima somma percorre gli ideali interi non nulli. Il carattere è determinato dai valori di Frobenius una volta fissata la retta inducente. L'altra scelta, \(c^2\), dà gli stessi coefficienti. Sono interi, con \(a_1=1\). Per un primo \(p\) usiamo \(P_p(X)=1-a_pX+\chi_D(p)X^2\).

| Condizione | \(a_p\) | \(P_p(X)\) |
|---|---:|---|
| \(p\nmid\Delta_m\), nessuna radice | \(-1\) | \(1+X+X^2\) |
| \(p\nmid\Delta_m\), una radice | \(0\) | \(1-X^2\) |
| \(p\nmid\Delta_m\), tre radici | \(2\) | \((1-X)^2\) |
| \(p\mid D\) | \(1\) | \(1-X\) |
| \(p\mid\Delta_m,\ p\nmid D,\ D\) quadrato modulo \(p\) | \(2\) | \((1-X)^2\) |
| \(p\mid\Delta_m,\ p\nmid D,\ D\) non quadrato modulo \(p\) | \(0\) | \(1-X^2\) |

Le radici sono contate senza molteplicità in \(\mathbb F_p\). La moltiplicatività per indici coprimi e la ricorrenza
\[
a_{p^{r+2}}=a_pa_{p^{r+1}}-\chi_D(p)a_{p^r}
\]
determinano ogni coefficiente.

**Due prove di controllo.** Per \(m=1\) si ritrova identicamente \(\eta(z)\eta(23z)\). Per \(m=115\) e \(127\) la cubica ha in entrambi i casi due radici distinte modulo \(11\), ma i livelli sono \(2951\) e \(3599\). Il primo dà \(a_{11}=0,\ a_{121}=1\), il secondo \(a_{11}=2\). La formula ingenua “radici meno uno” restituirebbe 1 in entrambi i casi. Si vedano [first_eta, corrected115 e contrast_index](../Level23/FamExamples.lean).

## La stima ottimale

Per \(n\ge1\) Lean verifica simultaneamente
\[
 |a_n(m)|\le \tau(n),\qquad 3a_n(m)^2\le4n.
\]
La costante \(2/\sqrt3\) per \(|a_n|/\sqrt n\) è ottimale. L'uguaglianza nella seconda stima vale esattamente quando \(n=3\) e \(3\mid m\). Più precisamente,
\[
 a_n(m)^2>n\quad\Longleftrightarrow\quad
 n\in\{3,15\}\ \text{e}\ n\mid m .
\]
Per esempio, \(m=15\) dà \(a_3=2\) e \(a_{15}=4\). La [dimostrazione aritmetica](../Level23/FamConstantSharp.lean) usa i fattori locali e la moltiplicatività. La [normalizzazione di Whittaker](../Level23/FamConstantFamily.lean) recupera lo stesso massimo per i coefficienti normalizzati.

## Dalla serie theta alla corrispondenza

1. **Aritmetica e geometria.** [FamGeomScheme](../Level23/FamGeomScheme.lean) costruisce lo schema cubico finito, étale, liscio e proiettivo. [FamGeomAll](../Level23/FamGeomAll.lean) identifica le realizzazioni semplici di \(H^0\) e i proiettori razionali. [FamLatticeDiscr](../Level23/FamLatticeDiscr.lean) verifica il discriminante con una base intera. [FamLocalMain](../Level23/FamLocalMain.lean) confronta i fattori degli ideali con il polinomio caratteristico rovesciato sugli invarianti d'inerzia. [FamCoefficients](../Level23/FamCoefficients.lean) passa dai primi a tutti gli ideali.
2. **Modularità.** [FamLatticeTheta](../Level23/FamLatticeTheta.lean) riscrive la serie come somma pesata delle theta dei reticoli ideali, tenendo conto delle unità. La somma dei pesi annulla la costante. La [trasformazione su tutto il gruppo](../Level23/FamThetaLawGammaZero.lean) usa la sommazione di Poisson in due variabili e somme di Gauss. [FamBound](../Level23/FamBound.lean) controlla la crescita alle cuspidi. L'autovalore \(-1\) di \(T_2\) forza [l'annullamento a ogni cuspide](../Level23/FamCuspVanishing.lean).
3. **Hecke e novità.** [FamClassical](../Level23/FamClassical.lean) costruisce un autentico oggetto `CuspForm` su \(\Gamma_1(N)\), con legge di trasformazione su \(\Gamma_0(N)\). La formula di Hecke si riduce a \(U_p\) se \(p\mid N\). [FamOld](../Level23/FamOld.lean) tratta tutte le degenerazioni \(g(dz)\) da \(M<N,\ Md\mid N\). [FamPrimitive](../Level23/FamPrimitive.lean) separa il carattere primitivo dalla combinazione lineare di tutti i caratteri imprimitivi. [FamNew](../Level23/FamNew.lean) conclude l'esclusione dallo spazio vecchio. [FamDistinct](../Level23/FamDistinct.lean) e [FamDistinctLinear](../Level23/FamDistinctLinear.lean) dimostrano l'infinità e l'indipendenza.
4. **Funzioni \(L\).** [FamComparison](../Level23/FamComparison.lean) parte da due dati distinti, i determinanti di Frobenius e i coefficienti dello sviluppo in \(q\) con il carattere. Per \(\Re s>1\) la serie di Dirichlet converge assolutamente e ha prodotto \(\prod_pP_p(p^{-s})^{-1}\). La [trasformata di Mellin](../Level23/FamCompletion.lean) produce due funzioni intere, ordinaria e completata. L'unicità della continuazione identifica i due lati anche fuori da quel semipiano.
5. **Realizzazione adelica.** [FamAdeleProperties](../Level23/FamAdeleProperties.lean) dà un sollevamento continuo, limitato, non nullo, invariante a sinistra per \(\mathrm{GL}_2(\mathbb Q)\) e a destra per \(K_1(N)\) alla parte finita. Il carattere centrale è unitario di ordine due. [FamAdeleRamified](../Level23/FamAdeleRamified.lean) calcola il suo valore sulle unità e sull'uniformizzante per ciascun \(p\mid N\). [FamConstant](../Level23/FamConstant.lean) annulla l'integrale sul quoziente additivo \(\mathbb Q\backslash\mathbb A\) per ogni traslato. [FamConstantFaithful](../Level23/FamConstantFaithful.lean) prova che la funzione di Whittaker alla frequenza uno determina il sollevamento anche confrontando livelli diversi.

Con la convenzione di Mathlib, nel semipiano di convergenza
\[
 \Lambda_m(s)=(\sqrt N)^s\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)L_m(s)
             =(\sqrt N)^s\Gamma_{\mathbb C}(s)L_m(s).
\]
Qui \(L_m(s)\) indica la funzione \(L\) del piano. La continuazione soddisfa \(\Lambda_m(1-s)=\Lambda_m(s)\). Il segno è \(+1\). La definizione intera evita di sostituire direttamente valori ai poli dei fattori gamma.

## Portata e limiti

La [linea B](LineaB.md) dà la discesa su insiemi finiti, la discesa esatta nella famiglia simmetrica e un criterio generale per passare dai proiettori della realizzazione agli addendi della categoria di partenza. Quest'ultimo richiede ipotesi aritmetiche residue.

Per \(m\) arbitrario la costruzione adelica qui verificata arriva alla funzione cuspidale con i suoi integrali e i suoi dati locali di Hecke. L'identificazione, per l'intera famiglia, della rappresentazione unitaria irriducibile da essa generata e di tutti i modelli locali di serie principale resta un passo ulteriore rispetto ai risultati del [caso di livello 23](../hzero23/README.md). Il problema generale di Baez in rango e grado arbitrari e la questione degli zeri restano aperti in questo progetto.

## Ripetere le verifiche

Entrambi gli archivi contengono i sorgenti della serie di lavori. L'archivio completo comprende anche le esportazioni originali compresse in `exports/`. Lean e Mathlib si installano separatamente. Per gli export occorrono anche Zstandard e un compilatore C compatibile con Lean. Il manifesto Lake conserva la versione della base pubblica v1.9.0 per mantenerne intatte le impronte. La v1.19.0 è una tappa privata identificata dalla directory `family119` e dal commit locale. Partire dalla cartella estratta `level23` con Lean 4.35.0, Python 3 e le dipendenze fissate nel manifesto. Per ricostruire la base da zero eseguire

```sh
set -e
for f in SHA256SUMS research/SHA256SUMS private23/SHA256SUMS unitary23/SHA256SUMS principal23/SHA256SUMS hzero23/SHA256SUMS family119/SHA256SUMS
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
```

Con la base v1.18.0 già compilata si parte direttamente dalla nuova fase.

```sh
python3 -B family119/verify.py --jobs 2
```

Questo comando ricompila i [91 moduli](modules.txt) e [l'aggregatore](../Level23Family.lean) con gli avvisi trattati come errori, esegue [l'audit](Inspect.lean), [il secondo passaggio nel kernel](Replay.lean) e i test numerici. L'opzione `--audit-only` ripete i controlli usando i moduli già compilati. Il [registro principale](audit.txt) elenca 890 dichiarazioni pubbliche. Il [replay](replay.txt) comprende 1.397 costanti distinte, incluse quelle private e ausiliarie. È un nuovo controllo con il kernel di Lean.

**Chiusura della prova generale per i parametri dispari.** Il passaggio successivo è necessario per rimuovere `HasClassTransfer`. Richiede alcuni GB di spazio temporaneo e una directory di lavoro nuova. Con il pacchetto completo usare

```sh
(cd ../exports && sha256sum --quiet -c SHA256SUMS)
python3 -B private23/verify_cft.py --export ../exports/HeckeArtin.solution.ndjson.zst --work ../cft119
python3 -B family119/verify_external.py --cft ../cft119
```

Con i soli sorgenti omettere il controllo di `exports` e l'opzione `--export` con il suo argomento. Lo script di teoria dei campi di classe scarica l'esportazione dal MIT e verifica l'impronta prevista. Per usare una directory di HeckeArtin già verificata, eseguire invece

```sh
python3 -B private23/verify_cft.py --reuse /percorso/HeckeArtin --work ../cft119
python3 -B family119/verify_external.py --cft ../cft119 --ha /percorso/HeckeArtin
```

La dipendenza di teoria dei campi di classe proviene da [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) tramite il [registro del MIT](https://math.mit.edu/~drew/erh/). Il [protocollo storico](../research/README.md) descrive il controllo delle 22.907 dichiarazioni ricostruite. Nella verifica corrente è stato riutilizzato quell'oggetto già controllato. Sono stati ricontrollati anche il digest dell'esportazione decompressa e gli oggetti compilati `ERHCompat`, `HAProof` e `HeckeArtin` con `leanchecker`. Sono stati ricompilati e sottoposti a `leanchecker` i sette moduli di teoria dei campi di classe e i due [moduli conclusivi](external.txt). L'[audit finale](audit_external.txt) aggiunge 5 dichiarazioni pubbliche alle 890 precedenti. Il teorema `family119` dipende soltanto da `propext`, `Classical.choice` e `Quot.sound`. Nessuna prova del programma esterno `gln` è richiesta. Il [rapporto di verifica](verifica.txt) distingue i controlli nuovi dalle dipendenze riusate.

**Controllo aritmetico indipendente.** [check_family.py](check_family.py) usa soltanto la libreria standard di Python. Il comando `python3 -B family119/check_family.py` confronta la ricorrenza locale con un conteggio di punti su forme quadratiche binarie ridotte. Per ciascun discriminante il programma compone le classi con la legge di Gauss, enumera i sottogruppi di indice tre e confronta le theta di tutti i candidati con i coefficienti ricavati dalla cubica. Per \(m=27\) ci sono quattro candidati. In tutti i 20 casi esattamente uno dà l'intera sequenza controllata. Sono 4.097 coefficienti da 0 a 4.096 per parametro, 81.940 in totale, con 564 primi nell'intervallo. Il [registro numerico](numerics.txt) include anche i quattro esempi con divisori dell'indice. Questo test finito è separato dalla dimostrazione per ogni parametro e indice.
