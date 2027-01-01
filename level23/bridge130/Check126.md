# v1.26.0 · Confronto con OpenAI Math 389

## Dove arriva il controllo

La revisione esaminata è [a2bbc6f di openai/math](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md). Lo [script di inventario](sources.py) legge il tarball in streaming. I [risultati](sources.txt) includono revisioni, impronte dei file, conteggi e impronte degli insiemi di dipendenze.

- Fra 350.086 file Lean esaminati, la chiusura stimata degli import delle 11 soluzioni comprende 53.886 moduli del progetto e 6.275.034 righe. Per la sola sfida su Artin forte risultano 36.681 moduli e 4.085.042 righe.
- Le dichiarazioni terminali delle 11 soluzioni coincidono testualmente, da «theorem» fino alla prova ed eliminando le differenze di spaziatura, con quelle dei rispettivi problemi. Ciascuna configurazione abilita Nanoda e ammette soltanto propext, Classical.choice e Quot.sound. Questo controllo riguarda il testo e le impostazioni. Non confronta le definizioni elaborate.
- Per gli import locali intercettati dallo script non si rilevano file mancanti né dipendenze delle soluzioni dai moduli ComparatorChallenges. Le espressioni regolari approssimano la sintassi di Lean e i commenti annidati. I conteggi non sostituiscono il grafo degli import calcolato da Lean.
- I soli marcatori segnalati sono 83 occorrenze della parola «admit» in 47 moduli. Nell'[elenco delle righe](identifiers.txt) la parola figura in contesto come identificatore, per esempio come nome di campo, lemma o variabile. Nessuno di questi casi è stato identificato come un buco nella prova.

**Verifica esterna incompleta.** L'ambiente di questo lavoro usa Lean 4.35.0. Il progetto esterno fissa Lean 4.34.1 e un'altra revisione di Mathlib. Il tentativo di importazione ha prodotto l'errore «unknown module prefix 'OAI'». Meno di 600 MiB erano liberi sul volume durante la verifica. Non è stato possibile installarvi in parallelo l'altra toolchain con la sua Mathlib e gli artefatti necessari. Non sono stati eseguiti Comparator o Nanoda sul lavoro 389. Nessun risultato OAI è stato introdotto come assioma o importato nei teoremi locali.

## Due controlli matematici in Lean

1. [Carattere di ordine tre](../Level23/Check126Cubic.lean) e [testimone esplicito](../Level23/Check126Convention.lean). La riduzione modulo 7 del carattere ciclotomico induce un carattere continuo finito di \(G_{\mathbb Q}\), non ramificato per \(p\ne7\). Il Frobenius aritmetico sopra 2 ha valore \(\zeta_3\) e il suo inverso \(\zeta_3^2\). I tre tipi di \(S_3\) sono autoduali e da soli non rileverebbero lo scambio. Il test determina quale convenzione è stata scelta nel progetto locale.
2. [Fattore del conduttore](../Level23/Check126Convention.lean). Mantenendo \(Q^{s/2}\) nella completata invece di traslare anche questo fattore, il rapporto con la convenzione traslata vale \(Q^{k/4}\). Per il livello 23 e il peso 2 si ottiene \(\sqrt{23}\) per ogni \(s\) complesso.

## Cosa richiede il collegamento in rango arbitrario

La [sfida terminale](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/Challenges/StrongArtin.lean) dà il confronto nei posti buoni. Per applicare il criterio locale [WeightZero](../Level23/Rank127Input.lean) servono dati più forti. Il candidato nel codice interno è [StrongArtin.cusp](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/GlobalLanglandsGroup/Analytic.lean#L57-L102), insieme a StrongArtin.factors e StrongArtin.continuation.

Il collegamento deve identificare le parametrizzazioni di Galois, tradurre le radici del Frobenius geometrico nei polinomi del Frobenius aritmetico con l'eventuale dualizzazione, confrontare inerzia, Swan e conduttore, quindi verificare i fattori archimedei e la continuazione per il catalogo effettivo. Il progetto locale verifica conseguenze precise di questi dati. La traduzione dalle definizioni esterne rimane aperta.

## Riproduzione

Dalla cartella level23, con Python 3 e Bash, il seguente comando ripete la sola scansione senza estrarre il codice.

~~~bash
set -eo pipefail
rev=a2bbc6fd79ca59f967fa6599169d1e688ca75185
curl -fsSL "https://codeload.github.com/openai/math/tar.gz/$rev" | python3 -B bridge130/sources.py > /tmp/389-scan.txt
diff -u bridge130/sources.txt /tmp/389-scan.txt
~~~

Per il controllo nativo occorre un ambiente separato con quella revisione e le dipendenze descritte nelle [istruzioni di Comparator](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/README.md). Verificare che il manifesto e la toolchain restino quelli registrati. Nella directory lean di quel progetto, una volta preparato l'ambiente, il comando per il primo test pertinente è il seguente.

~~~bash
lake env comparator ComparatorChallenges/StrongArtin.json
~~~

Il [modello diagnostico](Audit389.lean.in) elenca anche le 11 dichiarazioni e quattro risultati interni da sottoporre a controllo degli assiomi nel progetto esterno, dopo la loro compilazione. Si tratta di un file di lavoro non verificato, escluso dall'aggregatore. Un rapporto sugli assiomi da solo non certifica l'equivalenza matematica delle formulazioni.
