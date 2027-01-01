# Linea B · Reciprocità in peso arbitrario

Studio privato per la v1.18.0. Il riferimento è la [prima parte del problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/). Per un motivo irriducibile a coefficienti algebrici in $H^k(X)$, con $X/\mathbb Q$ liscia e proiettiva, si cerca una rappresentazione automorfa cuspidale $\pi$ di $\mathrm{GL}_n$ tale che
$$
L(M,s)=L(s-k/2,\pi),
$$
con analoga uguaglianza per le funzioni completate.

**Risultato verificato qui.** La deduzione dal dato isobarico alla singola costituente cuspidale unitaria e il confronto analitico sono formalizzati sotto ipotesi esplicite. Per la parte algebrica si danno due criteri sufficienti per la semplicità della realizzazione. Mancano ancora la costruzione di questi dati per ogni motivo di Baez e la verifica dell'integrazione con la libreria esterna.

| Oggetto | Verifica effettuata | Portata |
|---|---|---|
| [Extraction.lean](Extraction.lean) | Lean 4.35.0 e Mathlib, [audit](audit.txt) di sette dichiarazioni | Due definizioni e cinque teoremi, indipendenti da `gln` |
| [HZeroConditional.lean](../Level23/HZeroConditional.lean) e dipendenze | Sviluppo Lean locale nella stessa versione | Criteri algebrici e confronto globale meromorfo con ipotesi |
| [contract.py](gln/contract.py) e [Signature.lean.in](gln/Signature.lean.in) | [Tre deduzioni verificate](gln/contract.txt) su un'interfaccia ridotta | Le premesse esterne sono parametri |
| [Weight.lean.in](gln/Weight.lean.in) | Lettura sintattica, confronto manuale con i sorgenti | Adattatore candidato. L'elaborazione sugli import originali rimane da eseguire |
| [sources.py](sources.py) | [Impronte e analisi statica](sources.txt) dell'archivio | Controllo dei sorgenti e delle dipendenze testuali |

## Dalla parte di peso alla costituente cuspidale

Si fissa [constantterm/gln, revisione 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). I percorsi di questa sezione si riferiscono a quella revisione. Il file `Challenge.lean` specifica gli enunciati per il confronto e contiene segnaposti. Le dimostrazioni proposte dagli autori hanno i loro moduli sotto `Results` e altre directory. Il grafo degli import esaminati esclude `Challenge`.

1. [Results/Main.lean, righe 223–233 e 290](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L223-L233) assembla `automorphyOfMotives`. Nella congiunzione `hasse_weil_smooth_proper` la condizione sui dati di Langlands locali è interna al primo congiunto. Le clausole `Chow.MotiveResult` e `Chow.TensorResult` sono congiunti distinti. Si può cercare la specializzazione direttamente nei relativi moduli.
2. [Challenge.lean, righe 25994–26007](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L25994-L26007) presenta un oggetto `Chow.Motive F E` come una varietà con famiglia algebrica di proiettori sulla coomologia totale e twist $m$. Per il peso $w$, [Motive.IsPart](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L26316-L26319) richiede un'immersione lineare equivariante della rappresentazione matriciale $R$ nell'ambiente coomologico, con immagine
   $$
   U_v=M.\pi_v\bigl(M.X.\mathrm{degree}_v(w-2m)\bigr).
   $$
   Nel caso di Baez prendiamo $m=0$ e $w=k$. Il campo dei coefficienti $E$ nella clausola di automorfia è un campo di numeri.
3. [AutomorphicWeightPart.lean, righe 62–94](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/AllFields/TensorMotives/AutomorphicWeightPart.lean#L62-L94) fornisce `Chow.Tensor.Auto.serves`. Fissata $\tau:E\to\mathbb C$, lo stesso multinsieme isobarico $A$, lo stesso rango $n$ e gli stessi fattori $D$ valgono per ogni posto dei coefficienti $v$ con isomorfismo $\sigma:\overline{\mathbb Q}_\ell\simeq\mathbb C$ compatibile con $\tau$. Qui $v$ indica il dato `Chow.Place E`, che include $\ell$ e l'immersione $j_v$.
4. [Projectors/Statement.lean, righe 32–42](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/Motives/Projectors/Statement.lean#L32-L42) esplicita il passaggio decisivo
   $$
     A.\mathrm{card}=1 \quad\Longleftrightarrow\quad \mathrm{IsIrreducible}(R).
   $$
   L'irriducibilità qui riguarda la realizzazione $\ell$-adica su un campo algebricamente chiuso. L'assemblaggio si legge in [PureFrobeniusSystem.lean, righe 114–139](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/Motives/Projectors/PureFrobeniusSystem.lean#L114-L139). Nella prova locale, `SimplePart` esige $U_v\ne0$ e assenza di sottospazi stabili intermedi. La stabilità di $U_v$ segue dalla presentazione equivariante. `irreducible_of_part` trasferisce questa ipotesi a $R$, quindi `singleton_twist` estrae da $A$ una sola costituente unitaria di rango $n$ dopo il twist.
5. È sufficiente verificare `SimplePart` **in un solo posto** per applicare la deduzione a tutte le immersioni $\tau$. Infatti [IsAutomorphicMotive.choices](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/Motives/Projectors/Statement.lean#L51-L60) permette di fissare $\ell,j_v$ prima di scegliere $\sigma$ che estende $\tau$. Per ogni $\tau$ fissata, $A.\mathrm{card}=1$ implica a sua volta l'irriducibilità di ogni altra realizzazione di rango $n$ compatibile e il confronto con gli stessi fattori e conduttore. L'adattatore distingue `weight`, `degree` e `for_embedding`. La costituente ottenuta può dipendere da $\tau$.

## Convenzioni analitiche

Con $z=s-w/2$, la normalizzazione è $A^u=A.\mathrm{map}(\mathrm{normTwist}(w/2))$. [UnitaryTwist.lean, righe 20–42](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/LFunctions/SerreFactors/UnitaryTwist.lean#L20-L42) indica l'unitarietà e il segno del cambio di variabile. `reciprocity_of_data` deduce, per $A^u=\{\pi\}$,
$$
D_p^{\mathrm{inv}}(s)=L_p^{\mathrm{inv}}(z,\pi)
\quad\text{per ogni posto finito }p,\qquad
\gamma_D(w,s)^{-1}=L_\infty^{\mathrm{inv}}(z,\pi).
$$
I posti ramificati sono inclusi. La seconda identità riguarda il prodotto dei fattori archimedei. Usa i parametri gamma e l'unicità della loro lista con molteplicità nell'enunciato [RootNumber](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Reciprocity/LocalLanglands/Compatibility/Statement.lean#L94-L96).

[Completes](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Reciprocity/LocalLanglands/Compatibility/Interface.lean#L45-L48) usa numeratori interi. Per molteplicità polare $t$, le funzioni da confrontare sono
$$
  \frac{L(s)}{(z-1)^t},\qquad
  \frac{\Lambda(s)}{[z(z-1)]^t}.
$$
Questo dettaglio include il caso del carattere banale. [Assembly.lean, righe 22–30](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/NumberFields/HasseWeilTransport/Assembly.lean#L22-L30) ricava i poli da un `IsCompleted` esterno che include già un vincolo sugli zeri. Il confronto non costituisce una prova autonoma della seconda parte del problema.

Nel progetto locale [from_entire_numerators](../Level23/HZeroNumerators.lean) passa dalle identità di prodotto per $\Re z>1$ all'esistenza e all'unicità in forma normale meromorfa. La convenzione del conduttore usa $N^{z/2}$. Se sul lato motivico si usa $N^{s/2}$, il fattore aggiuntivo è $N^{w/4}$, come dimostra `conductor_correction`.

## Passaggi ancora necessari

- Identificare rigorosamente la categoria di motivi dell'enunciato, il proiettore di grado $k$ e la realizzazione esterna. Occorre giustificare la discesa dei dati da $\overline{\mathbb Q}$ a un campo di numeri e controllare l'effetto dell'estensione degli scalari sulla semplicità.
- Ottenere `SimplePart` in un posto dal motivo semplice. La [realizzazione funtoriale](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L26039-L26051) descrive l'azione dei morfismi motivici, senza asserire in questa clausola che ogni proiettore equivariante provenga da un proiettore motivico. La deduzione [conditional_reciprocity](../Level23/HZeroConditional.lean) richiede una realizzazione non nulla, semisemplice e la discesa degli idempotenti in una categoria in cui questi si scindono. In alternativa `part_of_comparison` usa, tra le altre ipotesi, la suriettività del confronto degli endomorfismi dopo estensione degli scalari. Resta da dimostrare uno di questi criteri, o un argomento equivalente, sui motivi in questione.
- Verificare l'adattatore sugli oggetti nativi, quindi collegare le definizioni delle funzioni $L$ alla formulazione scelta. L'esame di queste clausole non decide se altri moduli della libreria esterna contengano già i lemmi mancanti.

## Riproduzione

Dalla directory `level23`, con la versione del progetto e le dipendenze Lake già disponibili, si possono ripetere i controlli locali.

```bash
set -eo pipefail
mkdir -p .lake/build/lib/lean/lineaB118
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/lineaB118/Extraction.olean lineaB118/Extraction.lean
lake env lean -DwarningAsError=true lineaB118/Inspect.lean | diff -u lineaB118/audit.txt -
lake env python3 -B lineaB118/gln/contract.py | diff -u lineaB118/gln/contract.txt -
```

`Inspect.lean` controlla gli assiomi e legge la sintassi del candidato. `contract.py` ricava i tre corpi dimostrativi dal candidato e applica dodici sostituzioni dichiarate, per rimuovere campi superflui e sostituire i lemmi esterni con premesse. `Signature.lean.in` astrae varietà, forme cuspidali, fattori e teoremi esterni. Nessuna istanza di `Premises` è fornita. Questo test verifica la deduzione su tali ipotesi. La risoluzione dei nomi, le uguaglianze definizionali e la costruzione delle premesse nella libreria originale restano escluse.

Per ripetere il controllo statico si usa [l'archivio della revisione fissata](https://codeload.github.com/constantterm/gln/tar.gz/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474), osservato con SHA-256 `6150e59ee959a9159993a81d3c9259ed4b79fd303bed0fa913e9ec3d59fc7fce`. Il programma legge il flusso compresso senza estrarre file né eseguire codice esterno. Il confronto usa le impronte del contenuto dei sorgenti, indipendenti da eventuali ricompressioni.

```bash
set -eo pipefail
python3 -B lineaB118/sources.py /percorso/gln.tar.gz | diff -u lineaB118/sources.txt -
```

| Radici degli import | Moduli interni stimati | Byte di sorgenti | Caratteri di fine riga |
|---|---:|---:|---:|
| Tre import esterni di `Weight.lean.in` | 73 329 | 839 076 286 | 12 143 047 |
| `Results.All` | 129 496 | 1 235 831 223 | 18 164 368 |

Il conteggio cerca import testuali all'inizio delle righe. È una stima del sottografo dei moduli, distinta dalle dipendenze effettive dei termini dimostrativi. L'unico controllo qui effettuato su tutto l'archivio riguarda il testo. L'impronta di `Challenge.lean` coincide con quella del file di confronto disponibile presso [Andrew Sutherland](https://math.mit.edu/~drew/gln/). I controlli pubblicati su quel sito sono indipendenti da questo lavoro.

L'ambiente esterno richiede Lean **4.34.1** e Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Non erano disponibili gli oggetti compilati di questa libreria. La macchina locale era limitata a circa 16 GiB di RAM e aveva circa 2 GiB liberi su disco. La ricostruzione nativa resta da svolgere in un ambiente adeguato. Con una copia fidata già compilata alla revisione indicata, il comando previsto è

```bash
python3 -B lineaB118/gln/verify_native.py /percorso/gln
```

Questo comando confronta le impronte di 17 file selezionati, richiede gli import compilati e la versione prevista di Lean, quindi tenta di compilare in una directory temporanea `Extraction.lean` e l'adattatore. In caso di successo controlla anche gli assiomi dei tre risultati. La provenienza dei file compilati e la verifica integrale della libreria restano responsabilità di chi prepara tale ambiente.
