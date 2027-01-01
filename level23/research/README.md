# Dal livello 23 a famiglie di rappresentazioni di Artin

**Quaderno privato · v1.10.0, v1.11.0 e v1.12.0 · Lean 4.35.0 e Mathlib v4.35.0**

[Nota italiana di otto pagine](Ricerca.pdf) · [Sorgente LaTeX](Ricerca.tex) · [Moduli Lean](../Level23Research.lean) · [Applicazioni analitiche](HeckeArtin.lean)

Le sigle indicano tre tappe di ricerca. La [v1.9.0](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.9.0) rimane la base pubblicata. Sono invariati i relativi sorgenti, la configurazione Lake, il preprint e il manifesto. Nessuna delle tre tappe è una release pubblica. La revisione matematica indipendente è ancora da svolgere.

## Cosa leggere

I nomi degli enunciati sono relativi allo spazio dei nomi `Level23`.

| Tappa | Ingresso nel codice | Conclusione verificata |
|---|---|---|
| 1.10 | [WeightOne](../Level23/WeightOne.lean) · `Classical.level23` | Forma nuova classica di peso uno, normalizzazione, completamento con i due fattori reali, conduttore di Artin esattamente 23, dimensione e induzione |
| 1.10 | [ArtinMotive](../Level23/ArtinMotive.lean) · [CubicInduction](../Level23/CubicInduction.lean) | Proiettore razionale sulle tre immersioni e induzione da un carattere di ordine tre, anche sul gruppo di Galois assoluto |
| 1.11 | [AllCubics](../Level23/AllCubics.lean) · `Artin.all_negative_cubics` | Ogni cubica monica integrale irriducibile su ℚ di discriminante negativo dà una rappresentazione dispari irriducibile indotta dal campo quadratico. Se il discriminante è privo di fattori quadrati si ottengono anche conduttore e non ramificazione relativa |
| 1.11 | [OddFamily](../Level23/OddFamily.lean) · [ConductorOdd](../Level23/ConductorOdd.lean) | Per ogni m naturale dispari e Δ = 4 − 27m² = a²D con D privo di fattori quadrati, il conduttore è il valore assoluto di D. Si costruiscono infinite torri a due a due non isomorfe e si provano conduttori illimitati |
| 1.11 | [FamilyRoots](../Level23/FamilyRoots.lean) · [IndexEuler](../Level23/IndexEuler.lean) | `Artin.CubicFamily.all_factors_explicit` usa solo il numero di radici, la divisibilità e un test sui quadrati. Per m = 115 e p = 11 la radice doppia coesiste con inerzia banale e denominatore 1 − T² |
| 1.11 | [IndexTwo](../Level23/IndexTwo.lean) · [DihedralFamily](../Level23/DihedralFamily.lean) | Induzione di indice due, criterio di irriducibilità, fattori e famiglie diedrali |
| 1.12 | [MonomialEuler](../Level23/MonomialEuler.lean) · [LocalInduction](../Level23/LocalInduction.lean) | Matrici monomiali e determinanti sugli invarianti, anche con inerzia non banale |
| 1.12 | [ArtinEnvelope](../Level23/ArtinEnvelope.lean) · [HigherRank](../Level23/HigherRank.lean) | Realizzazione delle rappresentazioni razionali a immagine finita come addendi di rappresentazioni di permutazione. Esempi su gruppi finiti in ogni rango positivo |
| 1.12 | [KummerFamily](../Level23/KummerFamily.lean) · `KummerFamily.unbounded` | I campi di spezzamento di Xᵖ − 2 danno rappresentazioni continue irriducibili del gruppo di Galois assoluto di ℚ, di dimensione p − 1 e immagine di ordine p(p − 1) per p primo dispari |
| 1.11–1.12 | [RationalTransfer](../Level23/RationalTransfer.lean) · [HeckeArtin](HeckeArtin.lean) | `Transfer.cubic_euler` ottiene il prodotto sui primi razionali per ogni m dispari. `Transfer.unbounded_rank` applica la continuazione alle rappresentazioni di Kummer. Entrambi usano la prova esterna ricontrollata |

### Portata e limiti

Per i prodotti della famiglia si dimostrano continuazione meromorfa su ℂ, prodotto e assenza di zeri per Re(s) > 1, olomorfia e assenza di zeri per 0 < Re(s) < 1 e Re(s) ≠ 1/2. Si può togliere qualunque insieme finito di primi. La formulazione permette poli sulla retta critica. La conclusione più forte sul completamento della forma di livello 23 appartiene alla prova separata della v1.9.0.

Il passaggio tra la forma classica e una rappresentazione cuspidale unitaria di GL₂ sugli adeli con questi parametri locali resta aperto nel progetto. Per le famiglie manca ancora la costruzione automorfa. L'interpretazione motivica tratta i motivi di Artin di grado zero. La reciprocità motivica in peso positivo richiede altre idee e formalizzazioni.
## Riproduzione

Dalla cartella `level23`, con Elan, Git, Python 3.10 o successivo e gli strumenti GNU per SHA-256, eseguire in ordine i comandi seguenti. La prima costruzione richiede accesso alle dipendenze fissate nel manifesto Lake. I due archivi di esportazione esterni non servono per la verifica locale.

```sh
sha256sum --check SHA256SUMS
sha256sum --check research/SHA256SUMS
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
```

`lake build` compila la base della v1.9.0. Lo script ricompila i 40 moduli di [modules.txt](modules.txt) e il file aggregatore con gli avvisi trattati come errori. [Inspect.lean](Inspect.lean) rifiuta codice non sicuro o parziale, raccoglie gli assiomi e confronta l'inventario con [audit.txt](audit.txt). Il totale di 756 include definizioni, lemmi ausiliari e dichiarazioni generate con nome. Sono ammessi solo `propext`, `Classical.choice` e `Quot.sound`. Per ripetere unicamente i controlli su moduli già compilati si può usare `python3 -B research/verify.py --audit-only`.

Il controllo numerico [numerics.py](numerics.py) è incluso nella procedura. Il suo [rapporto](numerics.txt) copre 33.770 coppie di parametri e primi per 200 cubiche, i primi 10.000 coefficienti della serie eta e prove sulle matrici di induzione. Le verifiche finite sono un controllo indipendente dell'interpretazione matematica.

### Prove esterne

Installare anche `zstd` e, per lo scaricamento, `curl`. Il pacchetto completo include le due soluzioni compresse in una cartella accanto a `level23`. Usare un comando alla volta. Omettendo `--export` insieme al suo argomento si ottiene ciascuna soluzione dal sito del MIT. La prima verifica serve per le nuove applicazioni. La seconda riproduce il risultato sul livello 23 già pubblicato.

```sh
(cd ../exports && sha256sum --check SHA256SUMS)
python3 -B research/verify_ha.py --export ../exports/HeckeArtin.solution.ndjson.zst
python3 -B verify_erh.py --export ../exports/ExtendedRiemannHypothesis.solution.ndjson.zst
```

Con il pacchetto dei soli sorgenti si omette il comando nella cartella `exports`. Per ciascuno script si possono riservare diversi GB di spazio temporaneo. Le prove esterne vengono ricostruite a partire dagli export di [openai/math, famiglia 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) disponibili nel [registro del MIT](https://math.mit.edu/~drew/erh/). I digest SHA-256 dei file **decompressi** sono i seguenti.

| Soluzione | SHA-256 |
|---|---|
| HeckeArtin | `65330f4a561f611b2ae694fea647bb7bf1b84dab7fa06468d1b3395bf4acb100` |
| ExtendedRiemannHypothesis | `496f3f5c8d6c1e6eabbbbdccc66b1eeece90d519477a00db25fe74515adb46ea` |

[ReplayHA.lean](ReplayHA.lean) ricostruisce le dipendenze dei due teoremi. I tre lemmi di compatibilità sono dimostrati nuovamente in [ERHCompat.lean](../erh/ERHCompat.lean). La ricostruzione usa `doCheck := true`. Il [registro](replay.txt) riporta 134.356 costanti lette, 23.548 necessarie e 22.907 dichiarazioni accettate dal kernel, zero errori e zero dipendenze bloccate. I costruttori e ricorsori vengono prodotti con i tipi induttivi. Il [rapporto analitico](audit_ha.txt) contiene le dieci interrogazioni sugli assiomi, incluse le due sorgenti e le otto applicazioni. Lo script esegue `leanchecker` su `ERHCompat`, `HAProof` e `HeckeArtin`.

### Provenienza e limiti del confronto esterno

Direzione del progetto di Claudio Mattioni. Formalizzazione e verifiche con OpenAI Codex. Per i contributi già integrati nella base si vedano [README](../README.md), [NOTICE](../NOTICE) e [LICENSE](../LICENSE). La costruzione in [Monomial.lean](../Level23/Monomial.lean) adatta la mappa tensoriale di Mathlib, `RepresentationTheory.Induced`, © 2025 Amelia Livingston, Apache 2.0. Le prove analitiche importate vanno attribuite agli autori di `openai/math`. Gli export compressi sono copie inalterate dei file distribuiti dal MIT.

La formulazione classica si ispira a [Challenge.lean del progetto constantterm/gln](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L20478-L20523). Il confronto è manuale. Nessun risultato di quel progetto è importato. Il ricontrollo integrale [documentato dal MIT](https://math.mit.edu/~drew/gln/) richiede una versione Lean diversa e risorse superiori a quelle della macchina utilizzata.

Per rigenerare il PDF, da `level23`, eseguire due volte `pdflatex -halt-on-error -output-directory=research research/Ricerca.tex`.
