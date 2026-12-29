# Due primi, una cubica e una forma modulare

[Guida italiana di 14 pagine](Cubica-e-reciprocita.pdf) alla [release v1.9.0](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.9.0) del progetto di livello 23. Il preprint di riferimento è [*Counting roots of x³ − x − 1 with a weight-one eta product in Lean*](https://github.com/ing-mattioni/four-prime-comparisons/blob/v1.9.0/level23/paper/Cubic-level-23.pdf).

## Percorso di lettura

- Le pagine 1–4 confrontano 13 e 59 usando aritmetica modulare e prodotti di polinomi.
- Le pagine 5–8 introducono il Frobenius, i fattori locali e gli ideali.
- Le pagine 9–10 usano numeri complessi, serie e integrali per ottenere la funzione completata e localizzarne gli zeri nella striscia chiusa.
- A pagina 11 l'identità trigonometrica con i pesi 3, 4 e 1 permette di escludere gli zeri sui bordi. A pagina 12 il teorema esterno sulle zeta di Dedekind si applica al campo cubico. La conclusione riguarda tutti gli zeri della funzione completata. Per la funzione senza il fattore gamma si aggiungono gli zeri semplici negli interi non positivi. La prova non stabilisce la molteplicità degli zeri sulla retta critica.
- Le pagine 13–14 contengono esercizi risolti, istruzioni per la verifica e fonti.

## Riprodurre gli esempi

Con Python 3.9 o successivo e la sola libreria standard eseguire il comando seguente.

```sh
python3 -B esempi.py
```

Il file [risultati.txt](risultati.txt) riporta l'uscita attesa. Lo script confronta il prodotto finito e la formula pentagonale per gli indici da 1 a 1357 e verifica gli esempi aritmetici. Controlla numericamente la simmetria della curva di pagina 9, i 121 punti del grafico di pagina 11 e 404 esempi della disuguaglianza locale per i quattro tipi di fattore della zeta del campo.

## Dimostrazione formale e provenienza

L'archivio della guida contiene il testo, il codice delle figure e i controlli finiti. La verifica Lean richiede il pacchetto del progetto [v1.9.0](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.9.0) e le dipendenze indicate nelle istruzioni per la [verifica di base](https://github.com/ing-mattioni/four-prime-comparisons/blob/v1.9.0/level23/README.md) e per la [prova esterna](https://github.com/ing-mattioni/four-prime-comparisons/blob/v1.9.0/level23/erh/README.md).

Nel progetto di livello 23, `CubicBoundary.lean` esclude gli zeri della funzione completata sui bordi e `CriticalLine.lean` dimostra l'implicazione a partire dal risultato per la zeta del campo. La prova generale dell'ipotesi di Riemann estesa per i campi di numeri è degli autori di [openai/math, famiglia 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). Il progetto ricontrolla con Lean 4.35.0 i termini di prova necessari, disponibili nel [resoconto della verifica ospitato al MIT da Andrew Sutherland](https://math.mit.edu/~drew/erh/#ExtendedRiemannHypothesis). Il file `erh/Full.lean` specializza il teorema al campo cubico e ne deduce le conclusioni di pagina 12.

Claudio Mattioni ha ideato e diretto il progetto. OpenAI Codex ha redatto la guida e preparato i calcoli. La pagina 14 descrive le fonti e il confronto con il progetto GLₙ. La revisione matematica umana indipendente del progetto resta da svolgere.

## Ricompilare la guida

Il sorgente contiene le figure TikZ. Utilizzare una distribuzione TeX Live con pdfLaTeX, Latin Modern, i font PSNFSS e i pacchetti indicati nel preambolo. Servono due passaggi per i segnalibri e i collegamenti interni.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Cubica-e-reciprocita.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubica-e-reciprocita.tex
```

Il file `SHA256SUMS` si riferisce ai file distribuiti. Le informazioni sulla compilazione possono cambiare il contenuto binario di un nuovo PDF.
