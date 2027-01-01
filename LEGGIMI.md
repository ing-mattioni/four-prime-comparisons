# Reciprocità di Artin e Tate per una famiglia di cubiche in Lean

**Versione 1.30.0** · Materiale di ricerca per la revisione indipendente

[Guida divulgativa italiana](publication130/guida/Guida-v1.30.0.pdf) · [Preprint in inglese](publication130/paper/Artin-Tate-v1.30.0.pdf) · [Mappa dei risultati](RELEASE-MAP.md) · [Verifiche](verification/REPORT.md) · [Indice consultabile](verification/index.html)

## Da dove cominciare

1. **Per capire il problema**, parti dalla guida. Due cubiche hanno entrambe due radici modulo 11. I coefficienti delle forme modulari sono però 0 e 2. La quarta pagina spiega come vedere la differenza con un calcolo a mano.
2. **Per leggere il risultato matematico**, vedi i teoremi A e B alle sezioni 1 e 6 del preprint e il [file Lean conclusivo](level23/bridge130/SignedFamily.lean). La sezione 9 precisa il ruolo del peso zero in rango arbitrario.
3. **Per controllare la prova**, estrai l'intero archivio e apri il [manuale di riproduzione](REPRODUCE.md). L'indice HTML funziona anche senza connessione. I sorgenti Lean sono in `level23`.

## Cosa è stato dimostrato

Per ogni intero positivo dispari $m$, il campo di spezzamento di $x^3-x-m$ ha gruppo $S_3$. Per la famiglia sono costruiti i partner automorfi dei tre tipi irriducibili. Le rappresentazioni semplici regolari del prodotto con il gruppo moltiplicativo individuano un unico esponente intero, anche negativo. Il confronto locale sui vettori fissati dall'inerzia vale anche ai primi ramificati, con primo ausiliario diverso dal primo considerato. Nel modello graduato da 0 a $r$, il risultato sui sottoquozienti semplici determina un indice in questo intervallo.

Per la teoria dei campi di classe si usa una dimostrazione di OpenAI Math 384, ripresa dagli archivi del MIT e controllata in Lean. L'altra prova esterna riguarda uno studio precedente degli zeri a livello 23. La [ricognizione di OpenAI Math 389](level23/bridge130/Check126.md) esamina sorgenti e configurazioni. I criteri in rango arbitrario restano condizionali. La reciprocità motivica generale descritta da John Baez resta aperta nel progetto.

## Verifiche rapide

Esegui questi comandi nella directory che contiene questo documento.

~~~bash
python3 -B reproduce.py check
python3 -B reproduce.py numbers
python3 -B publication130/guida/esempiguida.py
~~~

Gli esempi numerici sono riproducibili senza scaricare Mathlib. Per ricostruire tutte le prove della famiglia usa `python3 -B reproduce.py family` con i prerequisiti del manuale. La modalità `all` comprende anche la prova storica separata relativa agli zeri. Il solo comando `lake build` nella sottocartella storica non copre le estensioni.

## Come interpretare le note precedenti

I quaderni delle singole tappe, la numerazione interna del progetto Lake e i registri sono conservati nelle versioni a cui si riferiscono i dodici manifesti. La parola “privato” presente in alcuni titoli descrive la fase di lavoro in cui furono scritti. Le questioni indicate come aperte in una nota storica possono essere state risolte in un modulo successivo. La mappa dei risultati descrive l'insieme degli sviluppi fino alla v1.30.0.

Claudio Mattioni ha proposto il confronto iniziale e diretto la ricerca. OpenAI Codex ha sviluppato argomenti, formalizzazioni, programmi, verifiche e testi con i [contributi indicati](publication130/CREDITS.md). La revisione matematica umana indipendente resta in attesa.
