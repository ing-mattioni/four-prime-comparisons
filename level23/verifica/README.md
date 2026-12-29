# Controlli della v1.9.0

Il controllo principale è descritto in [Verifica-v1.9.0.txt](Verifica-v1.9.0.txt). Per ripeterlo utilizzare i sorgenti della cartella [level23](../). Nei due registri dei comandi abbiamo abbreviato i percorsi locali di Python e dell’esportazione del MIT. I risultati sono invariati.

Lo [ZIP delle prove](../Cubic-level-23-v1.9.0.zip) corrisponde al [commit dei sorgenti verificati](https://github.com/ing-mattioni/four-prime-comparisons/commit/ef954b343e1d1cc088d7f8a9d4b90cd1e5842bb7). Il suo manifesto riguarda i file del progetto Lean. Questa cartella e la [guida italiana](../guida/) sono supplementi distribuiti con la [release](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.9.0).

| File | Che cosa registra |
| --- | --- |
| [verifica-base.txt](verifica-base.txt) | Esecuzione di `verify_release.py`, comprendente 108 impronte, 222 dichiarazioni e sette script |
| [audit.txt](../audit.txt) | Risultati di `Audit.lean` |
| [ricostruzione.txt](ricostruzione.txt) | Prima ricostruzione della prova esterna nel kernel, con i conteggi progressivi |
| [leanchecker-erh.txt](leanchecker-erh.txt) | Modulo ricontrollato nella prima esecuzione di `leanchecker -v ERHProof` |
| [erh/audit.txt](../erh/audit.txt) | Teorema della famiglia 384 e cinque applicazioni |
| [verifica-erh.txt](verifica-erh.txt) | Ripetizione a partire dall’archivio compresso fornito con `--export` |
| [controllo-aggiuntivo.txt](controllo-aggiuntivo.txt) | Verifica congiunta dei 75 moduli locali |

## Una verifica aggiuntiva del progetto

Il controllo congiunto usa direttamente `Lean.Kernel.Environment.replay` sulle dichiarazioni dei 74 moduli nella cartella `Level23` e del modulo principale. La verifica parte da Mathlib e sfrutta un unico ambiente di importazione. Questa procedura supplementare evita di caricare ripetutamente le stesse dipendenze. Come `leanchecker`, esegue il kernel standard di Lean. Per ripeterla, dopo la compilazione, partire dalla cartella `level23` della release.

```sh
python3 -B verifica/controllo_aggiuntivo.py
```

La procedura conta 1.642 nomi. Lean ricontrolla le 1.641 dichiarazioni sicure e totali. Come previsto dalla funzione di replay di Lean, è escluso il solo ausiliario di esecuzione `OMA.Mo131814.etaWork._unsafe_rec`, generato per la ricorsione. La definizione logica `etaWork`, la sua identità con il coefficiente del polinomio e i teoremi che la utilizzano rientrano nella verifica. L’audit controlla separatamente gli assiomi da cui dipendono gli enunciati.

La lettura delle parti dei moduli in [CheckProject.lean](CheckProject.lean) segue `src/lean/LeanChecker.lean` di Lean 4.35.0, copyright 2023 Kim Morrison, autori Kim Morrison e Sebastian Ullrich, [licenza Apache 2.0](../LICENSE). L’adattamento raccoglie le dichiarazioni di tutti i moduli locali, controlla i nomi, esclude nuovi assiomi e riporta il conteggio e le eventuali esclusioni.
