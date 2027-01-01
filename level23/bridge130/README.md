# Reciprocità di Artin–Tate, caratteri e sottoquozienti · v1.26.0–v1.30.0

Ricerca privata di Claudio Mattioni con OpenAI Codex. Base [v1.25.0](../atlas125/README.md), commit locale 7beece5. Lean 4.35.0 e Mathlib. Revisione matematica umana indipendente in attesa.

**Risultato principale.** Per tutta la famiglia cubica considerata, i [teoremi conclusivi](SignedFamily.lean) associano un tipo automorfo a ogni oggetto semplice della categoria di rappresentazioni regolari precisata qui sotto, comprese tutte le potenze ciclotomiche negative. Per i sottoquozienti semplici del modello graduato l'esponente si determina direttamente sul quoziente. Questi due teoremi sono indipendenti dal progetto OpenAI Math 389 e dalla congettura generale di Artin forte.

**Il problema generale di Baez resta aperto in questo progetto.** In rango arbitrario abbiamo dimostrato criteri di riduzione. Per applicarli ai motivi ottenuti da cicli algebrici servono ulteriori teoremi di realizzazione e di automorfia. L'inventario dei sorgenti OpenAI non è una ricertificazione della loro prova.

| Tappa privata | Risultato verificato localmente | Limite principale |
|---|---|---|
| [v1.26.0](Check126.md) | Carattere cubico modulo 7 che distingue i due Frobenius, normalizzazione del conduttore | Controllo esterno di 389 limitato ai sorgenti |
| [v1.27.0](Rank127.md) | Riduzione al peso zero in rango arbitrario, [applicazione cubica](RankFamily.lean) | In generale manca l'ingresso di Artin forte |
| [v1.28.0](Span128.md) | Densità a un primo, classificazione per un quoziente finito prodotto con un toro | La densità per il gruppo generale di XVI.B resta da provare |
| [v1.29.0](Simple129.md) | Criteri di semplicità, sottoggetti, estensione dei coefficienti | Le ipotesi categoriali vanno verificate per i cicli |
| v1.30.0 | [Reciprocità cubica](SignedFamily.lean), [criterio mediante caratteri](../Level23/Rec130Conclusion.lean) e [ricostruzione locale](../Level23/Rec130Moments.lean) | Per un motivo arbitrario mancano i candidati automorfi e le compatibilità richieste |

## Cosa cambia per le cubiche

Sia \(m>0\) dispari. Indichiamo con \(L_m\) il campo di spezzamento di \(t^3-t-m\) e con \(\Gamma_m=\operatorname{Gal}(L_m/\mathbb Q)\simeq S_3\) il suo gruppo. Sia \(k\) un campo di caratteristica zero. Consideriamo la [categoria piena](../Level23/Rec130Cubic.lean) delle rappresentazioni di \(\Gamma_m\times k^\times\) i cui coefficienti di matrice sono polinomi nelle indicatrici delle componenti e nelle coordinate \(t,t^{-1}\). Qui «regolare» si riferisce a questa condizione algebrica sui coefficienti.

Per ogni oggetto semplice \(X\), il teorema **signed130** dà un unico \(j\in\mathbb Z\) per cui l'azione è della forma
\[
  X(\gamma,t)=t^j\rho(\gamma).
\]
L'azione finita \(\rho\) è irriducibile. Il tipo è unico fra banale, segno e standard. Il partner unitario è quello costruito per il tipo nella famiglia cubica, su \(\mathrm{GL}_1\) oppure su \(\mathrm{GL}_2\). L'unicità enunciata riguarda il tipo nella famiglia.

Per ogni primo \(\ell\) e omomorfismo \(\mathbb Z_\ell\to k\), la restrizione lungo la coppia formata dalla mappa di Galois e dal carattere ciclotomico è irriducibile. Per ogni confronto \(k\to\mathbb C\), ogni \(p\ne\ell\) e ogni sollevamento del Frobenius aritmetico si ottiene
\[
 \det(1-T\,\mathrm{Frob}_p\mid X_\ell^{I_p})=P_{\pi,p}(p^jT).
\]
La [definizione locale](../Level23/CellAdic.lean) impiega gli invarianti dell'inerzia assoluta anche ai primi ramificati. Fissato \(\ell\), non si asserisce un confronto di teoria di Hodge \(p\)-adica in \(p=\ell\).

Il peso è \(2j\). Con la convenzione che trasla anche il fattore del conduttore, la funzione ordinaria e la completata, in forma normale meromorfa, sono \(L(s-j,\pi)\) e \(\Lambda(s-j,\pi)\). Le [formule di traslazione](../Level23/Rec130Shift.lean) valgono su tutto il piano complesso, inclusa la normalizzazione ai poli. La [nota sulle convenzioni](Check126.md) spiega quale costante compare se si mantiene il conduttore nella variabile originale.

Il teorema **subquotient130** considera una rappresentazione qualsiasi \(\tau\) del gruppo finito e un sottoquoziente semplice \(M/N\) del modello
\[
 \bigoplus_{a=0}^r (\tau\circ q_m)\chi_\ell^a.
\]
Determina l'unica coppia formata da un indice \(0\le j\le r\) e un'azione irriducibile di \(\Gamma_m\) sullo spazio \(M/N\) che ricostruisca l'azione data. Segue lo stesso confronto automorfo. Non si richiede che sia già fornito un proiettore. Il modello graduato è quello della [v1.25.0](../atlas125/README.md). L'identificazione con un funtore coomologico generale non fa parte dell'enunciato.

## Criterio generale mediante caratteri

Il risultato di algebra lineare [rigidity](../Level23/Rec130Rigidity.lean) tratta un gruppo arbitrario. Su un campo algebricamente chiuso di caratteristica zero, due rappresentazioni di dimensione finita con uguali tracce su tutti gli elementi sono isomorfe se la prima è irriducibile. La seconda può essere data senza un'ipotesi di semisemplicità.

Più precisamente, sia \(\rho\) irriducibile di dimensione \(d\) e supponiamo che il suo carattere coincida su un insieme denso con la somma di caratteri di rappresentazioni di dimensioni positive \(d_i\). Basta la continuità dei due membri a valori in un campo di Hausdorff. La continuità e il valore all'identità danno \(d=\sum_i d_i\). La [suriettività dell'azione dell'algebra di gruppo](../Level23/Rec130Burnside.lean) e la [separazione tramite la traccia](../Level23/Rec130Gram.lean) implicano
\[
 d^2\le\sum_i d_i^2.
\]
Se vi fossero almeno due addendi positivi, il quadrato della somma sarebbe strettamente più grande. [Rimane un solo addendo](../Level23/Rec130Characters.lean), isomorfo a \(\rho\). La prova non presuppone che le rappresentazioni siano già i pezzi di una filtrazione.

Per i fattori locali, [Moments.scaled](../Level23/Rec130Moments.lean) dimostra, per due matrici complesse di taglia al più \(d\), anche di dimensioni diverse, singolari o non diagonalizzabili,
\[
 \det(1-TM)=\det(1-cTN)
 \quad\Longleftrightarrow\quad
 \forall\,1\le n\le d,\quad
 \operatorname{tr}(M^n)=c^n\operatorname{tr}(N^n).
\]
Le [tracce locali](../Level23/Rec130Fibre.lean) si possono ottenere dagli endomorfismi sugli invarianti d'inerzia. La limitazione a \(d\) riguarda il numero di potenze per ciascun primo. Rimane il quantificatore su **tutti i primi**.

### Ipotesi ancora necessarie

Il teorema [simple_reciprocity](../Level23/Rec130Conclusion.lean) applica queste idee a un oggetto semplice. Occorrono un funtore di realizzazione pienamente fedele che preservi i morfismi nulli e abbia immagine essenziale chiusa per sottoggetti, più i dati [TraceMatch](../Level23/Rec130Blocks.lean). Questi dati comprendono

- un catalogo di cuspidali unitarie dotate dei rispettivi dati di Eulero e della continuazione meromorfa, e una lista di candidati di rango positivo,
- rappresentazioni del gruppo associate agli indici, con somma dei caratteri uguale al carattere della realizzazione su un insieme denso, sotto le ipotesi di continuità indicate,
- operatori locali per i fattori di Eulero e il confronto delle prime \(d\) tracce a ogni primo con il fattore \(p^{nw/2}\) di peso \(w\),
- l'uguaglianza dei fattori di completamento, conduttore incluso, dopo la traslazione.

La conclusione determina un unico indice, l'isomorfismo della rappresentazione e il confronto globale con traslazione \(s-w/2\). Le compatibilità sulle tracce di gruppo e sulle tracce locali sono ipotesi separate. La dimostrazione non costruisce i candidati per un motivo arbitrario. Una [seconda versione](../Level23/Rec130Realization.lean) accetta invece una [filtrazione stretta](../Level23/Rec130Selection.lean) indicizzata dai candidati.

Per arrivare alla prima parte del [problema di Baez](https://johncarlosbaez.wordpress.com/2026/12/21/post-millennium-problems/) occorre ancora giustificare la realizzazione per i motivi pertinenti, produrre le rappresentazioni automorfe e provare i confronti richiesti. Il primo obiettivo concreto rimane collegare e verificare la versione interna di Artin forte descritta nella [nota sul lavoro 389](Check126.md). Anche il completamento di quel collegamento riguarderebbe inizialmente la parte di Artin–Tate.

## Verifica riproducibile

L'[aggregatore](../Level23Reciprocity130.lean) importa i [46 moduli](modules.txt) di questa estensione. Il [rapporto principale](audit.txt) registra 386 dichiarazioni nominate. Il [replay](replay.txt) comprende 577 costanti distinte, inclusi ausiliari. I due moduli finali della famiglia aggiungono [quattro dichiarazioni](audit_external.txt) ricontrollate anche con leanchecker. Le uniche dipendenze assiomatiche ammesse sono propext, Classical.choice e Quot.sound. I numeri delle costanti e delle dichiarazioni descrivono controlli sovrapposti.

Dalla directory level23 di un'estrazione pulita completare prima la [procedura della v1.25.0](../atlas125/README.md), conservando le directory di compilazione delle dipendenze esterne. Con le directory di esempio della guida e HeckeArtin ricostruito in cft125, eseguire

~~~bash
sha256sum --quiet -c bridge130/SHA256SUMS
python3 -B bridge130/verify.py --jobs 3
python3 -B bridge130/verify_external.py --cft ../cft125 --family ../family-proof --uniform ../uniform-proof --geometric ../geometric-proof
~~~

Se HeckeArtin è stato riutilizzato da una directory separata, aggiungere l'opzione «--ha /percorso/HeckeArtin» all'ultimo comando. Le prove esterne riusano la teoria dei campi di classe della famiglia precedente. Gli archivi non includono la toolchain, Mathlib compilata o il progetto 389. L'archivio completo conserva anche le due esportazioni storiche di prova, con le loro impronte.

Lo [script numerico](check_moments.py) confronta la ricorrenza di Newton con il calcolo tramite minori principali e include otto controesempi finiti all'uso di sole \(d-1\) tracce. Verifica inoltre il carattere modulo 7 e l'identità fra i quadrati dei fattori di conduttore per valori interi di prova. I [risultati numerici](numerics.txt) sono controlli supplementari. Le identità generali sono dimostrate in Lean.

[Registro della verifica](verifica.txt) · [Manifesto SHA-256](SHA256SUMS) · [Inventario di 389](sources.txt)
