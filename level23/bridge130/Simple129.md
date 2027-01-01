## v1.29.0 · Quando una realizzazione conserva la semplicità

I risultati sono nello spazio dei nomi `Level23.LineB.Realization`. Si distinguono due passaggi. Il primo riguarda le sottorappresentazioni visibili a un singolo primo. Il secondo riguarda il cambio del campo dei coefficienti di una stessa rappresentazione.

### Dalla categoria ai sottospazi stabili

Sia \(F:\mathcal C\to\operatorname{Rep}_k(G)\) un funtore pieno e fedele che preserva gli zeri e la cui immagine essenziale è chiusa per sottoggetti. Allora, per ogni oggetto semplice \(M\), la rappresentazione \(F(M)\) è irriducibile. Il teorema `irreducible` in `Simple129Rep` non richiede semisemplicità né dimensione finita. Per ogni monomorfismo non nullo verso \(F(M)\) basta poter identificare il dominio con un oggetto dell'immagine essenziale. La pienezza permette di sollevarne la mappa, la fedeltà riflette la proprietà di essere un monomorfismo e la semplicità di \(M\) lo rende invertibile. La dimostrazione in `Simple129Category` vale anche per altre categorie di arrivo con morfismi nulli.

Se \(F\) preserva anche i monomorfismi, la semplicità è equivalente all'irriducibilità della realizzazione. I moduli `Simple129Lattice` e `Simple129Spaces` danno di più. Identificano come insiemi ordinati i sottoggetti di \(M\) e i sottospazi stabili di \(F(M)\). Il sottoggetto di freccia \(i\) corrisponde esattamente all'immagine lineare di \(F(i)\). Ogni sottospazio irriducibile proviene da un unico sottoggetto semplice, inteso come classe di monomorfismi in \(M\). La chiusura dell'immagine essenziale per sottoggetti equivale alla suriettività della mappa sui sottoggetti di tutti gli oggetti.

Il modulo `Simple129Regular` dimostra inoltre che la conservazione dei monomorfismi segue dalle altre ipotesi quando la categoria di arrivo è preadditiva e possiede nuclei. In particolare `realization_iff` dà l'equivalenza con l'irriducibilità senza aggiungere l'ipotesi di esattezza. Per la categoria piena delle rappresentazioni regolari nelle coordinate fissate in v1.28.0, la densità della mappa di gruppi basta a verificare tutte le ipotesi per il funtore di restrizione. I teoremi `regular_simple` e `regular_lift` danno allora il criterio di semplicità e il sollevamento unico dei sottospazi stabili.

### Estensione dei coefficienti e un test a un primo

Sia \(V\) una rappresentazione di un monoide arbitrario \(G\) su \(k\), di dimensione finita. Sia \(K/k\) una qualunque estensione algebricamente chiusa. Il teorema `closed_test` in `Simple129Schur` stabilisce
\[
 K\otimes_k V\text{ irriducibile}
 \quad\Longleftrightarrow\quad
 V\text{ irriducibile e }k\longrightarrow\operatorname{End}_{k[G]}(V)\text{ suriettiva}.
\]
Se la prova riesce per un solo \(K\), l'irriducibilità vale su qualunque altra estensione, per `transfer`. La direzione dal criterio del commutante all'irriducibilità assoluta vale persino in dimensione infinita. La densità di Jacobson permette di riprodurre ogni endomorfismo sulla lista finita di vettori necessaria per un tensore. Gli operatori di rango uno mostrano poi che un sottospazio stabile contenente un tensore non nullo contiene tutti i tensori puri. Questi sono i moduli `Simple129Tensor` e `Simple129Absolute`. La discesa in `Simple129Descent` usa la piattezza fedele delle estensioni di campi. Per il verso restante si applica il lemma di Schur su \(K\) e si legge lo scalare su una coordinata di una base definita su \(k\).

Nel modulo `Simple129Adic` si fissa una suriezione \(G_{\mathbb Q}\twoheadrightarrow G\). Per una stessa rappresentazione \(V\) della quale si estendono i coefficienti tramite immersioni \(k\to\overline{\mathbb Q}_\ell\), `one_prime` dà l'equivalenza dell'irriducibilità a qualunque coppia di primi e per qualunque coppia di potenze non negative del carattere ciclotomico. Se \(k\) è già algebricamente chiuso e \(V=F(M)\), `adic_equivalence` identifica questa condizione con la semplicità di \(M\) nelle ipotesi categoriali sopra indicate.

**Portata.** L'estensione dei coefficienti riguarda l'azione di uno stesso monoide sulla stessa rappresentazione iniziale. La sola compatibilità dei polinomi di Frobenius di un sistema arbitrario non fornisce questa identificazione. Per i motivi definiti tramite cicli occorre ancora giustificare la pienezza e la chiusura per sottoggetti della realizzazione nella categoria e con i coefficienti pertinenti. Il risultato di densità a un primo in XVI.B riguarda sistemi simultanei. Il confronto con le corrispondenze algebriche rimane un'ipotesi sostanziale.
