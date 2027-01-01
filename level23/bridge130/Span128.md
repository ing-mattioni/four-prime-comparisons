## v1.28.0 · Densità a un primo per il gruppo di Artin–Tate

Fissiamo un quoziente finito suriettivo \(q:G_{\mathbb Q}\to\Gamma\), un primo \(\ell\) e un campo \(k\) di caratteristica zero munito di un omomorfismo \(i:\mathbb Z_\ell\to k\). Scriviamo \(\chi\) per il carattere ciclotomico composto con \(i\). Tutti i risultati seguenti sono dimostrati nel progetto, senza usare i teoremi di OpenAI.

### Densità e sottoggetti

Il teorema `cyclo_dense` dimostra che l'immagine di
\[
G_{\mathbb Q}\longrightarrow\Gamma\times k^\times,\qquad g\longmapsto(q(g),\chi(g))
\]
è Zariski densa. Le coordinate affini sono le funzioni indicatrici delle componenti di \(\Gamma\), la coordinata \(t\) e il suo inverso. Il criterio `dense_iff` dice che per la densità è necessario e sufficiente ottenere infiniti valori distinti di \(t\) in ciascuna componente. Infatti, su una componente ogni polinomio nelle coordinate è un polinomio di Laurent. Moltiplicando per una potenza di \(t\) si ottiene un polinomio ordinario. Per la direzione opposta basta moltiplicare l'indicatrice della componente per il polinomio che si annulla sui suoi valori finiti.

Scegliamo un primo \(p>\ell\) e un Frobenius aritmetico sopra \(p\). La sua potenza di esponente \(|\Gamma|\) appartiene al nucleo di \(q\) e ha valore ciclotomico \(p^{|\Gamma|}\). Le potenze di questo elemento, moltiplicate per un sollevamento di ciascuna componente, verificano il criterio. Non si presume disgiunzione fra estensioni ciclotomiche e campi di Artin.

Per ogni rappresentazione regolare, vale a dire con coefficienti di matrice polinomiali nelle coordinate, la restrizione lungo un omomorfismo denso conserva e riflette i sottospazi stabili (`lattice`) e l'irriducibilità (`irreducible_iff`). La restrizione sugli spazi di morfismi equivarianti è un isomorfismo lineare (`restrictHom`). Il teorema `subquotient` ricostruisce anche i sottoquozienti scelti solo dopo la restrizione. L'annullamento dei coefficienti di matrice contro le forme lineari che si annullano sul sottospazio considerato permette di applicare direttamente la densità.

### Classificazione dei semplici

Ogni rappresentazione regolare semplice di \(\Gamma\times k^\times\) su uno spazio non nullo ha la forma
\[
(g,t)\longmapsto t^j\rho(g),\qquad j\in\mathbb Z,
\]
con \(\rho\) irriducibile. La dimostrazione di `classify` non richiede chiusura algebrica del campo o dimensione finita. Scegliamo un coefficiente di matrice sul toro che sia non nullo nell'identità e un suo coefficiente di Laurent non nullo in grado \(j\). Se l'operatore centrale \(R(1,t)-t^j\mathrm{id}\) fosse suriettivo, quel coefficiente proverrebbe da una differenza \(a(tu)-t^j a(u)\), che ha coefficiente nullo in grado \(j\). Il lemma `difference` lo verifica eliminando i denominatori. L'irriducibilità forza quindi l'operatore a essere nullo. `classify_restriction` prova l'unicità della coppia esponente e azione sullo stesso spazio vettoriale a partire dalla sola rappresentazione di Galois.

Per il modello della v1.25.0, `graded_classify` considera un qualsiasi sottoquoziente irriducibile \(M/N\) di
\[
\bigoplus_{a=0}^r (\rho\circ q)\,\chi^a.
\]
Esistono un unico \(0\le j\le r\) e un'unica azione irriducibile \(\sigma\) di \(\Gamma\) sullo spazio \(M/N\) tali che l'azione indotta sia \((\sigma\circ q)\chi^j\). I coefficienti sul toro sono polinomi di grado al più \(r\), proprietà ereditata dai sottoquozienti. Questo dà il limite preciso per l'esponente senza scegliere un proiettore. Il peso è \(2j\) nella convenzione aritmetica.

**Limite.** L'argomento aritmetico dimostra la densità nel gruppo esplicito \(\Gamma\times\mathbb G_m\). La densità per il gruppo tannakiano di tutti i sistemi di realizzazioni di XVI.B resta da provare, come pure l'identificazione con le corrispondenze algebriche in generale. Gli enunciati astratti di restrizione sono utilizzabili per altri gruppi quando si dimostrino le ipotesi di densità e regolarità.
