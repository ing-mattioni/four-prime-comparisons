## Rango arbitrario · Riduzione al peso zero

Nello spazio dei nomi `Level23.LineB.Rank127`, il teorema `artin_tate` parte da una rappresentazione continua, irriducibile, non nulla, a immagine finita di \(G_{\mathbb Q}\), su un campo algebricamente chiuso di caratteristica zero. La topologia degli endomorfismi è \(T_1\). Si ottengono il campo fissato dal nucleo, un campo di coefficienti e un proiettore geometrico di grado zero. Il teorema `tower_iff` dà quindi, per ogni immersione complessa dei coefficienti e ogni singolo candidato \(\pi\), l'equivalenza
\[
  \operatorname{WeightZero}(V,\pi)
  \quad\Longleftrightarrow\quad
  \operatorname{Tower}(V,\pi).
\]

A sinistra bastano una cuspidale unitaria del rango giusto, il confronto del conduttore e dei fattori reali, e un solo calcolo su un primo del campo di Galois con un solo sollevamento del Frobenius aritmetico per ciascun primo razionale, compresi quelli ramificati. A destra lo stesso partner funziona per ogni \(j\ge 0\), ogni \(\ell\), ogni immersione sui coefficienti \(\ell\)-adici e ogni confronto complesso compatibile. Le formule locali riguardano il vero sottospazio fissato dall'inerzia assoluta quando \(p\ne\ell\). Sono confrontati anche i singoli termini della somma di Swan e la molteplicità dei due segni della coniugazione complessa. Il teorema `partner_data_unique` dà l'unicità dei dati locali e del conduttore a parità di modello e di immersione.

In `Rank127Conductor` la finitezza dell'insieme dei primi con inerzia non banale segue da una prova elementare. Per ogni automorfismo \(g\ne 1\) si sceglie un intero algebrico \(x\) che esso sposta. Quando \(g\) appartiene all'inerzia sopra \(p\), il primo \(p\) divide la norma dell'ideale principale di \(gx-x\), che è non nulla. Si conclude usando la finitezza del gruppo. Il prodotto \(Q=\prod_p p^{e_p}\) degli esponenti razionali di Artin è quindi ben definito e positivo. Se il criterio del conduttore intero vale per \(N\), Lean dimostra \(Q=N\). L'integralità generale degli esponenti resta aperta in questa libreria.

Per il peso \(k=2j\), il lato aritmetico recupera \(L(s-j,\pi)\) e la completata traslata. Con il fattore di conduttore \(Q^{s/2}\) si ottiene
\[
  \Lambda_{\mathrm{arit}}(V\otimes\chi_\ell^j,s)
     = Q^{k/4}\Lambda(s-k/2,\pi).
\]
Spostando anche il fattore del conduttore, come nella v1.25, la costante scompare. Le due identità in `Rank127Analytic` e `Rank127Tower` riguardano ogni continuazione meromorfa dei rispettivi dati di Eulero, in forma normale anche ai poli. La convenzione è quella del Frobenius aritmetico. Per applicare il confronto geometrico del lavoro VIII occorre scegliere il partner duale dove richiesto.

**Applicazione alla famiglia cubica.** `Rank127Cubic` usa le due rappresentazioni di rango uno e la cuspidale di rango due già costruite. Nel modulo conclusivo `RankFamily`, `cubic_zero127` vale per ogni rappresentazione complessa irriducibile del gruppo di Galois del campo di spezzamento di \(t^3-t-m\), per ogni \(m\) positivo dispari. `cubic_tower127` tratta un proiettore su un insieme finito con azione di quel gruppo, per ogni immersione dei coefficienti che dia un'immagine semplice. Entrambi sono indipendenti dall'ipotesi generale di Artin forte.

**Che cosa rimane condizionale.** In rango arbitrario `from_strong_artin` richiede `StrongArtin A`. Il catalogo \(A\) deve essere interpretato mediante una teoria effettiva delle cuspidali con continuazione meromorfa. La dimostrazione di questa premessa e il confronto con le definizioni di OpenAI rimangono da eseguire. Il risultato di riduzione è autonomo rispetto agli import di OpenAI.
