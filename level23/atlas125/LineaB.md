# Linea B · Potenze ciclotomiche delle rappresentazioni di Artin

Sia \(\rho\) una rappresentazione continua, irriducibile, non nulla e a immagine finita di \(G_{\mathbb Q}\), a coefficienti in un campo algebricamente chiuso di caratteristica zero. Si richiede la proprietà \(T_1\) per la topologia dello spazio degli endomorfismi. Il teorema **`Level23.LineB.Tate.artin_tate`** in `Level23/CellArtTheorem.lean` costruisce il campo galoisiano \(F\) fissato dal nucleo, un campo di coefficienti \(E\) e un proiettore geometrico su \(H^0(\operatorname{Spec} F)\). Dopo un'immersione di \(E\), il proiettore restituisce la rappresentazione data. Per ogni primo \(\ell\), ogni immersione \(\iota:E\to\overline{\mathbb Q}_\ell\) e ogni \(j\ge0\), si considera la rappresentazione assoluta
\[
  \rho_{\iota,j}(g)=\chi_\ell(g)^j \rho_\iota(g|_F)
\]
dove \(\rho_\iota\) è la rappresentazione sul quoziente finito. Si usa il **Frobenius aritmetico**. Con questa convenzione la moltiplicazione per \(p^j\) corrisponde alla potenza positiva del carattere ciclotomico. Nella convenzione coomologica del Frobenius geometrico cambiano i versi dell'azione e del twist. Il risultato costruisce gli oggetti di rappresentazione necessari alla descrizione di Artin–Tate. L'identificazione con una teoria generale di coomologia étale in grado positivo resta un problema separato.

## Dal quoziente finito al gruppo assoluto

* `CellArtCyclotomic` usa il vero carattere ciclotomico continuo di Mathlib. Una radice primitiva di ordine \(\ell^a\) resta primitiva dopo riduzione modulo un primo sopra \(p\ne\ell\), come segue dal polinomio ciclotomico. Passando a tutti gli \(a\), si ottengono \(\chi_\ell(I_p)=1\) e \(\chi_\ell(\operatorname{Frob}_p)=p\).
* `CellArtFinite`, `CellArtCompact`, `CellArtAbsolute`, `CellArtGeneral` e `CellArtLifts` dimostrano la suriettività dell'inerzia assoluta sull'inerzia del quoziente. Si risolvono prima le congruenze su un insieme finito di interi algebrici in una sottoestensione galoisiana finita, poi si usa la compattezza del gruppo assoluto. Si dimostrano l'esistenza del Frobenius sopra ogni primo della chiusura algebrica e la possibilità di prescriverne una qualunque restrizione di Frobenius al quoziente finito.

## Il teorema di compatibilità

Per tutti i primi \(p\), con \(\ell\ne p\), il polinomio sui veri invarianti dell'inerzia assoluta è
\[
  \det(1-T\,\rho_{\iota,j}(g)\mid V_{\iota,j}^{I_p})
  =\iota\bigl(D_p(p^j T)\bigr).
\]
Qui \(g\) è qualunque sollevamento del Frobenius aritmetico e \(D_p\) è il polinomio di Artin originale in \(E[T]\). L'uguaglianza vale anche ai primi ramificati. `CellArtDet` e `CellArtTwist` calcolano il determinante sull'effettiva restrizione dell'operatore. `euler_unique` in `CellArtPackage` dimostra l'unicità del polinomio comune, scegliendo per ogni \(p\) un primo ausiliario diverso da \(p\).

L'azione dell'inerzia si fattorizza ancora attraverso il medesimo quoziente finito. Perciò in `CellArtExponent` si usano le controimmagini dei gruppi inferiori dentro l'inerzia assoluta e i pesi di ramificazione del campo di numeri \(F\). La somma di Swan ha supporto finito e l'esponente razionale di Artin resta invariato. `conductor_equiv` dimostra, per ogni \(N\), l'equivalenza con il criterio di conduttore originale. L'integralità degli esponenti per ogni rappresentazione di Artin non è richiesta e rimane da formalizzare in generale.

`CellArtArch` calcola il valore \(-1\) del carattere ciclotomico sulla coniugazione complessa. Il determinante corrispondente è
\[
 (1-(-1)^jT)^a(1+(-1)^jT)^b,\quad a+b=\dim\rho.
\]
Le due molteplicità sono comuni a tutti i primi e a tutte le immersioni. `CellTwistSimple` identifica il reticolo delle sottorappresentazioni prima e dopo la torsione. Ne segue l'irriducibilità di tutte queste realizzazioni. `CellArtContinuous` ne dimostra la continuità per la topologia \(\ell\)-adica dei coefficienti e ogni topologia sugli endomorfismi con azione scalare continua.

La linea B dimostra questi risultati in ogni rango senza ipotesi di automorfia. Restano fuori dall'enunciato il confronto cristallino sul lato \(p=\ell\) e la costruzione generale delle rappresentazioni automorfe corrispondenti.
