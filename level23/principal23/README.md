# Serie principali e cubica di discriminante −23

**Quaderno privato v1.17.0 · 31 dicembre 2026 · Lean 4.35.0 e Mathlib v4.35.0**

Direzione della ricerca di Claudio Mattioni. Formalizzazione e verifiche con OpenAI Codex. Base di partenza v1.16.0, commit locale `222fe95`. La revisione umana indipendente rimane aperta.

## Il risultato

Sia \(\pi\) la rappresentazione unitaria generata dalle traslate adeliche del prodotto
\[
f(z)=\eta(z)\eta(23z).
\]
Per ogni primo \(p\), la componente locale \(\pi_p\) è identificata in Lean con il completamento unitario di una **serie principale normalizzata**. Il confronto comprende lo spazio intero delle funzioni localmente costanti con la legge di trasformazione richiesta. La sua immagine è esattamente lo spazio dei vettori lisci della componente automorfa.

Scriviamo \(G_p=\mathrm{GL}_2(\mathbb Q_p)\), \(B_p\) per il sottogruppo triangolare superiore e \(K_p=\mathrm{GL}_2(\mathbb Z_p)\). Con le normalizzazioni precisate più avanti, il risultato è

\[
 \boxed{\quad \pi_p^{\mathrm{sm}}
    \simeq \operatorname{Ind}^{G_p,\mathrm{norm}}_{B_p}
                  (\alpha_p\otimes\beta_p)\quad}
\]

per **entrambi gli ordinamenti** dei due caratteri. Si ottiene anche l'isometria unitaria fra i completamenti. Fissata l'immagine del vettore di livello di norma uno, l'isometria che intreccia le azioni è unica.

- Per \(p\ne23\) i caratteri sono non ramificati. Posto \(r_p=\#\{x\in\mathbb F_p:x^3-x-1=0\}\), i loro valori in \(p\) sono le due radici, con molteplicità, di
  \[
  Z^2-(r_p-1)Z+\chi_{-23}(p).
  \]
- Per \(p=23\) la coppia è \(1,\omega_{23}\), dove \(\omega_{23}\) è la componente locale del carattere centrale idelico. Il carattere \(\omega_{23}\) è quadratico, vale 1 in 23 ed è banale su \(1+23\mathbb Z_{23}\), con \(\omega_{23}(-1)=-1\).

Il caso ramificato illustra il limite dell'informazione fornita dal solo fattore di Eulero. Il polinomio \(1-T\) conserva il contributo di un carattere. La restrizione del carattere centrale alle unità e l'azione del sottogruppo di livello recuperano il dato ramificato.

## Quattro esempi

Poniamo \(\zeta_3=\exp(2\pi i/3)\). Nei quattro esempi le radici sono elencate senza ripetizioni.

| Primo | Radici della cubica | \(a_p\) | Caratteri o valori in \(p\) | Polinomio di Eulero |
|---|---|---:|---|---|
| 2 | Nessuna | −1 | \(\zeta_3,\zeta_3^2\) | \(1+T+T^2\) |
| 5 | 2 | 0 | \(1,-1\) | \(1-T^2\) |
| 23 | 3, 10 | 1 | \(1,\omega_{23}\) | \(1-T\) |
| 59 | 4, 13, 42 | 2 | \(1,1\) | \((1-T)^2\) |

A 59 la radice doppia del polinomio dei parametri è ammessa dalla dimostrazione di irriducibilità. In tutta la costruzione non occorre dividere per la differenza dei due parametri.

## Costruzione del modello

### 1. Induzione e norma

Nel modello liscio le sezioni sono le funzioni localmente costanti \(F:G_p\to\mathbb C\) che soddisfano

\[
 F\left(\begin{pmatrix}a&b\\0&d\end{pmatrix}g\right)
   =\alpha_p(a)\beta_p(d)
        \sqrt{\frac{|a|_p}{|d|_p}}\,F(g).
\]

L'azione è \(R(h)F(g)=F(gh)\). Si usa \(|p|_p=p^{-1}\). La misura di Haar sul compatto massimale è normalizzata con \(\operatorname{vol}(K_p)=1\), anche a 23. Il prodotto scalare è

\[
 \langle F,H\rangle=\int_{K_p}\overline{F(k)}H(k)\,dk .
\]

La decomposizione \(G_p=B_pK_p\) dà la definita positività. Per l'invarianza rispetto a \(G_p\) si sfrutta il fattore \(|a/d|_p\) nella trasformazione dell'integrando. Il compatto è scomposto in \(p+1\) classi del sottogruppo di Iwahori. La matrice
\[
 W_p=\begin{pmatrix}0&1\\p&0\end{pmatrix}
\]
normalizza questo sottogruppo e scambia i contributi delle due celle con fattori \(p\) e \(1/p\). L'invarianza per il compatto e per \(W_p\), insieme alla decomposizione matriciale, dà l'invarianza per tutte le traslazioni. L'azione si estende al completamento di Hilbert.

### 2. Il vettore di livello e la ciclicità

Poniamo \(J_p=K_p\) ai primi buoni e
\[
 J_{23}=K_1(23)=
 \left\{k\in K_{23}:\ (k_{21},k_{22})\equiv(0,1)\pmod {23}\right\}.
\]

Per l'ordinamento in cui il primo carattere è non ramificato, la sezione \(F_0\) vale 1 all'identità, è invariante a destra per \(J_p\) e ha supporto \(B_pJ_p\). Lean verifica

\[
  \|F_0\|^2 =
    \begin{cases}
     1 & p\ne23,\\
     1/24 & p=23.
    \end{cases}
\]

La retta dei vettori fissati da \(J_p\) è unica. Per provare che le traslate generano **tutte** le sezioni lisce si isola l'indicatrice di una palla nella carta affine della retta proiettiva. A 23 la sezione standard la realizza direttamente. Ai primi buoni la si ottiene da una differenza di traslate. Le dilatazioni e le traslazioni danno palle arbitrarie. La compattezza e la costanza locale permettono di usare partizioni finite nelle due carte.

La dimostrazione di ammissibilità controlla gli invarianti di ciascun sottogruppo aperto. Il passaggio al completamento usa medie su orbite finite. I vettori lisci del completamento sono precisamente l'immagine delle sezioni originali.

### 3. Confronto delle azioni

La somma sui rappresentanti del doppio laterale di \(\mathrm{diag}(p,1)\) manda \(F_0\) in \(\sqrt p\,a_p F_0\). I rappresentanti sono \(p+1\) ai primi buoni e \(p\) a 23. In questa formula di Hecke ciascuna classe destra ha peso 1, come nella normalizzazione della v1.16.0. Va distinta dalla misura di probabilità su \(K_p\) usata per la norma.

La bi-invarianza per \(J_p\), l'azione del centro, la simmetria sotto inversione e l'equazione di Hecke determinano il coefficiente di matrice normalizzato. Il calcolo usa Cartan ai primi buoni e Iwahori a 23, incluse le celle di Weyl. Il coefficiente coincide quindi su ogni matrice con quello della rappresentazione di Petersson della v1.16.0.

Questo dà l'isometria cercata. Per un vettore ciclico unitario \(u\), infatti, tutti i prodotti scalari delle traslate sono già noti dalla formula
\[
 \langle R(g)u,R(h)u\rangle=\langle u,R(g^{-1}h)u\rangle .
\]
La ciclicità assicura che il prolungamento raggiunga l'intero spazio di Hilbert. Si dimostrano l'equivarianza, l'unicità e la continuità congiunta dell'azione. L'irriducibilità algebrica del modello liscio e quella unitaria del completamento sono enunciati distinti.

### 4. Invertire i caratteri al primo ramificato

Ai primi buoni la costruzione funziona scegliendo una qualunque delle due radici come primo parametro. Per l'ordinamento \((\omega_{23},1)\) si costruisce separatamente lo spazio di sezioni con i caratteri invertiti. La moltiplicazione per \(\omega_{23}(\det g)\) è un'isometria sul modello per \((1,\omega_{23})\) e trasforma l'azione nella sua torsione per il carattere del determinante.

Sia \(u=F_0/\|F_0\|\). La sezione di norma uno nel modello invertito è
\[
 u^{\mathrm{op}}(g)=\omega_{23}(\det g)\,u(gW_{23}).
\]
La prova usa esplicitamente la coniugazione di \(K_1(23)\) e la trasformazione della diagonale sotto \(W_{23}\). Il coefficiente sulle potenze diagonali vale \(23^{-n/2}\) per ogni \(n\ge0\), mentre sulle celle di Weyl vale zero. Si ottiene la stessa rappresentazione locale anche per questo ordinamento.

### 5. Conduttori, polinomi e prodotto ristretto

Per ogni carattere \(\chi\) si pone
\[
 D_p(\chi,T)=
 \begin{cases}
 1-\chi(p)T & \chi|_{\mathbb Z_p^\times}=1,\\
 1 & \text{altrimenti}.
 \end{cases}
\]
Lean verifica, per l'uno e l'altro ordine,
\[
 D_p(\alpha_p,T) D_p(\beta_p,T)
  =1-a_p T+\chi_{-23}(p)T^2
  =\det(1-T\,\rho(\mathrm{Frob}_p)\mid V^{I_p}).
\]
Il confronto con la matrice di Frobenius vale in qualunque base degli invarianti d'inerzia. La convenzione è quella del Frobenius aritmetico. Sono verificati anche il prodotto sui primi di \(\mathbb Q(\sqrt{-23})\) e il prodotto di Eulero per \(\Re(s)>1\). La somma dei due esponenti minimi dei conduttori coincide con l'esponente locale di Artin. È 0 ai primi buoni e 1 a 23.

La costruzione globale sostituisce ogni fattore finito della v1.16.0 con il corrispondente modello indotto. Con la componente reale già formalizzata si ottiene un'isometria unitaria equivariante
\[
 \mathcal H_\infty\widehat\otimes
 \widehat{\bigotimes}'_p(\mathcal H(\alpha_p,\beta_p),u_p)
 \ \simeq\ \mathcal H_\pi.
\]
La costruzione del prodotto usa la convenzione con il carattere ramificato nella seconda posizione. Il confronto con l'ordine opposto a 23 è disponibile come equivalenza locale separata. Il teorema globale ammette qualunque scelta dell'ordinamento ai primi buoni.

## Come orientarsi nei sorgenti

Il file `Level23Principal.lean` importa i 50 nuovi moduli. Il punto d'ingresso matematico è `Level23/PSAllPrimes.lean`. I nomi seguenti sono nel namespace `Level23.Adelic.Principal`.

| Dichiarazione | Che cosa verifica |
|---|---|
| `good_prime`, `bad_prime` | Confronto dai dati non ramificati e dai due ordinamenti a 23 |
| `Matches`, `orbit_smooth`, `orbit_dense` | Equivalenza di rappresentazioni di Mathlib, conservazione del prodotto scalare e identificazione del bersaglio liscio |
| `Param.standard_cyclic`, `Param.smoothRep_irreducible` | Generazione dell'intera induzione liscia e irriducibilità algebrica |
| `Param.admissible`, `Param.hilbert_admissible`, `Param.smooth_vectors` | Invarianti finito-dimensionali e passaggio al completamento |
| `Param.comparison`, `Param.irreducible` | Equivalenza unitaria normalizzata e irriducibilità |
| `Param.reverse_comparison`, `interchange` | Trasformazione di Fricke e inversione dei caratteri |
| `Param.inducingEuler_artin`, `Param.conductor_artin` | Fattore locale ed esponente del conduttore di Artin |
| `all_primes`, `level23_models`, `Global.assemble_unique` | Sintesi locale e ricostruzione globale con unicità |

In Lean un posto finito è rappresentato da un ideale primo non nullo di \(\mathbb Z\). L'equivalenza con `Nat.Primes` identifica `prime v` con \(p\). Il tipo `Param v` contiene dati e proprietà dei due caratteri. La funzione `parameter v` ne dimostra l'esistenza a ogni posto. Il teorema `good_prime` è formulato direttamente per due caratteri non ramificati verificanti le identità di traccia e determinante.

## Verifica riproducibile

Tutti i comandi partono dalla directory `level23` estratta dall'archivio. Servono Python 3, Lean 4.35.0 e le dipendenze fissate nel manifesto. Per ricostruire dalla base pubblica eseguire

```sh
sha256sum --check SHA256SUMS
sha256sum --check research/SHA256SUMS
sha256sum --check private23/SHA256SUMS
sha256sum --check unitary23/SHA256SUMS
sha256sum --check principal23/SHA256SUMS
lake exe cache get
lake build
python3 -B research/verify.py --jobs 2
python3 -B private23/verify_native.py --jobs 2
python3 -B unitary23/verify.py --jobs 2
python3 -B principal23/verify.py --jobs 2
```

Il comando finale ricompila i 50 moduli e l'aggregatore con gli avvisi come errori. Con i moduli già compilati si possono ripetere l'audit, il secondo controllo del kernel e i test numerici con

```sh
python3 -B principal23/verify.py --audit-only
```

`Inspect.lean` verifica gli assiomi da cui dipendono le dichiarazioni dei moduli. `Replay.lean` legge i dati compilati, comprese le parti private, carica i soli import esterni al blocco e sottopone di nuovo le costanti al kernel di Lean. Questo è un secondo passaggio dello stesso verificatore. Il rapporto dettagliato è in `principal23/audit.txt`.

Per ripetere il solo test aritmetico, senza installare Lean, eseguire `python3 -B principal23/check_models.py`. Lo script usa dal quaderno precedente il calcolo delle radici della cubica e dei coefficienti eta. Ai primi buoni calcola le medie del modello compatto con aritmetica esatta in \(\mathbb Z[\zeta_6]\) dopo aver eliminato il fattore \(p^{-n/2}\). La verifica riguarda 1.228 primi fino a 10.000, 24 esponenti e due ordinamenti. Il controllo aggiuntivo delle molteplicità enumera 6.703.361 rappresentanti su 1.310 quozienti proiettivi.

A 23 si enumerano le due carte proiettive modulo \(23^{n+1}\) per \(0\le n\le3\). Si valutano la sezione standard e la sezione trasformata con \(W_{23}\), comprese le correzioni di carattere e di norma. I 610.560 casi contano le righe con il rispettivo ordinamento. I calcoli verificano le masse, i valori sulla diagonale e gli zeri sulle celle con riflessione. La generalità in \(p\) ed \(n\) è garantita dalle prove Lean.

## Portata e attribuzioni

Il confronto riguarda la rappresentazione diedrale di livello 23 costruita dal progetto. Resta distinta la classificazione completa delle rappresentazioni locali di \(\mathrm{GL}_2\), incluse quelle speciali e supercuspidali. Il risultato non risolve la reciprocità generale di Langlands né implica una nuova affermazione sull'ipotesi di Riemann. La novità proposta è l'insieme delle costruzioni e delle verifiche esplicite per questo caso. La priorità della formalizzazione richiede una verifica bibliografica indipendente.

Il ramo è privato. Il manifesto Lake mantiene la versione della base pubblicata v1.9.0. I nuovi moduli dipendono dalla parte nativa del progetto. Le due esportazioni storiche, comprese soltanto nell'archivio completo, consentono di riprodurre le verifiche esterne precedenti seguendo `private23/README.md`. Per le licenze e le attribuzioni della base si vedano `LICENSE`, `NOTICE` e le guide delle tappe precedenti.
