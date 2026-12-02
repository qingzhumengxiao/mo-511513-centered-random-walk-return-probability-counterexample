# Counterexample to the ratio limit under growing time shifts

Let \(s:\mathbb N\to\mathbb N\) be fixed, eventually between 1 and \(n\), with \(s_n\to\infty\). There is a centered, integrable integer-valued law of span one for which
\[
 \limsup_{n\to\infty}\frac{\Pr(S_{n-s_n}=0)}{\Pr(S_n=0)}=\infty .
\]
In particular \(s_n=\lfloor\log n\rfloor\) and zero spatial shift refute the proposed limit in MO 511513.

**Sequence lemma.** Suppose \(0<b_n\le \rho^n\) for every \(n\), with \(0<\rho<1\). Given any \(M>0\) and \(N\), some \(n\ge N\) satisfies \(b_{n-s_n}/b_n>M\). Otherwise choose \(r\in(\rho,1)\) and a threshold \(K\) after which the putative ratio bound holds, \(1\le s_n\le n\), and \(r^{-s_n}\ge M\). Choose \(c>0\) making \(b_m\ge c r^m\) for all \(m<K\). Strong induction gives \(b_n\ge M^{-1}b_{n-s_n}\ge c r^n\) for every remaining \(n\). The upper bound would force \(c\le(\rho/r)^n\) for all \(n\), which is impossible.

**Construction.** Give 0 and 1 unnormalized masses 1, and put mass \(2^{-j}/a_j\) at \(-a_j\) for \(j=1,2,\dots\). Set \(a_1=1\). With the first \(j\) negative atoms in place, let \(W_j=2+\sum_{\ell=1}^j2^{-\ell}/a_\ell\). The mean of their normalized law is \(2^{-j}/W_j>0\). Its finite exponential moment \(\phi_j(t)=E_j e^{-tX}\) has value 1 and negative derivative at zero. Fix \(t>0\) such that \(0<\phi_j(t)=\rho_j<1\). The probability \(b_n^{(j)}\) of return to zero for this law is positive because the path of zero steps has positive mass. Independence gives \(b_n^{(j)}\le E_j e^{-tS_n}=\rho_j^n\). Choose \(n_j>\max(j,a_j,n_{j-1})\) with \(b_{n_j-s_{n_j}}^{(j)}/b_{n_j}^{(j)}>j\) using the lemma. Set \(a_{j+1}=n_j+1\). We may additionally require \(a_{j+1}\ge 2^{j+1}\).

Normalize the full law by \(W=2+\sum_{j\ge1}2^{-j}/a_j\), where \(2<W\le3\). The mean is \((1-\sum_{j\ge1}2^{-j})/W=0\), and the first absolute moment is \(2/W\). The atoms 0 and 1 give span one. For any \(m\le n_j\), a path using an atom \(-a_{\ell}\) with \(\ell>j\) has endpoint at most \(m-1-a_{j+1}<0\) since all increments are at most one. Thus exactly the first \(j\) atoms, plus 0 and 1, contribute to the return event, giving
\[
 \Pr(S_m=0)=(W_j/W)^m b_m^{(j)} .
\]
At \(n_j\), the ratio is consequently \((W/W_j)^{s_{n_j}} b_{n_j-s_{n_j}}^{(j)}/b_{n_j}^{(j)}>j\). The constructed increments can have infinite variance: the extra size condition makes \(\sum 2^{-j}a_j=\infty\). The positive atom at zero ensures all denominators are strictly positive.

**Source check.** The original discussion specifies span one and remarks on the positive finite-variance or stable-law cases. The only GitHub match in titles and bodies was [statement PR 124389](https://github.com/lefttosolve2/open-math-agents/pull/124389). The [research board](https://lefttosolve.com/api/desk/board?problem=mo-511513) showed only prior note 525533 on expressing the hypotheses. [Is it solved? IIS-L-43167](https://isitsolved.com/longlist/IIS-L-43167) referred to this precise MO question, with zero answers and no verified decision. [MathOverflow original](https://mathoverflow.net/questions/511513) · [Stone's 1966 paper](https://doi.org/10.1090/S0002-9947-1966-0217887-2)
