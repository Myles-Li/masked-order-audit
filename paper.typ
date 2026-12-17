#set document(title: "Optimal Fixed-Order Audits for Adaptive Masked Generation", date: none)
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 23mm),
 header: context if counter(page).get().first()>1 [
   #set text(size: 8pt, fill: rgb("#375965"))
   FIXED-ORDER AUDITS #h(1fr) MASKED GENERATION
   #v(-2pt)#line(length: 100%, stroke: 0.45pt + rgb("#91a6ac"))
 ],
 footer: context [
   #set text(size: 8.5pt,fill: rgb("#375965"))
   RESEARCH NOTE #h(5pt) / #h(5pt) v1.0 #h(1fr) #counter(page).display("1")
 ])
#set text(font:"Libertinus Serif", size: 11.5pt, lang:"en")
#set par(justify: true, leading: .65em, spacing: .91em)
#set heading(numbering: "1.1")
#let ink=rgb("#163e4c")
#let ocean=rgb("#066f73")
#show heading.where(level:1): it => block(above: 13pt,below: 8pt)[#text(size:16pt,fill:ink,weight:"bold")[#counter(heading).display() #h(3pt)#it.body]]
#show heading.where(level:2): it => block(above: 11pt,below:5pt)[#text(size:12pt,fill:ocean,weight:"bold")[#it.body]]
#show link: set text(fill:ocean)
#let claim(name,body)=block(inset:(left:10pt,top:3pt,bottom:3pt),stroke:(left:1.45pt+ocean),above:10pt,below:10pt)[#text(fill:ink,weight:"bold")[#name.] #body]
#let th(body)=text(weight:"bold",fill:ink,body)
#let tab(cols, ..data)=align(center,table(columns:cols,stroke:(x,y)=>(bottom:if y==0 {0.75pt+ink} else {0.35pt+rgb("#b7cdcf")}), inset:(x:7pt,y:5pt), ..data))
#let KL=math.op("KL")
#let TV=math.op("TV")
#let Ber=math.op("kl")
#let E=math.bb("E")
#let P=math.bb("P")
#let calT=math.cal("T")
#let calE=math.cal("E")
#let calA=math.cal("A")
#let calR=math.cal("R")

#text(size:24pt,weight:"bold",fill:ink)[Optimal Fixed-Order Audits for \
Adaptive Masked Generation]
#v(6pt)
#text(size:10pt,weight:"bold",fill:ocean)[Abstract]
A masked generator may choose its next position from the values it has already written. Can an evaluator certify every such policy by testing a short list of fixed orders? For binary generation with the first position fixed, we compare two rules that offer at most two choices at a time. Allowing only the physical neighbor of the first blank gives a sharp forward KL factor of at most three. Allowing the second blank gives $floor(n^2/4)$. For every intermediate distance the factor equals the minimum number of whole-order scores needed for any finite guarantee. We give explicit orders. Their sum is the best possible certificate given those scores alone, even for unequal scores. With probabilities in $[1/4,3/4]$, strict confidence selection can attain the factor with total loss bounded away from zero. At a fixed probability floor of $1/4$, the largest total loss near the sharp factor scales as the sequence length divided by the maximum block length. The number of orders changes when the evaluator can reuse predictions for all positions at each mask.

= What does a fixed-order test buy?
Suppose positions 1, 2 and 4 are filled. The first blank is 3. A decoder allowed to move one physical position to the right cannot choose 5. A decoder allowed to choose the second blank can. In both cases a developer might test several fixed orders before trying a new confidence rule. We ask how much those tests certify about the distribution of the final string.

Fix a positive reference law $P$ on $n$ bits and a shared table of strictly positive predictions. For a strategy $a$, write $L(a)=KL(P parallel Q_a)$ for the excess expected log loss of its output law. We count distinct fixed orders whose exact losses the evaluator requests. The list is chosen before seeing any predictions. One list must work for every allowed policy, including policies chosen after inspection.

#tab((auto,auto,auto,auto),
 [#th[Rule at length 22]],[#th[Sharp factor]],[#th[Score tests]],[#th[All-position runs]],
 [Physical neighbor],[3],[3],[2],
 [Second blank],[121],[121],[21],
 [Second blank, own L2R reference],[120],[120],[20])
#text(size:9.5pt)[The next pages explain why a run with all predictions can replace several score tests. All counts exclude the cost of obtaining the reference.]

The key distinction is which mistakes a single fixed order can encounter together. Closing a gap completes an interval of positions. Intervals crossing the same cut give incompatible closing steps. We show how to steer one decoder to all of them on disjoint sets of strings and how to make the resulting errors equally expensive.

The general separation, replay identity and a uniform local bound are already in #link("https://openreview.net/forum?id=HlLfzdx4Qe")[Order Stability in Masked Generation] [1]. Path covering is classical [2, 3]. Our question concerns the exact audit cost and the simultaneous realizability of worst cases inside a restricted policy class. This is a worst-case statement about conditional tables. It gives no estimate of typical model quality or inference time.

#pagebreak()
= Model and main result
An edge $e=(S,i)$ adds an unfilled position $i$ to a filled set $S subset.eq {1,...,n}$. A row specifies an edge and the visible assignment $y=x_S$. Its Bernoulli parameter $q_e(y)$ depends only on that row. Write $p_e(y)=P(X_i=1 ∣ X_S=y)$. We assume $0<p_e(y),q_e(y)<1$ and use natural logarithms.

A deterministic policy chooses $i$ from $(S,y)$ before drawing the bit from $q_e(y)$. It starts at 1, fills one position at a time and never revises. If the first two blanks are $i<j$, it may take $i$, or take $j$ when $j-i<=h$, for an integer $h>=0$. A lone blank is forced. Rule A has $h=1$, and B allows every such $j$. Confidence means maximizing $max(q,1-q)$ over the legal options. A fixed permutation $pi$ uses the same table, and the benchmark includes all $n!$ permutations, even those starting elsewhere.

For $n>=2$ put $D=min(h+1,n-1)$. Set $s=0$ for an external reference, or $s=1$ under the restriction $P=Q_("L2R")$, the model's own left-to-right law. Define
$ W=sum_(d=1)^D min(d,n-d), quad C=W-s. $
For $n=1$ set $W=1$ and $C=1-s$. An empty maximum of nonnegative losses is defined as zero. A certificate is a bound valid for every table and reference satisfying the stated assumptions.

#claim("Theorem 1")[There is an explicit family $calT$ of $C$ legal orders such that, simultaneously for every allowed policy,
$ L(a) <= sum_(pi in calT) L(pi) <= C max_(pi in calT) L(pi) <= C max_pi L(pi). $
The factor against all permutations is sharp. Fewer than $C$ fixed scores cannot give any finite multiplicative guarantee, even with arbitrary permutations as tests. Both assertions hold with $q$ in $[1/4,3/4]$ and strict confidence selection on every visited choice. When $C=0$, all allowed losses vanish.]

#claim("Theorem 2")[For any minimum family giving a finite multiplicative guarantee, each prescribed vector of nonnegative finite test scores is attainable, and the largest compatible adaptive loss equals their sum. This statement uses strict positivity without a fixed probability floor. It holds for any fixed positive $P$ with unrestricted deterministic policies. For strict confidence policies one reference can be chosen to work for every vector.]

For $n>=2$, A has $W=min(3,n-1)$ and B has $W=floor(n^2/4)$. With $h=0$, only left-to-right is legal. Under the own-reference restriction this needs zero tests. The same applies at $n=1$ under that restriction. For an external reference at $n=1$ the single order is both necessary and sufficient, and every finite loss is attainable by varying a Bernoulli parameter. We take all factors to be nonnegative.

*Example.* For five positions and rule A the three tests are $12345$, $13254$ and $12435$. The last two exchange disjoint neighboring pairs after the seed. Scores $0.001$, $0.002$ and $0.004$ certify $0.007$ nats. Replacing every score by the largest gives $0.012$. A minimum list for B needs six tests at this length.
#pagebreak()
= From output loss to an exact optimization problem
== What replay measures
On a full word $x$, replay the policy using the bits of $x$ as the answers. The event that replay takes edge $e$ is constant on each cylinder $X_S=y$. Indeed, if a run takes that edge, every word in the cylinder gives the same answers up to that decision. Write $v_a(e,y)$ for the resulting indicator. Each word has exactly one path through the decision tree. Its leaf probability under $Q_a$ is the product of the row probabilities along this path. Multiplying the corresponding reference probabilities telescopes to $P(x)$ by ratios of successive cylinder masses.

Let $w_e(y)=P(X_S=y)$ and let $Ber(p,q)$ denote binary forward KL. Taking logs and conditioning on the visible bits gives the standard identity [1, 4]
$ L(a)=sum_(e,y) v_a(e,y) w_e(y) Ber(p_e(y),q_e(y)). $
For a permutation the indicator depends only on $e$. Put $z_e=sum_y w_e(y) Ber(p_e(y),q_e(y))$. These nonnegative costs sum to $L(pi)$ along the path. Call an edge active if it is legal and reachable, excluding the straight left-to-right edges when $s=1$. The latter have zero cost because their probabilities are conditionals of $P$. Write $calE$ for the active set. Every test collection covering $calE$ therefore certifies
$ L(a) <= sum_(e in calE) z_e <= sum_(pi in calT) L(pi). $
For an independent random seed, the identity applies conditionally. Averaging bounds the labelled loss. Marginalizing the seed can lower output KL. No converse for an unlabelled mixture follows.

== One policy can visit every edge
At any two-way choice use the most recently read bit, with zero choosing the first blank. Each possible legal path has positive probability. The bit deciding a choice was drawn after the preceding position was selected, so it can be prescribed independently of all earlier choice requirements. The forced first position supplies the first bit. No history variable is needed. Replay from the beginning using the current assignment, stopping when it is exhausted. On an inconsistent assignment choose the first legal action. This defines a single function of the visible state.

#claim("Proposition 3")[Fix $P$. Given whole-order scores $b_pi$ on any set $T$ of permutations, the largest compatible policy loss (or its supremum) is the value of
$ max sum_(e in calE) z_e quad "subject to" quad z_e >= 0, quad sum_(e in pi) z_e=b_pi quad (pi in T), $
with one variable for every edge of the full permutation graph. In the own-reference case set all straight edge variables to zero. Infeasibility rules out the scores.]

*Proof.* The replay bound gives one direction. For each active edge put all of its prescribed cost on one row visited by the policy above. For each other non-straight edge use any one row, and do the same for remaining edges in the external case. Leave uncharged rows at $p$. Each assignment is possible since $Ber(p,q)$ is continuous for $p<=q<1$, starts at zero and tends to infinity, and every row has positive weight. The same table realizes every score and the objective. A finite optimum of this linear program is attained. $square$
#pagebreak()
= Optimal tests and the obstruction at the middle
Remove the seed and number the remaining positions from 1 through $m=n-1$. Use $n$ as an end marker. At a prefix ending just before $i$, the policy may hold $i$ open while filling $i+1,...,j-1$, then close $i$. This gives a block $[i,j)$ of length $1<=d=j-i<=D$. Every legal order is a concatenation of such blocks, since the only alternative to closing is to extend this same run by one.

== Completing a chain
After $t$ bits in total have been read, including the seed, a nonterminal suffix mask is $[1,t] without {i}$, where $1<=i<=t<=m$ and $t-i<h+1$. Each such mask is reachable. Closing gives a straight prefix of length $t$. Skipping fills $t+1$ if that position exists and $t+1-i<=h$.

Suppose this mask is contained in another such mask with parameters $(j,u)$. Cardinalities give $t<=u$. If $i=j$, extend by skips. Otherwise $j>t$ because the target omits $j$. Close, move straight to $j$, then skip up to $u$. A full target is immediate. Thus whenever the head of one legal step is contained in the tail of the next, they can be joined legally. Concatenation completes every chain, including the forced start and final suffix.

== An explicit cover
For each $d=1+s,...,D$ take one order per residue $r=0,...,min(d,n-d)-1$. Place every length-$d$ block with start $i$ satisfying $(i-1) mod d = r$ and $i+d<=n$. These blocks are disjoint. Fill all uncovered sites by singletons and prepend the seed.

Every required close appears by choosing its length and residue. A skip from $(i,t)$ occurs in the block ending at $j=t+2$, which exists by the skip condition. The straight order tests the seed when required. This proves the upper bound and gives an output procedure taking $O(n C)$ time for a nonempty list.

== A certificate against every permutation
Put $k=floor(n/2)$. Consider the closing edges of blocks with $i<=k<j$. For each length $d$ their starts run from $max(1,k+1-d)$ through $min(k,n-d)$, giving $min(d,n-d)$ choices. There are $W$ closures in total. For unrestricted distance the count is also $k(n-k)$. In the anchored case remove the single crossing singleton.

Every such closure leaves all of $[1,k]$ filled. Every one starts with a hole there. No permutation, even an illegal one, can contain two of these edges. If any active edge is missed, Proposition 3 with just that cost positive gives zero on all tests and positive policy loss. Thus at least $C$ scores are necessary, and every successful family of that size hits each required crossing closure exactly once.

Assign each desired score to its corresponding crossing closure and zero everywhere else. Proposition 3 attains the sum. Equal nonzero scores attain the factor against all permutations. For example, at length five with unrestricted distance the possible suffix intervals across $k=2$ have starts 1 or 2 and endpoints 3, 4 or 5. The six incompatible closures explain why the difference from rule A already matters at this size. This proves Theorem 2 and the unrestricted part of Theorem 1. The next section adds strict confidence and probability bounds.
#pagebreak()
= A single confidence rule and a bounded table
== Making the intended position strictly preferred
Take any deterministic routing rule from visible assignments. Define $P$ by generating in this order, using the probability
$ p_t = 1/2 + (n+1-t)/(1000 n^2) $
of a one at the $t$-th draw, for $t=1,...,n$. The bits are independent in chronological coordinates. They need not be independent in position coordinates. This defines one full-support law before the model table is chosen.

At a reached row, conditioning on the visible assignment fixes the entire replay history up to that point. The desired next bit has parameter $p_t$. Any other blank has parameter equal to a weighted average of later $p_u$. Indeed, partition the continuations by the time and history just before reading that blank. Its value is still undrawn in each part. Thus the intended action wins by at least $1/(1000 n^2)$ in confidence. Setting $q=p$ except for increases on rows where the intended action is taken preserves each strict decision by induction. Off-path competitors at a reached assignment keep their reference values. This also proves the strict-confidence assertion of Theorem 2 using the crossing rows of Section 4.

*Bounds on all rows.* Relative to the uniform law, every word has density between $(1-2/(1000n))^n >= 0.998$ and $exp(0.002)<1.003$. Comparing the two half-cylinders of any assignment shows that all reference conditionals lie in $[1/4,3/4]$, including those queried by illegal permutations.

== Equalizing expected costs
For a required crossing close $e$, let $rho_e$ be the reference probability of taking it. On precisely its visited rows, increase the next probability so that the conditional KL is $a/rho_e$. All those rows have the same chronological index. For any
$ 0 < a <= 0.14 min_e rho_e $
this is possible with $q<=3/4$. Indeed $Ber(p,3/4)>=0.14$ on $[0.5,0.501]$. One elementary check uses $Ber(1/2,3/4)=log(4/3)/2$, with derivative in $p$ at least $-log 3$ there. Continuity gives the desired value. Each charged edge now costs $a$ to any fixed order containing it and contributes the same $a$ to adaptive replay. Only one crossing closure occurs per path. With $s=1$ we have left every straight conditional unchanged, so $Q_("L2R")=P$ exactly.

Last-bit routing gives $rho_e>0$. This proves the sharpness assertion of Theorem 1 for $C>0$. For the minimum-test assertion apply the same construction to a single omitted active edge, even a skip or the seed. For the seed no comparison is necessary. The table with no modifications gives identical zero test scores.

This argument alone could charge exponentially rare events. It gives no useful lower bound on the size of the total loss at long lengths. We next redistribute the paths before they reach the cut.
#pagebreak()
= Attaining the factor with substantial total loss
#claim("Theorem 4")[Suppose $k=floor(n/2)>=8$ and $C>0$. Put $F=floor(2^(k-1)/W)$. The bounded strict-confidence construction can attain the exact factor with
$ L(a)=0.14 dot 0.998 dot C F / 2^(k-1). $
In particular the loss is at least $0.0349$ nats. For B at length 22 with external reference it exceeds $0.132$ nats.]

*Proof.* First route under fair chronological bits. For a hole $i<=k$ there are $b_i=max(0,min(n,i+D)-k)$ crossing endpoints, including the singleton where applicable. These counts are nondecreasing and sum to $W$. At depth $t$ we have read $t$ bits including the seed. Group the $2^t$ binary histories by their current first hole. For $1<=i<=t<=k$ reserve
$ m_i(t)=ceil(b_i F / 2^(k-t)) $
pairs of histories for group $i$. We need at least $2m_i(t)$ histories in this group.

== The reservations fit
At depth $k$, $sum_i m_i(k)=W F <=2^(k-1)$. For $t<k$ we prove $sum_(i<=t) m_i(t)<=2^(t-1)$. At $t=1,2,3$, each reservation is at most one because $b_i/W<=1/(k-i+1)$ and $2^(t-1)<=k-t+1$. For $4<=t<k$ the sum is at most
$ t + 2^(t-1) t/k, $
by monotonicity of the $b_i$. This suffices since $t k/(k-t)<=2^(t-1)$. For $t=4,5,6,7$ check $k=8$, the worst case. For $t>=8$ use $k>=t+1$ and $t(t+1)<=2^(t-1)$ by induction.

== Implementing the split
Initially both histories have hole 1. From group $i$ at time $t<k$, keep exactly $m_i(t+1)$ histories by skipping and close all others. This is possible since $m_i(t+1)<=2m_i(t)$ and a positive reservation implies $i+D>=k+1$, enough reach to skip. Each selected history gets two children. The closures create group $t+1$ with at least $2m_(t+1)(t+1)$ children by the reservation bound. Use any fixed ordering within groups.

At depth $k$, allocate at least $2F$ histories to each of the $b_i$ endpoints in its group. Groups with $b_i=0$ are empty since only group $k$ can have surplus and $b_k>=1$. Route to the assigned endpoint by further skips, close and finish straight. The endpoint is recovered by replay, without hidden state. Each edge has fair mass at least $F/2^(k-1)$. Section 5 transfers at least $0.998$ of that mass to $P$. Ignore the singleton charge if anchored. Finally $2^(k-1)>=k(k+1)>=W$, so $F>=2^(k-1)/(2W)$, and $C/W>=1/2$. $square$

*Numerical scale.* At length 22 for B, $W=121$, $k=11$ and $F=8$. Each of the 121 targets receives at least 16 of 2,048 fair histories. Each fixed order costs at most $0.14 dot 0.998 / 128$ nats. The construction distributes risk across contexts. It does not require one exceptional word of length 22.
#pagebreak()
= What else can the evaluator observe?
== From scalar losses to reusable predictions
Suppose a run on a fixed order returns every blank's prediction at every pre-draw mask, evaluated on the reference word. At population level this means access to the rows on all assignments of those masks. At sample level the runs share the same reference words. Count a mask once for each distinct set of filled positions. There is no evaluation after the final bit.

#claim("Proposition 5")[For $n>=2$ and $C>0$, the minimum numbers of fixed runs and distinct queried masks required to see all active rows are respectively
$ R=min(D,m-s), quad M=1+sum_(d=1)^D (n-d)-2s. $
These are separate optima. Every family certifying a finite multiplicative bound needs all active masks, and the displayed run count suffices to reconstruct every score in Theorem 1, given the reference. For $n=1$ both costs are $C$. For $C=0$ no queries are needed.]

*Proof.* The empty mask plus one pre-closure mask per block gives the count for $s=0$. A straight pre-closure mask still needs a query for the skip except at the very last position when $D>=2$. Thus the anchor removes just the seed mask and that last straight mask. At a missing mask we can change a single active edge as in Section 5. All observations elsewhere are unchanged, with the same reference.

For each initial offset $r=0,...,R-1$, start with $r$ straight suffix positions, then repeatedly take the longest possible block, truncating at the end. Every relevant start $i$ occurs and sees all its masks on the way to its deepest one. Grouping starts by $(i-1) mod D$ proves sufficiency. If $R=D-1$ the omitted residue represents only an irrelevant final singleton.

For necessity take the last $R$ relevant starts among $1,...,m-s$. At each use its deepest mask, with $t=min(m,i+D-1)$. For starts $i<j$ in that group, $j-i<=D-1$, so the earlier mask contains $j$ and omits $i$, and the later one does the reverse. These masks are incomparable even for unrestricted orders. $square$

Runs can incidentally query inactive masks. Skipping such evaluations and caching repeated masks achieves $M$. For rule B at length 22, the external counts are 121 scalar tests, 21 all-position runs, and 232 distinct masks. The corresponding uncached calls per reference word are 2,662 and 462. Directly replaying one policy takes just 22 calls. Eleven uncached policy replays exceed the complete mask count, though the replay paths themselves can share masks.

== An exact alternative for a small known table
Given the full reference and table, backward induction on visible assignments computes the maximum loss. At a state take the maximum over eligible positions of the row KL plus the expected continuation under its reference conditional. The terminal value is zero. The replay identity proves this recursion, which can require exponentially many assignments. The audit avoids enumerating assignments when fixed population scores are already available.
#pagebreak()
= How large can the loss be near the sharp ratio?
The factor alone leaves open whether a large ratio can accompany a large absolute loss. A second choice of test paths bounds how much can accumulate. Put $B=log(1/epsilon)$ if each bit has model probability at least $epsilon$, and let $M_0$ be the largest loss over all permutations. The same theorem holds for the largest loss on the explicit minimum list.

#claim("Theorem 6")[Assume $n>=2$ and $C>0$. If $L(a)>= C M_0/2$, then
$ L(a) <= 32 B n / D. $
For every $n>=16$ and either reference convention with $C>0$, there is a shared table in $[1/4,3/4]$ and a strict confidence policy with
$ L(a) = C M_0 >= 0.001 n / D. $
Consequently the largest attainable total loss at the exact factor, and even within a factor two of it, has order $n/D$ for this fixed probability floor.]

== Upper bound by paying for long blocks separately
For any integer $1<=r<=D$, include the Section 4 orders for lengths below $r$ to cover short closes. There are at most $r(r-1)/2$. Every skip at start $i$ appears in its longest possible block. All full length-$D$ blocks are covered by at most $D$ list entries. There is at most one truncated longest block per smaller length at the right boundary. Use its existing list entry when the length is at least two. This costs at most $D-1$ more entries. Include the straight test for the seed if needed.

On any actual path there are at most $n/r$ closes of length at least $r$ because the corresponding blocks are disjoint. Each costs at most $B$ pointwise. Using the replay bound for all other steps gives
$ L(a) <= (2D + r(r-1)/2) M_0 + n B/r. $
If $D<32$, use $L(a)<=n B$. Otherwise take $r=ceil(D/5)<=D/4$. The coefficient of $M_0$ is at most $3D^2/32$. Since $n>=D+1$, we have $C>=floor((D+1)^2/4)-1>=D^2/4$. The first term is at most $3L(a)/4$, giving the assertion.

== Lower bound by repetition
Let $ell=max(16,2D)$. When $n>=ell$, divide the word into $floor(n/ell)$ consecutive segments of length $ell$ with any leftover handled straight at the end. Otherwise take the whole word as one segment. A whole-word segment has the original $W$ trivially. In the other case both lengths are at least $2D$, so every summand in both counts is $d$. Use the routing of Section 6 inside each segment, including a local first draw. Use Section 5's decreasing bias with the *global* clock, so even competitors across a boundary lose strictly.

Charge only the specified closures at masks with all prior segments complete and all later segments empty. The global density bound applies to every local routing event. An arbitrary permutation hits at most one charged edge per segment. Concatenating local paths attains their summed fixed cost. Adaptive loss adds by replay and is at least $0.0349$ per segment. There are at least $n/(32 D)$ segments. Straight edges are untouched when anchored. $square$
#pagebreak()
= Extensions and limits
== Other rules with two choices
Consider any collection of legal actions depending only on the filled set, with a forced first position and one or two options thereafter until completion. For any designated fixed benchmark family covering the active edges, the optimal factor equals the fractional cost of covering these edges by benchmark paths. Indeed, in Proposition 3 replace the score equalities by upper limits of one and set all irrelevant costs to zero. Finite linear programming duality gives the fractional cover. Homogeneity converts this optimum to the sharp ratio. Scaling a realizing table's *row losses* down preserves the ratio, so Section 5 gives bounded strict-confidence examples too.

For all permutations as benchmarks, order the active edges by head-to-tail containment. For legal paths as benchmarks, use legal reachability from head to tail instead. Each chain can be completed to a benchmark path, since all retained edges are reachable and paths can finish. Dilworth's theorem [2] covers the edges by as many chains as the maximum antichain size. Every path meets an antichain at most once, so this is also the fractional optimum. Comparing the two reachability relations is essential. Section 4 proves equality here without invoking duality. The forced start matters in the routing argument. Without any observation the first choice is deterministic.

== Fixed probability bounds
For fixed $P$ and an interval $[epsilon,1-epsilon]$ for $q$, with $0<epsilon<1/2$, there is a finite optimization even when the scores are large. On each row the attainable weighted KL values form a closed interval by continuity. For straight rows in the own-reference setting require the exact reference prediction, checking feasibility first. For a fixed deterministic policy add the intervals separately on visited and missed rows of each edge to get $[a_e,b_e]$ and $[c_e,d_e]$, respectively. At given total $z_e$ the largest attainable visited contribution is
$ min(b_e,z_e-c_e), quad a_e+c_e<=z_e<=b_e+d_e. $
Indeed the residual is in the missed interval and every interval sum is attainable. Add the score constraints of Proposition 3, maximize the sum of these minima by linear programming with one auxiliary variable per edge, then maximize over the finite policy class. This can be expensive. The formula assumes free policy choice. It does not impose a confidence comparison on the optimized rows.

== Total variation
In the cut construction each word hits at most one changed row, with unchanged prefix and continuation kernels. Partitioning by that row gives output TV exactly $sum_e rho_e delta_e$, where $delta_e$ is the absolute increase at a visited closing row. A fixed order containing that closure has TV $rho_e delta_e$. Since binary KL is at most $delta_e^2/(q(1-q))$ by $log u<=u-1$, and $delta_e<=1/4$, adaptive TV is at least $3L(a)/4$ here. Choosing $delta_e$ inversely proportional to $rho_e$ instead gives a TV ratio $C$. We make no claim that $C$ upper-bounds general TV ratios. The proof of the KL upper bound uses nonnegative additive costs.
#pagebreak()
= Finite samples and a stronger comparison
Take $N$ independent words from $P$. Within each word, predictions at a mask are reused across choices. For now suppose the true reference conditionals are available and $q$ gives each bit probability at least $epsilon$. On a sampled word let $c_e$ be the conditional KL at the corresponding row. Then $0<=c_e<=B=log(1/epsilon)$. A fixed path sum is unbiased for its loss. The reference distribution and the table are fixed before sampling.

== A maximum computed after seeing the word
#claim("Proposition 7")[Write $U(x)$ for the largest sum of $c_e(x)$ along any legal path. With probability at least $1-alpha$, all policy losses are at most
$ overline(U) + n B sqrt(log(1/alpha)/(2N)), $
where the bar denotes the sample mean. One backward pass over the mask graph computes $U$ using the cached predictions.]

*Proof.* Each policy path is included on each word. Its expected cost is the output loss, so every loss is at most $E_P U$. The same random variable works for all policies. Apply the one-sided Hoeffding inequality [5] to $0<=U<=n B$. At each mask maximize the immediate cost plus the value at the successor, using zero at the full mask. This computes the path maximum since the word fixes every local cost. The resulting bound is no larger at population level than summing costs over all active edges. $square$

Unlike the recursion in Section 7, this maximum can use future bits. For three independent fair bits and $h=1$, bias the last draw to $3/4$ exactly when the first suffix bit drawn was one. Keep all other rows fair. Put $b=Ber(1/2,3/4)$. Each causal choice has expected loss $b/2$. The maximum after seeing the word has mean $3b/4$ because either suffix bit might be one. The sum over edges has mean $b$.

== Other ways to use the same sample
For $C>0$, a union bound gives a certificate of $C$ times the largest sample test mean plus $C n B sqrt(log(C/alpha)/(2N))$. Directly averaging the sum of test costs gives the sum of sample means plus $C n B sqrt(log(1/alpha)/(2N))$. The latter needs no independence across tests. Comparing several certificates after seeing their values requires a joint guarantee, for instance a split of $alpha$. A fixed shortlist of $J$ policies can use direct replay with a $log(J/alpha)$ term and range $n B$. It covers only the shortlist.

If only $P(x)$ is accessible, use the maximum of $log P(x)-log Q_pi(x)$ on legal paths. Its expectation still dominates by pointwise comparison, and the maximization adds the common $log P(x)$ after maximizing negative log probabilities. With $P(x)>=p_min$ a valid span is $n B-log p_min$. A sample from $P$ alone does not give $log P(x)$ or the conditionals. Using zero as an upper bound on $log P(x)$ can be very loose. Estimating the reference and its uncertainty is outside these call counts.

== Seeing the individual triggers
For Section 6 each charged event has mass at least $u=0.998 F/2^(k-1)$. A shared sample of $N$ words misses at least one of them with probability at most $C exp(-u N)$ by a union bound. For B at length 22, 1,000 words suffice for this bound to fall below 5%. One hit does not estimate the event probability accurately. In contrast, last-bit routing can require repeated skips from the first hole. Under fair bits, reaching it at the final mask in B requires $n-2$ consecutive skip decisions and has probability $2^(-(n-2))$.
#pagebreak()
= Independent checks and interpretation
== Small output laws
The accompanying *verify.py* constructs the reference by integer word weights and obtains conditionals by summing over consistent words. It builds one shared table by bisection. A second traversal chooses positions by confidence, computes every leaf probability and checks normalization. It also enumerates all 720 permutations on six positions, including those that violate the rule. The table reports forward KL in nats and maxima over fixed orders computed separately for KL and TV. All adaptive losses agree with backward induction to within $10^(-12)$.

#tab((auto,auto,auto,auto,auto,auto,auto),
 [#th[$h$]],[#th[Ref.]],[#th[Factor]],[#th[Adaptive KL]],[#th[Max KL]],[#th[Adaptive TV]],[#th[Max TV]],
 [1],[External],[3],[0.104994],[0.034998],[0.216501],[0.077378],
 [1],[Own],[2],[0.069996],[0.034998],[0.139143],[0.077378],
 [2],[External],[6],[0.104971],[0.017495],[0.213870],[0.045188],
 [2],[Own],[5],[0.087476],[0.017495],[0.168710],[0.045188],
 [5],[External],[9],[0.078750],[0.008750],[0.184639],[0.032492],
 [5],[Own],[8],[0.070000],[0.008750],[0.152147],[0.022594])

The six-bit construction uses last-bit routing. Rounding the confidence scores of the external $h=5$ case to IEEE binary16 produces 22 ties among 30 reached two-choice assignments. Increasing the bias scale from $1/1000$ to $1/50$ and using $0.13$ in place of $0.14$ leaves zero ties among the 30 comparisons in this check and still gives factor nine in the unrounded law. This checks position ranking only. It gives no guarantee for generation using rounded probabilities. In a further anchored run with eight unequal test scores, both their sum and the adaptive loss rounded to 0.03937499.

== Replayed costs
For that external $h=5$ example at the original scale, 4,096 shared independent reference draws with pseudorandom seed 17 gave the following results. We count unbatched all-position table calls, with no reuse between words.

#tab((auto,auto,auto,auto),
 [#th[Method]],[#th[Calls per word]],[#th[Calls]],[#th[Estimate]],
 [Nine tests, sum],[54],[221,184],[0.079326],
 [Cached path maximum],[16],[65,536],[0.079326],
 [Four direct policies],[24],[98,304],[0.079326 for confidence])

The other replay means were 0.008592 for leftmost, 0.009219 for second when possible and 0.004386 for choosing by parity. The confidence path wins pointwise in this construction because every charged row requires its visible routing event. Each order in the minimum suite sees one closure. The equal estimates are therefore expected.

Using $epsilon=1/4$ and 95% one-sided coverage separately, the maximum-test, sum-test and path limits were 1.96776, 1.51087 and 0.23839. Knowing in addition that at most one row contributes per word reduces the path limit to 0.10584. These loose limits illustrate the gap between exact population scores and sampling. The implementation simulates a table, with no accelerator timing or trained-model evaluation.
#pagebreak()
= Relation to earlier work
The closest comparison is the revised OpenReview manuscript [1]. Its Theorem 5 already separates all fixed orders from an adaptive policy exponentially in TV with a bounded binary table. Appendix F.4 quantifies the cost of an independent mask experiment. Equations (15) and (61) give the forward KL replay calculation. Theorem 6 and (71) give a local upper bound and discuss incompatibility between steps. With an L2R anchor, the width in (21) is $max(S union {i})-|S|$. Subject to a forced first step, width at most two at every step is precisely rule B. Indeed, after $t$ draws all filled positions lie among the first $t+1$. The first $t+2$ positions then contain just two blanks when available. Proposition 9 concerns the cost of inferring the reference conditional. Its width differs from the edge antichain size here. Appendix O.4 examines short conditional infills.

Other work identifies the deterministic output likelihood [4], proves exactness with true conditionals [6], studies blockwise policy dependence and TV diameters [7], and relates fixed paths to curl [8, 9]. The common-flow analysis in [10, equations (46)–(48)] already writes the excess log loss of a fixed order as an edge sum. Equality of averaged path costs does not identify the terminal law of a mixture. Related trajectory KL bounds [11] use the generated law in the expectation. Parallel schedules with exact marginals [12, 13] optimize different objectives.

The counting argument uses familiar chain covers and minimum flows [2, 3]. The additional issue is whether an edge-cost extremum comes from a shared table and a causal decoder. The row allocation, confidence construction and balanced routing handle that issue. Neither general practical interest in adaptive order [14, 15] nor a sliding window [16] establishes that a deployed sampler obeys these rules. Remasking, multiple draws per step and hidden state can invalidate the model.

== Scope of verification
The companion file *Audit.lean* checks reachability, construction of legal block programs, the cut obstruction, finite KL identities, and bounds and realizations under explicit structural hypotheses. It also checks the binary row capacity, parts of the routing argument and the numerical inequalities of Theorem 6. It does not formalize the full translation from the decoder to those hypotheses, or the entire confidence construction and sampling analysis. The companion *README.md* gives the precise scope. The finite experiments are checks on constructed tables. No pretrained model was evaluated here.

== Disclosure
OpenAI Codex assisted in developing the mathematics, writing the manuscript and implementing the checks. The investigation builds on a problem formulation and preliminary examples from the same project. The results have undergone internal checks only. References to submission manuscripts describe the versions consulted and imply no acceptance or endorsement.

#text(size:9.5pt)[Version 1.0. Original text and tables are licensed under #link("https://creativecommons.org/licenses/by/4.0/")[Creative Commons Attribution 4.0 International]. External sources retain their terms.]
#pagebreak()
#heading(numbering:none,outlined:false,level:2)[References]
#v(4pt)
#set text(size:11pt)
#set par(leading:.63em,spacing:.86em,justify:false)
#let ref(i,url,title,more)=block(inset:(left:22pt),above:10.4pt,below:10.4pt)[#place(left,dx:-22pt)[#text(fill:ink)[#i.]]#link(url)[#title] #more]

#ref(1,"https://openreview.net/forum?id=HlLfzdx4Qe",[Order Stability in Masked Generation: Swap Depth and Selective Repair.],[OpenReview, ICLR 2027 submission 58167, 34-page revision. Especially Theorems 5–6, Proposition 9 and Appendices F, G and O.])

#ref(2,"https://mathweb.ucsd.edu/~asuk/dilworth.pdf",[R. P. Dilworth. A decomposition theorem for partially ordered sets.],[Annals of Mathematics 51, 1950, 161–166.])

#ref(3,"https://proceedings.neurips.cc/paper_files/paper/2022/hash/39c60dda48ebf0a2e5dda52ce08eb5c8-Abstract-Conference.html",[A. Tirinzoni, A. Al Marjani and E. Kaufmann. Near Instance-Optimal PAC Reinforcement Learning for Deterministic MDPs.],[NeurIPS 2022. Minimum flows, policy covers and valid cuts.])

#ref(4,"https://arxiv.org/abs/2603.01367",[G. Turok, Y. Schiff, C. De Sa and V. Kuleshov. DUEL: Exact Likelihood Reshapes Masked Diffusion Scaling Laws and Beyond.],[arXiv 2603.01367, Theorem 1.])

#ref(5,"https://doi.org/10.1080/01621459.1963.10500830",[W. Hoeffding. Probability inequalities for sums of bounded random variables.],[Journal of the American Statistical Association 58, 1963, 13–30.])

#ref(6,"https://openreview.net/forum?id=jOTv7YPVji",[When Does State-Dependent Denoising Preserve Its Target?],[OpenReview, ICLR 2027 submission 33534, Theorem 3.2.])

#ref(7,"https://openreview.net/forum?id=bSBPmfUHt1",[Reveal Policies in Diffusion Language Models.],[OpenReview, ICLR 2027 submission 34713, Theorem 3 and Proposition 2.])

#ref(8,"https://openreview.net/forum?id=dPmN9nom2I",[Order-Asymmetry in Diffusion Language Models: Discrete Curl and Conditional Compatibility.],[ACL ARR 5761. See also #link("https://openreview.net/forum?id=p69v2KebSV")[ICLR 2027 submission 39471], Theorems 2 and 4.])

#ref(9,"https://arxiv.org/abs/2605.09303",[J. Kim. Path-Dependent Denoising: A Non-Conservative Field Perspective on Order Collapse in Diffusion Language Models.],[arXiv 2605.09303.])

#ref(10,"https://openreview.net/forum?id=BHF1Vm8jjy",[Beyond Local Prediction Frequencies: Hidden Path Coupling in Masked Diffusion.],[OpenReview, ICLR 2027 submission 31477, Theorems 2, 4, 9, 25 and Proposition 12.])

#ref(11,"https://doi.org/10.5281/zenodo.21830030",[M. Noguer Alonso. Density Modeling of Sequences: A Path-First Theory of Autoregression, Masked Diffusion, Adaptive Insertion, and the Price of Order.],[2026, Theorem 4.7.])

#ref(12,"https://openreview.net/forum?id=ZYhdJh98Eo",[Near-Linear Adaptivity Gaps in Parallel Masked Generation.],[OpenReview, ICLR 2027 submission 31465, Theorems 4.1 and 4.4–4.5.])

#ref(13,"https://openreview.net/forum?id=0mS7hxLdqQ",[Parallel Unmasking under Unknown Dependence: Exact Minimax Batching.],[OpenReview, ICLR 2027 submission 31490, Theorems 4.2 and E.4–E.5. See also #link("https://openreview.net/forum?id=0nl7tNIEOi")[Generation Order and Parallel Decoding in Masked Diffusion Models], submission 44602.])

#ref(14,"https://proceedings.mlr.press/v267/kim25ah.html",[J. Kim, K. Shah, V. Kontonis, S. M. Kakade and S. Chen. Train for the Worst, Plan for the Best: Understanding Token Ordering in Masked Diffusions.],[ICML 2025.])

#ref(15,"https://arxiv.org/abs/2606.00295v3",[J. H. Mohamud, M. Hasan, M. Ravanelli and Y. Bengio. Adaptive Order Policies for Masked Diffusion.],[arXiv 2606.00295v3.])

#ref(16,"https://arxiv.org/abs/2601.02076v2",[Y. Shu, Y. Tian, C. Xu, Y. Wang and H. Chen. Deferred Commitment Decoding for Diffusion Language Models.],[arXiv 2601.02076v2.])