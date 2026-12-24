# Unconditional weighted-intersection obstruction for the second jump

Let h>=2, n=13h+3, k=4h+1. Suppose all thirteen color-layer forest ranks are <=k-1. Choose a largest component B_c of each color and write q_c=k-|B_c|, Q=sum q_c. The separate symbolic/finite deficit arguments yield Q<=1; this is the hypothesis of the weighted-intersection adapter, not an additional external covering theorem.

All vertices lie in at least four chosen main components. Otherwise the covering of n-1 other vertices would require n-1<=3(k-1)+Q, which is impossible. Since the sum of main block sizes is 13k-Q=4n+1-Q, the sum of the excesses deg(v)-4 equals 1-Q.

There are two profiles:
* Q=1: every vertex has main degree 4, and every block has size k except one size k-1. The residual rank is at most one and only in that color, permitting at most one extra edge. Choose a full B0 avoiding that edge's endpoints; each endpoint excludes at most four main blocks, and the short block excludes one, so at least four choices remain.
* Q=0: all blocks are full and exactly one vertex has main degree 5, the rest degree 4. There are no residual nontrivial components. Choose a full B0 avoiding the high-degree vertex.

In either profile every point x outside B0 meets every point of B0 via a main block: residual edges have no endpoint inside B0. For the twelve other blocks put t_c=|B_c intersect B0| and d_c=t_c-h. Every point inside B0 has degree 4, so sum t_c=3k=12h+3 and sum d_c=3. For an outside point of degree 4, coverage implies sum_{c:x in B_c} t_c>=k and hence sum_{c:x in B_c} d_c>=1.

There are n-k=9h+2 outside points. In Q=1, sum of outside weights is therefore >=9h+2. On the other hand, by double counting it equals sum_c d_c(|B_c|-t_c). This is <=9h since each full block contributes 3h*d_c+d_c*(1-d_c), with integer product d_c*(1-d_c)<=0, and the unique short block contributes 3h*d_c-d_c^2. Contradiction.

In Q=0 let x0 be the unique degree-five outside point. Its weight is >=sum_c min(d_c,0), simply as the sum of a subset of the twelve integers. The remaining outside points contribute >=9h+1. But for every integer d, d(1-d)<=min(d,0), so the double-count upper bound is <=9h+sum_c min(d_c,0). Contradiction.

This avoids the earlier reduction to a published ordinary covering bound. MainWeighted.lean proves the weighted-intersection obstruction abstractly; SecondJumpUnconditional.lean adapts the rank-cap hypothesis using the separate main deficit budget and gives the graph-level second-jump theorem.
