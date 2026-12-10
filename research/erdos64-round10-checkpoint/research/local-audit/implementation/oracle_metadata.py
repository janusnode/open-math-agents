"""Untrusted positive next-hop metadata for a connected finite labelled graph.

Consumers must kernel-check zero, bound, adjacency, and exact distance-drop
facts before applying PackedTraceSoundness. This module supplies no Lean proof.
"""
from collections import deque

def build_metadata(n, edges):
    assert 0<n<=64
    neighbors=[set() for _ in range(n)]
    for u,v in edges:
        assert 0<=u<n and 0<=v<n and u!=v
        neighbors[u].add(v);neighbors[v].add(u)
    distances=[];hops=[]
    for source in range(n):
        distance=[None]*n;hop=[None]*n;distance[source]=0;hop[source]=source
        queue=deque([source])
        while queue:
            u=queue.popleft()
            for v in sorted(neighbors[u]):
                if distance[v] is None:
                    distance[v]=distance[u]+1
                    hop[v]=v if u==source else hop[u]
                    queue.append(v)
        assert all(x is not None for x in distance),'Canonical source graph must be connected'
        distances.append(distance);hops.append(hop)
    for u in range(n):
        for v in range(n):
            assert (distances[u][v]==0)==(u==v)
            assert distances[u][v]<=n
            if u!=v:
                assert hops[u][v] in neighbors[u]
                assert distances[hops[u][v]][v]+1==distances[u][v]
    return dict(n=n, nextHopPackedDecimal=[str(sum(x*64**v for v,x in enumerate(row))) for row in hops],distanceLiteral=distances,nextHopDiagnostic=hops,encoding='cell(u,v)=(Nat(code[u])/64^v)%64; target index little-endian',status='Python metadata only; Lean local potential certificates are required')
