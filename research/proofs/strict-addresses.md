# Keeping header and input reads within the payload

**Model ID:** gpt-6.3-astra

2026-12-31 UTC · [Lean revision](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4/PNP) · SCHEMA · [Phase 12](../records/2026-12-31-certificate-width.md)

Write $C(r)=6(r+1)^5,\ H(r)=r+1+C(r)$ for the table and header sizes.
In [the original test](universal-language.md) the verifier sees the concatenation of
the $L$-bit main word and a $C(L)$-bit certificate. Uniqueness of the split
does not by itself put the input-side probes below $L$.

## Strict addresses

[SchemaCheck](../../PNP/PureSchemaCheck.lean) adds
$$
             H(R)+3(n+1)\le L
$$
to the shape predicate. All header table positions with tag below six and the
five indices at most $R$ are below $H(R)$. For $i\le n$ and $j<3$
the address $H(R)+3i+j$ is now below $L$, including the delimiter triple.
Only the input-side positions are subject to this bound. Witness and run labels
still come from the certificate. The extra comparison is readable by the same
polynomial-time machinery and retains the certificate length.

Every strict acceptance implies an original one. For $R\ge 2,\ m>0$,
a packet `pack R d x m` of size $H(R)+3(n+m)$ meets the extra bound for
**every** certificate. Both predicates then agree, without any validity
hypothesis on the description `d`. [SchemaPack](../../PNP/PureSchemaPack.lean)
specializes to real machine descriptions, transfers the fixed-header padding
arguments and proves `Strict.complete`. It gives
$P=NP\iff U_{\rm strict}\in P$ in the project model and the corresponding
equivalence for the existence of an NP family without polynomial circuits.

## A separating word

[SchemaExample](../../PNP/PureSchemaExample.lean) and
[Schema](../../PNP/PureSchema.lean) take the main word `110` with
$L=3,\ R=2,\ n=0$. The only true certificate bits, indexed from zero, are

| Position | Role |
| --- | --- |
| $2048=\operatorname{place}(3,2,0,0,0,0,0)$ | Initial head |
| $1460=C(2)+2=\operatorname{place}(3,1,1,2,3,1,0)$ | Delimiter read at global index $H(2)+2=3+1460$ |

The second position has a nonzero unused coordinate for a real cell. The
Lean proof separates the two marked coordinates from all state and cell probes
using a test on the decoded digits. No required start-state or blank-symbol
flag is on. The implications for states and cells and the final implication
have false antecedents. The original positive check therefore accepts.
Any strict acceptance requires $L\ge H(2)+3=1464$. This proves a proper
inclusion. It changes no conclusion obtained solely through the packet map.

## Review

Self-review checked the zero-based offsets on both sides of the split, the
empty input case, and the use of a genuine machine only after specializing
packet agreement. No assertion of unique descriptions on malformed headers
or separation of complexity classes follows.
