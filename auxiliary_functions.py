#Inputs: natural numbers k, a, g
#Output: the set of partitions S_{k,a} of size g from the definition in equation eq:Ska 
def mathcalS(k, a, g):
    S = []
    for x in range(1, g//a + 1):
        for lam in Partitions(g - a * x, max_length = k-a, max_part = a-1):
            S.append([a] * x + list(lam))
    return S

#Input: a (k-1)-bounded partition p
#Output: the k-conjugate partition
def k_conjugate(p, k):
    p = Partition(p)
    c = p.to_core(k-1)
    ct = Partition(c).conjugate()
    ct = Core(ct, k)
    return ct.to_bounded_partition()

#Input: a (k-1)-bounded partitiion p
#Output: True if p is binomial, and False if it is not (as in equation eq:kbd)
def is_binomial(p,k):
    n = len(p)-1
    for r in range(len(p)):
        if p[r] != k-1:
            n = r
            break
    if n == len(p)-1:
        return True
    elif p[n+1] == 1:
        return True
    return False

#Input: a natural number N
#Output: the number N/3 - (2*sqrt(N))/3 appearing in Theorem thm:bochert
def few(N):
    return N/3 - (2*sqrt(N))/3

#Inputs: p is a (k-1)-bounded partition
#Output: the number of k-tableaux on core(p) (equivalently, reduced words for the corresponding affine symmetric group element)
def ennum(p, k):
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    return len(w.reduced_words())

#Input: tau an element of a permutation group
#Output: the number of elements in the set on which the permutation group acts that are moved by tau
def moved(tau):
    S = tau.parent()
    H = PermutationGroup([tau], domain=S.domain())
    return len(S.domain()) - len(H.fixed_points())

#Inputs: p is a (k-1)-bounded partition, (n,a) index a commutation in BK_{|p|} as in FIXME (n and n+1 are commuted when they are at distance +/-a mod k)
#Output: the number of k-tableaux on core(p) (equivalently, reduced words for the corresponding affine symmetric group element) that are moved by the commutation C_{n,a} 
def moved_toggle(n, a, p, k):
    if a % k == 1 or a % k == -1:
        raise ValueError("Not a toggle distance")
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()

    M = 0
    for r in R:
        r.reverse()
        if (r[n-1] - r[n]- a) % k == 0 or (r[n-1] - r[n] + a) % k == 0:
            M += 1
    return M

#Inputs: p is a (k-1)-bounded partition, n indexes a braid in BK_{|p|} as in FIXME (n, n+1, and n+2 are braided when their distances allow)
#Output: the number of k-tableaux on core(p) (equivalently, reduced words for the corresponding affine symmetric group element) that are moved by the braid B_n 
def moved_braid(n, p, k):
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()

    M = 0
    for r in R:
        r.reverse()
        j = r[n-1]
        if (r[n] - (j+1)) % k == 0 or (r[n] - (j-1)) % k == 0:
            if (r[n+1] - j) % k == 0:
                M += 1
    
    return M

#Input: p is a (k-1)-bounded permutation
#Output: the generators of the combinatorial monodromy group as a dictionary whose keys are either (n, a) for the commutation C_{n,a} or (n) for the braid B_n
def mon(p, k):
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()
    for r in R:
        r.reverse()

    Ri = {tuple(R[i]):i for i in range(len(R))}

    n = len(R)
    S = SymmetricGroup(n)

    c = len(R[-1])

    gens = {}

    for i in range(c - 1):
        for m in range(2, floor((k + 2)/2)):
            perm = []
            for j in range(n):
                if (R[j][i] - R[j][i + 1]) % k in (m, k - m):
                    new = R[j][:i] + [R[j][i + 1], R[j][i]] + R[j][i + 2:]
                    perm.append(Ri[tuple(new)] + 1)
                else:
                    perm.append(j + 1)

            #the permutation perm is associate to the toggle between i+1 and i+2 at distance m
            gens[(i+1,m)] = perm
	
    for i in range(c - 2):
        perm = []
        for j in range(n):
            if R[j][i] == R[j][i + 2] and (R[j][i] - R[j][i + 1]) % k in (1, k - 1):
                new = R[j][:i] + [R[j][i + 1], R[j][i], R[j][i + 1]] + R[j][i + 3:]
                perm.append(Ri[tuple(new)] + 1)
            else:
                perm.append(j + 1)
		
        #the permutation perm is associate to the braid between i+1, i+2 and i+3
        gens[(i+1)] = perm

    return gens
