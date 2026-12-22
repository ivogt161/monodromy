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

#Input: reduced words r1 and r2 for an k-affine permutation
#Output: True if and only if the words correspond to transpose tableaux on the corresponding cores
def is_transpose(r1, r2, k):
    if len(r1) != len(r2):
        return False
    for i in range(len(r1)):
        if (r2[i] % k) != ((-r1[i]) % k):
            return False
    return True

#Input: a (k-1)-bounded partition p
#Output: True iff p is fully commutative
def is_fully_commutative(p, k):
    a = p[0]
    for j in range(1,len(p)):
        if p[j] < a:
            return len(p) - j <= k - a
    return True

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

#Input: a (k-1)-bounded partitiion p
#Output: True if p is hypercube, and False if it is not
def is_hypercube(p, k):
    if k != 4:
        return False
    if p[0] > 2:
        return False
    if len(p) <= 2:
        return True
    if p[-3] == 1:
        return False
    return True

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

#Inputs: p is a (k-1)-bounded partition, (n,a) index the commutation C_{n,a} in Comb_{|p|} as in Definition 2.13 (n and n+1 are commuted when they are at distance +/-a mod k)
#Output: the number of k-tableaux on core(p) (equivalently, reduced words for the corresponding affine symmetric group element) that are moved by the commutation C_{n,a}
def moved_toggle(n, a, p, k):
    if a % k == 1 or a % k == -1:
        raise ValueError("Not a toggle distance")
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()
    if p.size()<n+1:
        return 0
    M = 0
    for r in R:
        r.reverse()
        if (r[n-1] - r[n]- a) % k == 0 or (r[n-1] - r[n] + a) % k == 0:
            M += 1
    return M

#Inputs: p is a (k-1)-bounded partition, (n,a) index the commutation C_{n,a}
#Output: True iff the commutation between n and n+1 at distance a moves some tableau to a tableau that is not its transpose
def nonzero_transpose_toggle(n, a, p, k):
    if a % k == 1 or a % k == -1:
        raise ValueError("Not a toggle distance")
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()
    if p.size()<n+1:
        return False
    
    for r in R:
        r.reverse()
        if (r[n-1] - r[n]- a) % k == 0 or (r[n-1] - r[n] + a) % k == 0:
            Cr = r[:n-1] + [r[n], r[n-1]] + r[n+1:]
            if not is_transpose(r, Cr, k):
                return True
    return False

#Inputs: p is a (k-1)-bounded partition, n indexes a braid B_n in Comb_{|p|} as in Definition 2.13 (n, n+1, and n+2 are braided when their distances allow)
#Output: the number of k-tableaux on core(p) (equivalently, reduced words for the corresponding affine symmetric group element) that are moved by the braid B_n
def moved_braid(n, p, k):
    p = Partition(p)
    w = p.from_kbounded_to_reduced_word(k-1)
    A = AffinePermutationGroup(['A', k-1, 1])
    w = A.from_word(w)
    R = w.reduced_words()
    if p.size() < n+2:
        return 0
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
def mon(p, k, returnwords=False):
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
    if returnwords:
        return gens, R
    return gens

#Input: p is a (k-1)-bounded permutation
#Output: the combinatorial monodromy group
def mongroup(p, k):
    gens, R = mon(p,k,returnwords=True)
    S = SymmetricGroup(len(R))
    Sgens = [S(w) for w in gens.values()]
    return S.subgroup(Sgens)

#Input: p is a (k-1)-bounded permutation that is self-dual (i.e., kconj(p) = p)
#Output: the image combinatorial monodromy group in S_{N/2} given by the action on pairs of transpose tableaux
def monpairgroup(p, k):
    p = Partition(p)
    if p != k_conjugate(p,k):
        raise ValueError("Partition was not self-dual")
    gens, R = mon(p,k,returnwords=True)
    N = len(R)
    #now we listify everything
    mydict = {tuple(r): i for i,r in enumerate(R)}
    listoduals = []
    for r in R:
        conj = tuple((-x)%k for x in r)
        assert conj in mydict
        listoduals.append(mydict[conj])
    for i in range(N):
        assert listoduals[listoduals[i]] == i
        assert is_transpose(R[i],R[listoduals[i]],k)
        assert listoduals[i] != i
    reps = []
    pairlabels = []
    for i in range(N):
        if listoduals[i] > i:
            pairlabels.append(len(reps))
            reps.append(i)
        else:
            pairlabels.append(pairlabels[listoduals[i]])
    assert N == 2 * len(reps)
    assert N == len(pairlabels)
    pairgens = []
    for w in gens.values():
        for i in range(N):
            assert listoduals[w[i] - 1] == w[listoduals[i]] - 1
        induced_w = []
        for rep in reps:
            image = w[rep] - 1
            imagepairlabel = pairlabels[image]
            induced_w.append(imagepairlabel+1)
        pairgens.append(induced_w)
    S = SymmetricGroup(len(reps))
    Sgens = [S(w) for w in pairgens]
    return S.subgroup(Sgens)

#Input: a pair of (k-1)-bounded partitions lam1 and lam2 with g boxes
#Output: True if the action of BK_g on viable pairs of tableaux with these shapes is transitive
def pair_transitive(lam1, lam2, k):
    lam1 = Partition(lam1)
    lam2 = Partition(lam2)
    A = AffinePermutationGroup(['A',k - 1,1])
    w1 = lam1.from_kbounded_to_reduced_word(k-1)
    w2 = lam2.from_kbounded_to_reduced_word(k-1)
    p1 = A.from_word(w1)
    p2 = A.from_word(w2)
    R1 = p1.reduced_words()
    R2 = p2.reduced_words()
    for r1 in R1:
        r1.reverse()
    for r2 in R2:
        r2.reverse()

    #make a list of viable pairs
    V = []
    for r1 in R1:
        for r2 in R2:
            if r1 != r2 and not is_transpose(r1, r2, k):
                V.append((r1, r2))
    n = len(V)

    Vi = {(tuple(V[i][0]), tuple(V[i][1])) : i for i in range(len(V))}


    n1 = len(R1)
    n2 = len(R2)

    c1 = len(R1[-1])
    c2 = len(R2[-1])
    assert c1 == c2

    gens = []

    #go through each possible toggle between i+1 and i+2
    for i in range(c1 - 1):
        perm = []
        for j in range(n):
            if (V[j][0][i] - V[j][0][i + 1]) % k not in (0, 1, k-1):
                new1 = V[j][0][:i] + [V[j][0][i + 1], V[j][0][i]] + V[j][0][i + 2:]
            else:
                new1 = V[j][0]
            if (V[j][1][i] - V[j][1][i + 1]) % k not in (0, 1, k-1):
                new2 = V[j][1][:i] + [V[j][1][i + 1], V[j][1][i]] + V[j][1][i + 2:]
            else:
                new2 = V[j][1]
            perm.append(Vi[(tuple(new1), tuple(new2))]+1)

        #the permutation perm is associate to the toggle between i+1 and i+2
        gens.append(perm)

    #go through the possible braids between i+1, i+2, i+3
    for i in range(c1 - 2):
        perm = []
        for j in range(n):
            if V[j][0][i] == V[j][0][i + 2] and (V[j][0][i] - V[j][0][i + 1]) % k in (1, k - 1):
                new1 = V[j][0][:i] + [V[j][0][i + 1], V[j][0][i], V[j][0][i + 1]] + V[j][0][i + 3:]
            else:
                new1 = V[j][0]
            if V[j][1][i] == V[j][1][i + 2] and (V[j][1][i] - V[j][1][i + 1]) % k in (1, k - 1):
                new2 = V[j][1][:i] + [V[j][1][i + 1], V[j][1][i], V[j][1][i + 1]] + V[j][1][i + 3:]
            else:
                new2 = V[j][1]
            perm.append(Vi[(tuple(new1), tuple(new2))]+1)

        #the permutation perm is associate to the braid between i+1, i+2 and i+3
        gens.append(perm)

    S = SymmetricGroup(n)
    Sgens = [S(g) for g in gens]

    for g in Sgens:
        assert(g.order() in (1, 2))

    G = S.subgroup(Sgens)
    return G.is_transitive()

#Input: k-1 bounded partition lam
#Output: True iff there exists C_{i,n} or B_i whose corresponding permutation on T^k(lam) moves nonzero number that is fewer than few(lam) 
#(respectively, a nonzero number of transpose pair that is fewer than fewstar(lam) if fewstar = True)
def find_good_generator(lam, k, fewstar=False):
    g = sum(lam)
    if not fewstar:
        F = few(ennum(lam,k))
    if fewstar:
        F = 2 * few(ennum(lam,k)/2)
    for i in range(k-1, g-1):
        if 0 < moved_braid(i,lam,k) < F:
            return True
    for j in range(2, g):
        for a in range(2, k//2 + 1):
                if 0 < moved_toggle(j, a, lam, k) < F:
                    #in the following case: additionally check that moves a nonzero number of transpose pairs
                    if j == 2 and fewstar:
                        if nonzero_transpose_toggle(j, a, lam, k):
                            return True
                    else:
                        return True
    return False

#Input: a group G and a number n (where G is thought of as a subgroup of S_n)
#Output: True iff order of G is at least n!/2 (i.e., if G is a subgroup of S_n, then it contains A_n)
def contains_an(G,n):
        return 2 * G.order() >= factorial(n)
