#proof of Lemma lem:small_base_case
for k in range(4, 10):
    print("k is", k)
    if k == 4:
        Max = 9
    if k > 4:
        Max = 8
    for g in range(1, Max +1):
        print("g is", g)
        for lam1 in Partitions(g, max_part=k-1):
            for lam2 in Partitions(g, max_part=k-1):
                if  not is_binomial(lam1, k) or not is_binomial(lam2, k):
                    if not is_hypercube(lam1, k) or not is_hypercube(lam2, k):
                        assert pair_transitive(lam1, lam2, k)

#proof of Lemma lem:1good_braid_k4
for lam in Partitions(12, max_part=3):
    if lam != [1] * 12 and k_conjugate(lam, 4) != [1] * 12:
        assert moved_braid(5, lam, 4) < few(ennum(lam, 4))


#proof of Lemma lem:1good_braid_k4 pairs case
for lam in Partitions(14, max_part=3):
    if lam != [1] * 14 and k_conjugate(lam, 4) != [1] * 14:
        assert moved_braid(5, lam, 4) < 2 * few(ennum(lam, 4)/2)

#proof of Lemma lem:2good_braid_k4
for lam in Partitions(7, max_part=3):
    if not is_binomial(lam, 4) and not is_hypercube(lam, 4):
        assert moved_braid(5, lam, 4) > 0

#proof of Lemma lem:4
for g in range(1,14):
    print(g)
    for lam in Partitions(g, max_part=3):
        if is_binomial(lam,4) or is_hypercube(lam, 4):
            continue
        if lam == k_conjugate(lam, 4):
            G = monpairgroup(lam,4)
        else:
            G = mongroup(lam,4)
        assert contains_an(G, len(G.domain()))

#proof of Lemmas lem:good_braids_567 and lem:nonspecial_nonzero
#k=5
for lam in Partitions(13, max_part=4):
    moved567 = moved_braid(5, lam, 5)
    moved678 = moved_braid(6, lam, 5)
    if lam != [1]*13 and k_conjugate(lam, 5) != [1]*13:
        assert moved567 < 2 * few(ennum(lam, 5)/2) and moved678 < 2 * few(ennum(lam, 5)/2)
    if moved567 == 0 and moved678 == 0:
        assert is_binomial(lam, 5) or lam in mathcalS(5, 2, 13) or k_conjugate(lam, 5) in mathcalS(5, 2, 13)

#k=6
for lam in Partitions(14, max_part=5):
    moved678 = moved_braid(6, lam, 6)
    moved789 = moved_braid(7, lam, 6)
    if lam != [1] * 14 and k_conjugate(lam, 6) != [1] * 14:
        assert moved678 < 2 * few(ennum(lam, 6)/2) and moved789 < 2 * few(ennum(lam, 6)/2)
    if moved678 == 0 and moved789 == 0:
        assert is_binomial(lam, 6) or lam in mathcalS(6, 2, 14) + mathcalS(6, 3, 14) or k_conjugate(lam, 6) in mathcalS(6, 2, 14) + mathcalS(6, 3, 14)

#k=7
for lam in Partitions(13, max_part=6):
    moved789 = moved_braid(7, lam, 7)
    moved8910 = moved_braid(8, lam, 7)
    if lam != [1] * 13 and k_conjugate(lam, 7) != [1] * 13:
        assert moved789 < 2 * few(ennum(lam, 7)/2) and moved8910 < 2 * few(ennum(lam, 7)/2)
    if moved789 == 0 and moved8910 == 0:
        assert is_binomial(lam, 7) or lam in mathcalS(7, 2, 13) + mathcalS(7, 3, 13) or k_conjugate(lam, 7) in mathcalS(7, 2, 13) + mathcalS(7, 3, 13)


#Proof of Lemma lem:special_magic_word
#k, a = 5, 2
for lam in mathcalS(5, 2, 11):
    S = SymmetricGroup(ennum(lam, 5))
    Mon = mon(lam, 5)
    C22 = S(Mon[(2,2)])
    C32 = S(Mon[(3,2)])
    C42 = S(Mon[(4,2)])
    M = C22 * ((C32 * C22)^2 * C32 * C42)^2
    assert 0 < moved(M) < 2 * few(ennum(lam, 5)/2)

#k, a = 6, 2
for lam in mathcalS(6, 2, 11):
    S = SymmetricGroup(ennum(lam, 6))
    Mon = mon(lam, 6)
    C22 = S(Mon[(2,2)])
    C33 = S(Mon[(3,3)])
    M = (C22 * C33)^3
    assert 0 < moved(M) < 2 * few(ennum(lam, 6)/2)

#k, a = 6, 3
for lam in mathcalS(6, 3, 10):
    S = SymmetricGroup(ennum(lam, 6))
    Mon = mon(lam, 6)
    C63 = S(Mon[(6,3)])
    C52 = S(Mon[(5,2)])
    M = (C63 * C52)^3
    assert 0 < moved(M) < 2 * few(ennum(lam, 6)/2)

#k, a = 7, 2
for lam in mathcalS(7, 2, 11):
    S = SymmetricGroup(ennum(lam, 7))
    Mon = mon(lam, 7)
    C63 = S(Mon[(6,3)])
    C72 = S(Mon[(7,2)])
    M = (C63 * C72)^3
    assert 0 < moved(M) < 2 * few(ennum(lam, 7)/2)

#k, a = 7, 3
for lam in mathcalS(7, 3, 11):
    S = SymmetricGroup(ennum(lam, 7))
    Mon = mon(lam, 7)
    C43 = S(Mon[(4,3)])
    C53 = S(Mon[(5,3)])
    M = (C43 * C53)^2
    assert 0 < moved(M) < 2 * few(ennum(lam, 7)/2)


#Proof of Lemma lem:567
for g in range(1,13):
    print(g)
    for lam in Partitions(g, max_part=4):
        if is_binomial(lam,5):
            continue
        if lam == k_conjugate(lam, 5):
            G = monpairgroup(lam,5)
        else:
            if 0 < moved_braid(5,lam,5) < few(ennum(lam,5)) or 0 < moved_braid(6,lam,5) < few(ennum(lam,5)):
                continue
            G = mongroup(lam,5)
        assert contains_an(G, len(G.domain()))
for g in range(1,14):
    print(g)
    for lam in Partitions(g, max_part=5):
        if is_binomial(lam,6):
            continue
        if lam == k_conjugate(lam, 6):
            G = monpairgroup(lam,6)
        else:
            if 0 < moved_braid(6,lam,6) < few(ennum(lam,6)) or 0 < moved_braid(7,lam,6) < few(ennum(lam,6)):
                continue
            G = mongroup(lam,6)
        assert contains_an(G, len(G.domain()))
for g in range(1,13):
    print(g)
    for lam in Partitions(g, max_part=6):
        if is_binomial(lam,7):
            continue
        if lam == k_conjugate(lam, 7):
            G = monpairgroup(lam,7)
        else:
            if 0 < moved_braid(7,lam,7) < few(ennum(lam,7)) or 0 < moved_braid(8,lam,7) < few(ennum(lam,7)):
                continue
            G = mongroup(lam,7)
        assert contains_an(G, len(G.domain()))

#Proofs of Lemma lem:special_commutation
#k=8
for lam in Partitions(15, max_part=7):
    moved54 = moved_toggle(5, 4, lam, 8)
    moved64 = moved_toggle(6, 4, lam, 8)
    if lam != [1] * 15 and k_conjugate(lam, 8) != [1] * 15:
        assert moved54 < 2 * few(ennum(lam, 8)/2) and moved64 < 2 * few(ennum(lam, 8)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 8)

#k=9
for lam in Partitions(14, max_part=8):
    moved64 = moved_toggle(6, 4, lam, 9)
    if lam != [1] * 14 and k_conjugate(lam, 9) != [1] * 14:
        assert moved64 < 2 * few(ennum(lam, 9)/2)
    if moved64 == 0:
        assert is_binomial(lam, 9)


#k=10
for lam in Partitions(13, max_part=9):
    moved75 = moved_toggle(7, 5, lam, 10)
    if lam != [1] * 13 and k_conjugate(lam, 10) != [1] * 13:
        assert moved75 < 2 * few(ennum(lam, 10)/2)
    if moved75 == 0:
        assert is_binomial(lam, 10)


#k=11
for lam in Partitions(13, max_part=10):
    moved54 = moved_toggle(5, 4, lam, 11)
    moved64 = moved_toggle(6, 4, lam, 11)
    if lam != [1] * 13 and k_conjugate(lam, 11) != [1] * 13:
        assert moved54 < 2 * few(ennum(lam, 11)/2) and moved64 < 2 * few(ennum(lam, 11)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 11)


#k=12
for lam in Partitions(13, max_part=11):
    moved54 = moved_toggle(5, 4, lam, 12)
    moved64 = moved_toggle(6, 4, lam, 12)
    if lam != [1] * 13 and k_conjugate(lam, 12) != [1] * 13:
        assert moved54 < 2 * few(ennum(lam, 12)/2) and moved64 < 2 * few(ennum(lam, 12)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 12)

#k=13
for lam in Partitions(13, max_part=12):
    moved54 = moved_toggle(5, 4, lam, 13)
    moved64 = moved_toggle(6, 4, lam, 13)
    if lam != [1] * 13 and k_conjugate(lam, 13) != [1] * 13:
        assert moved54 < 2 * few(ennum(lam, 13)/2) and moved64 < 2 * few(ennum(lam, 13)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 13)

#k=14+
for lam in Partitions(13, max_part=13):
    moved54 = moved_toggle(5, 4, lam, 14)
    moved64 = moved_toggle(6, 4, lam, 14)
    if lam != [1] * 13 and k_conjugate(lam, 14) != [1] * 13:
        assert moved54 < 2 * few(ennum(lam, 14)/2) and moved64 < 2 * few(ennum(lam, 14)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 14)
