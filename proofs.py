####### Section 5 #######

#proof of Lemma 5.3 (lem:small_N)
for k in range(4,7):
    for g in range(6):
        for lam in Partitions(g, max_part = k-1):
            if ennum(lam, k) == 2:
                if k == 4:
                    assert lam in [[2, 2], [2, 1], [2, 1, 1]]
                else:
                    assert lam in [[2, 2], [2, 1]]
    assert ennum((2, 1, 1, 1, 1), k) == 4
assert ennum((2, 1, 1, 1, 1), 7) == 5    


#proof of Lemma 5.26 (lem:small_base_case)
for k in range(4, 10):
    print("k is", k)
    if k == 4:
        Max = 10
    if k > 4:
        Max = 8
    for g in range(1, Max +1):
        print("g is", g)
        for lam1 in Partitions(g, max_part=k-1):
            for lam2 in Partitions(g, max_part=k-1):
                if  not is_binomial(lam1, k) or not is_binomial(lam2, k):
                    if not is_hypercube(lam1, k) or not is_hypercube(lam2, k):
                        assert pair_transitive(lam1, lam2, k)


####### Section 6 #######

#proof of Lemma 6.10 (lem:1good_braid_k4)
for lam in Partitions(14, max_part=3):
    if lam != [1] * 14 and k_conjugate(lam, 4) != [1] * 14:
        assert moved_braid(5, lam, 4) < 2 * few(ennum(lam, 4)/2)

#proof of Lemma 6.11 (lem:2good_braid_k4)
for lam in Partitions(7, max_part=3):
    if not is_binomial(lam, 4) and not is_hypercube(lam, 4):
        assert moved_braid(5, lam, 4) > 0

#proof of Lemma 6.12 (lem:4)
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

#proof of Lemmas 6.13 (lem:good_braids_567) and 6.14 (lem:nonspecial_nonzero)
#k=5
for lam in Partitions(13, max_part=4):
    moved567 = moved_braid(5, lam, 5)
    moved678 = moved_braid(6, lam, 5)
    if lam != [1]*13 and k_conjugate(lam, 5) != [1]*13:
        assert moved567 < 2 * few(ennum(lam, 5)/2) and moved678 < 2 * few(ennum(lam, 5)/2)
    if moved567 == 0 and moved678 == 0:
        assert is_binomial(lam, 5) or is_fully_commutative(lam, 5)

#k=6
for lam in Partitions(14, max_part=5):
    moved678 = moved_braid(6, lam, 6)
    moved789 = moved_braid(7, lam, 6)
    if lam != [1] * 14 and k_conjugate(lam, 6) != [1] * 14:
        assert moved678 < 2 * few(ennum(lam, 6)/2) and moved789 < 2 * few(ennum(lam, 6)/2)
    if moved678 == 0 and moved789 == 0:
        assert is_binomial(lam, 6) or is_fully_commutative(lam, 6)

#k=7
for lam in Partitions(13, max_part=6):
    moved789 = moved_braid(7, lam, 7)
    moved8910 = moved_braid(8, lam, 7)
    if lam != [1] * 13 and k_conjugate(lam, 7) != [1] * 13:
        assert moved789 < 2 * few(ennum(lam, 7)/2) and moved8910 < 2 * few(ennum(lam, 7)/2)
    if moved789 == 0 and moved8910 == 0:
        assert is_binomial(lam, 7) or is_fully_commutative(lam, 7)

#Proof of Lemma 6.18 (lem:special_magic_word)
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


#Proof of Lemma 6.19 (lem:567)
gdict = {5: 13, 6: 14, 7: 13}
for k in range(5, 8):
    print("k = ", k)
    for g in range(1, gdict[k]):
        print(g)
        Checked = []
        for lam in Partitions(g, max_part=k-1):
            if k_conjugate(lam, k) in Checked:
                continue
            if is_binomial(lam, k):
                Checked.append(lam)
                continue
            if lam == k_conjugate(lam, k):
                if find_good_generator(lam, k, fewstar=True):
                    Checked.append(lam)
                    continue
                G = monpairgroup(lam, k)
            else:
                if find_good_generator(lam, k):
                    Checked.append(lam)
                    continue
                G = mongroup(lam, k)
            assert contains_an(G, len(G.domain()))
            Checked.append(lam)


#Proofs of Lemma 6.20 (lem:special_commutation)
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
for lam in Partitions(13):
    moved54 = moved_toggle(5, 4, lam, 14)
    moved64 = moved_toggle(6, 4, lam, 14)
    if lam != [1] * 13 and k_conjugate(lam, 14) != [1] * 13:
        assert moved54 < 2 * few(ennum(lam, 14)/2) and moved64 < 2 * few(ennum(lam, 14)/2)
    if moved54 == 0 and moved64 == 0:
        assert is_binomial(lam, 14)


#Proof for Theorem 6.21 (thm:the_end)
gdict = {8: 15, 9: 14, 10: 13, 11: 13, 12: 13, 13: 13, 14: 13, 15: 13, 16: 13, 17:13, 18: 13, 19: 13, 20:13}
for k in range(8, 21):
    print("k = ", k)
    for g in range(1, gdict[k]):
        print("g = ", g)
        Checked = []
        for lam in Partitions(g, max_part=k-1):
            if k_conjugate(lam, k) in Checked:
                continue
            if is_binomial(lam,k):
                Checked.append(lam)
                continue
            if lam == k_conjugate(lam, k):
                if find_good_generator(lam, k, fewstar=True):
                    Checked.append(lam)
                    continue
                G = monpairgroup(lam,k)
            else:
                if find_good_generator(lam, k):
                    Checked.append(lam)
                    continue
                G = mongroup(lam, k)
            assert contains_an(G, len(G.domain()))
            Checked.append(lam)
