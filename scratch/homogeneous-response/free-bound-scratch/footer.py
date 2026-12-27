def projected_check():
    T, base, variance, odd, even = spectrum(16384)
    D, sigma, M = odd_projection(1536, odd)
    assert base.lo > I(".74233").hi and T.hi < I(".67685").lo
    assert variance.hi < I("1.14").lo and odd.hi < I(".04358").lo
    assert even.hi < I(".19435").lo and M.hi < I(".16674").lo
    assert D.lo > I(".3019").hi and sigma.hi < I(".03934").lo
    rate, end = 32, 6
    weights = bounds["hat_weights"](rate, end)
    for floor, target, first, second in [
        ("2.546", ".8256", ".01351", ".00200"),
        ("2.55", ".8270", ".01326", ".00194"),
        ("2.56", ".8304", ".01267", ".00182"),
    ]:
        d = I(floor)
        t = (d*d*d).sqrt()
        cost = projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end)
        sd = variance.sqrt()
        z = Q(((t-2*c.sqrt())/sd).lo*1000//S, 1000)
        e, f = gauss_tail(z)
        # Monotonicity of T halves the slope of the ramp for shortfalls.
        extra = k/c.sqrt()*sd*(e-I(z)*f)/(4*half_normal)
        risk = (d*d*d/12+base-cost-extra)/d
        print("Projected bound: floor, charges and lower risk in millionths",
              floor, -(-cost.hi*10**6//S), -(-extra.hi*10**6//S), risk.lo*10**6//S)
        assert cost.hi < I(first).lo and extra.hi < I(second).lo
        assert risk.lo > I(target).hi


projected_check()
