"""Rational checks for the pressure and bridge energy bounds in the CART notes."""
from bisect import bisect_right
from functools import cache
from fractions import Fraction as F
import math
from math import isqrt
from itertools import product
import unittest


class CutPressure(unittest.TestCase):
    def test_six_ceiling(self):
        L=F(3634242,1000000)
        self.assertGreater(L**3,48)
        self.assertGreater(12*F(3001,1000)/L,F(9909,1000))
        self.assertGreater(12*F(3001,1000)/L-9+F(23012,10000),F(321,100))
        exponent=32*F(103,100)**2
        self.assertLess(128*4*8**2/sum(exponent**k/math.factorial(k)
                                           for k in range(70)), F(1,10**9))
        self.assertLess(F(36742,10000)**2,F(6**3,16))
        self.assertGreater(F(36743,10000)**2,F(6**3,16))

    def test_junction(self):
        """Two contacts near a central split of the near-24 family."""
        self.assertLess(F(23997,1000)**3,16*F(2939,100)**2)
        self.assertGreater((F(1992,1000)-F(136,144))/(2*F(1087,1000))
                           -F(3,40000),F(4817,10000))
        a,b=F(4995,10000),F(5005,10000)
        self.assertLess(F(1037,100)**2,F(2939,100)**2*a**3)
        self.assertGreater(F(1042,100)**2,F(294,10)**2*b**3)
        self.assertLess(F(7067,10000)**2,a)
        self.assertGreater(F(7075,10000)**2,b)
        self.assertGreater(F(58,100)*F(7067,10000)-F(7075,200000),F(37,100))
        self.assertLess(F(65,100)*F(7075,10000)+F(7075,200000),F(1,2))
        self.assertGreater(F(348,100)**2*a**3,F(122,100)**2)
        self.assertLess(F(372,100)**2*b**3,F(132,100)**2)
        self.assertLess(F(1,1200)**2,1-F(999999,10**6)**2)
        self.assertGreater(1-F(1,2400)+F(999999,10**6)*F(866,1000), F(18655,10000))
        self.assertGreater((F(1,2)-F(10035,10000)/
                            (2*F(999999,10**6)*F(18655,10000)))*F(1037,200),F(119,100))
        self.assertLess((F(1,2)-F(9965,10000)/4)*F(1042,200),F(131,100))
        self.assertLess((F(11,2000)+F(1,10)/F(488,100))*F(174,100),F(46,1000))
        self.assertLess(F(19,100)/F(525,1000)**3,F(4,3))
        self.assertLess(F(39,100)*F(1,100)**2+
                        F(114,100)*(F(15,100)+F(6,100)*F(1,100)**2)**2,F(26,1000))
        self.assertLess(F(256,1000)*F(1202,100)+2,F(508,100))

    def test_contrast(self):
        """Exterior loss, interpolation and quadrature in cart-gate (15)-(18)."""
        # 4 Phi-bar(3.8 sqrt(4/3)).
        x=F(4387,1000)
        self.assertLess(x*x,F(38,10)**2*F(4,3))
        def exp_lo(y):
            return sum(y**j/math.factorial(j) for j in range(51))
        self.assertLess(4*F(2,5)/(x*exp_lo(x*x/2)),F(25,10**6))
        # Expansion in step units, including both contact derivatives.
        z=F(7,2)
        coeff=4*z**-44/(1-1/z)
        self.assertLess(coeff*140**2*240**2*4*512*(256+2*300), F(2,10**8))
        self.assertLess(F(8,5)/((1-F(5005,10000000))**10000),240)
        # Truncating one of 255 interior knots. First and last ordinates
        # at most two in absolute value here.
        tail=F(1,5)*4*64**2*F(202,100)**2*256/exp_lo(F(17,2)**2/2)
        self.assertLess(tail,F(1,10**9))
        self.assertLess(F(1,5)*4*64**2*2*2/exp_lo(F(64)),F(1,10**18))
        # The probe with l=24, e=0, j=1, older e=1, j=0.
        self.assertLess(F(2939,100)**2,24**3/16)
        self.assertGreater(F(294,10)**2,24**3/16)
        self.assertGreater(F(249,1000)**2*6,F(58,100)**2)
        self.assertLess(F(256,1000)**2*6,F(65,100)**2)
        self.assertGreater(F(238,1000)**2*216,F(348,100)**2)
        self.assertLess(F(1,4)**2*216,F(372,100)**2)
        self.assertGreater((F(249,1000)+6*F(226,1000))**2*6,F(38,10)**2)
        self.assertGreater(F(1,2)-F(49,48)/(2*(1+F(968,1000))),F(238,1000))
        self.assertGreater(F(1,2)-F(49,48)/(2*(1+F(866,1000))),F(226,1000))
        self.assertGreater((F(1992,1000)-F(136,144))/(2*F(1087,1000))
                           +F(8105,10000),F(1292,1000))

    def test_displacement_records(self):
        """Integrated record tails and one fixed distance, cart-propagation §8."""
        # Machin's formula, with alternating bounds for the two arctangents.
        def atan(n,last):
            return sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(last+1))

        density=F(398942280402,10**12)
        lower=F(398942280401,10**12)
        self.assertGreater(2*(16*atan(5,9)-4*atan(239,2))*density**2,1)
        self.assertLess(2*(16*atan(5,10)-4*atan(239,1))*lower**2,1)

        @cache
        def ordinate(d,a,tail=False):
            # Both expressions decrease in z. Round sqrt(d) down.
            q=F(isqrt(int(d*10**18)),10**9)
            z=q*(d/4-a)
            self.assertTrue(0 < z and z*z/2 < 14)
            # Even/odd Taylor sums bound exp(-x) including under the integral.
            term=expo=integral=F(1)
            for k in range(1,98 if tail else 71):
                term*=-z*z/(2*k)
                expo+=term
                integral+=term/(2*k+1)
            self.assertGreater(min(expo,integral),0)
            if tail:
                value=4*((1+z*z)*(F(1,2)-z*lower*integral)-z*lower*expo)
            else:
                value=F(16,3)/q*((2+z*z)*density*expo
                                 -(3*z+z**3)*(F(1,2)-z*density*integral))
            return F(math.ceil(value*10**9),10**9)

        @cache
        def reflected(T,a):
            def exp_lower(x):
                return sum(x**k/math.factorial(k) for k in range(50))
            u=a/2-F(4,100)
            x=u*(a-u)*T
            self.assertGreater(x,0)
            return 2*u/(T*(exp_lower(x)-1)*(1-F(3,4)/exp_lower(x/3)))

        for T,bounds in ((40,(606000,16300,250)),(44,(555000,13700,190)),
                         (48,(515000,11700,150))):
            for (d,last),bound in zip(((7,6),(11,11),(14,15)),bounds,strict=True):
                grid=[F(i,10) for i in range(4,last+1)]
                values=[ordinate(F(d,2),a) for a in grid]
                slopes=[0]+[10*(y-x) for x,y in zip(values,values[1:])]+[4]
                self.assertEqual(slopes,sorted(slopes))
                cost=values[0]+(T-12)*sum((y-x)*reflected(T,a)
                                          for a,x,y in zip(grid,slopes,slopes[1:]))
                self.assertLess(cost,F(bound,10**6))

        # All internal nodes of length at least T. For the probability
        # use a constant bound after reaching one at the final grid point.
        for T,d,last,bound in ((84,13,16,800),(84,14,17,140),
                               (112,9,9,48000),(112,14,15,20)):
            grid=[F(i,10) for i in range(2,last+1)]
            values=[ordinate(F(d,2),a,T==84) for a in grid]
            slopes=[0]+[10*(y-x) for x,y in zip(values,values[1:])]
            if T==84:
                self.assertGreaterEqual(values[-1],1)
            else:
                slopes.append(4)
            self.assertEqual(slopes,sorted(slopes))
            cost=F(9*84,4*T)*values[0]+84*sum((y-x)*reflected(T,a)
                                              for a,x,y in zip(grid,slopes,slopes[1:]))
            self.assertLess(cost,F(bound,10**6))

        # See the test at 48 in cart-gate. The weighted count pays for
        # both incident chains, by charging j+1 in shell j before doubling.
        for d,last,bound in ((7,17,600),(8,19,14)):
            grid=[F(i,10) for i in range(2,last+1)]
            values=[ordinate(F(d),a,True) for a in grid]
            slopes=[0]+[10*(y-x) for x,y in zip(values,values[1:])]
            self.assertGreaterEqual(values[-1],1)
            self.assertEqual(slopes,sorted(slopes))
            cost=F(9,4)*values[0]
            weighted=16*values[0]
            for a,left,right in zip(grid,slopes,slopes[1:]):
                extra=48*(right-left)*reflected(48,a)
                cost+=extra
                u=a/2-F(4,100)
                x=u*(a-u)*16
                exp_lower=sum(x**k/math.factorial(k) for k in range(50))
                weighted+=extra/(1-F(3,4)/exp_lower)
            self.assertLess(cost,F(bound,10**6))
            if d==8:
                self.assertLess(weighted,F(22,10**6))

    def test_terminal_gate(self):
        """Uniform two-wall test in cart-gate §5, excluding the open prices."""
        def decay(x):
            return 1/sum(x**k/math.factorial(k) for k in range(100))

        # Height, chord, projection and the capped terminal credit.
        h=F(942,1000)
        self.assertLess(h*h,1-F(4*8**2,48**2))
        self.assertGreater(F(1,2)-1/(2*(h+F(866,1000))),F(1,5))
        self.assertLess(8*(F(1,4)+F(8,48))/(2*(h+F(866,1000))),1)
        self.assertLess(F(14,48)+F(14,48)**2,1)
        k=F(32,10)
        loss=4*k*F(2,5)*decay(k*k/2)/(1+k*k)
        self.assertLess(F(411,100)**2,10*F(13,10)**2)
        loss+=4*k*k*F(2,5)*decay(F(169,20))/F(411,100)
        self.assertLess(loss,F(4,1000))
        self.assertLess(F(10*2*4,48*12)*F(5,8),F(87,1000))
        self.assertLess(F(10,48)*F(5,2),F(48,100)*F(1087,1000))
        self.assertLess(F(20,48)*4*13,22)
        # Exceptional ancestors. Low M implies a downward midpoint
        # deviation at least 2 sqrt(a), high M uses free reflection.
        x=F(19,20)**2*48
        mid=19*decay(x)/((1-decay(x))*(1-F(3,4)*decay(x/3))**2)
        high=decay(72)/(1-F(3,4)*decay(24))**2
        chord=19*decay(2*x)/((1-decay(2*x))*(1-F(3,4)*decay(2*x/3))**2)
        self.assertLess(mid+high+chord,F(1,10**12))
        self.assertLess(4*19*decay(x/2)/(1-decay(x/2)),F(1,10**6))
        # Truncation of z^2 at l^3/96. Use the oscillation of the
        # original Brownian motion and the enlarged cells of (52).
        rate=F(3,16)*F(2,5)
        b=F(48**3,96)
        self.assertLess(F(36,1)/rate*decay(rate*b)/(1-F(8,9)*decay(rate*b/8)),F(1,10**12))
        # Total costs in millionths per R/48. Allow a full extra
        # millionth for the two-curve comparison and the truncation.
        self.assertLess(F(3001,1000)*48/F(363,100)+2*13*F(48,100),53)
        total=F(1024,100)*600+46+53*46+22*15+3*15+1
        self.assertLess(total,9100)
        self.assertLess(9100*F(3635,1000)/48,700)

    def test_parent_gate(self):
        """Bounds on the parent-dependent target (14) of cart-gate."""
        c=F(1087,1000)
        self.assertGreater(23*c,25)
        self.assertGreater(F(92,10)*c,10)
        self.assertLess(F(23,48),F(48,100))
        # Minimum allowance with both children terminal, then with one.
        pair=(F(1992,1000)-F(136,3*48))/(2*c)-F(8,40)
        single=(F(996,1000)-F(136,3*80))/c
        self.assertGreater(pair,F(28,100))
        self.assertGreater(single,F(28,100))
        for z,rate,share,base in ((F(66,10),F(23,48),2,pair),
                                  (F(64,10),F(92,480),2,pair),
                                  (F(51,10),F(23,80),1,single)):
            reserve=(z*z-F(1024,100))/(share*c)
            self.assertGreater(reserve+base,1+F(256,1000)*48+rate*F(45,10))

    def test_steep_contact(self):
        """Obstacle bound at a single endpoint in cart-gate §5."""
        small,large=F(866,1000),F(942,1000)
        maximum=F(7,6)
        # Secant below the tangent by at most one after removing .20v.
        for gap,w in ((1-F(1,6)+small*large,F(1,4)),
                      (F(16,9),F(1,4)+F(8,48))):
            self.assertGreater(gap,0)
            self.assertLess(1/(2*(1+small)),F(3,10))
            self.assertLess(w*48*(maximum/(2*large*gap)-F(3,10)),1)
        self.assertGreater(1+small*large,F(16,9))
        self.assertGreater(1-maximum/(2*large),F(38,100))
        self.assertLessEqual(8+8*(1-2*F(38,100)),12)
        # Cost of the crossing leaf and the two fixed displacements.
        shift=F(52,1000)
        k=F(7,12)
        self.assertLess((1+shift)/k,2)
        self.assertLess(F(4,7)*(1+shift)**3,F(2,3))
        self.assertLess(F(11085,10000)*(1+shift)/k,2)
        self.assertGreater(F(11085,10000)**3,4*k**2)
        def obstruction(d):
            return F(4,7)*((1+shift)*d)**3-48*(shift*d)**2
        self.assertGreater(obstruction(F(9,2)),53)
        self.assertGreater(obstruction(F(19,5)),F(3454,100))
        self.assertLess(F(3,4)**4*48,F(76,5))
        self.assertLess(3634**3,48*1000**3)
        self.assertLess(F(3001,3634),F(826,1000))
        self.assertLess(F(57,100)*F(3635,1000),F(2099774,10**6))
        self.assertLess(F(57,100)*F(363,100),F(2175731,10**6))

    def test_shared_lower(self):
        """Curvature, exceptional histories and the global debit at 84."""
        def exp_lower(x):
            return sum(x**j/math.factorial(j) for j in range(61))

        # The wall's secant coefficient, first without a displacement
        # restriction, then at distances at most eight from the midpoint.
        u,v=F(866,1000),F(989,1000)
        self.assertLess(u*u,F(3,4))
        self.assertLess(v*v,1-F(4*8**2,112**2))
        self.assertGreater(F(1,2)-F(104,100)/(4*u),F(199,1000))
        self.assertGreater(F(1,2)-F(104,100)/(2*(u+v)),F(219,1000))
        self.assertGreater(F(199,1000)*F(71,8)-F(3,4),F(99,100))
        self.assertGreater(F(219,1000)*8-F(3,4),F(99,100))
        self.assertGreater(F(199,1000)*21-3,F(99,100))
        self.assertLess(F(18*27,5*84),2)
        # Truncated normal and the two exterior lines.
        k,r=F(32,10),F(99,100)
        y=F(408,100)
        self.assertLess(y*y,r*r*17)
        loss=4*k*F(2,5)/((1+k*k)*exp_lower(k*k/2))
        loss+=4*k*k*F(2,5)/(y*exp_lower(r*r*17/2))
        self.assertLess(loss,F(4,1000))
        self.assertLess(F(16,3)/exp_lower(F(3,8)*34),F(1,10000))
        self.assertLess(F(41,100)+F(61,100)*F(8,10)/F(458,100),F(52,100))
        self.assertLess(F(458,100)**2,21)
        self.assertLess(F(13,84),F(16,100))
        self.assertLess(F(16,100)+F(16,100)**2,1)

        def shell(x):
            return 1/(exp_lower(x)*(1-1/exp_lower(x/8)))
        self.assertLess(36*37*shell(F(9,4)*28*F(2,5)),F(1,10**6))
        self.assertGreater(F(3,80000)*112**3,50)
        self.assertLess(F(9,4)*F(9,8)*37*shell(F(50)),F(1,10**6))
        # Reflected chord excesses. At the stopping line disjointness
        # permits one application without summing any shells.
        for T,cost in ((84,1110),(112,114)):
            a=F(3,8)
            u=a/2-F(1,40)
            x=2*u*(a-u)*T
            self.assertLess(2*84*u/(T*(exp_lower(x)-1)*(1-F(3,4)/exp_lower(x/3))),
                            F(cost,10**6))
        self.assertLess(4/(exp_lower(F(21,2))-1),F(111,10**6))
        self.assertLess(1/((exp_lower(F(42))-1)*(1-F(3,4)/exp_lower(F(14)))),
                        F(1,10**9))
        # Terminal corrections, including missing contacts.
        self.assertGreater(F(84**3,16),192**2)
        self.assertGreater((F(1,2)-6/(2*F(866,1000)*192))*84/6-4,1)
        self.assertLess(F(61,100)**2,F(84)*8**2*F(85,10000)**2*(1-F(4*7**2,84**2)))
        self.assertGreater(F(99575,100000)*F(996,1000)-F(425,100000),F(987,1000))
        # In millionths per R/84. Include every allowance even when
        # other charges at the same node already cover the loss.
        debit=F(18*48000+12*(1110+8*114),84)+F(256,25)*800+2+2*20
        debit+=F(800,5)+F(61,100)*111+2*140+3*(111+F(1,1000))
        self.assertLess(debit,20000)

    def test_window_average(self):
        """Central Gaussian and weighted exceptions, cart-propagation §8."""
        def decay(x):
            return 1/sum(x**k/math.factorial(k) for k in range(51))

        b, slope, cut = F(19,2), F(35,100), F(83,100)
        self.assertLess(F(19,360),F(53,1000))
        self.assertGreater(F(23,100)*28-F(46,100)*b-F(2,100)*b*b/28
                           -F(10,3)*slope,cut)
        self.assertLess(2*F(2,5)*(4+F(1,4))*decay(F(8)),F(12,10000))
        self.assertLess(F(529,100)**2,28)
        self.assertLess(16*4*F(2,5)*decay(cut**2*14)/(cut*F(529,100)),F(4,10000))

        def weights(t):
            self.assertTrue(0 < t < 1)
            return 21/(1-t)+2*t/(1-t)**2

        x = slope*slope*360/F(5,2)
        self.assertLess(36*decay(x)*weights(F(8,9)*decay(x/8)), F(19,10**6))
        c = F(1675,1000)
        self.assertLess(F(308,100)**2,b)
        self.assertLess(4*F(2,5)*decay(c*c*b/2)*weights(F(3,4))/(c*F(308,100)),
                        F(55,10**6))
        self.assertLess(16*3*750*4*2*decay(F(27,100000)*90**3), F(1,10**8))
        self.assertGreater(F(2077220,10**6)-F(3634242,10**6)/360/10000,
                           F(2077218,10**6))

    def test_pin_images(self):
        """Common envelope and two arm integrals, cart-signed §8."""
        def root(x, upper=False):
            D = 10**8
            return F(isqrt(int(x*D**2))+int(upper),D)

        v, V, p, P = F(96,100), F(104,100), F(49,100), F(51,100)
        H, a, slope = F(22,100), F(163,100), F(79,100)
        b = a+slope+H
        for i in range(8):
            bound = 1/(root(p+v*i/8)+root(p))-2*F(97,100)*p*root(p)/(1+V*(i+1)/8)
            self.assertLess(root(V,True)*bound, H)
        t = F(5,8)
        k = 2*P*root(P,True)*root(V,True)
        # Intercept and slope of tangent of a majorant of -lower in (4).
        self.assertLess(((P+V*t/2)/root(P+V*t)+root(P,True))/root(v)
                        +k*v*t*t/(1+v*t)**2, a)
        self.assertLess(V/(2*root(P+V*t)*root(v))+k/(1+v*t)**2, slope)
        self.assertLess(F(6,100)*root(P,True)/root(v), F(5,100))
        self.assertGreater(a*b, F(1,4))

        # Unnormalized Gaussian integral and density for the shifted moments.
        # At |x|<=6 and for all exponent prefactors below, the degree
        # 110 remainder for exp(-u) is below 10^-35.
        self.assertLess(F(18**111,math.factorial(111)), F(1,10**35))
        @cache
        def sums(u):
            self.assertTrue(0 <= u <= 18)
            z = density = integral = F(1)
            for i in range(1,111):
                z *= -u/i
                density += z
                integral += z/(2*i+1)
            return density, integral

        def term(c,j,end):
            start = max(0,H-c) if c is not None else 0
            mean = H-2*j*a
            l, r = start-mean, end-mean
            fl, il = sums(l*l/2)
            fr, ir = sums(r*r/2)
            i0, i1 = r*ir-l*il, fl-fr
            z = mean+2*j*b
            val = i1+z*i0
            if c is not None:
                i2 = i0+l*fl-r*fr
                val = val*(mean+c-H)+z*i1+i2
            return sums(2*j*a*(H-j*(a-b)))[0]*val

        for c,pay in [(None,F(257,1000)), (F(5,100),F(442,1000))]:
            den = term(c,0,F(6))-F(1,10**24)
            num = sum(term(c,j,b) for j in range(-1,2))+F(1,10**24)
            self.assertTrue(0 < num < den)
            self.assertGreater(1-(num/den)**2, pay)
        # Sine series estimate for narrow wedges.
        self.assertGreater(F(314,100)**2*2,F(197,10))
        self.assertGreater(F(251,100)**2,2*F(22,7))
        self.assertLess(F(22,7)**2,10)
        e = sum(F(197,10)**j/math.factorial(j) for j in range(51))
        self.assertLess(F(4)/e**3,F(1,101))
        self.assertLess(F(251,100)*10*8*F(8,7)*F(101,100)/e,F(1,10**6))

    def test_short_signed_price(self):
        """Absolute maximum bound under upper tests, cart-signed §7."""
        def exp_lower(x):
            return sum(x**j/math.factorial(j) for j in range(45))

        pi_lo, pi_hi = F(314,100), F(22,7)
        a, rate = F(46,100), F(27,10)
        f, slope = F(108,1000), F(19,100)
        self.assertLess(F(3,2)**3/16, a*a)
        # log(9) via the atanh series for log(3).
        self.assertGreater(4*sum(F(1,2)**i/i for i in range(1,12,2)), F(2196,1000))
        self.assertGreater(pi_lo**2*F(2196,1000)/8, rate)
        self.assertGreater(exp_lower(8*rate/(2*a)**2), 10**5)
        self.assertGreater(F(1733,1000)**2, 3)
        self.assertLess(F(2,5)*F(1733,1000)*16/pi_lo**2*F(100000,99999), F(113,100))
        # Chord below x sqrt(t) and the derivative of its survival.
        self.assertGreater(F(1,3)+F(1,162), f*pi_hi)
        self.assertLess(F(398,1000)**2*2*pi_hi, 1)
        self.assertGreater(F(398,1000)*(1-F(1,4)**2/2)/2, slope)
        self.assertLess(2*F(17,100)**2, F(1,4)**2)
        self.assertGreater(F(1,2)+F(17,100)*F(38,100), F(56,100))
        self.assertGreater(F(398,1000)*(1-a*a/2)*F(56,100), slope)
        self.assertGreater(f/(f+slope*a)+2*rate/(2*a)**2, F(20,3))

        n, units, total = 256, 10**11, 0
        for i in range(1,n+1):
            r = a*(1+F(i,n))
            x = a*F(i-1,n)
            bound = F(113,100)*r/(exp_lower(rate/r**2)*(f+slope*x))
            total += (2*i-1)*math.ceil(bound*units)
        self.assertLess(F(total,n*n*units), F(81015,10**6))
        self.assertLess(F(82,1000)*F(3,4), F(63,1000)*(1-F(3,4)**13-F(1,4)**13))
        self.assertGreaterEqual(F(4,3)**16, 1+2*72/F(3,2))

    def test_signed_frontier(self):
        """Two integrated tails for first length below 48, cart-propagation §8."""
        def exp_lower(x):
            return sum(x**k/math.factorial(k) for k in range(17))

        # y=x/(1+sqrt(1-x^2)) for x <= 1/2.
        y = F(27,100)
        self.assertGreater(3*y*y, (1-2*y)**2)
        self.assertGreater(1-y*y, 4*F(23,100))
        # Lower tangent to sqrt(t) * (7/8 + 0.23*(t-6)) at 6.
        z, slope = F(214,100), F(74,100)
        self.assertGreater(6*F(7,8)**2, z*z)
        self.assertGreater(6*(F(23,100)+F(7,8)/12)**2, slope*slope)
        self.assertLess(4*F(2,5)/(slope*(1+z*z)*exp_lower(z*z/2)), F(4,100))
        # Reflected increments on the two half-intervals.
        u = F(28,100)
        x = 2*u*(F(5,8)-u)*24
        ratio = F(3,4)/exp_lower(x/3)
        self.assertLess(ratio, 1)
        self.assertLess(4*35*2*u/(48*(exp_lower(x)-1)*(1-ratio)), F(2,100))

    def test_incident_overlap(self):
        """The two-curve comparison at first length below 48 in cart-barrier.md."""
        floor = F(866,1000)
        self.assertLess(floor**2,F(3,4))
        high,old,osc=F(109,100),F(25,1000),F(28,1000)
        self.assertGreater(1-high/(2*floor),F(37,100))
        self.assertGreater(1-(1+8*osc/floor)/(2*floor),F(27,100))
        self.assertGreater(F(27,400),old+osc)
        # The upper half of the overlap. The least margin is at 1/4.
        h=F(1,4)
        self.assertGreater(1-h*2*(1+2*h*h),0)
        self.assertGreater(F(186,1000),3*F(888,1000)*h*h)
        self.assertGreater(F(37,400)-F(186,1000)*h+F(888,1000)*h**3,old+osc)
        self.assertGreater((floor-high+1)/(2*(1+floor)),F(207,1000))
        self.assertGreater(F(1,2)-high/(4*floor),F(185,1000))
        gap=F(1125,100000)
        self.assertEqual(F(207,4000)-old/2-osc,gap)
        self.assertGreater(F(185,1000)*F(3,4)**2-old*F(3,4)-osc,gap)

        r=F(17,16)
        rate=F(3,10000)
        C=4*(1+1/(r-1))
        self.assertEqual(C,68)

        # Every displayed reciprocal exponential is rounded up.
        @cache
        def decay(x):
            self.assertGreater(x,0)
            n=1
            while x>1:
                n*=2
                x/=2
            p=sum(x**i/math.factorial(i) for i in range(20))
            y=F(1,p)
            while n>1:
                y=F(math.ceil(y*y*10**50),10**50)
                n//=2
            return y

        for T,bound in ((36,F(7,1000)),(38,F(37,100000)),(40,F(15,10**6)),
                        (44,F(94,10**10)),(48,F(15,10**13))):
            cube=T**3
            def series(a,scale=None):
                self.assertGreaterEqual(a,rate)
                x=a*cube
                return decay(x)/(1-decay(x*(scale-1))) if scale else decay(x)
            total=C*series(osc**2/(4*r-2))
            total+=F(3,2)*C*series(old**2*F(4,3)/(4*r-2),r)
            total+=F(3,2)*series(F(3,128)*(high-1)**2*F(4,3)**3,r**3)
            total+=series(F(8,3)*gap**2)
            # Displacements at the creating interval. For i=9 charge
            # all nodes. For i=45 omit the Gaussian record factor.
            tail=0
            for i in range(9,46):
                a=F((i-1)**2,3*10**6) if i>9 else F(0)
                x=a*cube
                prefactor=(F(3*(i-1),4)/((1-decay(x))*(1-F(3,4)*decay(x/3)))
                           if i>9 else F(27,16))
                if i<45:
                    z2=F(cube,4)*(F(1,16)-F(i+1,1000))**2
                    z=F(isqrt(int(z2*10**18)),10**9)
                    self.assertGreater(z,0)
                    prefactor*=F(16,5)/z**3
                    a+=z2/(2*cube)
                tail+=prefactor*series(a)
            total+=2*tail
            # Bias of all strict descendants charged to the separating
            # split, and the independent allowance for absolute search.
            ratio=r*r*decay(rate*cube*(r**3-1))
            self.assertLess(ratio,1)
            scale=F(3635,1000)
            self.assertGreater(scale**3,48)
            err=scale*T*T*(r**3*total/(12*(1-ratio))+36*decay(F(64,100000)*cube))
            self.assertLess(err,bound)

    def test_ancestral_deletion(self):
        """Counting and numerical corollaries of (52) in cart-barrier.md."""
        def exp_lower(x, terms):
            term=total=F(1)
            for i in range(1, terms+1):
                term*=x/i
                total+=term
            return total

        rate=F(27,100000)
        self.assertGreater(F(26,1000)**2/F(5,2),rate)
        self.assertGreater(F(13,1000)**2*4/F(5,2),rate)
        self.assertGreater(F(16,100)**2*F(3,10)**3/F(5,2),rate)
        self.assertGreater(2*F(235,10000)**2/4,rate)
        self.assertGreater(2*F(235,10000)**2*F(4,3)**4/8,rate)
        self.assertEqual(36*(F(35,4)+F(20,3)),555)
        self.assertGreater(rate*48**3/8,F(37,10))
        self.assertGreater(exp_lower(F(37,10),12),40)
        self.assertLess(1+(117+45+555)*F(40,39),750)
        self.assertLess(1+48/(1-F(4,40**2)),50)
        L=F(3634242,10**6)
        self.assertGreater(L**3,48)
        for r,bound in [(48,F(181,10**6)),(64,F(6,10**22)),(96,F(2,10**94))]:
            self.assertLess(50*750*16*L*r*r/3, bound*exp_lower(rate*r**3,400))

        # Keep the near ancestor curves in (60).
        b,d,e=F(175,10000),F(29,100),F(205,10000)
        self.assertGreater(F(23,100)-F(46,100)*d-F(2,100)*d*d-7*b/3-e,F(23,1000))
        self.assertGreater(F(23,100)-F(154,100)*b/d,F(136,1000))
        self.assertLess((6+F(9,4))/d+F(5,4),30)
        for rate0 in [e*e*2/5,b*b*8/15,F(136,1000)**2*d**3*2/5,F(23,1000)**2/3]:
            self.assertGreater(rate0,F(16,100000))
        self.assertGreater(exp_lower(F(7,2),14),32)
        self.assertLess(1+36*F(77,2)*32/31,1500)
        for r,S,m,cap in [(8,64,11,F(105,10**6)),(10,64,11,F(136,10**11)),
                          (12,72,10,F(4,10**17)),(12,80,11,F(7,10**26))]:
            self.assertGreaterEqual(F(4,3)**(m-1),1+F(2*S,r))
            omit=150000*S**2/exp_lower(F(16,100000)*S**3,200)
            sign=576*r**2/exp_lower(F(4096,100000)*r**3,200)
            self.assertLess(L*(omit+sign),cap)

    def test_cap_likelihood(self):
        # Two symmetric Markov arms share a random ordinate at the cut.
        # Rows of K are ordered by monotone likelihood ratio.
        K = ((7,3,1),(2,6,3),(1,3,8))
        sites = range(3)
        paths = list(product(sites, repeat=4))

        def mass(row,x):
            return math.prod(K[i][j] for i,j in zip((1,)+row,row+(x,)))

        z = [sum(mass(r,x) for r in paths) for x in sites]
        cap = sum(t*t for t in z)
        nu = [F(mass(r,2),z[2]) for r in paths]
        xi = [F(sum(z[x]*mass(r,x) for x in sites),cap) for r in paths]
        factors = []
        for wall in paths:
            ok = [all(r[j] <= wall[j] for j in range(4)) for r in paths]
            n = sum(w for w,h in zip(nu,ok) if h)
            q = sum(w for w,h in zip(xi,ok) if h)
            mu = [w*h/n for w,h in zip(nu,ok)]
            best = F(1)
            for a in range(4):
                diff = {}
                for r,w,v in zip(paths,mu,nu):
                    diff[r[a:]] = diff.get(r[a:],0)+w-v
                delta = sum(abs(d) for d in diff.values())/2
                for t in (0,1):
                    p,l,u = (sum(w for w,r in zip(ws,paths) if r[a]>t)
                             for ws in (nu,xi,mu))
                    best = max(best, 1+(p-l)*delta,
                               1+(p-l)*(p-u)/(p*(1-p)))
            self.assertLessEqual(n*best,q)
            factors.append(([sum(mass(r,x) for r,h in zip(paths,ok) if h)
                             for x in sites],n*best))
        for (l,u),(r,v) in product(factors,repeat=2):
            self.assertLessEqual(cap*u*v, sum(x*y for x,y in zip(l,r)))

    def test_average_midpoint_increase(self):
        # cart-walls.md, uniform debit over all winning pins.
        from barrier import mills_ratio, R, PHI, P, M, N, up
        total = 0
        T = 4096
        for k in range(4*T):
            i = isqrt(isqrt(R**4*121*k**3//(16*T**3)))
            if not i:
                total += P
                continue
            self.assertLess(i,6*R)
            factor = (2*mills_ratio(i,True)+mills_ratio(i//4,True)
                      - mills_ratio(up(9*(i+1),4),False))
            self.assertGreater(factor,0)
            p = max(0,P-up(399*(PHI[i*(M*N//R)]+2)*factor,1000*P))
            total += P-p*p//P
        self.assertEqual(total,33945421705)
        self.assertLess(F(total,P*T)+F(1,10**5),F(829,1000))

        def inverse_exp(x):
            return 1/sum(x**j/math.factorial(j) for j in range(64))

        self.assertLess(F(2,3)*inverse_exp(F(12)),F(1,10**5))
        # For l>=6 the saturation remainder is at most 10^-5.
        self.assertLess(F(5,18)*inverse_exp(F(9*6**3,100)),F(1,10**5))
        def verify(frac, near, target):
            a = 1+F(isqrt(int(10**12*(1-frac**2))),10**6)
            c = F(15,64)*(1-frac/a)**2
            tail = 0 if not near else F(208,near)*inverse_exp(F(near**3,1664))
            budget = target-tail-F(1,10**5)
            self.assertGreater(budget,0)
            self.assertLess(169*F(829,1000)**3,c*budget**3)
        verify(F(1,2),0,F(916,100))
        for length, near, cents in [(96,20,885), (128,20,844), (192,21,808),
                                    (256,21,792), (384,22,776), (512,22,768),
                                    (768,23,760), (1024,23,756), (2048,24,750)]:
            verify(F(2*near,length),near,F(cents,100))

    def test_quarter_thresholds(self):
        # cart-barrier.md, "The two optimal quarter tests".
        def atan(m, terms):
            return sum(F((-1)**i,(2*i+1)*m**(2*i+1)) for i in range(terms))
        plo = 16*atan(5,20)-4*atan(239,7)
        phi = 16*atan(5,21)-4*atan(239,6)
        def inverse_root(k):
            grid = 10**18
            low = F(isqrt(int(grid**2/(k*phi))), grid)
            high = low+F(1,grid)
            self.assertGreater(k*plo*high**2,1)
            return low, high
        asin = sum(F(math.comb(2*i,i),4**i*(2*i+1)*3**(2*i+1))
                   for i in range(25))
        initial = F(1,4)+asin/(2*phi), F(1,4)+(asin+F(1,9**25))/(2*plo)
        g,r,s = (inverse_root(k) for k in [6,3,12])
        def normal(t, i):
            # Integrate the lower polynomials for i=0, upper for i=1.
            def coeff(x):
                return [(-x)**j/math.factorial(j) for j in range(26+i)]
            a,b = coeff(8*t*t/3),coeff(4*t*t/3)
            def integral(p):
                return sum(v/(2*j+1) for j,v in enumerate(p))
            mix = sum(x*y/((2*j+1)*(2*j+2*k+2))
                      for k,x in enumerate(a) for j,y in enumerate(b))
            p = initial[i]+8*t*g[i]*(integral(a)/2+2*t*r[i]*mix)
            return p, 4*g[i]*sum(a), F(1,2)+2*t*r[i]*integral(b), s[i]*sum(b)

        def value(t, eta):
            low,high = normal(t,0), normal(t,1)
            self.assertTrue(all(0 < a <= b for a,b in zip(low,high)))
            m = 4*t/3
            self.assertTrue(t < 1 and m > eta)
            gap = [box[1]*((m-eta)*box[2]-other[3])/(2*other[0])
                   for box,other in [(low,high),(high,low)]]
            self.assertGreater(gap[0],0)
            risk = 1-gap[1],1-gap[0]
            face = [F(2,3)+m*(m-eta)-(m+2*t-eta)*box[3]/other[2]
                    for box,other in [(high,low),(low,high)]]
            return risk,face
        for eta, threshold, price in [
                (F(0),5056270661,87578101), (F(1,4),6158014183,92542010),
                (F(1,2),7332716657,95889690), (F(1),9938727618,99106526)]:
            lo,hi = F(threshold,10**10), F(threshold+1,10**10)
            a,f = value(lo,eta)
            b,h = value(hi,eta)
            self.assertLess(f[1],a[0])
            self.assertGreater(h[0],b[1])
            # The optimal risk is the boundary value. On this interval
            # the tilted normal face mean at a fixed sum cutoff increases
            # near the root. Instead of relying on that, enclose the formula
            # with the density ratio bracketed by monotonicity alone.
            u,v = normal(lo,0),normal(hi,1)
            zmin,zmax = normal(hi,0)[3]/v[2],normal(lo,1)[3]/u[2]
            l,r0 = 4*lo/3,4*hi/3
            self.assertGreater(F(2,3)+l*(l-eta)-(r0+2*hi-eta)*zmax,F(price,10**8))
            self.assertLess(F(2,3)+r0*(r0-eta)-(l+2*lo-eta)*zmin,F(price+1,10**8))

    def test_frontier_contact(self):
        # cart-walls.md (89), (94)-(96). Bounds for R(x)=Phi(-x)/phi(x).
        def atan(m, terms):
            return sum(F((-1)**i,(2*i+1)*m**(2*i+1)) for i in range(terms))
        p_lo = 16*atan(5,20)-4*atan(239,7)
        p_hi = 16*atan(5,21)-4*atan(239,6)
        self.assertLess((p_hi/8)**3 * F(12,5)**6/6, F(1116,1000)**6)
        scale = 10**17
        c = F(isqrt(int(p_lo*scale**2/2)),scale)
        self.assertLess(p_hi,2*(c+F(1,scale))**2)
        def mills(x):
            self.assertLess(abs(x),4)
            even,odd = F(1),x
            y = F(0)
            for i in range(64):
                y += c*even-odd
                even *= x*x/(2*i+2)
                odd *= x*x/(2*i+3)
            # Geometric ratio <=1/8 after the 64 pairs. The error
            # of c at every even order gets multiplier exp(x^2/2)<3^8.
            err = 2*(2*even+abs(odd))+F(3**8,scale)
            return y-err,y+err

        def extra(m, j):
            r = F(j,32)
            h = r*r
            self.assertLess(h,30)
            d = m+4*F(222,1000)*h/(1+h/30)**2
            self.assertGreater(d,0)
            x,y = -m*r,(2*d-m)*r
            a,b = mills(x),mills(y)
            den = min(y*t for t in b)-max(x*t for t in a)
            num = max(u+v-(x+y)*(1-y*v) for u in a for v in b)
            self.assertGreater(den,0)
            self.assertGreater(num,0)
            return r*num/den

        hh = F(998,1000)
        self.assertLess(hh**2,1-F(1,16)**2)
        self.assertLess(F(866,1000)**2,F(3,4))
        self.assertGreater(F(1,2)-(1+F(2,128))/
            (2*hh*(1-F(1,32)+hh*F(866,1000))), F(222,1000))
        self.assertLess(2/(8*hh),F(251,1000))
        for z,k,cap in [(F(-251,1000),38,F(608,100)), (F(0),35,F(494,100))]:
            for i in range(32):
                a = extra(z-F(i+1,32), k+1+3*i//8)
                b = extra(z+F(i,32), k-i//3)
                self.assertLess(a+b,cap)

    def test_cone_prices(self):
        # cart-barrier.md, dilation towards the nonpositive cone.
        def atan(m, terms):
            return sum(F((-1)**i,(2*i+1)*m**(2*i+1)) for i in range(terms))
        plo = 16*atan(5,20)-4*atan(239,7)
        phi = 16*atan(5,21)-4*atan(239,6)
        grid = 10**18
        g = F(isqrt(int(grid**2/(2*phi))),grid)
        G = g+F(1,grid)
        self.assertGreater(2*plo*G**2,1)

        def normal(x):
            y = -x*x/2
            f = [y**j/math.factorial(j) for j in range(51)]
            integral = [v/(2*j+1) for j,v in enumerate(f)]
            p = sum(integral[:-1])*g
            P = sum(integral)*G
            return (F(1,2)+min(x*p,x*P), F(1,2)+max(x*p,x*P),
                    g*sum(f[:-1]), G*sum(f))

        rows = [
            (2, 0, 8399236754, 294529),
            (4, -6744897502, 3767417194, 603958),
            (8, -11503493804, 657952796, 919984),
            (16, -15341205444, -1770242331, 1240239),
            (32, -18627318675, -3800879715, 1563536),
            (64, -21538746941, -5567116816, 1889160),
            (128, -24175590163, -7143022347, 2216641),
            (256, -26600674687, -8574402695, 2545646),
            (1024, -30972690782, -11116398158, 3207305)
        ]
        for n,a,t,loss in rows:
            a,t = F(a,10**10),F(t,10**10)
            self.assertLessEqual(normal(a)[1],F(1,n))
            p,P,f,h = normal(t)
            self.assertTrue(0 < p <= P and 0 < f <= h and t > a)
            self.assertLess((t-a)*(t+h/p),1)
            self.assertGreater(t+f/P,0)
            self.assertLess((h/p)/(t+f/P),F(loss,10**6))

    def test_knot_prices(self):
        # cart-barrier.md (8)-(10). Use a lower bound on pi from
        # the alternating series in Machin's formula.
        def atan(m, terms):
            return sum(F((-1)**i,(2*i+1)*m**(2*i+1)) for i in range(terms))
        pi = 16*atan(5,16)-4*atan(239,5)
        self.assertGreater(pi,F(3141592653589793,10**15))
        def radial(k, d):
            if k<=d:
                return F(0)
            a = (k-d)/2
            h = F(k,2)
            if k%2:
                root = 1+isqrt(int(a*10**32/pi))
                self.assertGreater(F(root**2,10**32)*pi,a)
                e = (F(root,10**16)*a**(k//2) /
                     math.prod(F(j,2) for j in range(1,k,2)))
            else:
                e = a**(k//2)/math.factorial(k//2-1)
            # Integrate the Taylor upper polynomial of even order.
            v = F(0)
            for j in reversed(range(129)):
                v = 1/((h+j)*(h+j+1))-v*a/(j+1)
            self.assertGreater(v,0)
            return 2*a*e*v

        bounds = {2:294529,4:653153,8:1133572,
                  16:1724097,32:2405524,64:3144029}
        weights = [F(1)]
        for n in range(2,65):
            weights.append(F(0))
            for j in reversed(range(1,n)):
                weights[j] += weights[j-1]/(n-1)
            self.assertEqual(sum(weights),n)
            if n in bounds:
                d = F(bounds[n],10**6)
                debit = sum(p*radial(j,d) for j,p in enumerate(weights) if j)
                self.assertLess(debit,d)
        # At n=2 the positive-radius acceptance rule is attainable.
        # Reversing the estimate with its odd polynomial gives the
        # opposite comparison, equivalently integrate a normal density.
        def integral(d):
            e = 1-d
            x = isqrt(int(e*10**32))
            self.assertLessEqual(F(x*x,10**32),e)
            s = sum((-e/2)**j/math.factorial(j)*F(2,(2*j+1)*(2*j+3))
                    for j in range(16))
            self.assertGreater(s,0)
            self.assertLess(F(79788455,10**8)**2*(16*atan(5,17)-4*atan(239,4)),2)
            return F(79788455,10**8)*e*F(x,10**16)*s
        self.assertGreater(integral(F(294528,10**6)),F(294528,10**6))

    def test_two_ends(self):
        # Equations (82)-(85). Rational estimates in each box.
        def lo(x):
            return F(isqrt(int(10**14*x)),10**7)

        def hi(x):
            return lo(x)+F(1,10**7)

        pi, pi_upper = F(3141,1000), F(355,113)
        e = sum(F(1,math.factorial(j)) for j in range(9))+F(10,9*math.factorial(9))
        K = F(246,1000)
        self.assertGreater(12/(pi_upper**2*e**3), K*K)
        self.assertGreater(F(627,1000)**2, pi_upper/8)
        edge = F(399,1000)
        self.assertGreater(2*pi*edge**2, 1)
        self.assertGreater(2*F(8,10)*F(7,10)*F(138,100)**2*2*F(19,10)*F(7,10)**3,
                           F(22,10))
        self.assertLess(F(82,100)**2, 1-F(16,25)*F(51,100))
        t, c, R = F(16,25), F(11,20), F(144,100)
        n = 64
        for i in range(n):
            p = F(49,100)+F(i,50*n)
            P = p+F(1,50*n)
            h = F(3,4)/hi(4*P-1)
            H = F(3,4)/lo(4*p-1)
            k = hi(1-h*h)
            g = 1-lo(2*(1-H))*(1+(1-H)/12)/pi_upper
            X = lo(1/t-P)+lo(1-P)
            self.assertGreater(1/X-2*p*lo(p)*t, 0)
            r = 1/(4*p)
            self.assertLess(r,c)
            L = lo(1-P)*(c-r)*2/(1-r)
            price = F(627,1000)/L+5*R**2*hi(c/(1-c))/(K*lo(1-P))
            self.assertLess(price, 71)
            for j in range(n):
                z = F(1,20)+F(j,20*n)
                Z = z+F(1,20*n)
                a = (hi(P)/4-z*lo(1-P))/lo(4*p-1)
                f = F(21,10)*(1/X-2*p*lo(p)*t)+Z/X
                b = 3*f/4
                bound = (k/pi + H*g + (1+H)*edge*(a+b)
                         + k*edge**2*(a*a+b*b) + a*b*(g+edge*(a+b)))/h
                self.assertLess(bound,R)

    def test_three_payments(self):
        unit, n = 10**9, 500
        self.assertEqual(unit % (n*n), 0)
        self.assertEqual(unit % 250, 0)

        def profile(v, prices=lambda a: 0):
            # Construct an a >= 0 with q + a' - za + prices(a) >= v.
            # Levels, q and prices are all in billionths.
            b = peak = 0
            self.assertLessEqual(v, 4*unit)  # zero extension outside [-2,4]
            for i in range(-2*n, 4*n):
                t = i + 1
                q = min((5*n//2)**2, i*i, t*t) * (unit//(n*n))
                # Round h upwards, then check the lower price over
                # the whole segment. A decrease of c is strict.
                c = prices(b)
                while True:
                    y = b*n*n + (v-c-q)*n
                    h = max(0, -(-(y+t*b)//(n*n)), -(-y//(n*n-t)))
                    m = prices(min(b,h))
                    if m >= c:
                        break
                    c = m
                self.assertGreaterEqual(q*n + (h-b)*n*n - max(t*b,t*h)
                                        + prices(min(b,h))*n, v*n)
                self.assertGreaterEqual(h, 0)
                peak = max(peak,h)
                b = h
            self.assertEqual(b, 0)
            return peak

        step = unit//250
        peaks = [profile(j*step) for j in range(170)]
        self.assertEqual(peaks, sorted(peaks))
        self.assertEqual(peaks[0], 0)

        def theta(q):
            # Argument in 64ths, result rounded down to thousandths.
            t = isqrt((64+3*q)*10**6//64) - isqrt(3*q*10**6//64) - 1
            self.assertTrue(0 < t < 1000)
            self.assertLessEqual(12*q*t*t*10**6, 64*(10**6-t*t)**2)
            return t

        pairs = [(theta(64-p),theta(p+1)) for p in range(16,32)]

        def parent(floor, target):
            @cache
            def prices(b):
                def child(t):
                    j = bisect_right(peaks, t*b//1000) - 1
                    return max(floor, j*step)
                return min(child(l)+child(r) for l,r in pairs)
            return profile(target, prices)

        self.assertEqual(parent(0, 1260000000), 1994141175)
        self.assertEqual(parent(325000000, 1400000000), 1997246167)
        self.assertLess(1997246167, 2*unit)
        self.assertGreaterEqual(34**3, 64*96*25//4)
        self.assertGreaterEqual(3*21**3, 64*64*25//4)


if __name__ == '__main__':
    unittest.main()
