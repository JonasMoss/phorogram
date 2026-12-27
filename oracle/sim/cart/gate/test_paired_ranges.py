"""Checks for the paired long-root calculation, independent of its minima."""
import math
import unittest

import numpy as np

import paired_ranges as p
import ranges as r


class Endpoints(unittest.TestCase):
    def test_remote_rounding(self):
        for lo,hi in [((1,4),(1,3)), ((487,1025),(488,1024)),
                      ((1,2),(1,2)), ((2,3),(3,4))]:
            ids = p.remote(lo,hi)
            self.assertTrue((ids[p.FREE]==p.FREE).all())
            self.assertTrue((ids[:,0]==p.FREE).all())
            self.assertTrue((np.diff(ids,axis=0)>=0).all())
            self.assertTrue((np.diff(ids,axis=1)<=0).all())
            for h,H in enumerate(r.WALLS):
                for m,t in enumerate(range(-2*p.Q,3*p.Q+1),1):
                    # Bound each term separately with real square roots.
                    a,b = lo[0]/lo[1],hi[0]/hi[1]
                    target = H*math.sqrt(a if H<0 else b)
                    target -= t*r.D*math.sqrt(1-(a if t<0 else b))/(2*p.Q)
                    index = ids[h,m]
                    if index!=p.FREE:
                        self.assertGreaterEqual(r.WALLS[index]+1e-12,target)
                    if index:
                        self.assertLess(r.WALLS[index-1],target+0.01)

    def test_relax_both_coordinates(self):
        data = np.array([[1,0,7],[0,9,2],[7,2,3]])
        values = p.relax(data)
        for h in range(3):
            for k in range(3):
                self.assertEqual(values[h,k],data[h:,k:].max())

    def test_shared_bin_and_orientation(self):
        i = 1101
        # Vary costs with both endpoints and length. Below LOW both lines
        # are ignored, as they are in the unrestricted recursion.
        length = np.arange(i,dtype=np.int64)
        raw = length**3*r.U//2
        bonus = np.arange(p.FREE,-1,-1,dtype=np.int64)
        extra = bonus[:,None]+bonus[None,:]
        table = raw[:,None,None]+(length[:,None,None] % 19+1)*extra*10**9
        table[:r.LOW] = raw[:r.LOW,None,None]
        result = p.grouped(i,table)
        self.assertTrue(np.array_equal(result,result.swapaxes(1,2)))
        states = table[:,:,p.FREE].tolist()
        original = r.floors(i,raw.tolist(),states,True,p.Q)
        free = result[:,p.FREE,p.FREE,:].tolist()
        self.assertEqual(p.bounds(i,original[0]+original[1],free),original)

        # Enumerate both physical directions separately at one displacement.
        d = 1
        h,k = 0,8
        direct = [10*i**3*r.U]*p.BINS
        for j in range(i//4,i//2+1):
            if max(0,(i-2*(j+1))*r.GROUPS//i)!=d:
                continue
            left,right = p.children(i,j,table)
            for m in range(p.BINS):
                for a,b in [(h,k),(k,h)]:
                    direct[m] = min(direct[m],int(left[a,m])+int(right[b,m]))
        self.assertEqual(result[d,h,k].tolist(),direct)

    def test_nonmonotone_negative_floor_and_radii(self):
        i = 924
        scale = i**3*r.U
        # Make a far negative bin cheaper than both bins touching zero.
        row = [scale//4]*p.BINS
        row[4] = scale//8
        row[2*p.Q+6] = scale//8-r.UNIT//16
        regions = [row]
        base,cap,_ = p.bounds(i,scale,regions)
        self.assertEqual(base,scale//8)
        neg,pos = r.radii(i,base,cap,regions,p.Q)
        self.assertEqual(pos,sorted(pos))
        # Check every feasible bin, including the fractional final layer.
        for n,(v,w) in enumerate(zip(neg,pos),1):
            for m,cost in enumerate(row):
                t = 2*p.Q-m if m<=2*p.Q else m-2*p.Q-1
                available = min(n*n*scale,cap*r.K**2)+(base-cost)*r.K**2
                if available<=t*t*r.UNIT*r.K**2//p.Q**2:
                    continue
                outer = scale if m in (0,p.BINS-1) else (t+1)**2*r.UNIT//p.Q**2
                radius = v if m<=2*p.Q else w
                self.assertLessEqual(min(outer*r.K**2,available),radius**2*scale)


if __name__=='__main__':
    unittest.main()
