"""Run string_rule.cpp for all settings (ten minutes on four cores) and print the table.
Usage: python3 string_rule.py [directory with finished csv files]"""
import csv,math,os,subprocess,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
S=((1000,400),(10000,200),(100000,20))
here=os.path.dirname(os.path.abspath(__file__))
A="linear exponential normal laplace cosine wave bimodal kinks".split();D=A+"uniform steps plateau bump".split()
dat=sys.argv[1] if len(sys.argv)>1 else tempfile.mkdtemp()
if len(sys.argv)<2:
  subprocess.check_call(["g++","-O2","-std=c++17",here+"/string_rule.cpp","-o",dat+"/r"])
  run=lambda j:subprocess.check_call([dat+"/r",j[0],str(j[1]),str(j[2]),dat,"22"])
  with ThreadPoolExecutor(os.cpu_count()) as e:list(e.map(run,[(d,n,r) for n,r in S[::-1] for d in D]))
nm=["oracle"]+[a+b for b in(" c=1"," c=12") for a in("string","cosine","mean","steeper","choice")]
for n,r in S:
  R={}
  for d in D:
    for x in csv.reader(open(f"{dat}/{d}_{n}.csv")):R.setdefault((x[3],d),[]).append(float(x[4]))
  m={k:sum(v)/len(v) for k,v in R.items()}
  print(f"\nn = {n}, {r} samples: n^(2/3) mean loss; last two columns: geometric mean and maximum of loss / oracle over the first eight")
  print(" "*12,*["%8s"%d[:8] for d in D],"    mean     max")
  for k in nm:
    q=[m[k,d]/m["oracle",d] for d in A];print("%-12s"%k,*["%8.3f"%m[k,d] for d in D],"%8.2f%8.2f"%(math.exp(sum(map(math.log,q))/8),max(q)))
