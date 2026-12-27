// Included inside the sweep's anonymous namespace after Piece and Pieces.
// Locate potential winners in time before spending work on scale bisection.
struct Peaks {
    Search& s;
    const Node& n;
    Bounds len, slope, centreW, ell2;
    Tick lo,hi,il,ir;
    struct Site {
        Tick t=0;
        double w=0, value=-INFINITY;
        bool valid() const { return value>-INFINITY; }
    };
    struct Peak {
        End at;
        Site z;
    };
    std::vector<Peak> peaks;
    Peaks(Search& search,const Node& node) : s(search),n(node) {
        len=s.length(n);
        slope=(n.b.w-n.a.w)/len;
        centreW=(n.a.w+n.b.w)*point(.5);
        ell2=len*len;
        lo=n.a.lo+(n.b.lo-n.a.lo)/4;
        hi=n.b.hi-(n.b.hi-n.a.hi)/4;
        il=n.a.hi+(n.b.hi-n.a.hi+3)/4;
        ir=n.b.lo-(n.b.lo-n.a.lo+3)/4;
    }

    // Only ranking uses an approximate score.
    void offer(Site& z,Tick t,double w,double lambda) const {
        if (t<il || t>ir) return;
        double d=s.offset(n,t,t).mid(), v=std::sqrt(1-4*sq(d/len.mid()));
        double value=(w-centreW.mid()-d*slope.mid())/v-lambda*sq(d)/(2*(1+v));
        value=std::max(value,-lambda*sq(len.mid())*.25-value);
        if (value>z.value) z={t,w,value};
    }
    struct Test {
        Bounds f;
        double pos,neg;
    };
    // A single range for the coefficient of x-z on a group of time cells.
    Test compare(const Site& z, Tick a,Tick b,Bounds lambda) const {
        Bounds dz=s.offset(n,z.t,z.t), vz=Search::geom(dz/len);
        Bounds noise=(observed(z.w)-centreW-dz*slope)/vz;
        Bounds H=lambda*ell2*vz*point(.125)+noise;
        Bounds d=s.offset(n,a,b), v=Search::geom(d/len);
        Bounds f=(d+dz)*((point(4)*noise/ell2-lambda*v*point(.5))/(v+vz))-slope;
        return {f,down(2*v.lo*std::max(0.,-H.hi)),down(2*v.lo*std::max(0.,H.lo))};
    }
    bool possible(const Cell& c,Tick width,const Site& z,const Test& test,double margin) const {
        double pa=(c.t-z.t)*s.tick,pb=(c.t+width-z.t)*s.tick;
        Bounds a=point(c.a-z.w)+pad(pa,pa)*test.f;
        Bounds b=point(c.b-z.w)+pad(pb,pb)*test.f;
        return up(std::max(a.hi,b.hi)+margin)>=test.pos ||
               up(std::max(-a.lo,-b.lo)+margin)>=test.neg;
    }
    struct Line {
        Site site;
        double m,b;
    };
    struct Span {
        Line line;
        Bounds param;
    };
    std::vector<Line> lines;
    std::vector<Span> envelope;
    void add(Tick t,double w) {
        if (t<il || t>ir) return;
        double d=s.offset(n,t,t).mid(), v=std::sqrt(1-4*sq(d/len.mid()));
        double b=(w-centreW.mid()-d*slope.mid())/v;
        double m=-sq(d)/(2*(1+v));
        Site z{t,w,0};
        lines.push_back({z,m,b});
        if (len.lo<64) lines.push_back({z,-sq(len.mid())*.25-m,-b});
    }
    Line best(double r) const {
        Line z=lines.front();
        double value=z.m*r+z.b;
        for (auto& l:lines) {
            double y=l.m*r+l.b;
            if (y>value) { z=l; value=y; }
        }
        return z;
    }
    void build(Line a,Line b,Bounds lambda,int depth) {
        if (a.site.t==b.site.t || depth>=5 || a.m>=b.m) {
            envelope.push_back({a,lambda});
            return;
        }
        double r=(a.b-b.b)/(b.m-a.m);
        if (!(lambda.lo<r && r<lambda.hi)) {
            envelope.push_back({a,lambda});
            return;
        }
        Line z=best(r);
        if (z.site.t==a.site.t || z.site.t==b.site.t) {
            envelope.push_back({a,{lambda.lo,r}});
            envelope.push_back({b,{r,lambda.hi}});
        } else {
            build(a,z,{lambda.lo,r},depth+1);
            build(z,b,{r,lambda.hi},depth+1);
        }
    }
    bool scan(Bounds lambda) {
        ++s.result.cuts;
        if (s.result.exhausted || len.lo<=0 || len.hi>1.02*len.lo || il>ir) return false;
        auto& tree=s.tree;
        auto& now=s.now;
        auto& next=s.next;
        now.clear();
        now.push_back(0);

        for (int level=0;level<=s.depth;++level) {
            if (now.empty() || now.size()>2048) return false;
            Tick width=endTick>>level;
            double margin=up(band*s.sd[level]+3*pathError);
            lines.clear();
            for (auto& h:envelope) add(h.line.site.t,h.line.site.w);
            Tick prev=-1;
            for (int k:now) {
                const Cell& c=tree[k];
                if (prev!=c.t) add(c.t,c.a);
                add(c.t+width,c.b);
                prev=c.t+width;
            }
            envelope.clear();
            if (!lines.empty()) build(best(lambda.lo),best(lambda.hi),lambda,0);
            next.clear();
            size_t i=0;
            while (i<now.size()) {
                size_t h=i+1;
                Tick a=tree[now[i]].t;
                while (h<now.size() && tree[now[h]].t-a<16.*width) ++h;
                Tick b=tree[now[h-1]].t+width;
                Tick x=std::max(a,lo), y=std::min(b,hi);
                if (x>y) { i=h; continue; }
                // For a positive witness, -S(x) can beat H only if
                // S(x)+H <= 0 at the left endpoint (and conversely
                // for a negative witness at the right endpoint).
                std::array<Test,32> tests,edge;
                for (size_t q=0;q<envelope.size();++q) {
                    auto& h=envelope[q];
                    tests[q]=compare(h.line.site,x,y,h.param);
                    if (len.lo<128)
                        edge[q]=compare(h.line.site,x,y,point(tests[q].neg>0 ? h.param.lo : h.param.hi));
                }
                // A witness close in time controls uncertainty in a
                // shared endpoint height when opposite signs nearly tie.
                Site near;
                Test local{};
                if (envelope.size()>1) {
                    near=envelope.front().line.site;
                    for (auto& h:envelope)
                        if (std::abs(h.line.site.t-a)<std::abs(near.t-a)) near=h.line.site;
                    local=compare(near,x,y,lambda);
                }
                for (;i<h;++i) {
                    int k=now[i];
                    Cell c=tree[k];
                    Tick u=c.t,v=u+width;
                    if (v<lo || hi<u) continue;
                    if (near.valid() && !possible(c,width,near,local,margin)) continue;
                    bool keep=envelope.empty();
                    for (size_t q=0;q<envelope.size();++q) {
                        auto& z=envelope[q].line.site;
                        auto& test=tests[q];
                        if (!possible(c,width,z,test,margin)) continue;
                        if (len.lo<128) {
                            Test same=test;
                            if (test.neg>0) same.neg=INFINITY;
                            else if (test.pos>0) same.pos=INFINITY;
                            if (!possible(c,width,z,same,margin) &&
                                !possible(c,width,z,edge[q],margin)) continue;
                        }
                        keep=true;
                        break;
                    }
                    if (!keep) continue;
                    if (level==s.depth) {
                        if (peaks.empty() || v-peaks.back().at.lo>1000000)
                            peaks.push_back({{std::max(lo,u),0,{INFINITY,-INFINITY}},{}});
                        Peak& p=peaks.back();
                        p.at.hi=std::min(v,hi);
                        p.at.w.lo=std::min(p.at.w.lo,down(std::min(c.a,c.b)-margin));
                        p.at.w.hi=std::max(p.at.w.hi,up(std::max(c.a,c.b)+margin));
                        offer(p.z,u,c.a,lambda.mid());
                        offer(p.z,v,c.b,lambda.mid());
                        continue;
                    }
                    if (c.child<0) {
                        if (int(tree.size())>=2*s.budget+1) {
                            s.result.exhausted=true;
                            return false;
                        }
                        double m=(c.a+c.b)*.5+.5*s.sd[level]*s.normal(s.rng);
                        tree[k].child=c.child=int(tree.size());
                        tree.push_back({u,c.a,m});
                        tree.push_back({u+width/2,m,c.b});
                    }
                    next.push_back(c.child);
                    next.push_back(c.child+1);
                }
            }
            now.swap(next);
        }
        return !peaks.empty();
    }

    Cut enclose(End out) const {
        if ((out.hi-out.lo)*s.tick>0.001*len.lo) return {};
        Bounds left=s.length({n.a,out}),right=s.length({out,n.b});
        if (left.lo<=0 || right.lo<=0) return {};
        Bounds res=out.w-centreW-s.offset(n,out.lo,out.hi)*slope;
        Bounds var=left*right/len;
        return {true,out,std::max(0.,down(sq(res.near())/var.hi)),up(sq(res.mag())/var.lo),
                down(len.lo*left.lo*right.lo/4)};
    }

    // Test both signs against ONE signed witness at the two parameter
    // ends. Each difference is affine at fixed reference endpoints.
    bool loses(const End& e,const Site& z,Bounds lambda) const {
        Bounds d=s.offset(n,z.t,z.t), v=Search::geom(d/len);
        Bounds noise=(observed(z.w)-centreW-d*slope)/v;
        Bounds H=lambda*ell2*v*point(.125)+noise;
        if (H.lo<=0 && H.hi>=0) return false;
        Bounds delta=pad((e.lo-z.t)*s.tick,(e.hi-z.t)*s.tick);
        for (double r:{lambda.lo,lambda.hi}) {
            Test test=compare(z,e.lo,e.hi,point(r));
            Bounds D=e.w-observed(z.w)+delta*test.f;
            if (D.hi>=test.pos || -D.lo>=test.neg) return false;
        }
        return true;
    }
    // Return consecutive ranges with the same enclosure. A failed
    // enclosure occupies its own range, so pricing never crosses gaps.
    void split(int i,int j,Pieces& out,int& forks,int& merges) const {
        Bounds lambda=pad(power(scale(i)),power(scale(j)));
        Site z;
        if (peaks.size()>1)
            for (auto& p:peaks) if (p.z.valid()) offer(z,p.z.t,p.z.w,lambda.mid());
        End e{endTick,0,{INFINITY,-INFINITY}};
        int hits=0;
        for (auto& p:peaks) {
            if (z.valid() && loses(p.at,z,lambda)) continue;
            ++hits;
            e.lo=std::min(e.lo,p.at.lo);
            e.hi=std::max(e.hi,p.at.hi);
            e.w.lo=std::min(e.w.lo,p.at.w.lo);
            e.w.hi=std::max(e.w.hi,p.at.w.hi);
        }
        if (hits>1 && (e.hi-e.lo)*s.tick>1e-5 && i+1<j) {
            int m=(i+j)/2;
            ++forks;
            split(i,m,out,forks,merges);
            split(m,j,out,forks,merges);
            return;
        }
        Cut c=hits && (e.hi-e.lo)*s.tick<=1e-4 ? enclose(e) : Cut{};
        if (!c.found) ++s.result.unresolved;
        if (!out.empty()) {
            auto& q=out.back();
            if ((!c.found && !q.cut.found) ||
                (c.found && q.cut.found && e.lo==q.cut.at.lo && e.hi==q.cut.at.hi)) {
                ++merges;
                q.cut.at.w={std::min(q.cut.at.w.lo,c.at.w.lo),std::max(q.cut.at.w.hi,c.at.w.hi)};
                q.cut.noiseLo=std::min(q.cut.noiseLo,c.noiseLo);
                q.cut.noiseHi=std::max(q.cut.noiseHi,c.noiseHi);
                q.cut.gainLo=std::min(q.cut.gainLo,c.gainLo);
                q.j=j;
                return;
            }
        }
        out.push_back({i,j,c});
    }
};
