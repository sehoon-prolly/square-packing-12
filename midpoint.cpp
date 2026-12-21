// Independent midpoint check for D4 symmetric, integer weighted point files.
// Compile with -ftrapv. Units of both rotated coordinates are 1/(2*g*D).
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <thread>
#include <vector>

using namespace std;
using Z = __int128_t;
using Int = int64_t;
struct Point { Int x, y, weight; };
struct Event { Z x; int bottom, top; Int weight; };

struct Minimum {
    int base = 1;
    vector<Int> val, tag;
    explicit Minimum(int n) {
        while (base<n) base*=2;
        val.assign(2*base,0);
        tag.assign(2*base,0);
    }
    void increment(int i, Int w) {
        tag[i]+=w;
        val[i]+=w;
    }
    void pull(int i) {
        val[i]=tag[i]+min(val[2*i],val[2*i+1]);
    }
    // Half-open index ranges. Nodes include their own tags but not ancestors.
    void add(int a, int b, Int w) {
        int l=a+base, r=b+base;
        while (l<r) {
            if (l&1) increment(l++,w);
            if (r&1) increment(--r,w);
            l/=2; r/=2;
        }
        for(l=(a+base)/2,r=(b-1+base)/2; l; l/=2,r/=2) {
            pull(l);
            if (r!=l) pull(r);
        }
    }
    bool enough(int a,int b,Int need,int i,int lo,int hi) const {
        if (b<=lo || hi<=a || val[i]>=need) return true;
        if (a<=lo && hi<=b) return false;
        int mid=(lo+hi)/2;
        return enough(a,b,need-tag[i],2*i,lo,mid) &&
               enough(a,b,need-tag[i],2*i+1,mid,hi);
    }
};

struct Certificate {
    Int side, d, w;
    vector<Point> points;
    bool read(istream &in) {
        Int den,m;
        if (!(in>>side>>den>>d>>w>>m) || d!=den || d<1 || d>10000000 ||
            side<=2*d || side>4*d || w<=0 || w>10000000000LL || m<1 || m>50000)
            return false;
        map<pair<Int,Int>,Int> weights;
        Int total=0;
        for (int i=0;i<m;++i) {
            Int x,y,z;
            if (!(in>>x>>y>>z) || x<0 || y<0 || x>side || y>side || z<0 || z>12*w)
                return false;
            weights[{x,y}]+=z;
            total+=z;
        }
        string rest;
        if (in>>rest || total>=12*w) return false;
        for (const auto &[p,z]:weights) {
            auto [x,y]=p;
            for (auto key:{make_pair(y,x),make_pair(side-x,y)}) {
                if (!weights.count(key) || weights.at(key)!=z) return false;
            }
            // Rotate the centre to the lower-left quadrant. The bounding
            // half-width is at most 1, even before shrinking.
            if (z && 2*x<=side+2*d && 2*y<=side+2*d) points.push_back({x,y,z});
        }
        cout<<"weight "<<total<<"/"<<w<<", D4 confirmed, side "<<side<<"/"<<d<<endl;
        return true;
    }

    bool bin(Int k, Int n) const {
        // t = tan(theta/2) in [k/n,(k+1)/n], truncated at theta=pi/4.
        // The midpoint angle differs by at most 1/n radians.
        Z a=2*k+1,b=2*n,c=b*b-a*a,s=2*a*b,g=b*b+a*a;
        Z h=g*d*n/(n+1);
        Z l=g*d*(Z(n)*n-Z(k)*k+2*Z(k)*n)/(Z(n)*n+Z(k)*k);
        Z r=g*side;
        // Rotated u=(cx+sy)/g, v=(-sx+cy)/g, x,y in [l,r].
        Z start=(c+s)*l/g, stop=((c+s)*r+g-1)/g;
        struct Box { Z left,right,bottom,top; Int weight; };
        vector<Box> boxes;
        vector<Z> ys;
        for(auto [x,y,z]:points) {
            Z u=2*(c*x+s*y),v=2*(c*y-s*x);
            if (u+h<=start || u-h>=stop) continue;
            boxes.push_back({max(start,u-h),min(stop,u+h),v-h,v+h,z});
            ys.push_back(v-h);
            ys.push_back(v+h);
        }
        sort(ys.begin(),ys.end());
        ys.erase(unique(ys.begin(),ys.end()),ys.end());
        auto index=[&](Z v){return int(lower_bound(ys.begin(),ys.end(),v)-ys.begin());};
        vector<Event> events={{start,0,0,0},{stop,0,0,0}};
        for(auto &q:boxes) {
            int lo=index(q.bottom)+1,hi=index(q.top)+1;
            events.push_back({q.left,lo,hi,q.weight});
            events.push_back({q.right,lo,hi,-q.weight});
        }
        sort(events.begin(),events.end(),[](auto &p,auto &q){return p.x<q.x;});
        Minimum tree(int(ys.size())+1);
        for(size_t i=0;i+1<events.size();++i) {
            auto [x,lo,hi,z]=events[i];
            if(z) tree.add(lo,hi,z);
            Z y=events[i+1].x;
            if (x==y) continue;
            // Necessary bounds on v throughout x<u<y. C++ division truncates
            // toward zero, so widen both ends by one integral unit.
            Z low=max((c*x-g*r)/s,(g*l-s*y)/c)-1;
            Z high=min((c*y-g*l)/s,(g*r-s*x)/c)+1;
            if (low>=high) continue;
            int from=int(upper_bound(ys.begin(),ys.end(),low)-ys.begin());
            int to=index(high)+1;
            if(!tree.enough(from,to,w,1,0,tree.base)) return false;
        }
        return true;
    }
};

int main(int argc,char **argv) {
    if(argc!=2) return 2;
    ifstream file(argv[1]);
    Certificate cert;
    if(!cert.read(file)) return 2;
    Int n=6000;
    vector<Int> bins;
    for(Int k=0;(k+n)*(k+n)<2*n*n;++k) bins.push_back(k);
    while(!bins.empty()) {
        vector<unsigned char> pass(bins.size());
        atomic<size_t> next{0};
        vector<thread> pool;
        for(int j=0;j<5;++j) pool.emplace_back([&]{
            while(true) {
                auto i=next.fetch_add(1);
                if(i>=bins.size()) break;
                pass[i]=cert.bin(bins[i],n);
            }
        });
        for(auto &worker:pool) worker.join();
        vector<Int> children;
        for(size_t i=0;i<bins.size();++i) if(!pass[i]) {
            for(Int k:{2*bins[i],2*bins[i]+1})
                if((k+2*n)*(k+2*n)<8*n*n) children.push_back(k);
        }
        cout<<"N "<<n<<" tested "<<bins.size()<<" next "<<children.size()<<endl;
        if(children.empty()) {cout<<"PASS"<<endl;return 0;}
#ifdef DIAGNOSTIC
        if(n==384000) {
            for (auto k:children) cout<<"child "<<k<<"\n";
            return 1;
        }
#endif
        if(n>=1536000) {cout<<"INCONCLUSIVE at child "<<children[0]<<endl;return 1;}
        bins.swap(children);
        n*=2;
    }
    return 2;
}
