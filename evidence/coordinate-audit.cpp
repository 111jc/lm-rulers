#include <algorithm>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using std::vector;
using I = std::int64_t;
void require(bool condition, const std::string& description) {
    if (!condition) throw std::runtime_error(description);
}
I supporting_line_max(int n, bool reflection) {
    const I m = n-1;
    I best=0;
    // Each t gives a legitimate lower bound, so any matching witness suffices.
    for (I t=2; t<=105; ++t) {
        I bound = t*m - t*(t-1)*(t-2)/6;
        if (reflection) bound += (t-1)*(t-1)/4 - (m%2)*(t-2);
        best=std::max(best,bound);
    }
    return best;
}
struct Windows {
    vector<I> diameter=vector<I>(5003,-1);
    int windows=0, full=0;
    I distinct_updates=0;
    void check(int q, const vector<int>& core, bool center) {
        const int tail=(q-1)/2;
        vector<int> half=core;
        half.insert(half.end(),tail,q);
        vector<int> gaps(half.rbegin(),half.rend());
        if (center) gaps.push_back(2);
        gaps.insert(gaps.end(),half.begin(),half.end());
        vector<int> x{0};
        for (int g:gaps) {require(g>0,"positive increments");x.push_back(x.back()+g);}
        for(int i=0;i<(int)x.size();++i)
            require(x[i]+x[x.size()-1-i]==x.back(),"geometric reflection");
        vector<int> histogram(x.back()+1,0);
        I additions=0;
        auto pair=[&](int i,int j) {
            int d=x[j]-x[i];
            if (++histogram[d]>=d) throw std::runtime_error("capacity violation at q="+std::to_string(q)+" d="+std::to_string(d));
            ++additions;
        };
        int l=tail,r=(int)x.size()-1-tail;
        for(int i=l;i<=r;++i) for(int j=i+1;j<=r;++j) pair(i,j);
        while(true) {
            const int n=r-l+1, D=x[r]-x[l];
            require(additions==I(n)*(n-1)/2,"full unordered-pair census of each window");
            require(n>=1 && n<=5002 && (diameter[n]==-1 || diameter[n]==D),"shell overlap");
            require(supporting_line_max(n,true)==D,"independent lower bound");
            diameter[n]=D;++windows;
            if(!l)break;
            --l;++r;
            for(int i=l+1;i<r;++i) {pair(l,i);pair(i,r);}
            pair(l,r);
        }
        distinct_updates+=additions;
        ++full;
    }
};
struct Census {
    int D;
    vector<int> points,counts;
    I solutions=0,symmetric=0;
    std::set<vector<int>> fixed;
    explicit Census(int diameter):D(diameter),counts(diameter+1,0){}
    bool push(int y) {
        bool ok=true;
        for(int x:points){int d=std::abs(x-y); if (++counts[d]>=d)ok=false;}
        points.push_back(y);
        return ok;
    }
    void pop() {
        int y=points.back();points.pop_back();
        for(int x:points)--counts[std::abs(x-y)];
    }
    void record() {
        ++solutions; auto sorted=points;std::sort(sorted.begin(),sorted.end());
        bool pal=true;
        for(int i=0;i<(int)sorted.size();++i) if(sorted[i]+sorted[sorted.size()-1-i]!=D)pal=false;
        if(pal) {
            ++symmetric;vector<int> g;for(int i=1;i<(int)sorted.size();++i)g.push_back(sorted[i]-sorted[i-1]);
            fixed.insert(g);
        }
    }
    void search(int start,int last,int need,bool mirrored) {
        if(need==0){record();return;}
        for(int x=start;x<=last-need+1;++x){
            bool valid=push(x);
            if(mirrored) {
                if(valid) {
                    bool valid_mirror=push(D-x);
                    if(valid_mirror)search(x+1,last,need-1,true);
                    pop();
                }
            } else if(valid)search(x+1,last,need-1,false);
            pop();
        }
    }
    void enumerate(int n,bool mirrored) {
        push(0);
        if(n==1) {if(D==0)record(); return;}
        if(D==0 || !push(D))return;
        if(!mirrored){search(1,D-1,n-2,false);return;}
        if(n%2 && (D%2 || !push(D/2)))return;
        search(1,(D-1)/2,(n-2)/2,true);
    }
};
int main() {
    Windows w;std::ifstream in("independent-cores.txt");
    require(bool(in),"cores file");
    std::string line;int expected_q=3;
    while(std::getline(in,line)){
        std::istringstream row(line);int q,a;row>>q;require(q==expected_q++,"cutoff");
        vector<int> core,sorted,expected;
        while(row>>a)core.push_back(a);
        for(int d=1;d<q;++d)expected.insert(expected.end(),(d-1)/2,d);
        sorted=core;std::sort(sorted.begin(),sorted.end());require(sorted==expected,"core inventory");
        w.check(q,core,false);w.check(q,core,true);
    }
    require(expected_q==102 && w.full==198,"coverage of full words");
    std::ifstream table("source/diameters.txt");require(bool(table),"diameter table");std::getline(table,line);
    for(int want=1;want<=5002;++want){
        int n,D;require(bool(table>>n>>D) && n==want && w.diameter[n]==D,"table differs");
    }
    table>>std::ws;require(table.eof(),"extra table rows");
    std::cout<<"Full witnesses: "<<w.full<<". Inclusive windows: "<<w.windows
             <<". Sizes: 1..5002. Histogram updates over all full witnesses: "<<w.distinct_updates<<".\n";
    for(int n: {7,100,1000,5001,5002})std::cout<<"Table row n="<<n<<" L="<<supporting_line_max(n,false)
          <<" S="<<w.diameter[n]<<" extra="<<w.diameter[n]-supporting_line_max(n,false)<<'\n';
    std::set<vector<int>> all_fixed;
    for(bool symmetric : {false,true}) {
        std::cout<<(symmetric?"Symmetric":"Unrestricted")<<" exhaustive search by increasing coordinate diameter:\n";
        for(int n=1;n<=(symmetric?16:11);++n) {
            for(int D=0;;++D){
                require(D<200,"unexpected diameter");
                Census c(D);c.enumerate(n,symmetric);
                if(!c.solutions)continue;
                require(D==(symmetric?w.diameter[n]:supporting_line_max(n,false)),"brute force mismatch");
                if(!symmetric)all_fixed.insert(c.fixed.begin(),c.fixed.end());
                std::cout<<n<<" "<<D<<" optima="<<c.solutions<<" reflection_fixed="<<c.symmetric<<'\n';
                break;
            }
        }
    }
    std::set<vector<int>> advertised{{},{2},{3,2,3},{4,3,2,3,4},{3,4,2,4,3}};
    require(all_fixed==advertised,"fixed-point list disagrees");
    std::cout<<"All tests passed.\n";
}
