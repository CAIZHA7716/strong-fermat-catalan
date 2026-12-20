using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;
namespace ElevenSizes {
public sealed partial class FiberCount {
    // Only count. No sieve output from earlier experiments is read.
    readonly long X;
    readonly int[] limits = new int[30];
    readonly int[] exp = new int[30];
    readonly int[][][] tab=new int[72*72*72][][];
    readonly int[] T=new int[4096];
    readonly int[] S=new int[6561];
    long[] nsets=new long[30], sums=new long[30];
    long raw=0,allowed=0;
    static int Mod(int a,int m){return (a%m+m)%m;}
    static long Floor(long a,long m){return a>=0?a/m:-((-a+m-1)/m);}
    static long Root(long x){
        if(x<0)throw new Exception("negative");
        long r=(long)Math.Sqrt(x);
        while(r*r>x)--r;
        while((r+1)*(r+1)<=x)++r;
        return r;
    }
    // Return the least (weakest) viable row in the local table. 
    static int At2(int a,int b,int c,int d) {
        int u=b*b-a*c,v=a*d-b*c,w=c*c-b*d;
        if((v&1)!=0)return -1;
        int z=(v*v/4-u*w)&7, best=10;
        for(int x=0;x<8;x++)for(int y=0;y<8;y++){
            if(((x|y)&1)==0)continue;
            int f=((a*x+3*b*y)*x+3*c*y*y)*x+d*y*y*y;
            int target=(z%2==0)?0:z;
            if(((f-target)&7)!=0)continue;
            int h=((u*x-v*y)*x+w*y*y)&7;
            if(((z|h)&1)==0)continue;
            int sq=(target+h*h*h)&7;
            if(sq!=0 && sq!=1 && sq!=4)continue;
            int i=(z&1)==0?((z&3)==0?4:3):((h&1)==1?0:(h&3)==2?1:2);
            if(i<best)best=i;
        }
        return best==10?-1:best;
    }
    static int At3(int a,int b,int c,int d,bool baseline){
        int u=b*b-a*c,v=a*d-b*c,w=c*c-b*d;
        int z=Mod(7*v*v-u*w,9);
        if(z%3==0)return a%3==0&&d%3==0&&(b%3!=0||c%3!=0)?(z==0?5:4):-1;
        int g=z*z*z*z*z%9, best=10;
        for(int x=0;x<=1;x++)for(int y=-1;y<=1;y++){
            if(x==0&&y!=1)continue;
            int f=((a*x+3*b*y)*x+3*c*y*y)*x+d*y*y*y;
            if((f+g)%9!=0&&(f-g)%9!=0)continue;
            int h=(u*x-v*y)*x+w*y*y;
            int fx=a*x*x+2*b*x*y+c*y*y,fy=b*x*x+2*c*x*y+d*y*y;
            int k=fx*(v*x-2*w*y)+fy*(2*u*x-v*y); // twice the cubic covariant
            int j=(k%3==0?(k%9==0?3:2):(h%3==0?1:0));
            if((k*k-4*(h*h*h+z*f*f))%9!=0)throw new Exception("syzygy");
            if(j==0||j==2||baseline&&j==3)return j;
            best=Math.Min(best,j);
        }
        return best==10?-1:best;
    }
    public FiberCount(string root,bool baseline=false){
        X=baseline?15000000000:3175000000;
        foreach(string row in File.ReadAllLines(Path.Combine(root,"limits.txt")).Skip(7).Take(30)){
            var w=row.Split(' ');
            int i=int.Parse(w[0]),j=int.Parse(w[1]);
            exp[i*6+j]=int.Parse(w[4]);
            if(limits[i*6+j]!=0)throw new Exception("duplicate");
            limits[i*6+j]=baseline?(j>=4?410:new int[]{15000,9900,10000,6700,4200,2800,4600,3100}[Math.Min(i,3)*2+(j==1?1:0)]):int.Parse(w[3]);
        }
        if(limits.Min()<=0||limits.Max()!=X/1000000)throw new Exception("caps");
        for(int i=0;i<5;i++)for(int j=0;j<6;j++){
            int k=i*6+j;
            if(i>0 && i<=2 && limits[k]>limits[k-6])throw new Exception("2 monotonicity");
            if(limits[k]>limits[i*6]||limits[i*6+2]!=limits[i*6]||(!baseline&&limits[i*6+1]<limits[i*6+3]))throw new Exception("3 monotonicity");
        }
        for(int j=0;j<4096;j++)T[j]=At2(j%8,j/8%8,j/64%8,j/512);
        for(int j=0;j<6561;j++)S[j]=At3(j%9,j/9%9,j/81%9,j/729,baseline);
    }
    int[][] Table(int key){
        int[][] V=tab[key];
        if(V!=null)return V;
        int a=key%72,b=(key/72)%72,c=key/5184;
        var L=new List<int>[30];
        int x2=a%8+8*(b%8)+64*(c%8);
        int x3=a%9+9*(b%9)+81*(c%9);
        for(int d=0;d<72;d++){
            int r=T[x2+512*(d%8)];
            if(r<0)continue;
            int s=S[x3+729*(d%9)];
            if(s<0)continue;
            int id=r*6+s;
            if(L[id]==null)L[id]=new List<int>{id};
            L[id].Add(d);
        }
        return tab[key]=L.Where(w=>w!=null).Select(w=>w.ToArray()).ToArray();
    }
    static long Both(long n,long h,long m){
        if(n<0)return 0;
        return Floor(n-h,m)+Floor(n+h,m)+1;
    }
    // |K| in [L,R]. Both signs combined, without counting K=0 twice.
    static long Interval(long y,long z,long h,long m){
        if(z<0)return 0;
        return Both(Root(z),h,m)-(y<=0?0:Both(Root(y-1),h,m));
    }
    void Cases(int a,int b,int c,long u,long low){
        long A=(long)a*a,C=u*u*u;
        long step=(a&1)==0?A/2:A;
        int start=(a&1)==0?0:(b*c&1);
        long K0=b*u+a*(((long)a*start-b*c)/2);
        raw+=Interval(C-A*X,C-A*low,K0,step)+Interval(C+A*low,C+A*X,K0,step);
        long mid=b*u*2L-(long)a*b*c;
        foreach(var t in Table(a%72+72*(b%72)+5184*Mod(c,72))){
            int id=t[0];
            long cap=limits[id]*1000000L-(X==15000000000?0:1);
            if(cap<low)continue;
            long big=C+cap*A;
            if(big<0)continue;
            long p=Root(big),q=C+low*A<=0?-1:Root(C+low*A-1);
            long r=C-low*A<0?-1:Root(C-low*A),s=C-cap*A<=0?-1:Root(C-cap*A-1);
            long mod=36*A;
            long sum=0;
            for(int j=1;j<t.Length;j++){
                long k=(mid+A*t[j])/2;
                if(2*k!=mid+A*t[j])throw new Exception("parity");
                long count=Both(p,k,mod)-Both(q,k,mod)+Both(r,k,mod)-Both(s,k,mod);
                if(count<0)throw new Exception("order");
                if(count>0)nsets[id]++;
                sum+=count;
            }
            sums[id]+=sum;
            allowed+=sum;
        }
    }
    public static void Run(string path,bool baseline=false){
        var watch=System.Diagnostics.Stopwatch.StartNew();
        FiberCount K=new FiberCount(path,baseline);
        long X=K.X;
        long z=Root(X*4L/3);
        for(int a=1;27L*a*a*a*a<=256*X;a++){
            long low=(27L*a*a*a*a+255)/256;
            for(int b=0;b<=a/2;b++){
                for(int c=(int)(-Floor(z-b*b,a));c<=Floor(z+b*b,a);c++){
                    if((a&1)==0 && (b*c&1)!=0)continue;
                    long u=b*b-a*c;
                    K.Cases(a,b,c,u,Math.Max(low,(3*u*u+3)/4));
                }
            }
        }
        File.WriteAllLines(Path.Combine(path,baseline?"residue-old.txt":"residue.txt"),K.T.Concat(K.S).Select(j=>j.ToString()));
        if(K.raw!=(baseline?76250196192:16345827054))throw new Exception("raw");
        Console.WriteLine("raw {0} classes {1} admitted {2}",K.raw,K.nsets.Sum(),K.allowed);
        for(int i=0;i<30;i++)Console.WriteLine($"{i/6} {i%6} {K.limits[i]} {K.nsets[i]} {K.sums[i]}");
        Console.WriteLine("seconds {0:F4}",watch.Elapsed.TotalSeconds);
    }
}
}
