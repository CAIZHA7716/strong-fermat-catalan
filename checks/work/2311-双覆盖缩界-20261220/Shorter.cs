using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using DirectEleven;
using Z=System.Int128;
namespace ElevenSizes {
public sealed partial class FiberCount {
    bool Reduced(int a,int b,int c,long d,long u,long z){
        // Real shortest-vector conditions. Only necessary conditions.
        if(z<0){
            if(u<=0)return false;
            long t=(a*d-(long)b*c)%(2*u);
            if(Math.Abs(t)>u)t+=t>0?-2*u:2*u;
            return t*t>=4*(u*u+z);
        }
        long s=2*z*a*a+u*u*u,t1=16*z-9*u*u;
        return s<=0||27*(Z)s*s<=4*(Z)z*t1*t1;
    }
    static bool FailMod(int a,int b,int c,long d,long z,Steps.Vector col) {
        // An independent modulus. True means neither sign of z^5 is possible.
        const long P=100003;
        long x=(long)(col.x%P),y=(long)(col.y%P);
        long f=((a*x+3*b*y)%P*x%P*x%P+(3*c*x+d%P*y)%P*y%P*y%P)%P;
        long t=z%P,h=t*t%P;
        long m=h*h%P*t%P;
        return (m-f)%P!=0&&(m+f)%P!=0;
    }
    void Visit(BinaryWriter file,long[] stat,int id,int a,int b,int c,long d,long z,long u){
        stat[0]++; stat[7+id]++;
        if(!Reduced(a,b,c,d,u,z))return;
        stat[1]++;
        long N=Math.Abs(z),n=N;
        while(n%3==0)n/=3;
        int h=Steps.Lattice(a,b,c,d,n,out var p,out var q,true);
        if(h==1||h==5){stat[2]++;return;}
        if(h==0){
            if(Steps.Small(a,b,c,d,N,n,exp[id]+1,p)&&FailMod(a,b,c,d,z,p)) {stat[3]++;return;}
            if(Steps.Small(a,b,c,d,N,n,exp[id]+1,q)&&FailMod(a,b,c,d,z,q)) {stat[3]++;return;}
            stat[4]++;
        } else stat[5]++;
        stat[6]++;
        if((a*d-(long)b*c)%2!=0||z!=(a*d-(long)b*c)*(a*d-(long)b*c)/4-u*((long)c*c-b*d))throw new Exception("disc");
        file.Write(checked((short)a));file.Write(checked((short)b));file.Write(c);
        file.Write(checked((int)d));file.Write(z);file.Write(checked((byte)id));
    }
    void FromK(BinaryWriter f,long[] S,int[] t,int a,int b,int c,long u,long v,long X0,long Y0) {
        if(Y0<0)return;
        long upper=Root(Y0);
        if(X0<=0)Classes(f,S,t,a,b,c,u,v,-upper,upper);
        else {
            long lower=Root(X0-1)+1;
            if(lower>upper)return;
            Classes(f,S,t,a,b,c,u,v,-upper,-lower);
            Classes(f,S,t,a,b,c,u,v,lower,upper);
        }
    }
    void Classes(BinaryWriter f,long[] S,int[] t,int a,int b,int c,long u,long v,long lo,long hi) {
        long n=(long)a*a,step=n*36,k=2L*b*u-(long)a*b*c;
        for(int j=1;j<t.Length;j++){
            long start=(k+n*t[j])/2;
            long s=-Floor(start-lo,step);
            long d=t[j]+72*s;
            for(long K=start+step*s;K<=hi;K+=step,d+=72) {
                long z=(K*K-v)/n;
                if(z==0||Math.Abs(z)>=limits[t[0]]*1000000L)throw new Exception("range");
                Visit(f,S,t[0],a,b,c,d,z,u);
            }
        }
    }
    long[] Lead(int a,string folder,long xmax){
        long[] S=new long[37];
        using var f=new BinaryWriter(new FileStream(Path.Combine(folder,a+".bin"),FileMode.CreateNew,FileAccess.Write,FileShare.Read,65536));
        long n=(long)a*a,U=Root(4*xmax/3);
        for(int b=a/2;b>=0;b--){
            for(int c=(int)Floor(b*b+U,a);c>=-Floor(U-b*b,a);c--){
                if((a&1)==0&&(b*c&1)!=0)continue;
                long u=b*b-a*c,v=u*u*u;
                long low=Math.Max((27*n*n+255)/256,(3*u*u+3)/4);
                if(low>xmax)continue;
                foreach(var t in Table(a%72+72*(b%72)+5184*Mod(c,72))){
                    long cap=Math.Min(xmax,limits[t[0]]*1000000L-1);
                    if(cap<low)continue;
                    FromK(f,S,t,a,b,c,u,v,v+n*low,v+n*cap);
                    FromK(f,S,t,a,b,c,u,v,v-n*cap,v-n*low);
                }
            }
        }
        if(S[1]!=S[2]+S[3]+S[6]||S[4]+S[5]!=S[6]||S.Skip(7).Sum()!=S[0])throw new Exception("row sum");
        return S;
    }
    public static void Sweep(string path,string folder,int jobs,long cap=3175000000){
        if(cap<=0||cap>3175000000||jobs<1)throw new Exception("bounds");
        var clock=System.Diagnostics.Stopwatch.StartNew();
        var H=new FiberCount(path);
        if(Directory.Exists(folder))throw new Exception("use an unused label");
        Directory.CreateDirectory(folder);
        // All worker reads of Table are now immutable.
        for(int i=0;i<H.tab.Length;i++)H.Table(i);
        int max=0;
        while(27L*(max+1)*(max+1)*(max+1)*(max+1)<=256*cap)max++;
        using var log=new StreamWriter(Path.Combine(folder,"counts.txt")){AutoFlush=true};
        log.WriteLine($"cap {cap} maxA {max} jobs {jobs}");
        log.WriteLine("lead admitted reduced failed tapered large other saved [i*6+j] seconds");
        var total=new long[37];
        int finish=0;
        // Small A first. Dynamic partition with chunk size one.
        var work=System.Collections.Concurrent.Partitioner.Create(1,max+1,1);
        Parallel.ForEach(work,new ParallelOptions{MaxDegreeOfParallelism=jobs},r=>{
            int a=r.Item1;
            long[] cnt=H.Lead(a,folder,cap);
            lock(log){
                finish++;
                for(int i=0;i<total.Length;i++)total[i]+=cnt[i];
                log.WriteLine($"{a} {string.Join(" ",cnt)} {clock.Elapsed.TotalSeconds:F3}");
                if(finish%25==0)Console.WriteLine($"{finish} {total[0]} {total[1]} {total[6]} {clock.Elapsed.TotalSeconds:F3}");
            }
        });
        if(finish!=max || cap==3175000000 && total[0]!=2588643386)throw new Exception("full count");
        log.WriteLine($"total {string.Join(" ",total)} {clock.Elapsed.TotalSeconds:F3}");
        Console.WriteLine($"total {string.Join(" ",total)} {clock.Elapsed.TotalSeconds:F3}");
    }
}
}

