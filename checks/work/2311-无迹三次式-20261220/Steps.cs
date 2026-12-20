using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;
using System.Diagnostics;
using Z=System.Int128;
using UZ=System.UInt128;
namespace DirectEleven {
public static class Steps {
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static long Mod(Z x,long n) {long t=(long)(x%n);return t>=0?t:n+t;}
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static long Gcd(long r,long s) {
        while(s!=0){long k=r%s;r=s;s=k;}return r;
    }
    static long Ext(long n,long b,out long inv) {
        long x=0,y=1;
        while(b!=0) {
            long q=n/b,r=n-q*b,t=x-q*y;
            n=b;b=r;x=y;y=t;
        }
        inv=x;return n;
    }
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static int Bits(ulong n) {return 64-BitOperations.LeadingZeroCount(n);}
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static int Bits(UZ n) {return n>ulong.MaxValue ? 64+Bits((ulong)(n>>64)):Bits((ulong)n);}
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static UZ Abs(Z x) {return (UZ)(x<0?-x:x);}
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static UZ Max(UZ a,UZ b) {return a>b?a:b;}
    public struct Vector {
        public Z x,y;
        public Vector(Z a,Z b){x=a;y=b;}
        public UZ Size()=>Max(Abs(x),Abs(y));
        public override string ToString()=>x.ToString()+" "+y.ToString();
    }
    struct Pair {
        public long x,y;
        public Pair(long a,long b){x=a;y=b;}
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public ulong Size()=> (ulong)Math.Max(Math.Abs(x),Math.Abs(y));
        public Vector Lift(Vector u,Vector v)=>new Vector(x*u.x+y*v.x,x*u.y+y*v.y);
    }
    struct Cubic {
        public Z a,b,c,d;
        public Cubic(Z x,Z y,Z z,Z t){a=x;b=y;c=z;d=t;}
        public UZ Size()=>Max(Max(Abs(a),Abs(b)),Max(Abs(c),Abs(d)));
        // Choose the row H(e)*grad F(e)-F(e)*grad H(e) at the first or second coordinate.
        public bool Direction(long n,out long first,out long second) {
            long A=(long)(a%n),B=(long)(b%n),C=(long)(c%n),D=(long)(d%n);
            long h=(long)(((Z)B*B-(Z)A*C)%n), v=(long)(((Z)A*D-(Z)B*C)%n);
            long r=Mod((Z)A*h,n),s=Mod(3*(Z)B*h+(Z)A*v,n);
            long z=Ext(n,s,out long inv);
            if(z!=1 && Gcd(r,z)!=1) {
                long k=(long)(((Z)C*C-(Z)B*D)%n);
                long l=Mod((Z)D*v+3*(Z)C*k,n),m=Mod((Z)D*k,n);
                long bad=Gcd(r,z);
                for(;;) {
                    long d=Gcd(n/bad,bad);
                    if(d==1)break;
                    bad*=d;
                }
                long e=n/bad;
                r=Mod(r+(Z)l*e,n);s=Mod(s+(Z)m*e,n);
                z=Ext(n,s,out inv);
                if(z!=1 && Gcd(r,z)!=1){first=second=0;return false;}
            }
            first=z;
            second=Mod(-(Z)r*inv,n/z);
            return true;
        }
        // Only the residue of F_4 modulo n is needed. For a large intermediate, compute the
        // penultimate substitution modulo n^2, reducing again after each linear combination.
        public Cubic Last(Pair u,Pair w,long n,out bool good) {
            Z N=(Z)n*n,A=a%N,B=b%N,C=c%N,D=d%N;
            Z aa=(A*u.x+B*u.y)%N,ab=(B*u.x+C*u.y)%N,ac=(C*u.x+D*u.y)%N;
            Z px=(aa*u.x+ab*u.y)%N,py=(ab*u.x+ac*u.y)%N;
            Z tt=(A*w.x+B*w.y)%N,tu=(B*w.x+C*w.y)%N,tv=(C*w.x+D*w.y)%N;
            Z tx=(tt*w.x+tu*w.y)%N,ty=(tu*w.x+tv*w.y)%N;
            Z z0=px*u.x+py*u.y,z1=px*w.x+py*w.y,z2=tx*u.x+ty*u.y,z3=tx*w.x+ty*w.y;
            good=z0%n==0 && z1%n==0 && z2%n==0 && z3%n==0;
            return new Cubic(z0/n,z1/n,z2/n,z3/n);
        }
        // At the input each coefficient has bit length at most i, each matrix entry at most j,
        // with i+3*j+3 <= 127. Intermediates fit in signed 128 bits under this hypothesis.
        public Cubic Move(Pair u,Pair w,long n,out bool good) {
            Z aa=a*u.x+b*u.y,ab=b*u.x+c*u.y,ac=c*u.x+d*u.y;
            Z px=aa*u.x+ab*u.y,py=ab*u.x+ac*u.y;
            Z tx=aa*w.x+ab*w.y,ty=ab*w.x+ac*w.y;
            Z z0=px*u.x+py*u.y,z1=px*w.x+py*w.y,z2=tx*w.x+ty*w.y;
            Z z3=((a*w.x+3*b*w.y)*w.x+3*c*w.y*w.y)*w.x+d*w.y*w.y*w.y;
            good=z0%n==0 && z1%n==0 && z2%n==0 && z3%n==0;
            return new Cubic(z0/n,z1/n,z2/n,z3/n);
        }
    }
    // The double coordinates below choose integer shears. Every returned change has determinant +/-n.
    static bool Reduce(long first,long second,long n,Vector u,Vector w,out Pair r,out Pair s) {
        r=new Pair(first,second);s=new Pair(0,n/first);
        double ax=(double)u.x*first+(double)w.x*second,ay=(double)u.y*first+(double)w.y*second;
        double bx=(double)w.x*s.y,by=(double)w.y*s.y;
        for(int i=0;i<80;i++) {
            double t=ax*ax+ay*ay,k=bx*bx+by*by;
            if(k<t){(ax,bx)=(bx,ax);(ay,by)=(by,ay);(r,s)=(s,r);t=k;}
            double z=Math.Round((ax*bx+ay*by)/t);
            if(z==0)return true;
            if(!(Math.Abs(z)<(1L<<42)))return false;
            long l=(long)z;
            // check size before narrowing even when the reduction is ill-conditioned.
            Z i0=s.x-(Z)l*r.x,i1=s.y-(Z)l*r.y;
            if(Max(Abs(i0),Abs(i1))>=(UZ)1<<44)return false;
            s=new Pair((long)i0,(long)i1);
            bx-=z*ax;by-=z*ay;
        }
        return false;
    }
    public static int Lattice(int a,int b,int c,long d,long n,out Vector u,out Vector w,bool check) {
        u=new Vector(1,0);w=new Vector(0,1);
        Cubic F=new Cubic(a,b,c,d);
        if(n<2 || n%3==0)return 4;
        for(int i=0;i<5;i++) {
            if(!F.Direction(n,out var l,out var t))return 1;
            if(!Reduce(l,t,n,u,w,out var p,out var q))return 2;
            int j=Bits(Math.Max(p.Size(),q.Size()));
            if(Bits(Max(u.Size(),w.Size()))+j+1>127)return 2;
            if(check && Z.Abs((Z)p.x*q.y-(Z)p.y*q.x)!=n)throw new Exception("det");
            var x=p.Lift(u,w);w=q.Lift(u,w);u=x;
            if(i==4)return 0;
            bool good;
            if(Bits(F.Size())+3*j+3<=127)F=F.Move(p,q,n,out good);
            else if(i==3)F=F.Last(p,q,n,out good);
            else return 3;
            if(!good)return 5;
        }
        throw new Exception("iteration");
    }
    // Q(v) = |c|^(1/3) ||Pv||^2. q0 and q1 are upper bounds at the coordinate vectors.
    static ulong Coefficient(int b,long z,long H) {
        int j=(b+2*Bits((ulong)Math.Abs(z))+2)/3;
        return (2UL<<j)+(ulong)Math.Abs(H);
    }
    public static bool Small(int a,int b,int c,long d,long N,long n,int bound,Vector w) {
        int j=Bits((ulong)N);
        ulong q0=Coefficient(j,a,(long)b*b-(long)a*c), q1=Coefficient(j,d,(long)c*c-(long)b*d);
        int r=Math.Max(0,Bits(w.Size())-21);
        ulong x=(ulong)(Abs(w.x)>>r)+1, y=(ulong)(Abs(w.y)>>r)+1;
        UZ left=2*((UZ)q0*x*x+(UZ)q1*y*y);
        UZ nn=(UZ)n*(UZ)n;
        int s=Math.Max(0,Bits(nn)-18);
        UZ z=nn>>s;
        UZ right=(UZ)N*z*z*z*z*z;
        int k=bound+2*r-5*s;
        if(k>=0)return k<128 && left<=((right-1)>>k);
        return -k>=128 || (left>>-k)<right;
    }
    public static bool Miss(int a,int b,int c,long d,long n,Vector w) {
        const long p=65521;
        long x=(long)(w.x%p),y=(long)(w.y%p);
        long z=((((a*x+3*b*y)%p*x+3*c*y%p*y)%p)*x+(((d%p*y)%p*y)%p)*y)%p;
        long k=n%p,t=k*k%p;
        long m=t*t%p*k%p;
        return (z+m)%p!=0 && (z-m)%p!=0;
    }
}

public static class Probe {
    public static void Check(string data,string path) {
        using var f=new BinaryReader(File.OpenRead(data));
        using var output=new StreamWriter(path);
        while(f.BaseStream.Position<f.BaseStream.Length) {
            int a=f.ReadInt32(),b=f.ReadInt32(),c=f.ReadInt32();
            long d=f.ReadInt64(),N=f.ReadInt64(),n=N;
            if(n<=0)throw new Exception("probe");
            while(n%3==0)n/=3;
            int code=Steps.Lattice(a,b,c,d,n,out var u,out var w,true);
            int shortU=Steps.Small(a,b,c,d,N,n,142,u)?1:0,shortW=Steps.Small(a,b,c,d,N,n,142,w)?1:0;
            int missU=Steps.Miss(a,b,c,d,N,u)?1:0,missW=Steps.Miss(a,b,c,d,N,w)?1:0;
            output.WriteLine($"{code} {u} {w} {shortU} {missU} {shortW} {missW}");
        }
    }
}
}
