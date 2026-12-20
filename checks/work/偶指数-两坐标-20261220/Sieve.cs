using System;
using System.Diagnostics;
using System.Numerics;
using System.IO;
using System.Text;
namespace Powers {
public class Sieve {
    // Bit 0 of word j is u=64*j-U. For each residue of v store a periodic sequence of words.
    private class Pattern {
        public readonly int q;
        public readonly ulong[][] rows;
        public Pattern(BinaryReader r,int U,int n,bool expand) {
            q=r.ReadInt32();
            if(q<3 || q>500)throw new Exception("modulus");
            rows=new ulong[q][];
            int m=(q+7)/8;
            for(int v=0;v<q;v++) {
                byte[] raw=r.ReadBytes(m);
                if(raw.Length!=m)throw new Exception("short");
                bool empty=true;
                foreach(var b in raw)if(b!=0)empty=false;
                if(empty)continue;
                var row=rows[v]=new ulong[expand?Math.Max(q,n):q];
                ulong z=0;
                // Construct a period bit by bit, and retrieve the initial q bits for an independent check.
                int k=((q-U%q)%q);
                for(int j=0;j<q;j++) {
                    z=0;
                    for(int i=0;i<64;i++) {
                        if((raw[k>>3]&(1<<(k&7)))!=0)z|=1UL<<i;
                        if(++k==q)k=0;
                    }
                    row[j]=z;
                }
                for(int j=q;j<row.Length;j++)row[j]=row[j-q];
                for(int j=0;j<q;j++) {
                    int h=(U+j)%q;
                    if(((row[h>>6]>>(h&63))&1)!=(ulong)((raw[j>>3]>>(j&7))&1))throw new Exception("origin");
                }
            }
        }
    }
    static int Gcd(int x,int y) {
        while(y!=0){int k=x%y;x=y;y=k;}
        return x;
    }
    private static void Solve(BinaryReader r, StreamWriter output) {
        var time=Stopwatch.StartNew();
        int len=r.ReadInt32();
        string name=Encoding.ASCII.GetString(r.ReadBytes(len));
        int U=r.ReadInt32(),V=r.ReadInt32(),s=r.ReadInt32();
        if(U<1 || V<1 || U>250000 || V>250000 || s<1)throw new Exception("header");
        int n=(2*U+64)>>6;
        int l=Math.Min(7,s);
        Pattern[] P=new Pattern[s];
        ulong[][] row=new ulong[s][];
        for(int i=0;i<s;i++)P[i]=new Pattern(r,U,n,i<l);
        long tries=0,passed=0,points=0;
        for(int v=0;v<=V;v++) {
            bool empty=false;
            for(int j=0;j<s;j++) {
                row[j]=P[j].rows[v%P[j].q];
                if(row[j]==null){empty=true;break;}
            }
            if(empty)continue;
            tries+=n;
            for(int w=0;w<n;w++) {
                ulong z=row[0][w];
                for(int i=1;i<l && z!=0;i++)z&=row[i][w];
                if(z==0)continue;
                for(int i=l;i<s && z!=0;i++)z&=row[i][w%P[i].q];
                while(z!=0) {
                    int u=(w<<6)+BitOperations.TrailingZeroCount(z)-U;
                    z&=z-1;
                    if(u>U || (v==0 && u<=0))continue;
                    passed++;
                    if(Gcd(Math.Abs(u),v)!=1)continue;
                    points++;
                    output.WriteLine($"{name} {u} {v}");
                }
            }
        }
        output.Flush();
        Console.WriteLine($"{name} {U} {V} {s} {tries} {passed} {points} {time.Elapsed.TotalSeconds:F4}");
    }
    public static void Run(string folder) {
        using(var r=new BinaryReader(File.OpenRead(Path.Combine(folder,"tables.bin"))))
        using(var output=new StreamWriter(Path.Combine(folder,"pairs.txt"))) {
            int cases=r.ReadInt32();
            if(cases!=29)throw new Exception("length");
            for(int i=0;i<cases;i++)Solve(r,output);
            if(r.BaseStream.Position!=r.BaseStream.Length)throw new Exception("trailing input");
            Console.WriteLine("completed {0}",cases);
        }
    }
}
}
