using System;
using DirectEleven;
namespace ElevenSizes {
public sealed partial class FiberCount {
    public static void SampleColumns(string folder) {
        var h=new FiberCount(folder);
        Console.WriteLine(string.Join(",",h.T));
        Console.WriteLine(string.Join(",",h.S));
        string line;
        while((line=Console.ReadLine())!=null){
            string[] rec=line.Split(' ');
            int a=int.Parse(rec[0]),b=int.Parse(rec[1]),c=int.Parse(rec[2]);
            long d=long.Parse(rec[3]),z=long.Parse(rec[4]);
            int row=int.Parse(rec[5]);
            long N=Math.Abs(z),n=N;
            while(n%3==0)n/=3;
            long U=(long)b*b-(long)a*c;
            bool red=h.Reduced(a,b,c,d,U,z);
            int code=Steps.Lattice(a,b,c,d,n,out var p,out var q,true);
            int Flag(Steps.Vector col){
                if(code!=0)return -1;
                int bit=Steps.Small(a,b,c,d,N,n,h.exp[row]+1,col)?1:0;
                return bit+(FailMod(a,b,c,d,z,col)?2:0);
            }
            Console.WriteLine($"{(red?1:0)} {code} {p} {q} {Flag(p)} {Flag(q)}");
        }
    }
}
}
