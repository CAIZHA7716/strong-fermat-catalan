\\ Independent Tate conductors, short models and two characteristic-zero traces.
{
my(A=[[0,0,1,0,-7],[1,-1,0,12,8],[0,1,0,-2,0],[3,0],[-3,6],[-24,48],[24,-16],[-9,0]]);
my(B=[[0,2],[21,26],[-21,20],[3,0],[-3,6],[-6,6],[6,-2],[-9,0]]);
my(d=[-3/2,3/4,1/3,1,1,2,2,1],U=[1,-1,3,-3]);
my(Z=[[1],[1,-3],U,[1,3],U,U,U,[1]]);
my(S=Set([]),m=0);
for(i=1,#A,
    my(E=ellinit(A[i]),x=B[i][1]*d[i]^2,y=B[i][2]*d[i]^3);
    if(E.c4!=-48*x||E.c6!=-864*y,error("wrong change ",i));
    for(j=1,#Z[i],
        my(z=Z[i][j],F=ellinit([z^2*x,z^3*y]));
        my(N=ellglobalred(F)[1],f2=elllocalred(F,2)[1],f3=elllocalred(F,3)[1]);
        my(v=[N,ellap(F,5),ellap(F,7)]);
        if(N!=2^f2*3^f3,error("extra conductor prime"));
        S=setunion(S,Set([v])); m++;
        print(i," ",d[i]," ",z," ",N," ",f2," ",f3," ",v[2]," ",v[3])
    )
);
if(m!=22||#S!=22,error("collision"));
print("PASS 22 distinct triples (level, a5, a7)")
}
quit
