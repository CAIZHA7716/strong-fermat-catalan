\\ Independent check via PARI/GP. Work directly in Q(i) and Q(sqrt(-7)).
default(realprecision,72);
check(t) = if(!t,error("assertion failed"));
conjn(x) = if(type(x)=="t_POLMOD",polcoef(lift(x*conj(x)),0,y),x*x);
size2(p) = sum(i=0,poldegree(p),conjn(polcoef(p,i)));
mon(p) = p/pollead(p);
\\ Multiplicity partitions include the zeros at infinity.
{
part(p,d)=
 my(h=p,a=List(),g,n,k=0);
 if(poldegree(p)<d,listput(a,d-poldegree(p)));
 while(poldegree(h)>0,
  k++;
  g=mon(gcd(h,deriv(h)));
  n=poldegree(h)-poldegree(g);
  h=g;
  n-=poldegree(h)-poldegree(gcd(h,deriv(h)));
  for(i=1,n,listput(a,k))
 );
 vecsort(Vec(a));
}
{
bad(x,q)=
 my(t=abs(x));
 check(t>0);
 for(i=1,#q,t/=q[i]^valuation(t,q[i]));
 check(t==1)
}
{
u7(a,b)=
 my(z=Mod(y,y^2+y+2),
    f=(-275+87*z)*b^3+(-1184-10208*z)*b^2*a+(9024+10208*z)*b*a^2+(-362-87*z)*a^3,
    r=(31+13*z)*b+(18-13*z)*a);
 [49*f^3,27*a*b*r^7]
}
{
u5(a,b)=
 [(a^2+16*b^2)*(a+22*b)^4,256*b*(a-3*b)^5]
}
ell(x)=if(x>0,x*log(x),0);
mass(a,b)=1/a-1/b;
{
fee()=
 my(I=[[1,279/250,1],[279/250,471/250,2],[471/250,5,1]],R=0,delta=0,A=0,C=0,D=0,g=Euler+log(2*Pi));
 for(i=1,3,
  my(l=I[i][1],u=I[i][2],k=I[i][3],v=u/l);
  R+=k*mass(l,u);
  if(k==2,delta+=mass(l,u));
  A+=k^2*mass(l,u)*((ell(v)-ell(v-1))/(v-1)-g)/2;
  for(j=1,3,
   my(a=I[j][1],b=I[j][2],h=I[j][3]);
   if(j>i,A-=k*h*(ell(1/l-1/b)-ell(1/l-1/a)-ell(1/u-1/b)+ell(1/u-1/a))/2);
   D+=k*h*(ell(1/l+1/a)-ell(1/l+1/b)-ell(1/u+1/a)+ell(1/u+1/b))/4;
   for(q=2,4,C+=k*h*log(if(q==4,2,q))*max(0,mass(max(l,a*q),min(u,b*q))))
  )
 );
 [R,delta/R,(A+D+C)/(2*R),I]
}
m=fee();
print("R, delta, phi ",m[1]," ",m[2]," ",m[3]*1.);
{
rate(d,b)=
 my(w=if(b,28785/100000,37883/100000),h=1-1/d,S=log(2)/2+(2*b-1)*log(3)/4,F=-w*S,I=m[4]);
 for(i=1,3,
  my(l=I[i][1],u=I[i][2],k=I[i][3],a=vecsort(concat([l,u],apply(x->min(u,max(l,x)),[h/w,1/w,(2-h)/w]))));
  for(j=1,#a-1,
   my(r=a[j],s=a[j+1],t=(r+s)*w/2);
   if(k==1,F+=if(t<1,w*log(s/r)/2,mass(r,s)-w*log(s/r)/2),
      F+=if(t<h,w*log(s/r),if(t<=2-h,h*mass(r,s),2*mass(r,s)-w*log(s/r))))
  )
 );
 F/m[1]
}
{
test(label,P,pr,idx,dm,pa,pb,pc,M,w)=
 my(N=P[1],D=P[2],E=N-D,d=poldegree(N),L=[E,N,D],A=[pa,pb,pc],t,prodall=1,Y,ke,f=0,
    sy=if(idx==3,N,D),delta=m[2],lpr=[2,3,pr]);
 check(d==vecsum(pa) && d==vecsum(pb) && d==vecsum(pc));
 for(i=1,3,check(part(L[i],d)==A[i]));
 check(#pa+#pb+#pc==d+2);
 check(poldegree(gcd(N,D))==0);
 \\ Squarefree polynomials of the three finite preimage sets. All are in x^3 except for a power of x.
 for(i=1,3,
  my(B=L[i],g=mon(gcd(B,deriv(B))),r=mon(B/g),q=valuation(r,x));
  check(q==0 || q==1);
  bad(conjn(pollead(B)),lpr);
  r/=x^q;
  check(poldegree(r)%3==0);
  my(v=Polrev(vector(poldegree(r)/3+1,k,polcoef(r,3*(k-1)))));
  check(subst(v,x,x^3)==r);
  prodall*=v
 );
 bad(conjn(polcoef(prodall,0)),lpr);
 bad(conjn(poldisc(prodall)),lpr);
 \\ Check orders and the nonzero other specialization on x^6-1.
 t=if(idx==3,pc[1],if(idx==2,pb[1],pa[1]));
 check(L[idx]%(x^6-1)^t==0);
 check(poldegree(gcd(L[idx]/(x^6-1)^t,x^6-1))==0);
 my(q0=conjn(subst(sy,x,1)));
 check(q0==conjn(subst(sy,x,-1)) && poldegree(sy%(x^3-1))<=0 && poldegree(sy%(x^3+1))<=0);
 bad(q0,lpr);
 Y=dm/t;
 for(i=1,3,f=max(f,d-#A[i]+if(i==idx,6*(1-1/Y),0)));
 my(g0=rate(Y,0),g1=rate(Y,1),sigma=3*(g0+g1),cost=log(conjn(subst(N,x,0))*M)/2);
 check(sigma>1 && g1/2<delta/Y && g1<g0 && g0<1/3);
 if(Y==2,check(g0*g1<(delta/Y)^2));
 ke=d*(log(12)/4+m[3])+log(vecmax(apply(size2,L)))/2;
 ke+=d*(delta*sum(j=1,3,w[j]*log(lpr[j]))+if(Y>2,g0*log(2),0));
 ke+=(sigma-1)*cost-sigma*log(q0)/2;
 my(bits=(ke/log(2)+sigma)/(sigma-1),expo=f*delta/(sigma-1));
 print(label,"  d=",d,"  sigma=",sigma*1.," bits=",bits*1.," R=",expo*1.);
 check(bits<7713 && expo<397)
}
v(n,r) = vector(n,j,r);
iu=Mod(y,y^2+1);
p=u7(x^6,1); test("A54",p,7,1,2,concat(v(6,1),v(24,2)),v(18,3),concat([6,6],v(6,7)),conjn(subst(p[2],x,1)),[14/3,3,16/9]);
p=u7(-(x^6-1)^2,4*x^6); test("C108",p,7,3,7,v(54,2),v(36,3),concat([v(6,2),[6,6],v(12,7)]),conjn(subst(p[2]%(x^6+1),x,1)),[17/3,3,16/9]);
p=u5(2*iu*(1+x^6),x^3); test("B36",p,5,2,4,v(18,2),concat(v(6,2),v(6,4)),concat([3,3],v(6,5)),conjn(subst(p[2],x,1)),[5,3,2]);
p=u5(x^12-6*x^6+1,x^3-x^9); test("C72",p,5,3,5,v(36,2),v(18,4),concat([v(6,1),[3,3],v(12,5)]),conjn(subst(p[2],x,-iu)),[5,3,2]);
print("All four done");
quit
