\\ Q[t], identities for the order-7 Tate normal form and its quotient
{
my(t='t,C=t*(t-1),B=t*C,b2=(1-C)^2-4*B,b4=-(1-C)*B,b6=B^2);
my(c4=b2^2-24*b4,c6=-b2^3+36*b2*b4-216*b6,A=-c4/48,D=-c6/864);
my(U=t*(t-1),Q=t^3-8*t^2+5*t+1,P=t^2-t+1,g=P*(Q^2+245*Q*U+2401*U^2));
my(X=[0,B,C]+[1,1,1]*b2/12);
my(A1=A-10*sum(i=1,3,3*X[i]^2+A),D1=D-14*sum(i=1,3,5*X[i]^3+3*A*X[i]+2*D));
if(B*(B-C)!=C^3,error("normal form"));
if(-16*(4*A^3+27*D^2)!=U^7*Q,error("discriminant"));
if(-16*(4*A1^3+27*D1^2)!=U*Q^7 || -48*A1!=g,error("quotient"));
if(P^3!=Q^2+13*Q*U+49*U^2,error("P"));
if(polresultant(U,Q,t)^2!=1 || polresultant(U,g,t)^2!=1,error("resultant"));
print("PASS identities over Q[t], quotient c4 = ",g);
print("PASS quotient Delta = U*Q^7, res(U,Q)=",polresultant(U,Q,t),", res(U,g)=",polresultant(U,g,t));
for(j=0,2,if(subst(Q,t,j)%3==0,error("root mod 3")));
print("PASS Q has no projective root mod 3 since it is monic and has no affine root")
}
quit
