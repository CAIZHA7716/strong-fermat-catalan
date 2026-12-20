"""Two neighboring slots in six affine/min quantities, raw sum scaled by p."""
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("assertions required")
def raw(p,k,j,d,e,t):
    R=p*min(t,d)
    S=min(p*t,d)
    T=p*t+d
    Y=p*(t+e)
    U=p*t+e
    L=min(2*R,Y)
    return min([[(0,),(S,),(2*S,U)],
            [(R,),(T,R+S+1),(T+S,R+2*S+2,R+U+1)],
            [(L,),(R+T,Y+S+1,2*R+S+2),
             (2*T,2*R+2*S+4,R+T+S+1+int(p==2),Y+2*S+2,L+U+2)]][k][j])
def pair(p,k,j,d,e,t):
    return Q(raw(p,k,j,d,e,t),p)-Q(k+j,2)*t
