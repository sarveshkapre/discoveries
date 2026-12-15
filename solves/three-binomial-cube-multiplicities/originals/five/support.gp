\\ Complete decision for the eleven-power case on a fixed rational support.
\\ Args are the shared vertex, its two leaves, and the two isolated ends.
support(P)={
  my(arms=[arm(P[1],P[2]),arm(P[1],P[3]),arm(P[4],P[5])],T=arms[3],S=Set(concat(arms)));
  if(#Set(P)!=5 || #S!=11,error("requires five input exponents and eleven distinct expanded powers"));
  my(d=vector(11,i,prod(k=1,11,if(i==k,1,S[i]-S[k]))));
  my(q=sum(i=1,3,d[setsearch(S,T[i])]*binomial(3,i-1)*Z^(i-1)*prod(k=1,3,if(k==i,1,(W-T[k])/(T[i]-T[k])))));
  my(h=vector(2,i,apply(s->subst(q,W,s)/d[setsearch(S,s)],arms[i])),a=h[1],b=h[2]);
  my(f=subst(q,W,T[4])-d[setsearch(S,T[4])]*Z^3);
  if(poldegree(f,Z)!=3,error("missing remote cubic"));
  my(g=gcd([f,a[3]^2-3*a[2]*a[4],b[3]^2-3*b[2]*b[4],3*a[1]*a[3]*b[3]-a[2]^2*b[3]-b[2]^2*a[3]]));
  if(poldegree(g,Z)<=0,return([0,1]));
  g/=gcd(g,deriv(g,Z));
  g/=gcd(g,Z*prod(i=2,4,a[i]*b[i]));
  if(poldegree(g,Z)<=0,return([0,1]));
  [polsturm(g),g/pollead(g,Z)]
};
