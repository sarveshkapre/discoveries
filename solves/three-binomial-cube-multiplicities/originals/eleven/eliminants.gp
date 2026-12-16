default(parisize,150000000);
default(parisizemax,900000000);
Z=varhigher("Z",x);

chart(U,V,A,B)={
  my(K=[0,U,2*U,3*U,V,2*V,3*V],T=vector(4,i,3*A+(i-1)*(B-A)));
  my(n=vector(7,i,sum(j=1,4,binomial(3,j-1)*Z^(j-1)*prod(k=1,7,if(k==i,1,T[j]-K[k])))));
  my(D=vector(7,i,prod(k=1,7,if(k==i,1,K[i]-K[k]))));
  my(f=sum(j=1,4,binomial(3,j-1)*Z^(j-1)*prod(k=1,7,T[j]-K[k])));
  my(a=[D[2]*D[4],-3*D[3]^2],b=[D[5]*D[7],-3*D[6]^2]);
  my(c=[3*D[2]^2*D[5]^2,-D[1]*D[3]*D[5]^2,-D[1]*D[6]*D[2]^2]);
  a/=gcd(a);b/=gcd(b);c/=gcd(c);
  [f,a[1]*n[3]^2+a[2]*n[2]*n[4],b[1]*n[6]^2+b[2]*n[5]*n[7],c[1]*n[1]*n[3]*n[6]+c[2]*n[2]^2*n[6]+c[3]*n[5]^2*n[3]]
};
\\ Remove only nonzero differences of the eleven required distinct nodes.
vline(f,l)={if(poldegree(l,x)>0,return(valuation(f,l)));if(poldegree(l,y)>0,return(valuation(substvec(f,[x,y],[y,x]),subst(l,y,x))));if(poldegree(l,r)>0,return(valuation(substvec(f,[x,r],[r,x]),subst(l,r,x))));0};
stripnodes(f,S)={for(i=1,#S,for(j=1,i-1,my(l=S[i]-S[j],v=vline(f,l));if(v,f/=l^v)));f};
absolutecontent(f)={if(type(f)=="t_INT" || type(f)=="t_FRAC",return(abs(f)));gcd(apply(absolutecontent,Vec(f)))};

make(i)={my(S=[0,1,2,3,r,2*r,3*r,3*x,2*x+y,x+2*y,3*y],E=chart(1,r,x,y));
my(R=polresultant(E[1],E[i],Z));if(!R,error("zero resultant"));R=stripnodes(R,S);R/absolutecontent(R)};
