\\ Homogeneous layers H_n(a,1;r) of a polynomial in the two isolated inputs.
layer(f,n) = sum(i=0,n,polcoef(polcoef(f,i,x),n-i,y)*x^i);
infinitycheck(H,v)={
  my(A=apply(f->layer(f,40),H),B=apply(f->layer(f,39),H),C=apply(f->layer(f,38),H));
  my(lead=subst(A[1],r,v),L=lead/gcd(lead,deriv(lead,x))); L/=pollead(L,x);
  if(poldegree(L,x)!=19 || subst(L,x,0)!=0,error("unexpected infinity directions"));
  for(i=1,2,if(poldegree(A[i],x)!=38 || A[i]%L^2 || B[i]%L || poldegree(B[i],x)>38,error("unverified moving multiplicity")));
  my(h=vector(2,i,sum(k=0,2,(polcoef(subst((deriv(deriv(A[i],x),x)/2)*Z^2+deriv(B[i],x)*Z+C[i],r,v),k,Z)%L)*Z^k)));
  my(g=gcd(L,polresultant(h[1],h[2],Z)),lc=gcd(L,polcoef(h[1],2,Z)));
  print("fixed infinity points (with reflected chart) ",poldegree(L,x)+1,"; tangent and leading gcd degrees ",[poldegree(g,x),poldegree(lc,x)]);
  if(poldegree(g,x)>0 || poldegree(lc,x)>0,error("infinity branch needs another blowup"))
};
