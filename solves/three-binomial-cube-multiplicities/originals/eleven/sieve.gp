\\ Compute universal lower-edge coefficients before reducing modulo primes.
all_edge_rows(H)={my(v=11/7,P=[[-33/14,33/14],[-3/2,3/2],[-6/7,13/7],[-11/14,11/14],[-1/2,1/2],[5/7,2/7],[6/7,5/7],[3/2,1/2],[13/7,2/7],[15/7,6/7],[33/14,11/14],[5/2,1/2],[26/7,5/7],[55/14,11/14],[9/2,3/2],[39/7,6/7],[46/7,13/7],[99/14,33/14]],rows=List());
  for(i=1,#P,my(ab=track(P[i][1],P[i][2],v),f=apply(h->edgecoeff(h,ab[1],ab[2],v),H));listput(rows,[ab,f]));Vec(rows)
};
infprog(H)={
 my(A=apply(f->layer(f,40),H),B=apply(f->layer(f,39),H),C=apply(f->layer(f,38),H));
 my(lead=subst(A[1],r,11/7),L=lead/gcd(lead,deriv(lead,x)));L/=pollead(L,x);
 my(h=vector(2,i,((deriv(deriv(A[i],x),x)/2)%L)*Z^2+(deriv(B[i],x)%L)*Z+(C[i]%L)));
 [L,h[1],h[2]]
};
broad(D,infcheck,p,S)={
 my(OK=List(),L=infcheck[1]*Mod(1,p));
 if(poldegree(L,x)!=19 || poldegree(gcd(L,deriv(L,x)),x)!=0,return([]));
 for(k=0,p-1,my(v=Mod(k,p),safe=List());
  my(h1=Mod(1,p)*subst(infcheck[2],r,v),h2=Mod(1,p)*subst(infcheck[3],r,v));
  if(poldegree(gcd(L,polcoef(h1,2,Z)),x)>0 || poldegree(gcd(L,polresultant(h1,h2,Z)),x)>0,next);
  for(i=1,#D,my(row=D[i],ab=apply(f->lift(Mod(1,p)*subst(f,r,v)),row[1]),edges=row[2],eqs=vector(3,j,Mod(1,p)*subst(edges[j][3],r,v)));
   if(vecmin(vector(3,j,if(eqs[j] && polcoef(eqs[j],0,Z) && poldegree(eqs[j],Z)==edges[j][2],1,0))) && poldegree(gcd(eqs),Z)==0,listput(safe,ab);listput(safe,Vecrev(ab))));
  if(#setminus(Set(S[k+1]),Set(Vec(safe)))==0,listput(OK,k))
 );Vec(OK)
};
