\\ Use all three identities. Every common point must appear in both projections.
\\ A rational center is only accepted as settled if every algebraic width is
\\ a collision of expanded powers or of input exponents.
complexslice(v)={
  my(A=fixed(v,2),B=fixed(v,3),C=fixed(v,4));
  my(G=gcd(polresultant(A,B,y),polresultant(A,C,y)));
  if(!G,error("pair projections inconclusive ",v));
  my(S=G/gcd(G,deriv(G,x)),roots=Vec(nfroots(,S)),other=poldegree(S,x)-#roots,ok=0);
  if(other,return([#roots,other,-1]));
  for(i=1,#roots,my(m=roots[i],g=gcd([subst(A,x,m),subst(B,x,m),subst(C,x,m)]));
    if(!g,error("entire width line ",[v,m]));
    g=subst(g,y,x^2);
    my(a=m/3-x,b=m/3+x,K=[0,1,2,3,v,2*v,3*v,m-3*x,m-x,m+x,m+3*x],P=[0,1,v,a,b]);
    for(k=1,2,my(V=if(k==1,K,P));
      for(j=1,#V,for(i2=1,j-1,my(l=V[j]-V[i2]);if(poldegree(l,x)>0,g/=l^valuation(g,l)))));
    if(poldegree(g,x)>0,ok++)
  );[#roots,other,ok]
};
