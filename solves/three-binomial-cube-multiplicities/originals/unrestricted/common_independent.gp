\\ Independent projection. Construct cardinal denominators from the actual nodes,
\\ form pairs of binary-quadratic resultants, then eliminate the third offset.
default(parisize,128000000);
common_independent() = {
  my(z=varhigher("z",x), offsets=[1,x,y], S=[0,1,2,3,x,2*x,3*x,y,2*y,3*y]);
  my(q=vector(3), pairs=vector(2), d=vector(10,i,prod(j=1,10,if(i==j,1,S[i]-S[j]))));
  for(i=1,3,
    my(a=offsets[i], j=3*i-1);
    q[i]=d[j]*d[j+2]*(z+2*a)^2-3*d[j+1]^2*(z+a)*(z+3*a);
    my(g=content(Vec(q[i])));
    \\ This content divides both cardinal products (the z^2 and z^0
    \\ coefficients give an invertible linear combination away from a=0).
    q[i]/=g
  );
  for(i=1,2,
    my(E=polresultant(q[1],q[i+1],z), b=offsets[i+1], allowed=Set([1/3,1/2,2/3,1,3/2,2,3]));
    \\ Remove factors only on ratios whose nodes coincide.
    my(F=factor(E),keep=1);
    for(j=1,matsize(F)[1],
      my(h=F[j,1], skip=0);
      for(k=1,#allowed,if(subst(h,b,allowed[k])==0 && h==deriv(h,b)*(b-allowed[k]) && poldegree(h,b)==1,skip=1));
      if(!skip,keep*=h^F[j,2])
    );
    pairs[i]=keep
  );
  my(E=polresultant(pairs[1],pairs[2],y));
  if(!E,error("zero pairwise eliminant"));
  my(roots=Set(nfroots(,E)), forbidden=Set([0,1/3,1/2,2/3,1,3/2,2,3]));
  if(#setminus(roots,forbidden),error("surviving rational ratio ",roots));
  print("Ten nodes, raw cardinal derivatives and pairwise resultants: degree ",poldegree(E,x),"; rational candidates ",roots);
  \\ Nine nodes. Use signed eight-row Vandermonde cofactors, without D'.
  for(i=1,3,
    my(h=[2,3,3/2][i], fixed=Set([0,1,2,3,h,2*h,3*h]), S9=concat(fixed,[y,2*y,3*y]));
    my(cof=vector(3,k,(-1)^(6+k)*prod(i1=1,9,if(i1==6+k,1,prod(i2=1,i1-1,if(i2==6+k,1,S9[i1]-S9[i2]))))));
    my(f=cof[2]^2-3*cof[1]*cof[3]);
    if(!f,error("zero cofactor obstruction"));
    my(rr=nfroots(,f));
    for(k=1,#rr,if(#setunion(fixed,Set([rr[k],2*rr[k],3*rr[k]]))>8,error("surviving distinct configuration")));
    print("Nine nodes, signed cofactors, ratio ",h,": all rational candidates collapse")
  );
  print("PASS independent common-endpoint verification")
};
iferr(common_independent(),err,print(err);quit(1));
quit(0)
