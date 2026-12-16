\\ Exact elimination for three exponent pairs with one common endpoint.
default(parisize,128000000);
ratio_n(a,b) = 3*(a-2*b)*(a-3*b)*(3*a-b)*(3*a-2*b);
ratio_d(a,b) = 4*(2*a-b)^2*(2*a-3*b)^2;
moment_row(a,b,c) = {
  my(n = ratio_n(a,b)*ratio_n(a,c), d = ratio_d(a,b)*ratio_d(a,c));
  [n-d, 4*a*(n-d), a^2*(4*n-3*d)]
};
cross(a,b) = [a[2]*b[3]-a[3]*b[2],a[3]*b[1]-a[1]*b[3],a[1]*b[2]-a[2]*b[1]];
\\ Divisors listed here cannot vanish when all ten nodes are distinct.
strip_collisions(f) = {
  my(off=[1,x,y], terms=concat([0],vector(9,i,off[(i-1)\3+1]*((i-1)%3+1))));
  my(F=factor(f), out=1, h,g,islinear);
  for(k=1,matsize(F)[1],
    h=F[k,1]; islinear=0;
    for(i=1,#terms,for(j=1,i-1,
      g=terms[i]-terms[j];
      if(h*subst(subst(g,x,5),y,11)==g*subst(subst(h,x,5),y,11),islinear=1)
    ));
    if(!islinear,out*=h^F[k,2])
  );
  out
};
deriv_at(S,t) = prod(i=1,#S,if(S[i]==t,1,t-S[i]));
verify_common() = {
  my(r=moment_row(1,x,y),s=moment_row(x,1,y),t=moment_row(y,1,x));
  my(v=cross(r,s), det=strip_collisions(v*t~), conic=strip_collisions(v[2]^2-v[1]*v[3]));
  my(E=polresultant(det,conic,y),roots,ratios=Set([0,1,1/2,1/3,2,3,2/3,3/2]));
  if(!E,error("zero parameter resultant"));
  roots=Set(nfroots(,E)); if(#setminus(roots,ratios),error("surviving rational ratio ",roots));
  print("Ten nodes, determinant and conic: eliminant degree ",poldegree(E,x),"; rational roots ",roots);
  for(i=1,3,
    my(h=[2,3,3/2][i], fixed=Set([0,1,2,3,h,2*h,3*h]), S=concat(fixed,[y,2*y,3*y]));
    my(f=deriv_at(S,y)*deriv_at(S,3*y)-3*deriv_at(S,2*y)^2);
    if(!f,error("zero nine-node obstruction"));
    roots=Vec(nfroots(,f));
    for(j=1,#roots,if(#setunion(fixed,Set([roots[j],2*roots[j],3*roots[j]]))>8,error("nine-node candidate ",h," ",roots[j])));
    print("Nine nodes, ratio ",h,": all rational candidates have at most eight nodes: ",roots)
  );
  print("PASS common endpoint at every rational exponent span")
};
iferr(verify_common(),err,print(err);quit(1));
quit(0)
