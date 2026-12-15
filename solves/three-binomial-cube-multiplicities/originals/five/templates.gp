\\ Four exponents from a short progression; x is the unrestricted fifth.
\\ First recover the quadratic Q of the aggregate kernel from the remote arm.
kernel_on_line(arms)={
  my(S=Set(concat(arms)),d=vector(11,i,prod(j=1,11,if(i==j,1,S[i]-S[j]))),t=arms[3]);
  my(Q=sum(i=1,3,d[setsearch(S,t[i])]*binomial(3,i-1)*Z^(i-1)*prod(j=1,3,if(i==j,1,(W-t[j])/(t[i]-t[j])))));
  my(h=vector(2,i,apply(s->subst(Q,W,s)/d[setsearch(S,s)],arms[i])));
  my(a=h[1],b=h[2],eq=[subst(Q,W,t[4])-d[setsearch(S,t[4])]*Z^3,a[3]^2-3*a[2]*a[4],b[3]^2-3*b[2]*b[4],3*a[1]*a[3]*b[3]-a[2]^2*b[3]-b[2]^2*a[3]],g=0);
  eq=apply(f->numerator(f),eq);
  for(i=1,#eq,if(eq[i],eq[i]/=Z^valuation(eq[i],Z)));
  for(i=2,#eq,my(u=polresultant(eq[1],eq[i],Z));if(u,g=gcd(g,u)));
  if(!g,error("quadratic-kernel line inconclusive ",arms));g
};
coverage(pts)={
  my(count=0,worst=[0,0]);
  for(i=1,5,for(j=1,4,if(j==i,next);for(k=j+1,5,if(k==i,next);
    my(o=setminus([1,2,3,4,5],vecsort([i,j,k])),arms=[arm(pts[i],pts[j]),arm(pts[i],pts[k]),arm(pts[o[1]],pts[o[2]])]);
    if(#Set(concat(arms))!=11,next);count++;
    my(g1=kernel_on_line(arms),g2=project_all(arms));if(!g2,error("two-cube projection inconclusive ",arms));
    for(v=1,2,my(T=Vec(nfroots(,numerator(if(v==1,g1,g2)))));for(z=1,#T,
      my(p=apply(f->subst(f,x,T[z]),pts));
      if(#Set(p)==5 && #Set(apply(f->subst(f,x,T[z]),concat(arms)))==11,worst[v]=max(worst[v],(vecmax(p)-vecmin(p))*lcm(apply(denominator,p))))
    ))
  )));[count,worst]
};
large_template()={
  my(primes=[11,13,17,19,23,29,31],M=prod(i=1,#primes,primes[i]));
  my(arms=[arm(0,1),arm(0,M+2),arm(2*M+5,x)]);
  my(gs=[kernel_on_line(arms),project_all(arms)]);
  for(i=1,2,if(!gs[i],error("missing large-family obstruction"));
    my(R=Vec(nfroots(,numerator(gs[i]))));
    for(j=1,#R,if(#Set([0,1,M+2,2*M+5,R[j]])==5 && #Set(apply(f->subst(f,x,R[j]),concat(arms)))==11,error("large-family residual ",R[j])))
  );
  M
};
