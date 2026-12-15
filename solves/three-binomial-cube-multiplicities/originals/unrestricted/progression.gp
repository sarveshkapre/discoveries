\\ Five support endpoints in arithmetic progression, arbitrary rational sixth.
default(parisize,64000000);
A=varhigher("A",x);
nodes(a,b)=[3*a,2*a+b,a+2*b,3*b];
strip_arm_zero(f)=if(f==0,0,f/A^valuation(f,A));
progression(anchor,left,right)={
  my(fixed=[nodes(left[1],left[2]),nodes(right[1],right[2])], ts=nodes(anchor,x));
  my(E=Set(concat(fixed)), m=#E, H=vector(m), eqs=List());
  for(i=1,m,
    H[i]=-sum(j=1,4,binomial(3,j-1)*A^(4-j)*prod(k=1,m,if(k==i,1,(ts[j]-E[k])/(E[i]-E[k]))))
  );
  for(k=0,7-m,listput(eqs,sum(j=1,4,binomial(3,j-1)*A^(4-j)*ts[j]^k*prod(l=1,m,ts[j]-E[l]))));
  for(i=1,2,
    my(s=fixed[i], other=Set(fixed[3-i]), priv=vector(4,j,!setsearch(other,s[j])));
    my(h=vector(4,j,H[setsearch(E,s[j])]));
    for(j=1,2,if(priv[j] && priv[j+1] && priv[j+2],listput(eqs,h[j+1]^2-3*h[j]*h[j+2])));
    if(priv[1] && priv[4],
      if(priv[2],listput(eqs,h[2]^3-27*h[1]^2*h[4]));
      if(priv[3],listput(eqs,h[3]^3-27*h[1]*h[4]^2))
    );
    if(vecmin(priv),listput(eqs,h[2]*h[3]-9*h[1]*h[4]))
  );
  my(q=select(z->z!=0,apply(strip_arm_zero,Vec(eqs))), g=0);
  for(i=2,#q,my(r=polresultant(q[1],q[i],A));if(r,g=if(g,gcd(g,r),r)));
  if(!g,error("elimination inconclusive ",[anchor,left,right]));
  Vec(nfroots(,g))
};

verify_progression()={
  my(nshape=0,nmatching=0,maximum=0);
  for(L=4,8,
    forvec(v=[[1,L-1],[1,L-1],[1,L-1]],
      my(pts=concat(concat([0],Vec(v)),[L]), worst=0);
      if(gcd(pts)!=1 || cmp(pts,vecsort(apply(a->L-a,pts)))>0,next);
      nshape++;
      for(k=1,5,
        my(a=pts[k],rest=setminus(pts,[a]));
        for(i=2,4,
          my(b=[rest[1],rest[i]],c=setminus(rest,b),roots=progression(a,b,c));
          for(j=1,#roots,
            my(r=roots[j],s=denominator(r));
            worst=max(worst,max(L*s,numerator(r))-min(0,numerator(r)))
          );
          nmatching++
        )
      );
      maximum=max(worst,maximum);print(pts,"  15 matchings  candidate span <= ",worst)
    ,2)
  );
  if([nshape,nmatching,maximum]!=[37,555,24],error("unexpected coverage ",[nshape,nmatching,maximum]));
  print("PASS nine-term progression: 37 templates, 555 matchings, maximum candidate span 24")
};
iferr(verify_progression(),err,print(err);quit(1));
quit(0)
