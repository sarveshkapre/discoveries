\\ Two genuine binomial cubes and one monomial. Project over the rationals.
default(parisize,100000000);
Z=varhigher("Z",x);
remove_collisions(f,S)={
  if(!f,return(0));
  for(i=1,#S,for(j=1,i-1,
    my(t=S[i]-S[j],n=0);
    if(poldegree(t,x)>0,n=valuation(f,t),if(poldegree(t,y)>0,n=valuation(substvec(f,[x,y],[y,x]),subst(t,y,x))));
    if(n,f/=t^n)
  ));f
};
geometric(a,b)={
  my(h=vector(4,i,(a[i]-Z)*prod(j=1,4,a[i]-b[j])));
  [h[2]^2-h[1]*h[3],h[3]^2-h[2]*h[4],h[2]*h[3]-h[1]*h[4]]
};
\\ Independent setup. Interpolate the monomial on the two grids. Enforce
\\ the cube identities on their individual Lagrange cardinal coefficients.
strip_at_nodes(f,S)={my(n=numerator(f));for(i=1,8,n/=(Z-S[i])^valuation(n,Z-S[i]));my(c=content(Vec(n)),left=remove_collisions(c,S));if(deriv(left,x) || deriv(left,y),error("unexpected cardinal content"));n/c};
cardinal(a,S)={
  my(h=apply(t->prod(j=1,8,if(t==S[j],1,(Z-S[j])/(t-S[j]))),a));
  my(eq=[h[2]^2-3*h[1]*h[3],h[3]^2-3*h[2]*h[4],h[2]*h[3]-9*h[1]*h[4]]);
  apply(f->strip_at_nodes(f,S),eq)
};
replay(independent)={
  my(l=if(independent,[-3,-1,1,3],[0,1,2,3]),r=if(independent,apply(t->x+t*y,l),vector(4,i,x+(i-1)*y)),S=concat(l,r));
  my(q=if(independent,concat(cardinal(r,S),cardinal(l,S)),concat(geometric(l,r),geometric(r,l))));
  my(qs=List(),g=0);
  for(i=2,#q,my(f=remove_collisions(polresultant(q[1],q[i],Z),S));if(f,listput(qs,f)));
  for(i=2,#qs,my(u=polresultant(qs[1],qs[i],x));if(u,g=gcd(g,u)));
  if(!g,error("width projection failed"));
  my(ratios=select(t->t>=1,Vec(nfroots(,g))));if(ratios!=if(independent,[1,2,3],[1,2]),error("unexpected projected widths ",ratios));
  for(k=1,#ratios,
    my(Y=ratios[k],Q=apply(f->subst(f,y,Y),q),G=0);
    for(i=1,5,for(j=i+1,6,my(u=polresultant(Q[i],Q[j],Z));if(u,G=gcd(G,u))));
    if(!G,error("offset projection failed"));
    my(X=Vec(nfroots(,G)));
    for(j=1,#X,if(#Set(apply(f->substvec(f,[x,y],[X[j],Y]),S))==8,error("disjoint grids survived")));
    print(if(independent,"Cardinal","Derivative")," chart, width ratio ",Y,", candidate offsets ",X)
  );
};
iferr(replay(0);replay(1);print("PASS no two-binomial-plus-monomial witness at any rational span"),err,print(err);quit(1));
quit(0)
