\\ A second anchor, in residue characteristic. Eliminate the center FIRST;
\\ insist every possible intersection over the algebraic closure has been covered.
modwidth(f,v)={
  my(g=substvec(subst(f,r,v),[x,y],[x/3-y,x/3+y]));
  g=substvec(g,[x,y],[y,x]);if(subst(g,x,-x)!=g,error("asymmetry"));
  g=sum(i=0,poldegree(g,x)\2,polcoef(g,2*i,x)*x^i);substvec(g,[x,y],[y,x])
};
splitroots(g,t,p)={
  if(!g,error("zero fiber"));my(s=g/gcd(g,deriv(g,t)),R=Vec(polrootsmod(s,p)));
  if(#R!=poldegree(s,t),error("algebraic extension required"));R
};
modanchors(H,v,p)={
  my(h=apply(f->modwidth(f,v),H),T=polresultant(h[1],h[2],x),U=polresultant(h[2],h[3],x));
  my(W=splitroots(gcd(T,U),y,p),P=List());
  for(j=1,#W,my(g=gcd(apply(f->subst(f,y,W[j]),h)),M=splitroots(g,x,p));if(!#M,next);
    my(D=Vec(polrootsmod(x^2-W[j],p)));if(#D!=2,error("needs a quadratic width"));
    for(i=1,#M,listput(P,[M[i],D[1]])));
  print("residue width projections ",[poldegree(T,y),poldegree(U,y)],"; affine pairs ",#P);Vec(P)
};
residuecheck(H,p,k)={
  my(v=Mod(k,p),P=modanchors(H,v,p));
  for(i=1,#P,my(ab=track(P[i][1],P[i][2],v),f=apply(h->face(h,ab[1],ab[2],v),H));
    if(#Set(apply(e->e[1],f))==1 && poldegree(gcd(apply(e->e[2],f)),Z)>0,error("possible residue lift")));
  infinitycheck(H[1..2],v);print("no eleven-power lift when r = ",lift(v)," mod ",p)
};
