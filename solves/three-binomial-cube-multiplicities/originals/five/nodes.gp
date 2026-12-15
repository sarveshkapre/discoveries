\\ Exact equations on collision flats. Variables x,y are free chart coordinates.
default(parisize, 180000000);
default(parisizemax, 800000000);
Z=varhigher("Z",x); W=varhigher("W",Z);
canon(f)={my(c=substvec(f,[x,y],[0,0]),a=substvec(f,[x,y],[1,0])-c,b=substvec(f,[x,y],[0,1])-c);if(a,a*x,0)+if(b,b*y,0)+c};
arm(a,b)=vector(4,j,canon((4-j)*a+(j-1)*b));
layout(r,a,b)=[arm(0,1),arm(0,r),arm(a,b)];
line_strip(f,S)={
  if(!f,return(0));
  for(i=1,#S,for(j=1,i-1,
    my(v=S[i]-S[j],n=0);
    if(poldegree(v,x)>0,n=valuation(f,v),if(poldegree(v,y)>0,n=valuation(substvec(f,[x,y],[y,x]),subst(v,y,x))));
    if(n,f/=v^n)
  ));f
};
equations(arms,Q,Hgiven=[])={
  my(S=Set(concat(arms)), H=if(#Hgiven,Hgiven,vector(#S,i,subst(Q,W,S[i])/prod(j=1,#S,if(j==i,1,S[i]-S[j])))));
  my(ids=apply(v->apply(t->setsearch(S,t),v),arms));
  my(priv=vector(3,i,select(k->sum(j=1,3, !!setsearch(Set(ids[j]),ids[i][k]))==1,[1,2,3,4])));
  my(g=vector(3,i,vector(4,k,H[ids[i][k]]/binomial(3,k-1))),conds=List());
  for(i=1,3,for(a=1,2,for(b=a+1,3,for(c=b+1,4,
    if((#priv[i]!=4 || c-a==2)&&setsearch(priv[i],a)&&setsearch(priv[i],b)&&setsearch(priv[i],c),
      my(d=gcd(c-b,b-a));listput(conds,g[i][b]^((c-a)/d)-g[i][a]^((c-b)/d)*g[i][c]^((b-a)/d))
    )
  ))));
  \\ For each shared node reconstruct its summands whenever the arm has a
  \\ consecutive pair of private slots. Private coefficients are all nonzero.
  for(n=1,#S,
    my(f=H[n],count=0,ok=1);
    for(i=1,3,
      my(idx=select(k->ids[i][k]==n,[1,2,3,4]));if(!#idx,next);count++;
      my(k=idx[1],pairs=select(a->setsearch(priv[i],a)&&setsearch(priv[i],a+1),[1,2,3]));
      if(!#pairs,ok=0;break);
      my(a=pairs[1]);f-=binomial(3,k-1)*g[i][a]^(a+1-k)*g[i][a+1]^(k-a)
    );if(ok && count>1,listput(conds,f))
  );
  \\ Recover both missing slots of a cube from the other contributors.
  for(i=1,3,if(#priv[i]!=2,next);
    my(v=g[i],ok=1);
    for(k=1,4,if(setsearch(priv[i],k),next);my(n=ids[i][k],z=H[n]);
      for(j=1,3,if(j==i,next);
        my(slots=select(m->ids[j][m]==n,[1,2,3,4]));if(!#slots,next);
        my(m=slots[1],pairs=select(b->setsearch(priv[j],b)&&setsearch(priv[j],b+1),[1,2,3]));
        if(!#pairs,ok=0;break);
        my(b=pairs[1]);for(h=2,#pairs,if(abs(2*m-2*pairs[h]-1)<abs(2*m-2*b-1),b=pairs[h]));
        z-=binomial(3,m-1)*g[j][b]^(b+1-m)*g[j][b+1]^(m-b)
      );if(!ok,break);v[k]=z/binomial(3,k-1)
    );
    if(ok,listput(conds,v[2]^2-v[1]*v[3]);listput(conds,v[3]^2-v[2]*v[4]);listput(conds,v[2]*v[3]-v[1]*v[4]))
  );
  select(t->t,Vec(conds))
};
nine(r,a,b)={
  my(arms=layout(r,a,b),eq=equations(arms,1),G=0);
  for(j=1,#eq,G=gcd(G,numerator(eq[j])));if(!G,G=sum_at_node(arms));if(!G,error("no 9-node obstruction"));
  my(R=Vec(nfroots(,G)), out=List());
  for(i=1,#R,my(P=apply(f->subst(f,x,R[i]),[r,a,b]));if(#Set(concat([0,1],P))==5 && #Set(concat(layout(P[1],P[2],P[3])))==9,listput(out,P)));
  Vec(out)
};
clear_z(t,S)={
  my(f=numerator(t),c=content(Vec(f)));
  my(rem=line_strip(c,S));
  if(deriv(rem,x) || deriv(rem,y),return(f));
  f/c
};
\\ On the second route set a private coefficient to 1 and a second to Z.
pivots(arms,S)={
  my(priv=select(t->sum(i=1,3,!!setsearch(Set(arms[i]),t))==1,S));
  my(a=priv[1],b=priv[#priv],E=setminus(S,Set([a,b])));
  if(#E!=8,error("expected eight pivots"));
  vector(#S,i,if(S[i]==a,1,if(S[i]==b,Z,-sum(j=1,2,if(j==1,1,Z)*prod(k=1,8,if(E[k]==S[i],1,(if(j==1,a,b)-E[k])/(S[i]-E[k])))))))
};
projection(arms,route)={
  my(S=Set(concat(arms)),raw=if(route,equations(arms,0,pivots(arms,S)),equations(arms,Z+W)));
  my(eq=apply(f->clear_z(f,S),raw),rr=List());
  for(j=2,#eq,for(i=1,j-1,
    my(r=line_strip(polresultant(eq[i],eq[j],Z),S));if(!r,next);
    for(k=1,#rr,my(u=polresultant(rr[k],r,y));if(u,return(Vec(nfroots(,numerator(u))))));
    listput(rr,r)
  ));error("no finite-kernel projection")
};
constant_proj(arms)={
  my(S=Set(concat(arms)),eq=apply(f->line_strip(numerator(f),S),equations(arms,1)));
  for(i=1,#eq,for(j=i+1,#eq,my(u=polresultant(eq[i],eq[j],y));if(u,return(Vec(nfroots(,numerator(u)))))));
  error("no constant-kernel projection")
};

finish_line(P)={
  my(arms=layout(P[1],P[2],P[3]));
  if(#Set(concat([0,1],P))<5 || #Set(concat(arms))<10,return([]));
  my(g=project_all(arms));
  if(!g,
    my(eq=equations(arms,Z+W),h=0,G=gcd(apply(numerator,equations(arms,1))));
    for(i=1,#eq,for(j=i+1,#eq,my(u=polresultant(numerator(eq[i]),numerator(eq[j]),Z));if(u,h=gcd(h,u))));
    if(!h || !G,error("inconclusive specialized line ",P));g=G*h
  );
  my(R=Vec(nfroots(,numerator(g))),out=List());
  for(i=1,#R,my(pt=apply(f->subst(f,x,R[i]),P));if(#Set(concat([0,1],pt))==5 && #Set(concat(layout(pt[1],pt[2],pt[3])))==10,listput(out,pt)));
  Vec(out)
};
ten(r,a,b,route=0)={
  my(arms=layout(r,a,b),out=[],params=[r,a,b]);
  if(#Set(concat(arms))!=10,error("unexpected stratum"));
  my(X=projection(arms,route));if(!route,X=setunion(X,constant_proj(arms)));
  for(i=1,#X,my(P=apply(f->canon(substvec(f,[x,y],[X[i],x])),params));out=setunion(out,Set(finish_line(P))));
  out
};
