fixed(v,i)={my(S=[0,1,2,3,v,2*v,3*v,x-3*y,x-y,x+y,x+3*y],E=chart(1,v,(x-3*y)/3,(x+3*y)/3));
my(q=E[i],f=E[1],R=polresultant(f,q,Z));R=stripnodes(R,S);R/=absolutecontent(R);
if(subst(R,y,-y)!=R,error("not even"));
my(sw=substvec(R,[x,y],[y,x]), g=sum(k=0,poldegree(sw,x)\2,polcoef(sw,2*k,x)*x^k));
substvec(g,[x,y],[y,x])};

slice(v)={
  my(A=fixed(v,2),B=fixed(v,3),T=polresultant(A,B,y));
  if(!T,error("inconclusive center projection ",v));
  my(C=Vec(nfroots(,T)),cand=List(),n=0,lines=0);
  for(i=1,#C,my(m=C[i],a=subst(A,x,m),b=subst(B,x,m),g=gcd(a,b),D);
    if(g,
      D=List();my(R=Vec(nfroots(,g)));
      for(j=1,#R,my(d);if(R[j]>0 && issquare(R[j],&d),listput(D,d)));D=Vec(D),
      lines++;my(P=[arm(0,1),arm(0,v),arm((m-3*x)/3,(m+3*x)/3)]);
      my(J=kernel_on_line(P));if(!J,error("free vertical line"));
      D=select(s->s>0,Vec(nfroots(,numerator(J))))
    );
    for(j=1,#D,my(d=D[j],P=[0,1,v,(m-3*d)/3,(m+3*d)/3],arms=[arm(0,1),arm(0,v),arm(P[4],P[5])]);
      if(#Set(P)==5 && #Set(concat(arms))==11,n++;if(support(P)[1],listput(cand,P)))
    )
  );[poldegree(T,x),#C,lines,n,Vec(cand)]
};
