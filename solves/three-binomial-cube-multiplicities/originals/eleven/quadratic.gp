\\ Independent assembly from the quadratic Vandermonde kernel on all eleven nodes.
qsection(v,index) = {
  my(K=[0,1,2,3,v,2*v,3*v],T=[x-3*y,x-y,x+y,x+3*y],S=concat(K,T));
  my(p=vector(4,i,prod(j=1,7,T[i]-K[j])));
  my(Q=s->sum(i=1,3,binomial(3,i-1)*Z^(i-1)*p[i]*(T[i]-T[4])*prod(j=1,3,if(i==j,1,s-T[j]))));
  my(data=vector(7,i,prod(j=1,7,if(i==j,1,K[i]-K[j]))*prod(j=1,4,K[i]-T[j])));
  my(h=vector(7,i,Q(K[i])/data[i]));
  my(f=Q(T[4])-Z^3*p[4]*prod(j=1,3,T[4]-T[j]),i=if(index==2,2,5));
  my(e=numerator(h[i+1]^2-3*h[i]*h[i+2]),R=polresultant(f,e,Z));
  if(!R,error("zero quadratic resultant"));
  R=stripnodes(R,S);R/=absolutecontent(R);
  if(subst(R,y,-y)!=R,error("odd quadratic eliminant"));
  my(sw=substvec(R,[x,y],[y,x]),g=sum(k=0,poldegree(sw,x)\2,polcoef(sw,2*k,x)*x^k));
  substvec(g,[x,y],[y,x])
};

qslice(v)={
  my(A=qsection(v,2),B=qsection(v,3),T=polresultant(A,B,x));
  if(!T,error("width projection vanished ",v));
  my(R=Vec(nfroots(,T)),widths=0,n=0);
  for(i=1,#R,my(d);if(R[i]<=0 || !issquare(R[i],&d),next); widths++;
    my(h=gcd(subst(A,y,R[i]),subst(B,y,R[i])));
    if(!h,error("free horizontal line ",[v,d]));
    my(C=Vec(nfroots(,h)));
    for(j=1,#C,my(m=C[j],a=m/3-d,b=m/3+d);
      if(#Set([0,1,v,a,b])==5 && #Set([0,1,2,3,v,2*v,3*v,3*a,2*a+b,a+2*b,3*b])==11,n++))
  );[poldegree(T,y),#R,widths,n]
};
