\\ Quadratic interpolation on eleven nodes. Evaluate this chart over dual
\\ numbers for an independent Jacobian and check the eight raw moments.
quadratic_equations(v,a,b,z) = {
  my(K=[0,1,2,3,v,2*v,3*v],T=[3*a,2*a+b,a+2*b,3*b],S=concat(K,T));
  my(d=vector(11,i,prod(j=1,11,if(i==j,1,S[i]-S[j]))));
  my(allw=vector(4,i,binomial(3,i-1)*z^(i-1)));
  my(q=s->sum(i=1,3,d[7+i]*allw[i]*prod(j=1,3,if(i==j,1,(s-T[j])/(T[i]-T[j])))));
  my(h=vector(7,i,q(K[i])/d[i]));
  my(eq=[q(T[4])-d[11]*z^3,h[3]^2-3*h[2]*h[4],h[6]^2-3*h[5]*h[7],3*h[1]*h[3]*h[6]-h[2]^2*h[6]-h[5]^2*h[3]]);
  [eq,concat(h,allw),S]
};
check_smooth(p,P)={
  my(A=apply(t->Mod(t,p),P),Q=quadratic_equations(A[1],A[2],A[3],A[4]));
  if(#Set(Q[3])!=11 || #Set(concat([Mod(0,p),Mod(1,p)],A[1..3]))!=5 || !A[4],error("boundary support"));
  for(i=2,11,if(!Q[2][i],error("zero private weight")));
  if(Q[1]!=[0,0,0,0],error("equations failed"));
  my(mom=vector(8,i,sum(j=1,11,Q[2][j]*Q[3][j]^(i-1))));
  if(mom!=vector(8,i,0),error("moments failed"));
  my(cols=vector(4,j,my(v=A+vector(4,k,if(k==j,t+O(t^2),0)));
    apply(s->polcoef(s,1,t),quadratic_equations(v[1],v[2],v[3],v[4])[1])));
  my(det=matdet(matrix(4,4,i,j,cols[j][i])));if(!det,error("singular quadratic chart"));
  my(E=chart(1,r,x,y),V=[r,x,y,Z],J=matrix(4,4,i,j,deriv(E[i],V[j])));
  if(apply(f->substvec(f,V,A),E)!=[0,0,0,0],error("connected chart failed"));
  my(det2=matdet(substvec(J,V,A)));if(!det2,error("singular connected chart"));
  my(m=p,pt=A);
  for(i=1,6,m=m^2;pt=apply(q->Mod(q,m),lift(pt));
    pt=pt-(matsolve(substvec(J,V,pt),apply(f->substvec(f,V,pt),E)~))~;
    if(vecmax(apply(f->lift(substvec(f,V,pt)),E)),error("Hensel precision failed")));
  print("p ",p,"; (r,a,b,z) ",P,"; moments ",lift(mom),"; determinants ",lift([det,det2]),"; lift verified through p^64")
};
