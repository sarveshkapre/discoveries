\\ Independent derivation by Taylor convolution and direct divided differences.
\\ Run with gp -fq independent-taylor.gp. Every computation is exact.
check(a,b,msg) = if(a!=b,error(msg));
binjet(v,m) = vector(9,i,if(i%2,v^((i-1)/2),m*v^((i-2)/2))/(i-1)!);
timesjet(a,b) = vector(#a,n,sum(i=1,n,a[i]*b[n-i+1]));
cubejet(v,m,shift) = {
  my(e=vector(9,i,shift^(i-1)/(i-1)!), b=binjet(v,m));
  timesjet(e,timesjet(b,timesjet(b,b)))
};

common() = {
  my(a=[x,y,z], s=x+y+z, u=x*y+y*z+z*x, w=x*y*z);
  my(w0=27*s*u/119-36*s^3/833, b0=3*u/2-9*s^2/14);
  my(weights=[1/((x-y)*(x-z)),1/((y-x)*(y-z)),1/((z-x)*(z-y))]);
  my(diffs=vector(9), raw, b='B, k='K, v='V);
  \\ A symbolic quadratic interpolating the squared halfwidths, with
  \\ initially free leading and linear coefficients.
  raw=vector(3,i,cubejet(v*a[i]^2+k*a[i]+b,a[i],0));
  for(n=0,6,diffs[n+1]=n!*sum(i=1,3,weights[i]*raw[i][n+1]));
  check(diffs[3],3*(v+2),"quadratic width");
  check(subst(diffs[4],v,-2),21*k-36*s,"linear width");
  diffs=subst(subst(diffs,v,-2),k,12*s/7);
  check(diffs[5],-24*(b-b0),"constant width");
  diffs=subst(diffs,b,b0);
  check(diffs[6],612*(w-w0),"symmetric product");
  my(obstruction=-540/5831*(15*s^2-49*u)*(57*s^2-119*u));
  check(divrem(diffs[7]-obstruction,w-w0,x)[2],0,"order six obstruction");
  \\ After u=15*s^2/49, this provides the exact factorization.
  my(F='X^3-'S*'X^2+'U*'X-(27*'S*'U/119-36*'S^3/833));
  check(subst(F,'U,15*'S^2/49),('X-'S/7)*('X-3*'S/7)^2,"repeated means");
  print("PASS direct Taylor and barycentric derivation of common midpoint obstruction");
};

reflected() = {
  \\ y is the displacement and z the tilt; eliminate the displacement.
  my(a=cubejet(1,z,y), b=cubejet(1,0,0), c2=a[3]/b[3]);
  my(p=a[5]-b[5]*c2^2, q=a[7]-b[7]*c2^3);
  my(H=3915*z^12-14715*z^10+19467*z^8-10638*z^6+2115*z^4-45*z^2-100);
  my(res=polresultant(p,q,y), fact=factor(res));
  check(Set(Vec(fact[,1])),Set([z-1,z,z+1,H]),"tilt resultant");
  my(iv=[-121037894319/10^11,-121037894318/10^11]);
  check(polsturm(H,iv),1,"isolated tilt");
  check(polisirreducible(H),1,"tilt field");
  my(t=Mod(z,H), d=gcd(subst(p,z,t),subst(q,z,t)));
  check(poldegree(d,y),1,"unique displacement");
  my(w=-polcoef(d,0,y)/polcoef(d,1,y), j=cubejet(1,t,w));
  my(vv=j[3]/b[3], h);
  for(n=0,3,check(j[2*n+1],b[2*n+1]*vv^n,"even jet"));
  \\ These inequalities identify the same example, keep all coefficients
  \\ active, give distinct means and establish exact order eight.
  my(positive=[w-203548/100000,203549/100000-w,vv,-1-t,-w-3*t,
               b[9]*vv^4-j[9]]);
  for(i=1,#positive,
    h=lift(positive[i]);
    check(polsturm(h,iv),0,"constant sign on tilt interval");
    check(sign(subst(h,z,iv[1])),1,"sign at rational endpoint"));
  print("PASS exact order eight over the independent tilt field with three nonzero inputs");
};

iferr(common();reflected();quit(0),e,print(e);quit(1))
