\\ Run with gp -fq check.gp
assert_eq(lhs, rhs, label) = if (lhs != rhs, error(label));

moment(n) = sum(k=0, 3, binomial(3,k)*(1-t)^(3-k)*(1+t)^k*(2*k-3)^n)/8;
displaced(n) = sum(k=0, 3, binomial(3,k)*(1-t)^(3-k)*(1+t)^k*(z+2*k-3)^n)/8;

midpoint() = {
  my(F=x^3-s*x^2+u*x-w, v, moments, eq, bv, wv, r6, r7, example);
  my(F6,v6,intervals,h,order6);
  my(h2=polcoef(moment(2),0,t), a2=polcoef(moment(2),2,t));
  assert_eq([h2,a2],[3,6],"second derivative");
  \\ v = -2*x^2+A*x+b from moment 2. Moment 3 fixes A by its remainder.
  v = -2*x^2+A*x+b;
  assert_eq(polcoef(lift(Mod(21*x*v+6*x^3,F)),2,x),21*A-36*s,"third derivative");
  v = subst(v,A,12*s/7);
  moments = vector(8,i, sum(k=0, 3, if ((i-1-k)%2 == 0 && i-1>=k,
                polcoef(moment(i-1),k,t)*x^k*v^((i-1-k)/2))));
  eq = vector(8,i,polcoef(lift(Mod(moments[i],F)),2,x));
  assert_eq(eq[1..4],[0,0,0,0],"moments 0 through 3");
  bv = 3*u/2-9*s^2/14;
  assert_eq(eq[5],-24*(b-bv),"fourth derivative fixes b");
  wv = 27*s*u/119-36*s^3/833;
  assert_eq(subst(eq[6],b,bv),612*(w-wv),"fifth derivative fixes w");
  r6 = subst(subst(eq[7],b,bv),w,wv);
  r7 = subst(subst(eq[8],b,bv),w,wv);
  assert_eq(r6,-540/5831*(15*s^2-49*u)*(57*s^2-119*u),"sixth derivative");
  assert_eq(r7,7020/40817*s*(15*s^2-49*u)*(33*s^2-175*u),"seventh derivative");
  assert_eq(subst(subst(F,w,wv),u,15*s^2/49),(x-s/7)*(x-3*s/7)^2,"coincident means");
  assert_eq(3*57-119,52,"second factor incompatible with distinct real means");
  example = 2250*(x^3-x^2)^3-125*(x^4-x)^3+9*(x^5-1)^3;
  assert_eq(subst(example/(x-1)^7,x,1),2925,"maxkieff's seventh-order example");
  print("PASS common exponent midpoint: eliminated moments 0..7; sharpness witness checked");
  F6 = x^3-x^2+3*x/10-207/8330;
  v6 = -2*x^2+12*x/7-27/140;
  assert_eq(subst(subst(subst(F,w,wv),s,1),u,3/10),F6,"order-six witness means");
  assert_eq(subst(subst(subst(v,b,bv),s,1),u,3/10),v6,"order-six witness widths");
  intervals = [[136/1000,137/1000],[366/1000,367/1000],[496/1000,497/1000]];
  for(i=1,3,
    assert_eq(polsturm(F6,intervals[i]),1,"three distinct isolated real means");
    assert_eq(polsturm(v6,intervals[i]),0,"width sign constant");
    assert_eq(sign(subst(v6,x,intervals[i][1])),1,"positive squared width");
    assert_eq(polsturm(v6-x^2,intervals[i]),0,"input is a genuine binomial")
  );
  order6 = subst(subst(r6,s,1),u,3/10);
  if (order6==0,error("sixth derivative should survive"));
  print("PASS common midpoint and all input values nonzero: sharp real-exponent order 6");
}

reflection() = {
  my(p=3*displaced(4)-7*displaced(2)^2, q=9*displaced(6)-61*displaced(2)^3);
  my(f=145*z^12-990*z^10-7344*z^8+48915*z^6+115965*z^4-679050*z^2-16875);
  my(degenerate=[t-1,t^2,t+1], root, d, zz, tt, c2, eighth, signs, h);
  my(bounds=[203548/100000,203549/100000]);
  assert_eq(polresultant(p,q,t),-3851755393646592*(z-3)^4*z^4*(z+3)^4*f,"resultant");
  assert_eq(vector(7,i,lift(Mod(subst(f,z,i-1),7))),[2,4,5,2,2,5,4],"mod 7");
  for(i=1,3,
    root = 3*(i-2);
    d = gcd(subst(p,z,root),subst(q,z,root));
    assert_eq(d/pollead(d,t),degenerate[i],"exceptional rational displacement")
  );
  print("PASS reciprocal pair: exact resultant, mod 7 exclusion, three rational cases");
  assert_eq(polisirreducible(f),1,"irreducible real witness field");
  assert_eq(polsturm(f,bounds),1,"isolated real root");
  zz = Mod(z,f);
  d = gcd(subst(p,z,zz),subst(q,z,zz));
  assert_eq(poldegree(d,t),1,"one t for the selected algebraic z");
  tt = -polcoef(d,0,t)/polcoef(d,1,t);
  c2 = subst(subst(displaced(2),z,zz),t,tt)/3;
  for(n=0,3,
    assert_eq(subst(subst(displaced(2*n),z,zz),t,tt), subst(moment(2*n),t,0)*c2^n,
              "even moment of real-exponent witness")
  );
  eighth = subst(subst(displaced(8),z,zz),t,tt)-1641*c2^4;
  signs = [c2,zz+3*tt,tt+1,eighth];
  for(i=1,4,
    h=lift(signs[i]);
    assert_eq(polsturm(h,bounds),0,"constant sign on the isolating interval");
    assert_eq(sign(subst(h,z,bounds[1])),if(i==1,1,-1),"witness sign")
  );
  print("PASS algebraic real exponents: all three values 1, distinct means, exact order 8");
}

iferr(midpoint();reflection();quit(0),err,print(err);quit(1))
