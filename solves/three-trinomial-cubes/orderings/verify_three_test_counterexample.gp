\\ Independent replay using actual signed coefficients and the 27 eliminations.
cube(a,b,c)=[3*a,2*a+b,2*a+c,a+2*b,a+b+c,a+2*c,3*b,2*b+c,b+2*c,3*c];
coeffs(a,b,c)=[a^3,3*a^2*b,3*a^2*c,3*a*b^2,6*a*b*c,3*a*c^2,b^3,3*b^2*c,3*b*c^2,c^3];
ref=concat([cube(0,1,12),cube(2,13,14),cube(3,15,16)]);
e=concat([cube(0,1,4500),cube(650,4501,4502),cube(700,4503,4504)]);
co=concat([coeffs(1,-1,1/100000),coeffs(1,-1,5/4),coeffs(-1,-1,1)]);
{
  projection(a,b,c)=
    my(p=e[b]-e[a],q=e[c]-e[b],keep=[a,b,c],
       v=vector(3,k,co[keep[k]]*prod(j=1,30,if(j==a||j==b||j==c,1,e[keep[k]]-e[j]))));
    if(min(p,q)<=0 || v[1]*v[2]>=0 || v[2]*v[3]>=0,error("projection or sign"));
    abs(v[1]/v[2])^q * abs(v[3]/v[2])^p * (p+q)^(p+q)/(p^p*q^q);
}
{
  if(#Set(ref)!=30 || #Set(e)!=30 || vecsort(ref,,1)!=vecsort(e,,1),error("order"));
  S=projection(1,3,5); U=projection(4,7,8); V=projection(6,9,10);
  D=projection(14,17,18); F=projection(15,16,20);
  if(vecmax([S,U,V,D,F])>=1,error("common coefficients"));
  if(!(92388593<10^8*S*U && 10^8*S*U<92388594),error("first pair"));
  if(!(40296208<10^8*S*V && 10^8*S*V<40296209),error("second pair"));
  if(!(2^-1356<D*F && D*F<2^-1355),error("third pair"));
  if(projection(24,27,28)*projection(25,26,30)<=2^4931,error("fourth pair"));
  print("PASS: three common failures and a fourth exclusion, from the signed projections.");
}
