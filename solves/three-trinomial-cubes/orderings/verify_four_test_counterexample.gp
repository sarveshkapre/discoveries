\\ PARI/GP independent replay by signed projections and integer cross-multiplication.
cube(a,b,c)=[3*a,2*a+b,2*a+c,a+2*b,a+b+c,a+2*c,3*b,2*b+c,b+2*c,3*c];
coeffs(a,b,c)=[a^3,3*a^2*b,3*a^2*c,3*a*b^2,6*a*b*c,3*a*c^2,b^3,3*b^2*c,3*b*c^2,c^3];
e=concat([cube(0,1,150000),cube(30,150066,150224),cube(240,150940,150980)]);
c=concat([coeffs(1,-469/463,1),coeffs(1,-11/7,1),coeffs(-1,-11/10,1)]);
{
projection(i,j,k)=
  my(p=e[j]-e[i],q=e[k]-e[j],keep=[i,j,k]);
  my(v=vector(3,t,c[keep[t]]*prod(z=1,30,if(z==i||z==j||z==k,1,e[keep[t]]-e[z]))));
  if(min(p,q)<=0 || v[1]*v[2]>=0 || v[2]*v[3]>=0,error("exponents or projected signs"));
  my(a=abs(v[1]/v[2])*(p+q)/q,b=abs(v[3]/v[2])*(p+q)/p);
  [numerator(a)^q*numerator(b)^p,denominator(a)^q*denominator(b)^p];
}
{
  ref=concat([cube(0,1,12),cube(2,13,14),cube(3,15,16)]);
  if(#Set(e)!=30 || #Set(ref)!=30 || vecsort(e,,1)!=vecsort(ref,,1),error("order"));
  rows=[[1,3,5],[4,7,8],[6,9,10],[14,17,18],[15,16,20],[24,27,28],[25,26,30],[21,22,23],[25,26,27]];
  ratios=vector(#rows,i,projection(rows[i][1],rows[i][2],rows[i][3]));
  for(i=1,7,if(ratios[i][1]>=ratios[i][2],error("common assignment")));
  pairs=[[1,2],[1,3],[4,5],[6,7],[8,9]];
  floors=[-3,-4,-38770,-3749,10546];
  for(i=1,5,
    my(a=pairs[i][1],b=pairs[i][2],n=floors[i]);
    my(num=ratios[a][1]*ratios[b][1],den=ratios[a][2]*ratios[b][2]);
    if(n>=0,den=den<<n,num=num<<(-n));
    if(!(den<num && num<2*den),error("dyadic enclosure"));
    print("Product ",i,": strictly between 2^",n," and 2^",n+1));
  print("PASS: labeled order, seven signed projections and five integer comparisons.");
}
