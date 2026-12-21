cube(a,b,c)=[3*a,2*a+b,2*a+c,a+2*b,a+b+c,a+2*c,3*b,2*b+c,b+2*c,3*c];
coeffs(a,b,c)=[a^3,3*a^2*b,3*a^2*c,3*a*b^2,6*a*b*c,3*a*c^2,b^3,3*b^2*c,3*b*c^2,c^3];
ref=concat([cube(0,1,12),cube(2,13,14),cube(3,15,16)]);
\\ Direct signed Rolle projections at the four vertices.
w=[[0,1,600,2,609,610,3,622,623],[0,1,300,2,301,302,3,311,312],[0,1,50000,7500,50003,50035,7501,50040,50041],[0,1,2400,12,2422,2423,765,3195,3196]];
expected=[[198,-2,-23,-9],[-25,135,-27,-4],[-1,-3,250558,-7],[-6,-20,-15,217]];
co=concat([coeffs(1,-1,1),coeffs(1,-1,1),coeffs(-1,-1,1)]);
{
projection(e,a,b,c)=
  my(p=e[b]-e[a],q=e[c]-e[b],keep=[a,b,c],
    v=vector(3,k,co[keep[k]]*prod(j=1,30,if(j==a||j==b||j==c,1,e[keep[k]]-e[j]))));
  if(min(p,q)<=0 || v[1]*v[2]>=0 || v[2]*v[3]>=0,error("projection or sign"));
  abs(v[1]/v[2])^q * abs(v[3]/v[2])^p * (p+q)^(p+q)/(p^p*q^q);
}
{
for(i=1,4,
  x=w[i];e=concat(vector(3,j,cube(x[3*j-2],x[3*j-1],x[3*j])));
  if(#Set(e)!=30 || vecsort(ref,,1)!=vecsort(e,,1),error("order"));
  s=projection(e,1,3,5);
  pairs=[s*projection(e,4,7,8),s*projection(e,6,9,10),
    projection(e,14,17,18)*projection(e,15,16,20),
    projection(e,24,27,28)*projection(e,25,26,30)];
  bounds=vector(4,j,exponent(numerator(pairs[j]))-exponent(denominator(pairs[j])));
  for(j=1,4,if(pairs[j]<2^bounds[j],bounds[j]--));
  for(j=1,4,if(!(2^bounds[j] < pairs[j] && pairs[j] < 2^(bounds[j]+1)),error("dyadic interval"));if((pairs[j]>1)!=(i==j),error("unexpected signs")));
  if(bounds!=expected[i],error("unexpected powers of two"));
  print(i," strict dyadic intervals from exponents ",bounds));
}
\\ Symbolic replay of the internal factors in the sector 3 < T <= 4.
{
  z='z; t=(4+3*z)/(1+z);
  mon=cube(0,1,t); mult=coeffs(1,1,1);
  heights=vector(10,i,mult[i]*prod(j=1,10,if(i==j,1,if(subst(mon[i]-mon[j],z,0)>0,mon[i]-mon[j],mon[j]-mon[i]))));
  ai=heights[1]*heights[8]/(heights[3]*heights[4]);
  bi=heights[5]*heights[4]/(heights[3]*heights[7]);
  da=(t-3)*(t-2)*(2*t-1)*(3*t-2);
  db=6*(t-3)^2*(2*t-3);
  if((ai-32)*da*(1+z)^4 != 2100*z^4+9245*z^3+13771*z^2+7192*z+380,error("internal A"));
  if((bi-16)*db*(1+z)^3 != 175*z^3+740*z^2+755*z+10,error("internal B"));
  if(4*(3/4)^2*(2/3)^7<=1/8 || (2/3)^2*(9/10)^7/3<=1/15,error("external constants"));
  if(16*(12/15)^2<=1 || 32*16^3*(96/(8*15^3))^2<=1,error("sector conclusion"));
  print("PASS: uniform first-test sector, 3 < T <= 4.");
}
