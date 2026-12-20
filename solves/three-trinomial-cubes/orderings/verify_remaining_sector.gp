\\ Exact symbolic certificate for the near interactions and a T=1293/100 witness.
coefficients(p)=if(p!=0 && type(p)=="t_POL",concat(vector(poldegree(p)+1,i,coefficients(polcoef(p,i-1)))),[p]);
{
crosscheck(d,k,f,g)=
  my(l=d+k,m=g+2*l);
  my(a2n=prod(j=0,2,m+j*f)*prod(j=0,3,3*k+j*f));
  my(a2d=prod(j=0,2,g+2*k+j*f)*prod(j=0,3,2*d+3*k+j*f));
  my(a3n=prod(j=0,2,m-j*d)*prod(j=0,3,3*l+3*f-j*d));
  my(a3d=prod(j=0,2,m-j*d+2*f)*prod(j=0,3,3*l+f-j*d));
  my(b2n=prod(j=0,3,3*l+j*f-d)*prod(j=0,2,m+j*f-d));
  my(b2d=prod(j=0,3,3*l+j*f)*prod(j=0,2,g+2*k+j*f));
  my(b3n=prod(j=0,3,3*l-j*d+f)*prod(j=0,2,m+f-j*d));
  my(b3d=prod(j=0,3,3*l-j*d)*prod(j=0,2,m+2*f-j*d));
  my(polys=[b2n-b2d,b3n-b3d,a2n*b2n^2-a2d*b2d^2,a3n*b3n^2-a3d*b3d^2]);
  for(i=1,4,
    my(p=polys[i],c=select(a->a!=0,coefficients(p)));
    if(vecmin(c)<0 || subst(subst(subst(p,u,0),x,1),y,1)<=0,error("coefficient certificate"));
  );
  print("Positive polynomial differences: ",vector(4,i,#select(a->a!=0,coefficients(polys[i]))));
}
crosscheck(3*x,x+u,y,(4*x+u)/4);
crosscheck(3*x+u,x,y,x);
cube(a,b,c)=[3*a,2*a+b,2*a+c,a+2*b,a+b+c,a+2*c,3*b,2*b+c,b+2*c,3*c];
powvec(p)=concat(vector(3,i,cube(p[3*i-2],p[3*i-1],p[3*i])));
{
  ref=powvec([0,1,12,2,13,14,3,15,16]);
  v=[0,100000,1293000,144995,1293001,1293002,145005,1293003,1293004];
  e=powvec(v);
  if(#Set(e)!=30 || vecsort(e,,1)!=vecsort(ref,,1),error("order"));
  mult=[1,3,3,3,6,3,1,3,3,1];
  H=vector(30,i,mult[(i-1)%10+1]*prod(j=1,30,if(i==j,1,abs(e[i]-e[j]))));
  a=[H[1]*H[8]/(H[4]*H[3]),H[1]*H[10]/(H[3]*H[6]),H[14]*H[20]/(H[16]*H[18]),H[24]*H[30]/(H[26]*H[28])];
  b=[H[5]*H[4]/(H[3]*H[7]),H[5]*H[6]/(H[3]*H[9]),H[18]*H[15]/(H[17]*H[16]),H[28]*H[25]/(H[27]*H[26])];
  for(i=1,2,if(a[i]^100*b[i]^1293>=1,error("first two tests")));
  if(v[6]-v[5]!=1 || v[9]-v[8]!=1 || min(v[6]-v[4],v[9]-v[7])<128,error("gap weights"));
  if(b[3]>=1 || a[3]*b[3]^128>=1 || b[4]<=1 || a[4]*b[4]^128<=1,error("last two tests"));
  if(73*81>=80^2 || 3/24*(1+1/24)*(7/2+7/(2-1/24))>=1,error("distance bound"));
  print("PASS: 30-power ordering and products respectively <1, <1, <1, >1.");
}
