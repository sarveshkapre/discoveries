\\ PARI/GP replay. Powers are scaled by three to give integer coefficients.
S=3*s; T=3*(3*s+2*x+y+w); b=z+x+2*y+s; a=b+3*x; c=2*b-3*y;
cube(u,v,h)=[3*u,2*u+v,2*u+h,u+2*v,u+v+h,u+2*h,3*v,2*v+h,v+2*h,3*h];
P=cube(0,S,T); Outside=cube(-a,-b,T+c); M=[1,3,3,3,6,3,1,3,3,1];
one(f)=substvec(f,[s,x,y,z,w],[1,1,1,1,1]);
mag(f)=if(one(f)>0,f,if(one(f)<0,-f,error("zero factor")));
own(i)=M[i]*prod(j=1,10,if(i==j,1,mag(P[i]-P[j])));
ext(i)=prod(j=1,10,mag(P[i]-Outside[j]));
stats(f)=if(type(f)=="t_INT",return([f>0,f<0])); sum(j=0,poldegree(f),stats(polcoef(f,j)));
test(v,a,b,c,d)=my(df=v[a]*v[b]-v[c]*v[d],counts=stats(df)); print(counts); if(counts[1]<=0 || counts[2]!=0,error("sign failure"));
for(k=1,2,V=vector(10,i,if(k==1,own(i),ext(i)));test(V,1,8,3,4);test(V,5,4,3,7));
