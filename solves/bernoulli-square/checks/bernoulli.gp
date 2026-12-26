\\ Independent square-divisor screen for the two Luschny sequences.
\\ n and p limits below. The gcd with a fixed product of DISTINCT primes
\\ only identifies candidates. A witness is tested against its square.
screen(N,L) = {
 my(v=bernvec(N\2),p=1,t=0,b=0,z=1,acc=0);
 forprime(q=2,L,z*=q);
 for(j=1,N,
  my(m=j-1,r=if(isprime(j),j,1));
  b=if(m==1,-1/2,if(m%2,0,v[m\2+1]));
  t=r*t+r*p^2*b; p*=r;
  if(type(t)!="t_INT" || gcd(t,p)!=1,error("normalization"));
  if(j<16,print("prefix ",j," ",t," ",if(j==1,1,t+p)));
  for(u=0,1,
   if(u==1&&j<7,next);
   my(x=t+u*p,y=gcd(z,x),w=gcd(y,x/y));
   if(w!=1,
    forprime(q=2,L,if(w%q==0,if(x%(q*q)!=0,error("square check"));print("witness ",j," ",u," ",q))));
   acc+=1);
  if(j%500==0,print("n=",j," count=",acc)));
 print("end ",N," ",L," ",acc);
}
screen(4000,150000)
quit
