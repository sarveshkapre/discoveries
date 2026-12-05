\\ Independent coefficient check with PARI/GP native rational functions.
a = 1 + u;
t = 3*a + v;
distfactor(k,z) = my(d=if(k==1,2,3), n=if(k==1,2*t,t-2)); 1-n/((z-t)*(z-d));
low(k) = my(d=if(k==1,2,3), n=if(k==1,2*t,t-2)); 1+n/((t-3)*(3*a-d));
bound(k) = low(k)^4 * distfactor(k,3*a) * distfactor(k,3*(t+1)/2)^3 * distfactor(k,3*t)^7 * distfactor(k,t+2*a)^2 * distfactor(k,2*t+a)^3;
counts(f) = if(type(f)=="t_INT",return([f>0,f<0])); sum(i=0,poldegree(f),counts(polcoef(f,i)));
check(f,expected) = my(c=[counts(numerator(f)),counts(denominator(f))]); if(c!=expected,error("unexpected sign counts: ",c)); print(c);
{
  L2=bound(2);
  check(L2-1,[[799,0],[617,0]]);
  check(bound(1)*L2-1,[[944,0],[756,0]]);
  print("PASS: both rational lower bounds are strictly greater than one.");
}
