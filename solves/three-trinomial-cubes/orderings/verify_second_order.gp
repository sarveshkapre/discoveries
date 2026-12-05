\\ Native PARI/GP rational functions for the two gap-uniform lower bounds.
a = 1+u;
t = 3*a+v;
distfactor(k,z) = my(d=if(k==1,2,3), n=if(k==1,2*t,t-2)); 1-n/((z-t)*(z-d));
low(k) = my(d=if(k==1,2,3), n=if(k==1,2*t,t-2)); 1+n/((t-3)*(3*a-d));
internal(k) = if(k==1,1+10*t*(7*t^2-t+10)/((t-3)*(t-2)*(2*t-1)*(3*t-2)),1+5*(14*t^2-41*t+32)/(6*(t-3)^2*(2*t-3)));
bound(k) = internal(k) * low(k)^2 * distfactor(k,-3*v/2) * distfactor(k,3*a) * distfactor(k,3*(t+1)/2)^3 * distfactor(k,3*t)^8 * distfactor(k,t+2*a)^2 * distfactor(k,2*t+a)^3;
counts(f) = if(type(f)=="t_INT",return([f>0,f<0])); sum(i=0,poldegree(f),counts(polcoef(f,i)));
check(f,expected) = my(c=[counts(numerator(f)),counts(denominator(f))]); if(c!=expected,error("unexpected sign counts: ",c)); print(c);
{
  lowerB=bound(2);
  check(lowerB-1,[[934,0],[806,0]]);
  check(bound(1)*lowerB-1,[[930,0],[860,0]]);
  print("PASS: B > 1 and A*B > 1 throughout the strict order.");
}
