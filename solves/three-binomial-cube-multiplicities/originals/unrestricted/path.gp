\\ Four distinct input exponents arranged as a path. All operations are over Q.
default(parisize,160000000);
Z=varhigher("Z",x); W=varhigher("W",Z);
arm(a,b)=[3*a,2*a+b,a+2*b,3*b];
\\ Each outside arm is oriented away from the endpoint it shares with the middle.
patharms(a,b,c,d)=[arm(b,a),arm(b,c),arm(c,d)];
rev(v)=Vecrev(v);
primitive_z(f)={my(n=numerator(f));n/content(Vec(n))};
square_rule(h)=primitive_z(h[3]^2-3*h[2]*h[4]);
split_rule(l,m)=primitive_z(3*l[1]*l[3]*m[3]-l[2]^2*m[3]-m[2]^2*l[3]);

\\ Remove factors only where two of the ten distinct symbolic nodes coincide.
strip_node_lines(f,S)={
  if(!f,error("identically zero projected condition"));
  for(i=1,#S,for(j=1,i-1,
    my(line=S[i]-S[j],n=0);
    if(poldegree(line,x)>0,
      n=valuation(f,line),
      if(poldegree(line,y)>0,n=valuation(substvec(f,[x,y],[y,x]),subst(line,y,x)))
    );
    if(n>0,f/=line^n)
  ));
  f
};

chart_arms(outer,X,Y)=if(outer,patharms(0,X,Y,1),patharms(X,0,1,Y));
span(X,Y)=lcm(denominator(X),denominator(Y))*(vecmax([0,1,X,Y])-vecmin([0,1,X,Y]));
ten(outer)={
  my(arms=chart_arms(outer,x,y),S=Set(concat(arms)));
  my(weights=vector(10,i,(Z+S[i])/prod(j=1,10,if(i==j,1,S[i]-S[j]))));
  my(h=vector(3,i,vector(4,j,weights[setsearch(S,arms[i][j])])));
  my(L=square_rule(h[1]),R=square_rule(h[3]),U=split_rule(h[1],h[2]),V=split_rule(h[3],rev(h[2])));
  if([poldegree(L,Z),poldegree(R,Z),poldegree(U,Z),poldegree(V,Z)]!=[2,2,3,3],error("wrong homogeneous degrees"));
  my(A=strip_node_lines(polresultant(L,R,Z),S));
  my(B=strip_node_lines(polresultant(if(outer,R,L),U,Z),S));
  my(C=strip_node_lines(polresultant(if(outer,L,R),V,Z),S));
  my(g=gcd(polresultant(A,B,y),polresultant(A,C,y)));
  if(!g,error("parameter elimination failed"));
  my(roots=Vec(nfroots(,g)),n=0,bound=0);
  for(i=1,#roots,for(j=1,#roots,
    my(X=roots[i],Y=1-roots[j]); \\ Reverse the path, then reflect t -> 1-t.
    if(#Set([0,1,X,Y])==4 && #Set(concat(chart_arms(outer,X,Y)))==10,
      n++;bound=max(bound,span(X,Y))
    )
  ));
  if([n,bound]!=if(outer,[24,16],[22,20]),error("unexpected ten-node coverage"));
  print(if(outer,"Outer","Inner")," chart, ten nodes. Rational projection ",roots,"; ",n," candidate pairs, maximum normalized span ",bound)
};

\\ Independent calculations on a line with nine distinct nodes.
\\ Route 1: interpolate two cubes from the third, using private cube identities.
project_on_line(a,b,t)={
  my(fixed=[a,b],E=Set(concat(fixed)),m=#E,eqs=List());
  my(H=vector(m,i,-sum(j=1,4,binomial(3,j-1)*Z^(4-j)*prod(k=1,m,if(k==i,1,(t[j]-E[k])/(E[i]-E[k]))))));
  for(k=0,7-m,listput(eqs,sum(j=1,4,binomial(3,j-1)*Z^(4-j)*t[j]^k*prod(l=1,m,t[j]-E[l]))));
  for(i=1,2,
    my(s=fixed[i],other=Set(fixed[3-i]),pr=vector(4,j,!setsearch(other,s[j])),h=vector(4,j,H[setsearch(E,s[j])]));
    for(j=1,2,if(pr[j]&&pr[j+1]&&pr[j+2],listput(eqs,h[j+1]^2-3*h[j]*h[j+2])));
    if(pr[1]&&pr[4],
      if(pr[2],listput(eqs,h[2]^3-27*h[1]^2*h[4]));
      if(pr[3],listput(eqs,h[3]^3-27*h[1]*h[4]^2))
    );
    if(vecmin(pr),listput(eqs,h[2]*h[3]-9*h[1]*h[4]))
  );
  my(q=select(f->f!=0,apply(f->if(!f,0,numerator(f)/Z^valuation(numerator(f),Z)),Vec(eqs))),G=0);
  for(i=2,#q,my(r=numerator(polresultant(q[1],q[i],Z)));if(r,G=if(G,gcd(G,r),r)));G
};
project_all(arms)={
  for(i=1,3,my(g=project_on_line(arms[1+i%3],arms[1+(i+1)%3],arms[i]));if(g,return(g)));0
};

\\ Route 2: use the one-dimensional aggregate moment kernel. Reconstruct powers
\\ of individual coefficients at a node and eliminate their sum.
sum_at_node(arms)={
  my(S=Set(concat(arms)),freq=vector(#S,i,sum(j=1,3,!!setsearch(Set(arms[j]),S[i]))));
  my(H=vector(#S,i,1/prod(j=1,#S,if(i==j,1,S[i]-S[j]))));
  my(priv=vector(3,i,select(j->freq[setsearch(S,arms[i][j])]==1,[1,2,3,4])));
  for(s=1,#S,
    my(p=Z,valid=1);
    for(i=1,3,
      my(slots=select(j->arms[i][j]==S[s],[1,2,3,4]));
      if(!#slots,next);
      my(k=slots[1],pr=select(j->j!=k,priv[i]));
      if(#pr<2,valid=0;break);
      my(a=pr[1],b=pr[2],m=b-a);
      my(ca=H[setsearch(S,arms[i][a])]/binomial(3,a-1),cb=H[setsearch(S,arms[i][b])]/binomial(3,b-1));
      my(f=binomial(3,k-1)^m*ca^(b-k)*cb^(k-a));
      p=polresultant(W^m-f,subst(p,Z,Z-W),W)
    );
    if(valid,my(test=numerator(subst(p,Z,H[s])));if(test,return(test)))
  );0
};

value(f,a,b)=subst(subst(f,x,a),y,b);
linekey(f)={
  my(c=value(f,0,0),key=[value(f,1,0)-c,value(f,0,1)-c,c]);
  key/=gcd(key);if(select(z->z!=0,key)[1]<0,-key,key)
};
canonical_affine(f)={my(c=subst(f,x,0),m=subst(f,x,1)-c);if(m,m*x+c,c)};

nine(outer)={
  my(S=Set(concat(chart_arms(outer,x,y))));
  my(lines=Set(concat(vector(#S,i,vector(i-1,j,linekey(S[i]-S[j]))))));
  my(total=0,residual=0,worst=0);
  for(k=1,#lines,
    my(L=lines[k]);if(!L[1]&&!L[2],next);
    my(X=if(L[2],x,-L[3]/L[1]),Y=if(!L[2],x,if(L[1],(-L[3]-L[1]*x)/L[2],-L[3]/L[2])));
    if(#Set([0,1,X,Y])!=4,next);
    my(arms=apply(v->apply(canonical_affine,v),chart_arms(outer,X,Y)),N=#Set(concat(arms)));
    if(N<=8,next);if(N!=9,error("collision line has ten nodes"));total++;
    my(G=if(outer,sum_at_node(arms),project_all(arms)));if(!G,error("no line obstruction ",L));
    my(roots=Vec(nfroots(,G)));
    for(i=1,#roots,
      my(a=subst(X,x,roots[i]),b=subst(Y,x,roots[i]));
      if(#Set([0,1,a,b])==4 && #Set(concat(chart_arms(outer,a,b)))==9,residual++;worst=max(worst,span(a,b)))
    )
  );
  if(total!=20 || worst>64,error("unexpected line coverage ",[total,residual,worst]));
  print(if(outer,"Outer","Inner")," chart, nine nodes. ",total," collision lines, ",residual," candidate pairs, maximum normalized span ",worst)
};
verify_path()={for(outer=0,1,ten(outer);nine(outer));print("PASS both path projections and both collision-line calculations")};
iferr(verify_path(),err,print(err);quit(1));
quit(0)
