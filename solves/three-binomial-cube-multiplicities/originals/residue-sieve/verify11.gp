\\ Independent prime-11 check using PARI's finite-field linear algebra.
\\ Run with gp -q -f verify11.gp. Six distinct endpoints are assumed.
\\ A point z of the moment kernel is a vector of the twelve cube coefficients.

grid(d,n) = {
  if(d==1, return([[n]]));
  my(points=List(), tails);
  for(first=0,n,
    tails=grid(d-1,n-first);
    for(i=1,#tails, listput(points,concat([first],tails[i]))));
  Vec(points)
};

checkpairs(pairs) = {
  my(nodes=vector(12), p=11);
  for(i=1,3, for(j=0,3,
    nodes[4*(i-1)+j+1]=(3-j)*pairs[i][1]+j*pairs[i][2]));
  my(moments=matrix(8,12,i,j,Mod(nodes[j],p)^(i-1)));
  my(kernel=lift(matker(moments)), d=matsize(kernel)[2]);
  if(moments*kernel!=matrix(8,d), error("invalid kernel"));
  my(points=grid(d,4), multipliers=grid(d,2), size4=binomial(d+3,4));
  if(#points!=size4, error("grid size"));
  my(values=matrix(size4,9*#multipliers));
  for(r=1,size4,
    my(t=points[r], z=kernel*t~, quadrics=vector(9));
    for(i=0,2,
      my(a=z[4*i+1], b=z[4*i+2], c=z[4*i+3], e=z[4*i+4]);
      quadrics[3*i+1]=b^2-3*a*c;
      quadrics[3*i+2]=c^2-3*b*e;
      quadrics[3*i+3]=b*c-9*a*e);
    for(j=1,#multipliers,
      my(m=prod(k=1,d,t[k]^multipliers[j][k]));
      for(q=1,9, values[r,9*(j-1)+q]=m*quadrics[q])));
  [12-d, size4, matrank(Mod(1,p)*values)]
};

\\ Quartic evaluations at nonnegative tuples summing to four determine the
\\ polynomial over F_11. On the plane sum(t)=4, eliminate the last variable.
\\ Polynomials of degree <=4 there have the triangular binomial basis
\\ prod(binomial(t_i,a_i)) for sum(a_i)<=4. Its evaluation matrix has
\\ diagonal one at these points. Homogenization with sum(t)/4 inverts
\\ restriction, since four is a unit. Thus full evaluation rank is full
\\ quartic rank, including points and polynomials over the algebraic closure.

run() = {
  my(count=0, failures=0, rankcount=Map(), rec, pairs, key);
  for(a=2,7, for(b=a+1,8, for(c=b+1,9, for(e=c+1,10,
    for(k=1,3,
      pairs=[[0,1],[[a,b],[a,c],[a,e]][k],[[c,e],[b,e],[b,c]][k]];
      rec=checkpairs(pairs);
      key=Str(rec);
      mapput(rankcount,key,if(mapisdefined(rankcount,key),mapget(rankcount,key),0)+1);
      if(rec[2]!=rec[3], print("Rank failure ",pairs," ",rec); failures++);
      count++)))));
  print("p=11, anchored arm (0,1), six distinct endpoints");
  print("Moment rank, dimension of quartics, observed rank -> cases");
  my(stats=Mat(rankcount));
  for(i=1,matsize(stats)[1], print(stats[i,1]," -> ",stats[i,2]));
  print("Diagrams: ",count,", rank failures: ",failures);
  if(count!=378 || failures!=0, error("certificate check failed"));
  \\ Two identical arms admit opposite nonzero cubes, an exact common zero.
  rec=checkpairs([[0,1],[0,1],[2,3]]);
  print("Repeated-arm control: quartic rank ",rec[3]," of ",rec[2]);
  if(rec[3]>=rec[2],error("repeated-arm control failed"));
  \\ Compare a diagram with its transform e -> 7*e+4 (mod 11).
  pairs=[[0,1],[2,4],[3,8]];
  if(checkpairs(pairs)!=checkpairs(apply(v->apply(x->(7*x+4)%11,v),pairs)),
    error("affine control failed"));
  print("Affine control: equal ranks")
};

run();
