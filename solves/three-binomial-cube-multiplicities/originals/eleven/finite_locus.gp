\\ Work in the chart with connected endpoints 0,1,r and isolated endpoints x,y.
\\ The anchor fiber is computed from the GLOBAL polynomials before removing
\\ any specialized factors. Endpoints of the isolated pair can be interchanged.
widthpoly(f,v)={
  my(g=substvec(subst(f,r,v),[x,y],[x/3-y,x/3+y]));
  g=substvec(g,[x,y],[y,x]);
  if(subst(g,x,-x)!=g,error("remote swap failed"));
  g=sum(i=0,poldegree(g,x)\2,polcoef(g,2*i,x)*x^i);
  g=substvec(g,[x,y],[y,x]);g/absolutecontent(g)
};
allroots(f,var)={
  if(!f,error("identically zero residual"));
  my(s=f/gcd(f,deriv(f,var)),R=Vec(nfroots(,s)));if(#R!=poldegree(s,var),error("nonrational residual"));R
};
anchors(H,v)={
  my(h=apply(f->widthpoly(f,v),H),t=polresultant(h[1],h[2],y),u=polresultant(h[1],h[3],y));
  my(centers=allroots(gcd(t,u),x),out=List());
  for(i=1,#centers,my(m=centers[i],g=gcd(apply(f->subst(f,x,m),h)),wide=allroots(g,y));
    for(j=1,#wide,my(d);if(wide[j]<=0 || !issquare(wide[j],&d),error("width outside anchor chart"));
      listput(out,[m,d])));
  print("center projection degrees ",[poldegree(t,x),poldegree(u,x)],"; anchor pairs ",#out);
  Vec(out)
};
track(m,d,v)={
  my(K=[0,1,2,3,r,2*r,3*r],J=List(),S=List());
  for(i=0,3,for(j=1,7,if(m+(2*i-3)*d==subst(K[j],r,v),listput(J,i);listput(S,K[j]))));
  if(#J<2,error("expected two colliding expanded slots"));
  my(gap=(S[2]-S[1])/(J[2]-J[1]),a=(S[1]-J[1]*gap)/3);
  if(subst(a,r,v)!=m/3-d || subst(a+gap,r,v)!=m/3+d,error("wrong endpoints"));
  [a,a+gap]
};
edgecoeff(H,a,b,v)={
  my(f=subst(subst(H,r,v),x,x+subst(a,r,v)));
  f=subst(f,y,y+subst(b,r,v));
  my(I=valuation(subst(f,y,0),x),J=valuation(subst(f,x,0),y));
  if(I<1 || J<1 || I>20 || J>20,error("unexpected intercepts ",[I,J]));
  my(s=subst(H,x,x+a),e=0);
  for(i=0,I,my(h=subst(polcoef(s,i,x),y,y+b),cut=(I-i)*J/I);
    if(h && valuation(h,y)<cut,error("a monomial below the face survives over Q(r)"));
    if(denominator(cut)==1,e+=polcoef(h,cut,y)*Z^cut));
  [I,J,e]
};
face(H,a,b,v)={
  my(row=edgecoeff(H,a,b,v),e=subst(row[3],r,v));
  if(!polcoef(e,0,Z) || poldegree(e,Z)!=row[2],error("edge coefficient lost at anchor"));
  [row[1]/row[2],e]
};
checkanchor(H,v)={
  my(P=anchors(H,v));
  for(i=1,#P,my(ab=track(P[i][1],P[i][2],v),f=apply(h->face(h,ab[1],ab[2],v),H));
    if(#Set(apply(e->e[1],f))==1 && poldegree(gcd(apply(e->e[2],f)),Z)>0,error("possible escaping branch ",P[i]));
  );print("affine collision neighborhoods certified ",#P);
  infinitycheck(H[1..2],v)
};
