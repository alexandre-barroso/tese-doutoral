ClearAll[f,p,l,z,t,d,u,v,x,y,k,n,m,rr,ss,a,b,c,e,h,q,aa,uu,xx,kk,nn,mm,qq,cc];
f[q_] := 2 q/(1+q);
p[c_] := c^2-(a+1-b)c-a(1-b);
l = 2 e/(1+2 e);
z = a-l;
t = e(e-1)(1+h);
d = e^2(1+h)-e h;
u = (2-t)l+t;
v = (2-t)z;
x = (1-d)l+1+d;
y = (1-d)z;
k = (1+e)^2/(1+4 e+e^2)x-u;
n = v+(1+e)^2/(1+4 e+e^2)(x-y)-b x;
m = ((1+e)^2/(1+4 e+e^2)-b)y;
q = l+(a-l)/c;
aa = 2 q/(1-q)-e(2+h);
rr = (aa+e(2+h))/(2+aa+e(2+h));
ss = (aa+e+e^2(1+h))/(1+aa+2 e+e^2(1+h));
checks = <|
  "TangentIdentity" -> (Together[f[uu]+2/(1+uu)^2 (xx-uu)-f[xx]-2(xx-uu)^2/((1+xx)(1+uu)^2)]===0),
  "PolynomialEnvelope" -> (Together[(1-c+2 a c/(a+c)-b)(a+c)+p[c]]===0),
  "FirstResponseExact" -> (Together[rr-q]===0),
  "FirstMeanExact" -> (Together[c rr+(1-c)l-a]===0),
  "SecondResponseIdentity" -> (Together[ss-(u c+v)/(x c+y)]===0),
  "SecondEquationPolynomial" -> (Together[(c ss+(1-c)(1+e)^2/(1+4 e+e^2)-b)(x c+y)+k c^2-n c-m]===0),
  "CoefficientsAtZero" -> (Simplify[{k,n,m}/.e->0]==={1,a+1-b,a-a b}),
  "FirstLimit" -> (Together[(rr/.e->0)-a/c]===0),
  "SecondLimit" -> (Together[(ss/.e->0)-2 a/(a+c)]===0),
  "CommonEnvelopeLimit" -> (Together[(c ss+(1-c)(1+e)^2/(1+4 e+e^2))/.e->0]===Together[1-c+2 a c/(a+c)]),
  "DeterminantPositive" -> Resolve[ForAll[{qq,cc},0<qq<1&&cc>0, cc(1-2 qq^2/(1+qq)^2)>cc/2],Reals],
  "QuadraticPositiveRoot" -> Resolve[ForAll[{kk,nn,mm},kk>0&&mm>0,kk((nn+Sqrt[nn^2+4 kk mm])/(2 kk))^2-nn((nn+Sqrt[nn^2+4 kk mm])/(2 kk))-mm==0],Reals]
|>;
<|"Checks"->checks,"AllTrue"->And@@Values[checks]|>
