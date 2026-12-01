import json,os,urllib.request as r
U=os.environ["MAKEFUN_ENV_URL"]
def post(p,b):
 with r.urlopen(U+p,json.dumps(b).encode()) as x:return json.load(x)
S=[-1]*128;J=S[:];PM=[0]*32;PK=PM[:];A=[0,0,2,4,7,11,16,0]
for q in range(32):
 a=q>>2;f=(q&3)*2+(a&1);v=A[a]+(3 if 1<a<6 and 1<f<6 else 0)-(f in(0,7))
 if a==0:v+=8 if f in(2,6)else 4 if f==4 else 0
 PM[q]=v;PK[q]=3*(min(f,7-f)+min(a,7-a))-6
 for d in range(4):
  u=1 if d<2 else -1;w=1 if d%2 else -1;x=a+u;y=f+w
  if 0<=x<8 and 0<=y<8:S[q*4+d]=x*4+(y>>1)
  x=a+2*u;y=f+2*w
  if 0<=x<8 and 0<=y<8:J[q*4+d]=x*4+(y>>1)
def jp(a,q,kg,lo,hi,oc,th,tk,cr,out):
 y=0
 for d in range(lo,hi+1):
  l=J[q*4+d]
  if l<0 or oc>>l&1:continue
  m=S[q*4+d]
  if not th>>m&1:continue
  y=1;t=tk|1<<m
  if not kg and cr>>l&1:out.append(a|l<<5|1<<10|t<<11)
  else:jp(a,l,kg,lo,hi,oc&~(1<<m),th&~(1<<m),t,cr,out)
 if not y and tk:out.append(a|q<<5|tk<<11)
def gen(B,W,K,sd):
 us=(B,W)[sd];th=(W,B)[sd];oc=B|W;out=[];st=[]
 cr=(15<<28,15)[sd];lo=sd*2;u=us
 while u:
  x=u&-u;q=x.bit_length()-1;u^=x;kg=K>>q&1;n0=len(out)
  jp(q,q,kg,(lo,0)[kg],(lo+1,3)[kg],oc&~(1<<q),th,0,cr,out)
  if len(out)==n0:st.append((q,kg))
 if out:return out
 for q,kg in st:
  for d in range((lo,0)[kg],(lo+2,4)[kg]):
   t=S[q*4+d]
   if t>=0 and not oc>>t&1:out.append(q|t<<5|((not kg and cr>>t&1)<<10))
 return out
def ev(B,W,K):
 m=p=n=0;b=B|W
 while b:
  x=b&-b;q=x.bit_length()-1;b^=x;n+=1;k=K>>q&1;g=1 if B>>q&1 else -1;v=q if g>0 else 31-q
  m+=g*(130 if k else 100);p+=g*(PK[v] if k else PM[v])
 t=abs(m)*(24-n)//96
 return m+p+(t if m>=0 else -t)
def mk(B,W,K,sd,m):
 f=m&31;t=m>>5&31;c=m>>11;cr=m>>10&1;kg=K>>f&1
 if sd:B,W=B&~c,(W^(1<<f))|(1<<t)
 else:B,W=(B^(1<<f))|(1<<t),W&~c
 K&=~c
 if kg:K^=(1<<f)|(1<<t)
 elif cr:K|=1<<t
 return B,W,K
TT={};KL=[0]*260;HS=[0]*2048;ND=0;LM=0;AB=0;BG=18000
def sr(B,W,K,sd,qu,dp,al,be,pl,cp):
 global ND,AB
 ND+=1
 if LM and ND>=LM:AB=1;return 0
 if qu>=40 or pl>=cp:return 0
 mv=gen(B,W,K,sd)
 if not mv:return -100000+pl
 c0=mv[0]>>11
 if dp<=0 and not c0:
  v=ev(B,W,K);return v if sd==0 else -v
 key=(B,W,K,sd,qu,cp-pl)
 en=TT.get(key);tm=en[3] if en else -1
 if en and en[0]>=dp:
  s=en[1]-pl if en[1]>99000 else en[1]+pl if en[1]<-99000 else en[1]
  if en[2]==1 or en[2]==2 and s>=be or en[2]==3 and s<=al:return s
 hs=sd*1024;k0=KL[pl*2];k1=KL[pl*2+1]
 def ok(m):
  c=m>>11
  if m==tm:return 1<<30
  if c:return (1<<29)+c.bit_count()*16+(c&K).bit_count()*8
  if m>>10&1:return 1<<28
  if m==k0 or m==k1:return (1<<27)+(m==k0)
  return HS[hs+((m&31)*32)+((m>>5)&31)]
 mv.sort(key=ok,reverse=True)
 a0=al;best=-100000;bm=mv[0]
 for m in mv:
  B2,W2,K2=mk(B,W,K,sd,m)
  s=-sr(B2,W2,K2,1-sd,0 if m>>11 else qu+1,dp-1,-be,-al,pl+1,cp)
  if AB:return 0
  if s>best:best=s;bm=m
  if s>al:al=s
  if al>=be:
   if not m>>11 and not m>>10&1:
    if KL[pl*2]!=m:KL[pl*2+1]=KL[pl*2];KL[pl*2]=m
    HS[hs+((m&31)*32)+((m>>5)&31)]+=dp*dp+1
   break
 ss=best+pl if best>99000 else best-pl if best<-99000 else best
 TT[key]=(dp,ss,3 if best<=a0 else 2 if best>=be else 1,bm)
 return best
def rt(B,W,K,sd,qu,cp):
 global ND,AB,LM
 ND=0;AB=0
 mv=gen(B,W,K,sd)
 if len(mv)==1:return mv[0]
 n=len(mv);sc=[0]*n;od=[*range(n)];best=mv[0]
 for d in range(1,33):
  LM=0 if d==1 else BG;AB=0
  al=-100000
  for i in od:
   m=mv[i]
   B2,W2,K2=mk(B,W,K,sd,m)
   s=-sr(B2,W2,K2,1-sd,0 if m>>11 else qu+1,d-1,-100000,-al,1,cp)
   if AB:break
   sc[i]=s
   if s>al:al=s
  if AB:break
  od.sort(key=sc.__getitem__,reverse=True)
  best=mv[od[0]]
  if sc[od[0]]>=99000:break
 return best
sq=lambda n:(ord(n[1])-49)*4+((ord(n[0])-97)>>1)
def mt(m,lg):
 f=m&31;t=m>>5&31
 for s in lg:
  if sq(s[:2])!=f or sq(s[-2:])!=t:continue
  return s
 return lg[0]
def ps(p):
 B=W=K=0
 for i,ch in enumerate(p[:32]):
  k="bBwW".find(ch)
  if k<0:continue
  q=1<<i
  if k<2:B|=q
  else:W|=q
  if k&1:K|=q
 return B,W,K,0 if p[33]=='b' else 1,int(p[35:])
while (g:=post("/game",{}))["status"]!="done":
 while g["status"]=="your_move":
  B,W,K,sd,qu=ps(g["position"])
  g=post("/move",{"game":g["game"],"move":mt(rt(B,W,K,sd,qu,400-g["plies"]),g["legal_moves"])})
