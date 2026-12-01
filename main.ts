import fs from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const V={e:'#VALUE!'},A={e:'#N/A'},R={e:'#REF!'},U={e:'#NUM!'},M={e:'#NAME?'},J={e:'#DIV/0!'},C={e:'#CIRC!'};
const fin=x=>isFinite(x)?x:U,tr=v=>v?.e?v:Math.trunc(v);
const EP=Date.UTC(1899,11,30),D=864e5;
const TK=/\s*(?:(<>|<=|>=|[-+*/^&=<>%(),])|(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![\w.(])|([A-Za-z_][\w.]*))/y;
const P={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
const AR={'+':(x,y)=>fin(x+y),'-':(x,y)=>fin(x-y),'*':(x,y)=>fin(x*y),'/':(x,y)=>y==0?J:fin(x/y)};
const Y='TRUE',Z='FALSE';
const AN={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
function parse(src){const ts=[];let m;TK.lastIndex=0;
for(;;){if(!(m=TK.exec(src)))break;ts.push([m[1]?0:m[2]?1:m[3]?2:m[4]?3:4,m[1]||(m[2]?+m[2]:m[3]?m[3].slice(1,-1).replaceAll('""','"'):m[4]?m[4].replaceAll('$',''):m[5].toUpperCase())])}
let i=0;const isO=v=>ts[i]?.[0]==0&&ts[i]?.[1]==v;
function ex(m){let a;
if(isO('-')||isO('+')){const o=ts[i++][1];a=[5,o,ex(6)]}
else{const t=ts[i++];if(!t)throw 0;
if(t[0]==1||t[0]==2)a=[0,t[1]];
else if(t[0]==3){const p=t[1].split(':');if(p.length==1)a=[1,p[0].charCodeAt(0)-64,+p[0].slice(1)];
else{const b=p[0].charCodeAt(0)-64,c=+p[0].slice(1),d=p[1].charCodeAt(0)-64,e=+p[1].slice(1);a=[2,Math.min(b,d),Math.min(c,e),Math.max(b,d),Math.max(c,e)]}}
else if(t[0]==4){if(isO('(')){i++;const g=[];while(!isO(')')){g.push(ex(1));if(isO(','))i++}if(!isO(')'))throw 0;i++;a=[4,t[1],g]}
else if(t[1]==Y||t[1]==Z)a=[0,t[1]==Y];else a=[3,t[1]]}
else if(t[0]==0&&t[1]=='('){a=ex(1);if(!isO(')'))throw 0;i++}
else throw 0}
for(;;){if(isO('%')){i++;a=[6,a];continue}const t=ts[i];if(t?.[0]!=0)break;
const p=P[t[1]];if(!p||p<m)break;i++;a=[7,t[1],a,ex(p+1)]}return a}
return ex(1)}
const NUMRE=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toN=v=>{if(typeof v!='string')return typeof v=='number'?v:v==null?0:v?.e?v:+v;
const m=NUMRE.exec(v);return m?+m[1]/(m[2]?100:1):V};
const toT=v=>typeof v=='string'?v:v==null?'':v?.e?v:typeof v=='boolean'?(v?Y:Z):''+(+v.toPrecision(15));
const toB=v=>typeof v=='boolean'||v?.e?v:v===null?false:typeof v=='number'?v!==0:(u=>u==Y?true:u==Z?false:V)(v.toUpperCase());
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const nz=(v,o)=>v===null?(typeof o=='number'?0:typeof o=='string'?'':false):v;
const ord=(a,b)=>{a=nz(a,b);b=nz(b,a);
const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;
if(x==1)return(a=a.toLowerCase())<(b=b.toLowerCase())?-1:a>b?1:0;
return a<b?-1:a>b?1:0};
function wb(text){
const cs=[],fs=[];
for(const line of text.split('\n')){if(!line)continue;
const[ref,s]=line.split('\t');
const c=ref.charCodeAt(0)-64,r=+ref.slice(1),x={c,r,ref};
if(s[0]=='='){x.ast=parse(s.slice(1));fs.push(x)}
else x.v=s[0]=="'"?s.slice(1):s==Y?true:s==Z?false:/^-?\d+\.?\d*$/.test(s)?+s:s;
cs[r*32+c]=x}
function dp(a){const o=new Set(),st=[a];while(st.length){const n=st.pop(),k=n[0];
if(k==1){const x=cs[n[2]*32+n[1]];if(x&&x.ast)o.add(x)}
else if(k==2){for(const g of fs)if(g.c>=n[1]&&g.c<=n[3]&&g.r>=n[2]&&g.r<=n[4])o.add(g)}
else if(k==7)st.push(n[2],n[3]);else if(k==5||k==6)st.push(n[k==5?2:1]);
else if(k==4)for(const y of n[2])st.push(y)}return o}
for(const f of fs)f.ds=dp(f.ast);
const cy=new Set();
for(const f of fs){const s=new Set(),t=[f];let h=false;
while(t.length){const x=t.pop();if(x===f&&s.has(f)){h=true;break}if(!s.has(x)){s.add(x);t.push(...x.ds)}}if(h)cy.add(f)}
const vl=(c,r)=>{const x=cs[r*32+c];return!x?null:cy.has(x)?C:x.v};
const rc=n=>n[0]==2?[n[1],n[2],n[3],n[4]]:n[0]==1?[n[1],n[2],n[1],n[2]]:null;
const ci=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(vl(c,r));return o};
const lk=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];
if(x===null||x?.e||rk(x)!=rk(v))continue;
const o=ord(x,v),m=t==0?o==0:t==1?o<=0:o>=0;if(m){if(t==0)return k;f=k}else if(t)break}return f};
const su=x=>x.reduce((s,y)=>s+y,0);
const it=(a,f,g)=>{for(const x of a){const q=rc(x);const vs=q?ci(q):[ev(x)],h=q?f:g||f;for(const v of vs){const r=h(v);if(r)return r}}};
const ns=a=>{const o=[];const r=it(a,v=>{if(v?.e)return v;if(typeof v=='number')o.push(v)},v=>{const n=toN(v);if(n?.e)return n;o.push(n)});return r||o};
const ag=(a,f)=>{const x=ns(a);return x?.e?x:f(x)};
const gi=a=>tr(toN(ev(a)));
function ev(n){const k=n[0];
if(k==0)return n[1];
if(k==1)return vl(n[1],n[2]);
if(k==2||k==3)return k==2?V:M;
if(k==5){const v=ev(n[2]),x=toN(v);return n[1]=='+'?v:x?.e?x:-x}
if(k==6){const x=toN(ev(n[1]));return x?.e?x:x/100}
if(k==4){const f=F[n[1]],an=AN[n[1]];if(!f)return M;const l=n[2].length;if(an&&(l<(an/10|0)||l>an%10))return V;return f(n[2])}
return bin(n[1],ev(n[2]),ev(n[3]))}
function bin(o,a,b){
if(o=='&'){const s=toT(a);if(s?.e)return s;const t=toT(b);return t?.e?t:s+t}
if(o[0]=='='||o[0]=='<'||o[0]=='>'){if(a?.e)return a;if(b?.e)return b;
const d=ord(a,b);return o=='='?d==0:o=='<>'?d!=0:o=='<'?d<0:o=='>'?d>0:o=='<='?d<=0:d>=0}
const x=toN(a);if(x?.e)return x;const y=toN(b);if(y?.e)return y;
if(AR[o])return AR[o](x,y);
const p=x**y;return x==0?(y?y<0?J:0:U):p!=p?U:fin(p)}
function sd(a,l){const t=toT(ev(a[0]));if(t?.e)return t;
const n=a.length==2?gi(a[1]):1;if(n?.e)return n;if(n<0)return V;
return l?t.slice(0,n):n==0?'':t.slice(-n)}
function pt(a,k){const n=toN(ev(a[0]));if(n?.e)return n;
const f=Math.floor(n);if(f<61||f>2958465)return U;const d=new Date(EP+f*D);
return d['getUTC'+['FullYear','Month','Date'][k]]()+(k==1)}
const F={
SUM:a=>ag(a,x=>fin(su(x))),
AVERAGE:a=>ag(a,x=>x.length?fin(su(x)/x.length):J),
MIN:a=>ag(a,x=>x.length?Math.min(...x):0),
MAX:a=>ag(a,x=>x.length?Math.max(...x):0),
COUNT:a=>{let n=0;it(a,v=>{n+=typeof v=='number'},v=>{n+=typeof v!='string'?typeof v=='number'||typeof v=='boolean':NUMRE.test(v)});return n},
IF:a=>{const c=toB(ev(a[0]));if(c?.e)return c;
return c?ev(a[1]):a.length==3?ev(a[2]):false},
VLOOKUP:a=>{const v=ev(a[0]);if(v?.e)return v;if(v===null)return A;const q=rc(a[1]);if(!q)return V;
const col=gi(a[2]),ap=a.length==4?toB(ev(a[3])):true;if(col?.e)return col;if(ap?.e)return ap;
if(col<1)return V;if(col>q[2]-q[0]+1)return R;
const k=lk(v,ci([q[0],q[1],q[0],q[3]]),ap?1:0);if(k<0)return A;
return vl(q[0]+col-1,q[1]+k)},
INDEX:a=>{const q=rc(a[0]);if(!q)return V;
let row=gi(a[1]),col=a.length==3?gi(a[2]):1;if(row?.e)return row;if(col?.e)return col;
if(a.length<3&&q[1]==q[3]&&q[2]>q[0]){col=row;row=1}
if(row<1||col<1)return V;if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return R;
return vl(q[0]+col-1,q[1]+row-1)},
MATCH:a=>{const v=ev(a[0]);if(v?.e)return v;if(v===null)return A;const q=rc(a[1]);if(!q)return V;let t=1;
if(a.length==3){t=gi(a[2]);if(t?.e)return t;t=Math.sign(t)}
if(q[1]!=q[3]&&q[0]!=q[2])return A;
const k=lk(v,ci(q),t);return k<0?A:k+1},
CONCAT:a=>{let s='';const r=it(a,v=>{const t=toT(v);if(t?.e)return t;s+=t});return r||s},
LEFT:a=>sd(a,1),RIGHT:a=>sd(a,0),
LEN:a=>{const t=toT(ev(a[0]));return t?.e?t:t.length},
DATE:a=>{const p=a.map(gi);
for(const v of p)if(v?.e)return v;
if(p[0]<1900||p[0]>9999)return U;
const s=(Date.UTC(p[0],p[1]-1,p[2])-EP)/D;return s<61||s>2958465?U:s},
YEAR:a=>pt(a,0),MONTH:a=>pt(a,1),DAY:a=>pt(a,2)};
for(const f of fs)if(cy.has(f))f.v=C;else f.p=[...f.ds].filter(d=>!cy.has(d)).length;
const q=fs.filter(f=>!cy.has(f)&&!f.p);
for(let h=0;h<q.length;h++){const f=q[h];f.v=ev(f.ast);if(f.v===null)f.v=0;
for(const g of fs)if(g.p&&g.ds.has(f)&&!--g.p)q.push(g)}
const fmt=v=>v?.e?v.e:typeof v=='boolean'?(v?Y:Z):typeof v=='string'?JSON.stringify(v):''+v;
return fs.map(x=>x.ref+'\t'+fmt(x.v)+'\n').join('')}
for(const id of fs.readdirSync(I)){const o=O+'/'+id;fs.mkdirSync(o,{recursive:true});
fs.writeFileSync(o+'/values.txt',wb(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')))}
