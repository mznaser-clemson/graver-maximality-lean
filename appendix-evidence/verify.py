"""Offline source comparison for Appendix A. Python 3.8+, standard library."""
import csv,hashlib,re
from collections import Counter
from pathlib import Path
base=Path(__file__).resolve().parent
def check(test,message):
 if not test:raise SystemExit("FAIL "+message)
for row in (base/'SHA256SUMS.txt').read_text('utf8').splitlines():
 digest,name=row.split('  ',1)
 check(hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name)
print("Digests passed.")
d=[(base/('D%d.tex'%i)).read_text('utf8') for i in range(1,9)]
records=list(csv.DictReader((base/'activity.csv').read_text('utf8').splitlines()))
check(len(records)==len({r['key'] for r in records})==434,'record keys')
print("Table A.1    chats  Codex  Claude  reports  work")
count=Counter((x["local_date"],x["source"] if x["category"]=="worker" else x["category"]) for x in records)
total=[0]*5
def table(row):
 check(' & '.join(str(x) for x in row)+r'\\' in d[-1],'table row '+str(row))
for date in sorted({r['local_date'] for r in records}):
 x=[count[date,t] for t in ('conversation','Codex','Claude','report')]
 x.append(sum(x[1:]))
 total=[a+b for a,b in zip(total,x)]
 print(date,*('%6d'%a for a in x))
 table(['Dec. '+str(int(date[-2:]))]+x)
print('Total     ',*('%6d'%a for a in total))
check(total==[18,273,115,28,416],"counts")
table([r'\textbf{'+str(t)+'}' for t in ['Total']+total])
print('Dec 25',sorted(Counter(r['record_kind'] for r in records if r['local_date']=='2026-12-25' and r['category']!='conversation').items()))
def blocks(t,kind):
 return list(re.finditer(r'\\begin\{'+kind+r'\}.*?\\end\{'+kind+r'\}',t,re.S))
for k,n in [('theorem',1),('lemma',12),('prop',4),('equation',15),('proof',17)]:
 groups=[[m.group() for m in blocks(t,k)] for t in d]
 check(all(len(g)==n for g in groups),k+' count')
 if k=='proof':
  check(groups[0]==groups[1]==groups[2]==groups[3],'historical proofs')
  check(all(x!=y for x,y in zip(groups[3],groups[4])),'revision proof comparison')
  check(groups[4]==groups[5],'appendix proof text')
  print('D1-D4 share 17 proofs. All change in D5. D5 and D6 proofs match.')
  changed=[i+1 for i,(x,y) in enumerate(zip(groups[5],groups[6])) if x!=y]
  check(changed==[7,13,14],'D7 proof revisions')
  import difflib
  names='Lemma 2.2|Lemma 2.3|Lemma 3.1|Lemma 3.2|Lemma 3.3|Lemma 4.1|Lemma 4.2|Proposition 4.3|Lemma 5.1|Lemma 5.2|Lemma 5.3|Proposition 6.1|Proposition 7.1|Lemma 8.1|Lemma 8.2|Proposition 8.3|Theorem 2.1'.split('|')
  latest=[i+1 for i,(x,y) in enumerate(zip(groups[6],groups[7])) if x!=y]
  check(len(latest)==15,'D8 proof revisions')
  check('edits the wording of 15 proofs' in d[-1],'D8 count in the text')
  for i,k7 in [(i,6) for i in changed]+[(i,7) for i in latest]:
   print('D%d to D%d'%(k7,k7+1),names[i-1])
   left,right=(g[i-1].split() for g in groups[k7-1:k7+1])
   for op,s,t,u,v in difflib.SequenceMatcher(None,left,right,autojunk=False).get_opcodes():
    if op!='equal':
     print('  before:', ' '.join(left[max(0,s-3):t+3]))
     print('  after: ', ' '.join(right[max(0,u-3):v+3]))
 else:
  check(all(g==groups[0] for g in groups),k+' blocks')
  print(n,k,'blocks identical in D1-D8')
print("Table A.2         D1        D3        Present")
ids='L2.2 L2.3 L3.1 L3.2 L3.3 L4.1 L4.2 P4.3 L5.1 L5.2 L5.3 P6.1 P7.1 L8.1 L8.2 P8.3 T2.1'.split()
for j,number in enumerate(ids):
 ranges=[]
 for text in (d[0],d[2],d[-1]):
  m=blocks(text,'proof')[j]
  ranges.append('%d--%d'%(text.count('\n',0,m.start())+1,text.count('\n',0,m.end())+1))
 label={'L':'Lemma','P':'Prop.','T':'Thm.'}[number[0]]+' '+number[1:]
 line=next((t for t in d[-1].splitlines() if t.startswith(label+' & ')),'')
 check(line.endswith(' & '+' & '.join(ranges)+r'\\'),label)
 print(label.ljust(16),*(x.ljust(10) for x in ranges))
print('PASS. These checks cover records and source text, not date authentication, mathematical correctness or independent discovery.')
