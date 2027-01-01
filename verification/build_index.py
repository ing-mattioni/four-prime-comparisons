#!/usr/bin/env python3
"""Build the offline HTML index and CSV from the bundled v1.30.0 audit.

Run with Python 3.10+ in the unpacked distribution. No network or Lean
installation is required. This is a presentation step, not a proof check.
"""
from collections import Counter
import csv
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "level23"
STAGES = [
    ("", "1.9", "Level 23"),
    ("research", "1.10–1.12", "Artin representations"),
    ("private23", "1.13", "Idelic characters"),
    ("unitary23", "1.14–1.16", "Unitary models"),
    ("principal23", "1.17", "Principal series"),
    ("hzero23", "1.18", "Degree zero"),
    ("family119", "1.19", "Theta family"),
    ("uniform120", "1.20", "Local models"),
    ("geometric121", "1.21", "Cubic fields"),
    ("splitting122", "1.22", "Splitting fields"),
    ("atlas125", "1.23–1.25", "Artin–Tate models"),
    ("bridge130", "1.26–1.30", "Reciprocity criteria"),
]
EXAMPLES = [
    ("bridge130", "SignedFamily", "signed130", "Signed twists"),
    ("bridge130", "SignedFamily", "subquotient130", "Simple subquotients"),
    ("bridge130", "RankFamily", "cubic_zero127", "Weight zero"),
    ("bridge130", "RankFamily", "cubic_tower127", "Tate tower"),
    ("atlas125", "ProjectiveFamily", "projective125", "Projective spaces"),
    ("splitting122", "SplittingFamily", "splitting_h0_reciprocity", "Splitting fields"),
    ("geometric121", "GeometricFamily", "family_h0_reciprocity", "Cubic fields"),
    ("uniform120", "AutomorphicFamily", "unitary_irreducible", "Irreducibility"),
    ("family119", "FamilyReciprocity", "family119", "Theta family"),
]
FIELDS = ["record", "module", "declaration", "kind", "axioms", "version_group", "name_occurrences", "source"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def read(path):
    return path.read_text(encoding="utf-8")


def load():
    modules = read(HERE / "core.txt").splitlines()
    by_name = {m: i for i, m in enumerate(modules)}
    if len(by_name) != 690 or len(modules) != len(by_name):
        raise ValueError("Unexpected module inventory")
    groups = {}
    for g, (folder, _, _) in enumerate(STAGES):
        if folder:
            names = read(PROJECT / folder / "modules.txt").splitlines()
        else:
            names = [s.split("  ")[1][:-5].replace("/", ".")
                     for s in read(PROJECT / "SHA256SUMS").splitlines()
                     if "  Level23/" in s and s.endswith(".lean")]
        for m in names:
            if m in groups:
                raise ValueError("Duplicate module " + m)
            groups[m] = g
    if groups.keys() != by_name.keys():
        raise ValueError("Version group mismatch")
    sources = [m.replace(".", "/") + ".lean" for m in modules]
    for path in sources:
        if not (PROJECT / path).is_file():
            raise FileNotFoundError(path)

    lines = read(HERE / "core-audit.txt").splitlines()
    summary = lines.pop()
    if summary != f"Verified {len(lines)} named declarations in {len(modules)} modules.":
        raise ValueError(summary)
    entries = []
    for line in lines:
        module, name, kind, axioms = line.split("\t")
        names = [x for x in AXIOMS if x in axioms]
        if axioms != "[" + ", ".join(names) + "]":
            raise ValueError("Unknown axiom profile")
        mask = sum(1 << AXIOMS.index(x) for x in names)
        entries.append([by_name[module], name, ["theorem", "definition"].index(kind), mask])
    counts = Counter(r[1] for r in entries)
    if (len(entries), len(counts), len({r[0] for r in entries}), len({k for k in counts if counts[k] > 1})) != (7675, 7661, 690, 13):
        raise ValueError("Unexpected scope of v1.30.0 audit")

    examples = []
    for folder, mod, name, title in EXAMPLES:
        path = f"{folder}/{mod}.lean"
        raw = read(PROJECT / path)
        start = raw.index("theorem " + name + " ")
        end = raw.index("\n\n", start)
        if not re.search(rf"^{mod} \S+\.{name} \[", read(PROJECT / folder / "audit_external.txt"), re.M):
            raise ValueError("Missing external report for " + name)
        examples.append([title, name, path, raw[:start].count("\n") + 1, raw[start:end]])
    with (HERE / "declarations.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(FIELDS)
        for i, line in enumerate(lines, start=1):
            m, n, k, ax = line.split("\t")
            writer.writerow([i, m, n, k, ax, STAGES[groups[m]][1], counts[n], "../level23/" + sources[by_name[m]]])
    return dict(modules=modules, stage=[groups[m] for m in modules], groups=STAGES, rows=entries,
                axioms=AXIOMS, examples=examples, fields=FIELDS)


PAGE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean declaration index · Artin–Tate reciprocity · v1.30.0</title>
<style>
:root{--ink:#15334b;--green:#006964;--light:#e6f4f0;--rule:#d8e2e4;--dim:#516678;--sand:#f5f7f6;--serif:Georgia,"Times New Roman",serif;--mono:"SFMono-Regular",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}
body{margin:0;color:var(--ink);background:var(--sand);font:15px/1.49 system-ui,sans-serif}
main,header>div,footer{max-width:1220px;margin:auto;padding:0 32px}
button,input,select{font:inherit;color:inherit}
button,select{cursor:pointer}
a{color:var(--green);text-underline-offset:3px}
a:hover,button:hover:not(:disabled){text-decoration:underline;text-underline-offset:3px}
:focus-visible{outline:3px solid #d48225;outline-offset:3px}
button{border:0;background:none;padding:0}
button:disabled{opacity:.42;cursor:default}
header{background:var(--ink);color:#fff;border-top:4px solid #5ec0ad}
header>div{position:relative;padding-top:23px;padding-bottom:24px;overflow:hidden}
nav,.row,.tools,.pager,.counts,.bar,.stat,.extra,footer{display:flex;align-items:center;gap:14px;flex-wrap:wrap}
nav,.row,.bar,.pager,footer{justify-content:space-between}
nav,header h1,.counts{position:relative}
nav{z-index:1}
nav a,.counts button{color:#dcfaf1;text-decoration:none}
.tag,nav,.kicker,th,.label{letter-spacing:.115em;text-transform:uppercase;font-size:11px;font-weight:720}
nav .row{gap:20px}
.tag{color:#a7e4d7}
header h1{font:normal clamp(33px,4.2vw,55px)/1.08 var(--serif);letter-spacing:-.03em;margin:28px 0 23px}
.counts{gap:32px}
.stat{gap:9px;color:#d9e7ef;font-size:13px}
.stat strong{font:27px var(--serif);color:white}
.art{position:absolute;right:22px;bottom:-37px;opacity:.76;max-width:40%;pointer-events:none}
.context{margin:21px 0;display:grid;grid-template-columns:1fr 1.15fr;gap:32px;align-items:center}
.context p{margin:0}
details{margin-top:7px;color:var(--dim);font-size:13px}
summary{cursor:pointer;color:var(--green);font-weight:620}
details p{padding:7px 0 0}
.extra{gap:8px;align-content:center;border-left:1px solid #bfd2d0;padding-left:28px}
.kicker{color:var(--green);flex-basis:100%}
.pill,.btn{padding:7px 12px;font-size:13px;font-weight:600;line-height:1.55;border:1px solid #bdd2d2;border-radius:7px;background:white;color:var(--green);text-decoration:none}
.pill{font:13px var(--mono);padding:9px 10px}
.btn.main{background:var(--green);color:white;border-color:var(--green)}
.sheet{border:1px solid var(--rule);border-radius:11px;background:white;box-shadow:0 4px 16px #15334b05}
.tools{padding:17px;gap:12px;align-items:end}
.tools label,.choose{display:grid;gap:5px;font-weight:580;font-size:12px}
.tools .search{flex:1 1 270px;position:relative}
.tools label:not(.search){flex:1 1 145px}
.tools label:nth-child(2){flex:1 1 205px}
input[type=search],select{border:1px solid #b7cacc;border-radius:6px;min-width:0;width:100%;height:40px;background:white;font-size:14px;font-weight:400;padding:0 9px}
input[type=search]{padding-left:34px}
.search svg{position:absolute;left:11px;bottom:11px}
input[type=checkbox]{accent-color:var(--green);height:16px;width:16px;margin:0}
.bar,.pager{gap:10px;padding:12px 17px;border-top:1px solid var(--rule);font-size:13px}
.bar{background:#f8fbfb}
.bar label{display:flex;align-items:center;gap:7px;cursor:pointer}
#status{font-weight:650}
.link,.openName{color:var(--green);font-size:13px;font-weight:620}
.link{padding:5px 0}
table{width:100%;border-collapse:collapse;table-layout:fixed;text-align:left}
th{padding:12px 9px 10px;color:var(--dim);font-size:10px}
th button{font:inherit;letter-spacing:inherit;text-transform:inherit}
th[aria-sort=ascending] button::after{content:" ↑"}
th[aria-sort=descending] button::after{content:" ↓"}
td{font-size:13px;padding:12px 9px;overflow-wrap:anywhere;vertical-align:middle}
th,td{border-top:1px solid var(--rule)}
td:first-child,th:first-child{padding-left:18px}
td:last-child,th:last-child{padding-right:18px}
td.num{font:12px var(--mono);color:var(--dim)}
tbody tr:hover{background:#f7fbfa}
.openName{display:block;text-align:left;font:600 14px/1.35 var(--mono);overflow-wrap:anywhere;max-width:100%}
.sub,.module{font:12px/1.45 var(--mono);color:var(--dim)}
.module{color:var(--ink);text-decoration:none}
.module::after{content:" ↗";color:var(--green)}
.sub{display:block;margin-top:3px}
.kind,.repeat{display:inline-block;font:600 11px/1.5 system-ui,sans-serif;padding:3px 8px;border-radius:5px;background:var(--light);color:#035d59}
.kind.def{background:#edf1f8;color:#355982}
.repeat{background:#fff0d6;color:#815012;margin-left:6px;padding:1px 5px}
.ax{font:12px/1.6 var(--mono);color:var(--dim)}
.version{font-size:12px;white-space:nowrap;color:var(--dim)}
.pager select{height:33px;width:auto;font-size:13px}
.pager .row{gap:10px}
footer{padding-top:22px;padding-bottom:40px;font-size:13px;color:var(--dim)}
dialog{margin:auto;border:1px solid var(--rule);border-radius:13px;width:min(870px,94vw);color:var(--ink);max-height:90vh;padding:24px;box-shadow:0 10px 60px #102e4755}
dialog::backdrop{background:#0b283eb0}
h2{font:28px/1.2 var(--serif);margin:14px 0}
pre,.full{background:#f1f6f5;padding:14px;border:1px solid var(--rule);border-radius:7px;font:13px/1.65 var(--mono);white-space:pre-wrap;overflow-wrap:anywhere}
.full{user-select:all;color:var(--green)}
#detail p{font-size:14px}
#examples{display:flex;gap:7px;flex-wrap:wrap;margin:15px 0}
#examples button[aria-pressed=true]{color:white;background:var(--green)}
#empty{text-align:center;padding:45px 20px}
noscript{display:block;padding:18px}
@media(max-width:950px){
.context{grid-template-columns:1fr;gap:14px}.extra{padding:0;border:0}
main,header>div,footer{padding-left:20px;padding-right:20px}
.tools label:nth-child(2){flex:1 1 235px}.tools .search{flex:1 1 50%}
.tools label:not(.search){flex:1 1 35%}
.counts{gap:10px 23px}.art{opacity:.25}
}
@media(max-width:760px){
main,header>div,footer{padding-left:14px;padding-right:14px}
nav,.tag,.kicker{font-size:10px}header h1{margin:18px 0}.counts{display:grid;grid-template-columns:1fr 1fr}.stat{gap:6px;font-size:12px}.stat strong{font-size:23px}.context{font-size:14px}
.tools{padding:13px;gap:10px}.tools label:nth-child(2){flex-basis:100%}
table,thead,tbody{display:block}tr{display:grid;grid-template-columns:1fr auto;gap:6px 12px;border-top:1px solid var(--rule);padding:12px 14px}td{padding:0!important;border:0}
thead tr{display:flex;flex-wrap:wrap;gap:8px 14px;padding:10px 14px}th{width:auto!important;border:0;padding:0!important;font-size:10px}
td:nth-child(1){grid-column:1;grid-row:1}td:nth-child(4){grid-column:2;grid-row:1;text-align:right}td:nth-child(2){grid-column:1 / 3;grid-row:2}
td:nth-child(3){grid-column:1 / 3;grid-row:3}td:nth-child(5){grid-column:2;grid-row:4;text-align:right}td:nth-child(6){grid-column:1;grid-row:4}
td.ax::before{content:"Axioms · "}.pager,.bar{padding:11px 13px}.pager .row{gap:7px}
dialog{padding:16px}.pill{font-size:12px}
}
</style>
</head>
<body>
<header><div>
<svg class="art" width="370" height="196" viewBox="0 0 370 196" aria-hidden="true">
<g fill="none" stroke="#77ccba"><ellipse cx="187" cy="112" rx="162" ry="49" transform="rotate(-18 187 112)"/><ellipse cx="187" cy="112" rx="162" ry="49" transform="rotate(18 187 112)"/><ellipse cx="187" cy="112" rx="162" ry="49" opacity=".65"/><path d="M37 112 L187 40 L337 112 L187 184Z M37 112H337 M187 40V184" opacity=".38" stroke-dasharray="3 5"/></g>
<g fill="#f3cb87"><circle cx="25" cy="112" r="4.3"/><circle cx="349" cy="112" r="4.3"/><circle cx="187" cy="112" r="5"/></g></svg>
<nav><span class="tag">Artin–Tate reciprocity &nbsp; / &nbsp; v1.30.0</span><div class="row"><a href="../RELEASE-MAP.md">Theorem guide</a><a href="../REPRODUCE.md">Rebuild</a></div></nav>
<h1>Lean declaration index</h1>
<div class="counts"><span class="stat"><strong>7,675</strong> audit entries</span><span class="stat"><strong>7,661</strong> distinct names</span><span class="stat"><strong>690</strong> core modules</span><span class="stat"><strong>13</strong> repeated names</span></div>
</div></header>
<main>
<section class="context" aria-label="Scope">
<div><p>Explore the local Lean core. Select a declaration for its audit record or a module to open the source.</p>
<details><summary>How to read the audit</summary>
<p>Search accepts multiple words. Type <code>@Level23.AllPrimes</code> for a single module. The CSV export includes every matching entry in the current sort order.</p>
<p>The log lists named theorems and definitions, including some generated by Lean. It omits private and internal names and skips the generated runtime helper <code>etaWork._unsafe_rec</code>. Twelve names occur twice, one three times. Each occurrence keeps its own record number.</p>
<p>The axiom column lists dependencies reported by Lean. Hypotheses live in the statement itself. Read the source and <a href="../RELEASE-MAP.md">theorem guide</a> to assess the scope of each conclusion.</p>
</details></div>
<div class="extra"><div class="kicker">Family proofs outside the core · HeckeArtin</div>
<button class="pill" data-ex="0">signed130</button><button class="pill" data-ex="1">subquotient130</button><button class="link" data-ex="2">More results →</button></div>
</section>
<section class="sheet" aria-label="Audit entries">
<noscript>Enable JavaScript for filters. The <a href="declarations.csv">CSV</a> and <a href="core-audit.txt">audit text</a> also work offline.</noscript>
<div class="tools">
<label class="search">Search names and modules
<svg width="18" height="18" viewBox="0 0 20 20" fill="none" stroke="#426273" stroke-width="1.7" aria-hidden="true"><circle cx="8" cy="8" r="6"/><path d="m13 13 5 5"/></svg>
<input type="search" id="q" placeholder="Try simple_reciprocity or AllPrimes" autocomplete="off"></label>
<label>Version group<select id="stage"><option value="">All versions</option></select></label>
<label>Declaration<select id="kind"><option value="">Both kinds</option><option value="0">Theorems</option><option value="1">Definitions</option></select></label>
<label>Exact axiom set<select id="profile"><option value="">All sets</option></select></label>
</div>
<div class="bar"><div class="row"><label><input id="repeat" type="checkbox">Repeated names only</label><button id="reset" class="link">Reset</button></div>
<div class="row"><span id="status" role="status"></span><button class="btn main" id="save">Export CSV ↓</button></div></div>
<table aria-label="Named declarations in the core modules">
<thead><tr>
<th style="width:7%"><button data-sort="id">No.</button></th><th style="width:34%"><button data-sort="name">Name</button></th><th style="width:22%"><button data-sort="mod">Module</button></th><th style="width:11%"><button data-sort="kind">Kind</button></th><th style="width:10%"><button data-sort="stage">Group</button></th><th style="width:16%"><button data-sort="ax">Axioms</button></th>
</tr></thead><tbody id="results"></tbody></table>
<div id="empty" hidden><b>No matches in the local core.</b><p>Try a shorter name or open the separate family proofs above.</p><button class="btn" id="clear">Clear filters</button></div>
<div class="pager"><div class="row"><label for="size">Entries per page</label><select id="size"><option>25</option><option>50</option><option>100</option></select></div>
<div class="row"><button id="prev" class="btn">← Previous</button><span id="page"></span><button id="next" class="btn">Next →</button></div></div>
</section>
<footer><span>Lean 4.35.0 &nbsp;·&nbsp; Local core &nbsp;·&nbsp; UTF-8</span><div class="row"><a href="CoreAudit.lean">Audit code</a><a href="core-audit.txt">Raw records</a><a href="declarations.csv" download>Full CSV</a><a href="build_index.py">Generator</a></div></footer>
</main>
<dialog id="modal" aria-labelledby="detailTitle"><div class="row"><span class="tag" style="color:var(--green)" id="section"></span><button class="btn" id="close" aria-label="Close dialog">Close ×</button></div><div id="detail"></div></dialog>
<script id="data" type="application/json">@@JSON@@</script>
<script>
"use strict";
const $=id=>document.getElementById(id);
const db=JSON.parse($("data").textContent), fmt=n=>n.toLocaleString("en-US");
const esc=x=>String(x).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
const masks=Array.from({length:8},(_,m)=>db.axioms.filter((a,j)=>m&(1<<j)).join(", "));
const counts=new Map();
const all=db.rows.map(([module,n,k,a],i)=>{
    counts.set(n,(counts.get(n)||0)+1);
    const mod=db.modules[module],stage=db.stage[module];
    return {id:i+1,name:n,mod,kind:k,ax:a,stage,path:"../level23/"+mod.replaceAll(".","/")+".lean",text:(n+" "+mod).toLowerCase()};
});
const source=(p,title)=>'<a class="module" href="'+esc(p)+'" target="_blank" rel="noopener">'+esc(title)+'</a>';
const kind=r=>r.kind?"definition":"theorem";
const stage=r=>db.groups[r.stage][1];
db.groups.forEach((g,i)=>$("stage").add(new Option("v"+g[1]+" · "+g[2],i)));
[7,5,3,1,0].forEach(m=>$("profile").add(new Option(masks[m]||"None",m)));
let order="id",direction=1,page=1,list=all;
const sortButtons=[...document.querySelectorAll("button[data-sort]")];
function filter(){
    page=1;
    const tokens=$("q").value.toLowerCase().trim().split(/\s+/);
    const s=$("stage").value,k=$("kind").value,a=$("profile").value;
    const repeat=$("repeat").checked;
    list=all.filter(r=>(s===""||r.stage===+s)&&(k===""||r.kind===+k)&&(a===""||r.ax===+a)
        &&(!repeat||counts.get(r.name)>1)&&tokens.every(t=>t.startsWith("@")?r.mod.toLowerCase()===t.slice(1):r.text.includes(t)));
    sort();
}
function sort(){
    const value=r=>order==="kind"?kind(r):order==="ax"?masks[r.ax]:r[order];
    list.sort((a,b)=>{
        const x=value(a),y=value(b);
        return (x===y?a.id-b.id:direction*(x<y?-1:1));
    });
    sortButtons.forEach(b=>b.parentElement.setAttribute("aria-sort",b.dataset.sort===order?(direction===1?"ascending":"descending"):"none"));
    render();
}
function render(){
    const size=+$("size").value,offset=(page-1)*size,n=list.length,pages=Math.ceil(n/size);
    $("results").innerHTML=list.slice(offset,offset+size).map(r=>{
        const cut=r.name.lastIndexOf("."),count=counts.get(r.name);
        return '<tr><td class="num">'+r.id+'</td><td><button class="openName" data-id="'+r.id+'" aria-label="'+esc(r.name)+'">'+esc(r.name.slice(cut+1))+
            (count>1?'<span class="repeat" title="Occurrences across the full audit">×'+count+'</span>':'')+'</button><span class="sub">'+esc(r.name.slice(0,Math.max(0,cut)))+'</span></td>'+
            '<td>'+source(r.path,r.mod)+'</td><td><span class="kind '+(r.kind?"def":"")+'">'+kind(r)+'</span></td><td class="version">'+stage(r)+'</td>'+
            '<td class="ax">'+(masks[r.ax]||"None")+'</td></tr>';
    }).join("");
    $("empty").hidden=n>0;
    $("status").textContent=n?fmt(offset+1)+"–"+fmt(Math.min(n,offset+size))+" of "+fmt(n)+" entries":"0 entries";
    $("prev").disabled=page===1;
    $("next").disabled=page>=pages;
    $("save").disabled=!n;
    $("page").textContent=n?page+" / "+pages:"—";
}
function reset(){
    ["q","stage","kind","profile"].forEach(id=>$(id).value="");
    $("repeat").checked=false;
    order="id";direction=1;filter();$("q").focus();
}
function openDetail(section,html){
    $("section").textContent=section;
    $("detail").innerHTML=html;
    if(!$("modal").open)$("modal").showModal();
    $("modal").scrollTop=0;
    $("close").focus();
}
function record(id){
    const r=all[id-1],dups=all.filter(x=>x.name===r.name);
    const refs=dups.length>1?'<p>All occurrences of this name in the audit</p><div class="row">'+dups.map(x=>
        '<button class="btn'+(x.id===id?' main':'')+'" data-id="'+x.id+'">#'+x.id+' · '+esc(x.mod)+'</button>').join("")+'</div>':'';
    openDetail("Core entry "+r.id+" / "+kind(r),
        '<h2 id="detailTitle">'+esc(db.groups[r.stage][2])+' · v'+stage(r)+'</h2><div class="full">'+esc(r.name)+'</div>'+
        '<p><b>Module</b> &nbsp; '+source(r.path,r.mod)+'</p><p><b>Recorded axioms</b> &nbsp; <code>'+esc(masks[r.ax]||"None")+'</code></p>'+
        '<p>Inspect the Lean declaration for hypotheses. Some generated names have no literal occurrence in the source.</p>'+
        '<div class="row"><button id="modFilter" class="btn main">View this module</button><a href="core-audit.txt">Raw audit · line '+id+'</a></div>'+refs);
    $("modFilter").onclick=()=>{$("modal").close();reset();$("q").value="@"+r.mod;filter();};
}
function example(i){
    const [title,name,path,ln,code]=db.examples[i],part=path.split("/")[0];
    const tabs=db.examples.map(([t,n],j)=>'<button class="btn" aria-pressed="'+(i===j)+'" data-ex="'+j+'">'+esc(t)+'</button>').join("");
    openDetail("Family proof / HeckeArtin",
        '<h2 id="detailTitle">'+esc(title)+'</h2><p>These applications use the class field theory input supplied through the HeckeArtin replay. They lie outside the 690 local modules.</p>'+
        '<div id="examples">'+tabs+'</div><div class="row">'+source("../level23/"+path,path.split("/")[1]+" · line "+ln)+
        '<a href="../level23/'+part+'/audit_external.txt" target="_blank" rel="noopener">External audit</a></div>'+
        '<pre>'+esc(code)+'</pre><p>The excerpt includes the proof. Open the complete file for imports, variables and notation.</p>');
}
document.addEventListener("click",event=>{
    const b=event.target.closest("button");if(!b)return;
    if(b.dataset.ex!==undefined)example(+b.dataset.ex);
    if(b.dataset.id)record(+b.dataset.id);
});
$("close").onclick=()=>$("modal").close();
$("q").oninput=filter;
["kind","profile","stage","repeat"].forEach(id=>$(id).onchange=filter);
$("size").onchange=()=>{page=1;render();};
$("reset").onclick=$("clear").onclick=reset;
sortButtons.forEach(b=>b.onclick=()=>{
    direction=b.dataset.sort===order?-direction:1;
    order=b.dataset.sort;page=1;sort();
});
function advance(by){
    page+=by;render();
    document.querySelector(".bar").scrollIntoView({block:"start"});
}
$("next").onclick=()=>advance(1);$("prev").onclick=()=>advance(-1);
$("save").onclick=()=>{
    const quote=s=>/[",\n\r]/.test(String(s))?'"'+String(s).replaceAll('"','""')+'"':String(s);
    const csv=[db.fields,...list.map(r=>[r.id,r.mod,r.name,kind(r),"["+masks[r.ax]+"]",stage(r),counts.get(r.name),r.path])]
        .map(row=>row.map(quote).join(",")).join("\r\n")+"\r\n";
    const a=document.createElement("a");
    a.href=URL.createObjectURL(new Blob([csv],{type:"text/csv;charset=utf-8"}));
    a.download="lean-v1.30.0-"+list.length+".csv";
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(a.href),5000);
};
filter();
</script>
</body>
</html>
'''

if __name__ == "__main__":
    data = load()
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    (HERE / "index.html").write_text(PAGE.replace("@@JSON@@", payload), encoding="utf-8")
    print(f"Indexed {len(data['rows'])} records in {len(data['modules'])} modules.")
