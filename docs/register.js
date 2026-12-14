/* register.js — the Filters (papers × blocks × statuses) of the Ledger, Predictions and Explicability tabs.
   The Ledger tab, ledger.html (22 October 2026: the master ledger and the register in one page), shows every choice in place: the
   master's rows are the page's own, and any other choice is drawn from register-data.js (the records of register.json and the
   rows' rendered cells, a script: the page opens from a local file too). Without an address it shows the master, written
   ledger.html?paper=00-master. Predictions and Explicability show a choice they can show in place; any other opens the tab that
   can, else the Ledger tab. The counts come from register-index.js: every row's paper, block and status, and the restatements
   the Predictions and Explicability tabs fold into their first appearance. No framework. */
(function () {
  "use strict";
  var BLOCKS = {X: "Explanation", P: "Prediction", Z: "Horizon", T: "Task", Y: "Hypothesis"}, BLOCK_ORDER = ["X", "P", "Z", "T", "Y"];
  var FORCED_TAG = {X: "T", P: "T", T: "O", Y: "O"};                       /* the rule: choosing X or P sets the status to theorem (Q23), T or Y to open */
  var TAGS = {G: "ground", P: "pillar", T: "theorem", D: "definition", R: "realisation", I: "import", "Ω": "Ω-hard", O: "open", N: "numerical observation"};
  var TABS = ["ledger", "expl", "pred"], FILE = {ledger: "ledger.html", pred: "predictions.html", expl: "explicability.html"};
  var HAS = {ledger: function (s) { return s.paper === "00"; },             /* what a tab shows in place: the master's rows on the Ledger, */
             pred: function (s) { return s.block === "P"; },                /* the predictions, a restatement folded into its first appearance, by source paper */
             expl: function (s) { return s.block === "X"; }};               /* and the explanations, folded the same way */
  var OPENS = {ledger: HAS.ledger,                                          /* what opens a tab from elsewhere: a paper's own predictions or explanations, */
               pred: function (s) { return s.block === "P" && s.paper === "all"; },   /* restatements included, stay on the register */
               expl: function (s) { return s.block === "X" && s.paper === "all"; }};
  var PAGE = window.FRC_PAGE || null;                                       /* the tab in view: ledger, pred or expl */
  var IDX = window.FRC_INDEX || {papers: [], rows: [], folded: [], restated: {}}, FOLD = {};
  IDX.folded.forEach(function (k) { FOLD[k] = true; });
  function tabOf(s) { if (!PAGE || PAGE === "ledger") return "ledger"; if (HAS[PAGE](s)) return PAGE; for (var i = 0; i < TABS.length; i++) if (OPENS[TABS[i]](s)) return TABS[i]; return "ledger"; }   /* the Ledger tab shows every choice */
  function esc(s) { return String(s).replace(/[&<>"']/g, function (c) { return "&#" + c.charCodeAt(0) + ";"; }); }
  function tagsOf(r) { return r.tag.split("|"); }
  function copy(s) { return {paper: s.paper, block: s.block, tag: s.tag, q: s.q}; }
  function setBlock(s, b) { s.block = b; if (FORCED_TAG[b]) s.tag = FORCED_TAG[b]; return s; }
  function noView(s) { return s.paper === "all" && s.block === "all" && s.tag === "all"; }   /* the rule: all papers, all blocks and every status is no view; one status is (14 October 2026) */
  /* the three choices, each a function of the selection: the selection it yields */
  function pickPaper(s, k) { s = copy(s); s.paper = (s.paper === k && k !== "all") ? "all" : k; if (noView(s)) s.tag = "O"; return s; }                              /* then every paper: every block's open rows (14 October 2026) */
  function pickBlock(s, k) { s = copy(s); if (k === "all" || s.block === k) { s.block = "all"; if (noView(s)) s.paper = "00"; } else setBlock(s, k); return s; }   /* then every block: the master */
  function pickTag(s, k) { s = copy(s); s.tag = (s.tag === k && k !== "all") ? "all" : k; if (noView(s)) s.paper = "00"; return s; }                                  /* then every status: the master */
  /* the rows a selection shows: on Predictions and Explicability, and in every paper's view of the Ledger tab, a restatement is folded into its first appearance */
  function shows(s, r, tab) {
    if (s.paper !== "all" && r.paper !== s.paper) return false;
    if (s.block !== "all" && r.block !== s.block) return false;
    if (s.tag !== "all" && tagsOf(r).indexOf(s.tag) < 0) return false;
    return !((tab === "pred" || tab === "expl" || s.paper === "all") && FOLD[r.rid]);
  }
  var recs = [];                                                            /* the rows counted: the index on a tab; the records, with their text, on the register */
  function count(s) { var tab = tabOf(s), n = 0; recs.forEach(function (r) { if (shows(s, r, tab) && (!s.q || !r._t || r._t.indexOf(s.q) >= 0)) n++; }); return n; }
  function href(s) {                                                        /* the address of a selection: the tab that shows it, else the register */
    var tab = tabOf(s), u = new URLSearchParams();
    if (tab === "ledger") u.set("paper", s.paper === "00" ? "00-master" : s.paper);   /* the Ledger tab names its paper, every paper as all; the master is 00-master */
    else if (s.paper !== "all") u.set("paper", s.paper);
    if (s.block !== "all" && tab === "ledger") u.set("block", s.block);
    if (s.tag !== (FORCED_TAG[s.block] || "all")) u.set("tag", s.tag);
    if (s.q) u.set("q", s.q);
    return FILE[tab] + (u.toString() ? "?" + u.toString() : "");
  }
  /* the selection: the tab's own, then the address */
  var qs = new URLSearchParams(location.search);
  var st = {paper: PAGE === "ledger" ? "00" : "all", block: PAGE === "pred" ? "P" : (PAGE === "expl" ? "X" : "all"), tag: "all", q: ""};
  ["paper", "block", "tag", "q"].forEach(function (k) { if (qs.has(k)) st[k] = qs.get(k); });
  if (st.paper === "00-master") st.paper = "00";
  if (!qs.has("tag")) st.tag = FORCED_TAG[st.block] || "all";              /* the status the block implies, unless the address says otherwise */
  if (noView(st)) st.tag = "O";                                             /* an address with no view: every block's open rows (14 October 2026) */
  st.q = st.q.trim().toLowerCase();
  var tbody = document.getElementById("rows"), count_ = document.getElementById("count"), empty = document.getElementById("empty"), q = document.getElementById("q");
  if (!tbody && PAGE === "ledger") { tbody = document.createElement("tbody"); tbody.id = "rows"; document.getElementById("ledger").appendChild(tbody); }   /* the other papers' rows, drawn from the register's data */
  q.value = st.q;
  var waiting = null;
  function withData(then) {                                                 /* register-data.js, loaded once, when a view needs it */
    if (window.FRC_REGISTER) { then(); return; }
    if (waiting) { waiting.push(then); return; }
    waiting = [then]; var sc = document.createElement("script"); sc.src = "register-data.js";
    sc.onload = function () { var w = waiting; waiting = []; w.forEach(function (f) { f(); }); }; document.head.appendChild(sc);
  }
  function pill(box, label, dot, next, active) {
    var n = count(active ? st : next);
    var b = document.createElement("button"); b.type = "button"; b.setAttribute("aria-pressed", String(active));
    b.innerHTML = (dot ? '<span class="dot ' + dot + '"></span>' : "") + label + ' <span class="n">' + n + "</span>";
    b.addEventListener("click", function () { go(next); }); box.appendChild(b);
  }
  var KEEP = "frc-filters-open";                                            /* the Filters stay open across a pill that opens another page (14 October 2026) */
  function keepOpen() { try { if (document.getElementById("filters").open) sessionStorage.setItem(KEEP, "1"); } catch (e) {} }
  function restoreOpen() { try { if (sessionStorage.getItem(KEEP)) { sessionStorage.removeItem(KEEP); document.getElementById("filters").open = true; } } catch (e) {} }
  function go(s) { if (tabOf(s) !== PAGE) { keepOpen(); location.href = href(s); return; } st = s; update(); }
  var allTags = {};
  function build() {
    var pb = document.getElementById("papers"), bb = document.getElementById("blocks"), tb = document.getElementById("tags");
    pb.innerHTML = '<span class="cap">Papers</span>'; bb.innerHTML = '<span class="cap">Blocks</span>'; tb.innerHTML = '<span class="cap">Status</span>';
    pill(pb, "All", "", pickPaper(st, "all"), st.paper === "all");
    IDX.papers.forEach(function (p) { var k = p[0]; pill(pb, k === "00" ? "00 master" : k, "", pickPaper(st, k), st.paper === k); });
    pill(bb, "All", "", pickBlock(st, "all"), st.block === "all");
    BLOCK_ORDER.forEach(function (k) { pill(bb, k + ": " + BLOCKS[k], "", pickBlock(st, k), st.block === k); });
    pill(tb, "All", "", pickTag(st, "all"), st.tag === "all");
    Object.keys(TAGS).forEach(function (k) { if (allTags[k]) pill(tb, TAGS[k], "dot t-" + (k === "Ω" ? "om" : k.toLowerCase()), pickTag(st, k), st.tag === k); });
    /* the collapsed filters: the selection in one line (the address's values escaped) */
    function cap(c, v) { return '<span class="grp"><span class="cap">' + c + "</span>" + v + "</span>"; }
    var pv = st.paper === "all" ? "All" : (st.paper === "00" ? "00 master" : esc(st.paper)), bv = st.block === "all" ? "All" : esc(BLOCKS[st.block] ? st.block + ": " + BLOCKS[st.block] : st.block),
        tv = st.tag === "all" ? "All" : '<span class="dot t-' + esc(st.tag === "Ω" ? "om" : st.tag.toLowerCase()) + '"></span>' + esc(TAGS[st.tag] || st.tag);
    document.getElementById("sel").innerHTML = [cap("Papers", pv), cap("Blocks", bv), cap("Status", tv)].join('<span class="sep">·</span>');
  }
  function update() {
    history.replaceState(null, "", href(st) + location.hash);
    build(); if (PAGE === "ledger" && st.paper !== "00") renderData(); else renderTab();
  }
  q.addEventListener("input", function () { st.q = q.value.trim().toLowerCase(); update(); });
  function mark() { var k = location.hash.slice(1), t = k && document.getElementById(k); if (t) { var tr = t.closest("tr") || t; tr.classList.add("target"); return tr; } return null; }

  /* ---- a tab: the page's rows, filtered in place ---- */
  var trs = [], heads = [];
  function inPlace(tr) {
    var paper = PAGE === "ledger" ? "00" : tr.dataset.block, block = PAGE === "ledger" ? tr.dataset.block : (PAGE === "pred" ? "P" : "X");
    return (st.paper === "all" || paper === st.paper) && (st.block === "all" || block === st.block)
        && (st.tag === "all" || tr.dataset.tag.split("|").indexOf(st.tag) >= 0) && (!st.q || tr.textContent.toLowerCase().indexOf(st.q) >= 0);
  }
  var unitEl = document.getElementById("unit");                             /* the counts beside the search (20 October 2026): the rows shown, and per witness the shown rows that carry it (data-wit) */
  function unit(shown, wits, total) {                                       /* wits: the shown rows' witnesses ("py core ml", "!" after a red one); total: every row */
    if (!unitEl) { if (count_) count_.textContent = shown + " of " + total; return; }
    var n = {py: 0, core: 0, ml: 0}, bad = {py: false, core: false, ml: false}, what = unitEl.dataset.what;
    wits.forEach(function (wt) {
      (wt || "").split(" ").forEach(function (w) { var k = w.replace("!", ""); if (k in n) { n[k]++; if (w !== k) bad[k] = true; } });
    });
    Array.prototype.forEach.call(unitEl.querySelectorAll(".sum"), function (s) {
      var k = s.dataset.k, v = k ? n[k] : shown, img = s.querySelector("img");
      s.querySelector(".n").textContent = v;
      if (!k) { s.title = shown + " " + what + " shown" + (shown < total ? ", of " + total : ""); return; }
      s.classList.toggle("fail", bad[k]); if (img) img.src = bad[k] ? img.dataset.fail : img.dataset.ok;
      s.title = v + " of the " + what + " shown " + s.dataset.verb + (bad[k] ? " — " + s.dataset.why : "");
    });
  }
  function renderTab() {
    if (tbody) tbody.innerHTML = ""; if (observer) observer.disconnect();   /* the master again: the drawn rows go */
    var shown = 0, vis = {};
    trs.forEach(function (tr) { var ok = inPlace(tr); tr.hidden = !ok; if (ok) { shown++; vis[tr.dataset.block] = true; } });
    heads.forEach(function (h) { h.hidden = !vis[h.dataset.block]; });
    unit(shown, trs.filter(function (tr) { return !tr.hidden; }).map(function (tr) { return tr.dataset.wit; }), trs.length); empty.hidden = shown > 0;
    corpusSearch();
  }
  /* the Ledger tab: the search also runs over every public paper ledger, the hits listed under the table as links to the predicates on their pages */
  var corpus = document.getElementById("corpus"), hits = document.getElementById("corpus-hits"), chead = document.getElementById("corpus-head");
  function corpusSearch() {
    if (!corpus) return;
    if (!st.q) { corpus.hidden = true; return; }
    withData(function () {
      if (!st.q) { corpus.hidden = true; return; }
      var found = window.FRC_REGISTER.rows.filter(function (r) { return r.paper !== "00" && (r.no + ":" + r.label + " " + (r.key || "") + " " + r.tag + " " + r.paper + " " + r.text).toLowerCase().indexOf(st.q) >= 0; });
      hits.innerHTML = "";
      found.slice(0, 200).forEach(function (r) {
        var li = document.createElement("li"), a = document.createElement("a"), tg = document.createElement("span"), sn = document.createElement("span");
        a.className = "rowref"; a.href = r.page; a.title = r.key || ""; a.textContent = r.no + ":" + r.label;
        tg.className = "tag " + (r.tag === "Ω" ? "om" : r.tag.split("|")[0].toLowerCase()); tg.textContent = r.tag;
        var t = r.text; sn.className = "snip"; sn.textContent = t.length > 180 ? t.slice(0, 180).replace(/\s+\S*$/, "") + "…" : t;
        li.appendChild(a); li.appendChild(document.createTextNode(" ")); li.appendChild(tg); li.appendChild(document.createTextNode(" ")); li.appendChild(sn); hits.appendChild(li);
      });
      chead.textContent = found.length ? "In the papers' ledgers: " + found.length + (found.length === 1 ? " predicate" : " predicates") + (found.length > 200 ? " (the first 200 listed)" : "") : "In the papers' ledgers: nothing matches";
      corpus.hidden = false;
    });
  }

  /* ---- the Ledger tab, any choice but the master's rows: the rows from register-data.js ---- */
  function data(then) {                                                     /* register-data.js, read once */
    withData(function () {
      if (!reg) { reg = window.FRC_REGISTER; frags = window.FRC_REGISTER_ROWS; reg.header.papers.forEach(function (p) { papers[p.key] = p; }); reg.rows.forEach(function (r) { r._t = text(r); byRid[r.rid] = r; }); }
      then();
    });
  }
  function renderData() {
    trs.forEach(function (tr) { tr.hidden = true; }); heads.forEach(function (h) { h.hidden = true; });
    if (corpus) corpus.hidden = true;
    data(function () { if (st.paper !== "00") render(); });
  }
  var reg = null, frags = null, papers = {}, byRid = {};
  function restated(r, src) {                                               /* every paper: the restatements folded into this first appearance, linked as on Predictions and Explicability */
    var rest = st.paper === "all" && IDX.restated && IDX.restated[r.rid];
    if (!rest || !rest.length || src.indexOf('class="master">restated: ') >= 0) return "";   /* a master row lifted from Predictions has its line already */
    return '<div class="master">restated: ' + rest.map(function (x) { var t = byRid[x]; return t ? '<a class="rowref" href="' + t.page + '" title="' + (t.key || "") + '">' + x + "</a>" : x; }).join(", ") + "</div>";
  }
  function text(r) { return (r.no + ":" + r.label + " " + (r.key || "") + " " + r.tag + " " + r.paper + " " + r.text).toLowerCase(); }
  function badge(tag) { return tag.split("|").map(function (t) { return '<span class="tag ' + (t === "Ω" ? "om" : t.toLowerCase()) + '" title="' + (TAGS[t] || t) + '">' + t + "</span>"; }).join(" "); }
  var observer = null;
  function typeset(nodes) { if (window.MathJax && MathJax.typesetPromise) MathJax.startup.promise.then(function () { return MathJax.typesetPromise(nodes); }); }
  function render() {
    var rows = reg.rows.filter(function (r) { return shows(st, r, null) && (!st.q || r._t.indexOf(st.q) >= 0); });
    tbody.innerHTML = ""; if (observer) observer.disconnect();
    var head = null, html = [], byPaper = st.paper === "all";
    rows.forEach(function (r) {
      var h = byPaper ? r.paper : r.block;
      if (h !== head) {
        head = h;
        var p = papers[r.paper], title = byPaper ? ((r.paper === "00" ? "00. " : r.no + ". ") + (p ? p.title : r.paper) + ' <a class="lnk" href="' + (p ? p.page : "#") + '" title="the ledger">¶</a>')
                                                : (r.block + ". " + ((p && p.blocks.filter(function (b) { return b.letter === r.block; })[0] || {}).title || BLOCKS[r.block] || ""));
        html.push('<tr class="blockhead"><td colspan="4"><b>' + title + "</b></td></tr>");
      }
      var f = frags.rows[r.rid] || frags.rows[r.key] || {statement: "", source: ""};
      html.push('<tr data-key="' + (r.key || "") + '"><td class="lab"><a href="' + r.page + '" title="the predicate in its ledger">' + (r.paper === "00" ? "00" : r.no) + ":" + r.label + '</a><span class="key" id="' + (r.key || "") + '">' + (r.key || "") + "</span></td>"
              + '<td class="pred">' + f.statement + '</td><td class="status">' + badge(r.tag) + '</td><td class="src">' + f.source + restated(r, f.source) + "</td></tr>");
    });
    tbody.innerHTML = html.join("");
    unit(rows.length, rows.map(function (r) { return (frags.rows[r.rid] || frags.rows[r.key] || {}).wit; }), reg.rows.length); empty.hidden = rows.length > 0;
    /* typeset the first rows now, the rest as they scroll into view (60 at a time) */
    var trs = Array.prototype.slice.call(tbody.querySelectorAll("tr[data-key]"));
    trs.forEach(function (t) { t.dataset.ts = "0"; });
    function chunk(from) { var list = []; for (var i = from; i < trs.length && list.length < 60; i++) if (trs[i].dataset.ts === "0") { trs[i].dataset.ts = "1"; list.push(trs[i]); } if (list.length) typeset(list); }
    chunk(0);
    if ("IntersectionObserver" in window && trs.length > 60) {
      observer = new IntersectionObserver(function (es) { es.forEach(function (e) { if (e.isIntersecting && e.target.dataset.ts === "0") chunk(trs.indexOf(e.target)); }); }, {rootMargin: "600px 0px"});
      trs.forEach(function (t) { observer.observe(t); });
    }
    var row = mark(); if (row) row.scrollIntoView({block: "center"});
  }

  var key = /^#p\d{5}$/.test(location.hash) ? location.hash.slice(1) : null;
  IDX.rows.forEach(function (r) { recs.push({paper: r[0], block: r[1], tag: r[2], rid: r[3]}); r[2].split("|").forEach(function (t) { allTags[t] = true; }); });
  if (PAGE !== "ledger" && !HAS[PAGE](st)) { location.replace(href(st) + location.hash); return; }   /* an address Predictions or Explicability does not show */
  trs = Array.prototype.slice.call(document.querySelectorAll("#ledger tbody tr[data-tag]")); heads = Array.prototype.slice.call(document.querySelectorAll("#ledger tbody tr.blockhead"));
  restoreOpen(); update(); mark();
  if (key && !document.getElementById(key)) data(function () {             /* a key the page does not list: the register says whose */
    if (document.getElementById(key)) return;                               /* drawn meanwhile: the address's paper holds it */
    var hits = reg.rows.filter(function (r) { return r.key === key; }), hit = hits.filter(function (r) { return r.no === parseInt(key.slice(1, 3), 10); })[0] || hits[0];   /* a shared key: the row of its ledger of origin (LM12) */
    var sup = hit ? null : (reg.superseded || []).filter(function (s) { return s.key === key; })[0];   /* a key that left: superseded, with its successors (Q19) */
    if (PAGE !== "ledger" || (hit && hit.paper === "00")) { if (hit) location.replace(hit.page); else if (sup) location.replace("ledger.html#" + key); return; }   /* the predicate opens on its page */
    if (hit) { st = {paper: hit.paper, block: "all", tag: "all", q: st.q}; update(); return; }   /* the key's paper, every status (MS1); its row is marked when drawn */
    if (sup) { var note = document.createElement("p"); note.className = "note superseded"; note.id = key;
      var links = sup.successors.map(function (s) { var r = reg.rows.filter(function (x) { return x.key === s; }); r = r.filter(function (x) { return x.no === parseInt(s.slice(1, 3), 10); })[0] || r[0];
        return r ? '<a href="' + r.page + '"><code>' + s + '</code></a>' : "<code>" + s + "</code>"; });
      note.innerHTML = "<code>" + key + "</code> is superseded" + (links.length ? " by " + links.join(", ") : "") + ".";
      var tb = document.getElementById("ledger"); tb.parentNode.insertBefore(note, tb); note.scrollIntoView({block: "center"}); }
  });
})();
