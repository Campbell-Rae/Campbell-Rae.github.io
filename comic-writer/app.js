/*
 * Comic Script Writer — browser edition
 * -------------------------------------
 * A JavaScript port of comic_script_writer.py that runs entirely in the browser
 * (no server). It reads and writes the same human-readable .comicxml format and
 * the same author_<First>_<Surname>.xml author files, and exports the script as a PDF.
 *
 * Author identities are kept in this browser's storage. Use "Export" in the author
 * chooser to take an identity to another device, and "Import author file" to bring
 * one in (author files made by the desktop program work too).
 */
'use strict';

const APP_NAME = 'Comic Script Writer';
const APP_VERSION = 'web 2026.12.01.3';
const UNDO_LIMIT = 10;
const MAX_ROWS = 8, MAX_COLS = 6;
const SOUND_TYPES = ['Sound', 'Action', 'Text'];
const CAPTION_STYLES = ['Speech', 'Thought'];
// A "sound text" row is lettering placed straight in the panel (no bubble), with its own font.
// Stored as <sound_text font="...">: a font family name or a font file (.ttf / .otf).
const FONT_FILE_RE = /\.(ttf|otf|ttc|pfb)$/i;
const COMMON_FONTS = ['Arial Black', 'Impact', 'Comic Sans MS', 'Verdana', 'Georgia', 'Trebuchet MS', 'Courier New',
  'Bangers', 'Luckiest Guy', 'Permanent Marker', 'Anton', 'Bebas Neue', 'Komika Axis', 'BadaBoom BB'];
const isFontFile = f => FONT_FILE_RE.test(String(f || '').trim());
const fontLabel = f => { f = String(f || '').trim(); return isFontFile(f) ? f.split(/[\\/]/).pop() : f; };
const RED = '#d90429', GREEN = '#2e9e44', ORANGE = '#e67e22', PLAIN = '#d6d6d6';
const LS_AUTHORS = 'csw.authors.v1';
const LS_DRAFT = 'csw.draft.v1';
const LS_LAST_AUTHOR = 'csw.lastAuthor.v1';

/* ==========================================================================
 * Model helpers (same rules as the Python program)
 * ======================================================================== */
const newPanel = () => ({ scene: '', items: [] });
const newRow = (slices = 1) => ({ slices, panels: Array.from({ length: slices }, newPanel) });
const newPage = (rows = 2, cols = 2) => ({ nrows: rows, rows: Array.from({ length: rows }, () => newRow(cols)) });
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const samePos = (a, b) => !!a && !!b && a[0] === b[0] && a[1] === b[1] && a[2] === b[2];

/** Make sure every visible division/panel exists (extra ones are kept as spares). */
function ensurePage(page) {
  while (page.rows.length < page.nrows) {
    page.rows.push(newRow(page.rows.length ? page.rows[page.rows.length - 1].slices : 1));
  }
  for (const row of page.rows) while (row.panels.length < row.slices) row.panels.push(newPanel());
}

/** [row, slice, panel] in reading order for what is on the page. */
function visiblePanels(page) {
  ensurePage(page);
  const out = [];
  for (let r = 0; r < page.nrows; r++) {
    const row = page.rows[r];
    for (let c = 0; c < row.slices; c++) out.push([r, c, row.panels[c]]);
  }
  return out;
}

function allPanels(page) {
  return page.rows.flatMap(row => row.panels);
}

/** Running count within a panel, kept separately per character (captions) and per
 *  type (sound / action / text rows): Darius 1, Sound 1, Darius 2, Sound 2 ... */
function captionNumbers(items) {
  const counts = new Map();
  return items.map(it => {
    const key = it.kind + '\u0000' + (it.kind === 'caption' ? it.character : (it.type || ''));
    const n = (counts.get(key) || 0) + 1;
    counts.set(key, n);
    return n;
  });
}

/** Cut from panel src and paste into panel tgt. kind 'scene' appends the scene text;
 *  kind 'item' moves the k-th caption / sound row to the end of the target's rows. */
function moveContent(src, tgt, kind, k) {
  if (src === tgt) return false;
  if (kind === 'scene') {
    const text = src.scene;
    if (!text.trim()) return false;
    tgt.scene = tgt.scene.trim() ? tgt.scene.replace(/\s+$/, '') + '\n\n' + text.replace(/^\s+/, '') : text;
    src.scene = '';
    return true;
  }
  if (k == null || k < 0 || k >= src.items.length) return false;
  tgt.items.push(src.items.splice(k, 1)[0]);
  return true;
}

/** Every visible panel of every page as [page, row, slice], in reading order. */
function readingOrder(pages) {
  const out = [];
  pages.forEach((pg, p) => visiblePanels(pg).forEach(([r, c]) => out.push([p, r, c])));
  return out;
}

/** Neighbouring panel of pos in a direction, or null. left/right walk the reading
 *  order; up/down jump to the division above/below; all continue onto other pages. */
function step(pages, pos, direction) {
  if (direction === 'left' || direction === 'right') {
    const order = readingOrder(pages);
    const i = order.findIndex(x => samePos(x, pos));
    if (i < 0) return null;
    const j = direction === 'left' ? i - 1 : i + 1;
    return j >= 0 && j < order.length ? order[j] : null;
  }
  const [p, r, c] = pos;
  const pg = pages[p];
  ensurePage(pg);
  let np, nr;
  if (direction === 'up') {
    if (r > 0) { np = p; nr = r - 1; }
    else if (p > 0) { np = p - 1; ensurePage(pages[np]); nr = pages[np].nrows - 1; }
    else return null;
  } else {
    if (r < pg.nrows - 1) { np = p; nr = r + 1; }
    else if (p < pages.length - 1) { np = p + 1; nr = 0; }
    else return null;
  }
  ensurePage(pages[np]);
  const oldN = pg.rows[r].slices, newN = pages[np].rows[nr].slices;
  return [np, nr, Math.min(newN - 1, Math.floor((c + 0.5) * newN / oldN))];
}

/* ==========================================================================
 * XML (byte-for-byte the same layout as the Python program's files)
 * ======================================================================== */
const node = (tag, attrs = {}, text = null, children = []) => ({ tag, attrs: Object.entries(attrs), text, children });
const cleanXml = s => String(s ?? '').replace(/[\u0000-\u0008\u000B\u000C\u000E-\u001F￾￿]/g, '');
const xmlText = s => cleanXml(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const xmlAttr = s => xmlText(s).replace(/"/g, '&quot;').replace(/\n/g, '&#10;').replace(/\r/g, '&#13;').replace(/\t/g, '&#09;');

function serialize(n, level = 0) {
  const pad = '  '.repeat(level);
  const a = n.attrs.map(([k, v]) => ` ${k}="${xmlAttr(v)}"`).join('');
  if (n.children.length) {
    return `${pad}<${n.tag}${a}>\n` + n.children.map(ch => serialize(ch, level + 1)).join('\n') + `\n${pad}</${n.tag}>`;
  }
  if (n.text) return `${pad}<${n.tag}${a}>${xmlText(n.text)}</${n.tag}>`;
  return `${pad}<${n.tag}${a} />`;
}
const xmlDocument = root => "<?xml version='1.0' encoding='utf-8'?>\n" + serialize(root);

function parseXml(text) {
  const d = new DOMParser().parseFromString(text, 'application/xml');
  const err = d.getElementsByTagName('parsererror')[0];
  if (err) throw new Error('The file is not valid XML.');
  return d.documentElement;
}
const kids = (e, tag) => (e ? [...e.children].filter(c => c.tagName === tag) : []);
const kid = (e, tag) => kids(e, tag)[0] || null;
const txt = (e, tag) => { const k = kid(e, tag); return k ? k.textContent : ''; };
const findAll = (e, path) => path.split('/').reduce((acc, t) => acc.flatMap(x => kids(x, t)), [e]);
const int = (v, d) => { const n = parseInt(v, 10); return Number.isFinite(n) ? n : d; };

function writerNodes(w) {
  return [
    node('first_name', {}, w.first), node('surname', {}, w.surname), node('address', {}, w.address),
    node('phones', {}, null, (w.phones || []).map(p => node('phone', {}, p))),
    node('email', {}, w.email),
  ];
}
function writerFromElement(e) {
  return {
    first: txt(e, 'first_name'), surname: txt(e, 'surname'), address: txt(e, 'address'),
    phones: findAll(e, 'phones/phone').map(p => p.textContent || ''), email: txt(e, 'email'),
  };
}
const authorXml = w => xmlDocument(node('author', { version: '1' }, null, writerNodes(w)));
function authorFromXml(text) {
  const root = parseXml(text);
  if (root.tagName !== 'author') throw new Error('This is not an author file.');
  return writerFromElement(root);
}

function docToXml(d) {
  const pages = d.pages.map((pg, i) => {
    ensurePage(pg);
    const divs = [];
    for (let r = 0; r < pg.nrows; r++) {
      const row = pg.rows[r];
      const panels = [];
      for (let c = 0; c < row.slices; c++) {
        const panel = row.panels[c];
        const nums = captionNumbers(panel.items);
        const els = panel.items.map((it, j) => {
          if (it.kind === 'caption') {
            return node('caption', { number: String(nums[j]), character: it.character, style: it.style || 'speech' }, it.text);
          }
          if (it.kind === 'sfx') return node('sound_text', { number: String(nums[j]), font: it.font || '' }, it.text);
          return node('sound', { number: String(nums[j]), type: it.type }, it.text);
        });
        // panel numbering restarts in every division
        panels.push(node('panel', { number: String(c + 1) }, null, [
          node('scene_description', {}, panel.scene), node('elements', {}, null, els)]));
      }
      divs.push(node('division', { number: String(r + 1), vertical_slice_divisions: String(row.slices) }, null, panels));
    }
    return node('page', { number: String(i + 1), vertical_divisions: String(pg.nrows) }, null, divs);
  });
  return xmlDocument(node('comic_script', { version: '4' }, null, [
    node('title', {}, d.title), node('issue', {}, d.issue),
    node('author', { file: d.authorFile }, fullName(d.writer)),  // details live in that file
    node('characters', {}, null, d.cast.map(n => node('character', {}, n))),
    node('pages', {}, null, pages),
  ]));
}

function docFromXml(text) {
  const root = parseXml(text);
  if (root.tagName !== 'comic_script') throw new Error('This is not a comic script file.');
  const a = kid(root, 'author');
  const w = kid(root, 'writer');  // legacy: details embedded in the script
  const cast = findAll(root, 'characters/character').map(c => (c.textContent || '').trim()).filter(Boolean);

  const parsePanel = pn => {
    let els = kid(pn, 'elements');
    if (!els) els = kid(pn, 'captions');  // older files
    const items = [];
    for (const e of (els ? [...els.children] : [])) {
      if (e.tagName === 'caption') {
        const who = e.getAttribute('character') || '';
        if (who && !cast.includes(who)) cast.push(who);
        const style = (e.getAttribute('style') || 'speech').trim().toLowerCase() === 'thought' ? 'thought' : 'speech';
        items.push({ kind: 'caption', character: who, style, text: e.textContent || '' });
      } else if (e.tagName === 'sound_text') {
        items.push({ kind: 'sfx', font: e.getAttribute('font') || '', text: e.textContent || '' });
      } else if (e.tagName === 'sound') {
        items.push({ kind: 'sound', type: e.getAttribute('type') || SOUND_TYPES[0], text: e.textContent || '' });
      }
    }
    return { scene: txt(pn, 'scene_description'), items };
  };

  const pages = findAll(root, 'pages/page').map(pe => {
    const nrows = clamp(int(pe.getAttribute('vertical_divisions'), 2), 1, MAX_ROWS);
    const divs = kids(pe, 'division');
    const rows = [];
    if (divs.length) {
      for (const de of divs) {
        const n = clamp(int(de.getAttribute('vertical_slice_divisions'), 1), 1, MAX_COLS);
        rows.push({ slices: n, panels: kids(de, 'panel').map(parsePanel) });
      }
    } else {  // older files: one slice count for the whole page, flat panel list
      const n = clamp(int(pe.getAttribute('vertical_slice_divisions'), 2), 1, MAX_COLS);
      const flat = kids(pe, 'panel').map(parsePanel);
      for (let r = 0; r < nrows; r++) rows.push({ slices: n, panels: flat.slice(r * n, (r + 1) * n) });
    }
    const pg = { nrows: clamp(Math.min(nrows, rows.length) || 1, 1, MAX_ROWS), rows: rows.length ? rows : [newRow(1)] };
    ensurePage(pg);
    return pg;
  });
  return {
    title: txt(root, 'title'), issue: txt(root, 'issue'),
    authorFile: a ? (a.getAttribute('file') || '') : '',
    authorName: a ? (a.textContent || '').trim() : '',
    writer: w ? writerFromElement(w) : null,
    cast, pages: pages.length ? pages : [newPage()],
  };
}

/* ==========================================================================
 * Author identities (kept in this browser, keyed by their author file name)
 * ======================================================================== */
const fullName = w => `${(w && w.first) || ''} ${(w && w.surname) || ''}`.trim();
function authorFilename(w) {
  const safe = t => String(t || '').replace(/[^\p{L}\p{N}_]+/gu, '_').replace(/^_+|_+$/g, '') || 'x';
  return `author_${safe(w.first)}_${safe(w.surname)}.xml`;
}
function loadAuthors() {
  try { return JSON.parse(localStorage.getItem(LS_AUTHORS) || '{}') || {}; } catch { return {}; }
}
function saveAuthors(all) {
  try { localStorage.setItem(LS_AUTHORS, JSON.stringify(all)); return true; }
  catch (ex) { alert('Could not store the author details in this browser:\n' + ex.message); return false; }
}
function storeAuthor(key, w) { const all = loadAuthors(); all[key] = w; return saveAuthors(all); }
function newAuthorKey(w) {
  const all = loadAuthors();
  const base = authorFilename(w).slice(0, -4);
  let key = base + '.xml', n = 2;
  while (all[key]) key = `${base}_${n++}.xml`;
  return key;
}
function listAuthors() {
  return Object.entries(loadAuthors()).sort((x, y) => fullName(x[1]).toLowerCase().localeCompare(fullName(y[1]).toLowerCase()));
}
function findAuthor(file, name) {
  const all = loadAuthors();
  if (file) { const base = file.split(/[\\/]/).pop(); if (all[base]) return [base, all[base]]; }
  if (name) for (const [k, w] of listAuthors()) if (fullName(w) === name) return [k, w];
  return null;
}
function writerBlockLines(w) {
  return [fullName(w), ...String(w.address || '').split(/\r?\n/).map(l => l.trim()).filter(Boolean),
    'Tel: ' + (w.phones || []).join(', '), w.email || ''];
}

/* ==========================================================================
 * PDF export (same layout as the Python/ReportLab version, A4)
 * ======================================================================== */
function buildPdf(title, issue, writer, pages) {
  const { jsPDF } = window.jspdf;
  const doc = new jsPDF({ unit: 'pt', format: 'a4', compress: true });
  const W = doc.internal.pageSize.getWidth(), H = doc.internal.pageSize.getHeight();
  const M = 36, LEAD = 12;
  title = title.trim() || '(untitled)';
  doc.setProperties({ title, author: fullName(writer), creator: `${APP_NAME} ${APP_VERSION}` });
  const lines = writerBlockLines(writer);
  const headerH = 18 + 18 + 10 + lines.length * LEAD + 14;
  const top = M + headerH, bottom = H - M, width = W - 2 * M;
  const font = (bold, size) => { doc.setFont('helvetica', bold ? 'bold' : 'normal'); doc.setFontSize(size); };

  // word-wrap a list of {t, b} runs (b = bold) into lines of runs
  function wrap(runs, size, maxW) {
    const out = [[]];
    let lw = 0;
    const add = (t, b) => {
      const L = out[out.length - 1], last = L[L.length - 1];
      if (last && last.b === b) last.t += t; else L.push({ t, b });
    };
    for (const { t, b } of runs) {
      font(b, size);
      String(t).split(/\r?\n/).forEach((para, pi) => {
        if (pi > 0) { out.push([]); lw = 0; }
        for (let w of (para.match(/\S+\s*|\s+/g) || [])) {
          const core = w.replace(/\s+$/, '');
          if (lw > 0 && lw + doc.getTextWidth(core) > maxW) { out.push([]); lw = 0; if (!core) continue; }
          while (doc.getTextWidth(w.replace(/\s+$/, '')) > maxW - lw) {  // a word longer than the line
            let n = w.length;
            while (n > 1 && doc.getTextWidth(w.slice(0, n)) > maxW - lw) n--;
            add(w.slice(0, n), b); out.push([]); lw = 0; w = w.slice(n);
          }
          if (!w) continue;
          add(w, b); lw += doc.getTextWidth(w);
        }
      });
    }
    return out;
  }

  const para = (runs, o) => {
    const size = o.size, leading = o.leading || size * 1.2, indent = o.indent || 0;
    return { lines: wrap(runs, size, width - indent), size, leading, indent,
             before: o.before || 0, after: o.after || 0 };
  };
  const heightOf = (ps, atTop) => ps.reduce((h, p, i) => h + ((i === 0 && atTop) ? 0 : p.before) + p.lines.length * p.leading + p.after, 0);

  let y = top;
  const newSheet = () => { doc.addPage(); y = top; };
  function drawPara(p) {
    if (y > top) y += p.before;
    for (const line of p.lines) {
      if (y + p.leading > bottom + 0.5 && y > top) newSheet();
      let x = M + p.indent;
      const base = y + (p.leading - p.size) / 2 + p.size * 0.8;
      line.forEach((run, i) => {
        const t = i === line.length - 1 ? run.t.replace(/\s+$/, '') : run.t;
        font(run.b, p.size);
        if (t) doc.text(t, x, base);
        x += doc.getTextWidth(run.t);
      });
      y += p.leading;
    }
    y += p.after;
  }
  function drawBlock(ps) {  // keep a panel's block together on one sheet when it fits
    const h = heightOf(ps, y <= top);
    if (y > top && y + h > bottom && heightOf(ps, true) <= bottom - top) newSheet();
    ps.forEach(drawPara);
  }

  const H1 = { size: 13, leading: 15.6, after: 8 };
  const H2 = { size: 10.5, leading: 12.6, before: 8, after: 2 };
  const BODY = { size: 10, leading: 13 };
  const CAP = { size: 10, leading: 13, indent: 18, before: 4 };

  pages.forEach((pg, n) => {
    if (n > 0) newSheet();
    let first = [para([{ t: `PAGE ${n + 1}`, b: true }], H1)];
    for (const [r, c, panel] of visiblePanels(pg)) {
      const block = [
        para([{ t: `DIVISION ${r + 1} · PANEL ${c + 1}`, b: true }], H2),
        para([{ t: 'SCENE DESCRIPTION: ', b: true }, { t: panel.scene, b: false }], BODY),
      ];
      const nums = captionNumbers(panel.items);
      panel.items.forEach((it, j) => {
        let label;
        if (it.kind === 'caption') {
          let who = (it.character || '').toUpperCase() || '—';
          if (it.style === 'thought') who += ' (THOUGHT)';
          label = `${who} — CAPTION ${nums[j]}: `;
        } else if (it.kind === 'sfx') {
          const f = fontLabel(it.font);
          label = `SOUND TEXT ${nums[j]}${f ? ` [${f}]` : ''}: `;
        } else {
          label = `${String(it.type).toUpperCase()} ${nums[j]}: `;
        }
        block.push(para([{ t: label, b: true }, { t: it.text, b: false }], CAP));
      });
      block[block.length - 1].after += 4;
      drawBlock(first.concat(block));  // the PAGE heading stays with its first panel
      first = [];
    }
  });

  // running header and page number on every sheet
  const total = doc.getNumberOfPages();
  for (let i = 1; i <= total; i++) {
    doc.setPage(i);
    let yy = M + 12;
    font(true, 14); doc.text(title, W / 2, yy, { align: 'center' });
    yy += 18;
    font(false, 11); doc.text(`Issue #${issue.trim()}`, W / 2, yy, { align: 'center' });
    yy += 24;
    font(false, 9);
    const bw = Math.max(...lines.map(l => doc.getTextWidth(l)));
    const x = (W - bw) / 2;  // block centred on the page, contents left aligned
    for (const l of lines) { doc.text(l, x, yy); yy += LEAD; }
    doc.setLineWidth(0.5);
    doc.line(M, M + headerH - 4, W - M, M + headerH - 4);
    font(false, 8); doc.text(String(i), W / 2, H - M + 16, { align: 'center' });
  }
  return doc;
}

/* ==========================================================================
 * Small DOM helpers and dialogs
 * ======================================================================== */
function h(tag, props, ...children) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props || {})) {
    if (v == null || v === false) continue;
    if (k === 'class') e.className = v;
    else if (k === 'style') e.style.cssText = v;
    else if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (k === 'value' || k === 'checked' || k === 'disabled' || k === 'hidden') e[k] = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  for (const c of children.flat()) if (c != null && c !== false) e.append(c.nodeType ? c : String(c));
  return e;
}
function makeSelect(values, current, onchange, extraClass) {
  const opts = values.slice();
  if (current && !opts.includes(current)) opts.unshift(current);
  const s = h('select', { class: extraClass }, opts.map(v => h('option', { value: v }, v)));
  s.value = current;
  s._old = current;
  if (onchange) s.addEventListener('change', onchange);
  return s;
}

/** Modal dialog. buttons: [{label, value, cls, action}] — action may return false to keep it open. */
function modal(title, body, buttons, opts = {}) {
  return new Promise(resolve => {
    const dlg = h('dialog', { class: 'modal' + (opts.cls ? ' ' + opts.cls : '') });
    let done = false;
    const close = v => { if (done) return; done = true; dlg.close(); dlg.remove(); resolve(v); };
    const bar = h('div', { class: 'modal-buttons' });
    for (const b of buttons) {
      bar.append(h('button', {
        type: 'button', class: b.cls || '',
        onclick: async () => {
          if (b.action) {
            const r = await b.action();
            if (r === false) return;
            close(r === undefined ? b.value : r);
          } else close(b.value);
        },
      }, b.label));
    }
    dlg.append(h('h2', {}, title), body, bar);
    dlg.addEventListener('cancel', e => { e.preventDefault(); close(opts.cancelValue ?? null); });
    dlg._close = close;
    document.body.append(dlg);
    dlg.showModal();
    const focus = dlg.querySelector('[autofocus]') || dlg.querySelector('input, textarea, select');
    if (focus) focus.focus();
  });
}
const info = (title, text) => modal(title, h('p', { style: 'white-space:pre-line' }, text), [{ label: 'OK', value: true, cls: 'primary' }]);

function pickFiles(accept, multiple = false) {
  return new Promise(resolve => {
    const inp = h('input', { type: 'file', accept, multiple, style: 'display:none' });
    inp.addEventListener('change', () => { resolve([...inp.files]); inp.remove(); });
    inp.addEventListener('cancel', () => { resolve([]); inp.remove(); });
    document.body.append(inp);
    inp.click();
  });
}
function download(name, data, type) {
  const url = URL.createObjectURL(data instanceof Blob ? data : new Blob([data], { type }));
  const a = h('a', { href: url, download: name, style: 'display:none' });
  document.body.append(a);
  a.click();
  setTimeout(() => { URL.revokeObjectURL(url); a.remove(); }, 2000);
}

/** Writer details dialog. Resolves to the details, or null if cancelled. */
function writerDialog(data = {}, title = 'Writer details') {
  const first = h('input', { value: data.first || '', autofocus: true, autocomplete: 'given-name' });
  const surname = h('input', { value: data.surname || '', autocomplete: 'family-name' });
  const address = h('textarea', { rows: 4, value: data.address || '' });
  const phones = h('textarea', { rows: 3, value: (data.phones || []).join('\n') });
  const email = h('input', { type: 'email', value: data.email || '', autocomplete: 'email' });
  const note = h('div', { class: 'note' });
  const body = h('div', {},
    h('div', { class: 'form' },
      h('label', {}, 'First name(s):'), first, h('label', {}, 'Surname:'), surname,
      h('label', {}, 'Address:'), address, h('label', {}, 'Phone number(s)', h('br'), h('span', { class: 'small' }, '(one per line)')), phones,
      h('label', {}, 'Contact email:'), email),
    note);
  return modal(title, body, [
    { label: 'Cancel', value: null },
    {
      label: 'OK', cls: 'primary', action: () => {
        const d = {
          first: first.value.trim(), surname: surname.value.trim(), address: address.value.trim(),
          phones: phones.value.split(/\r?\n/).map(p => p.trim()).filter(Boolean), email: email.value.trim(),
        };
        const missing = [['first name', d.first], ['surname', d.surname], ['address', d.address],
          ['phone number', d.phones.length], ['email', d.email]].filter(([, ok]) => !ok).map(([n]) => n);
        if (missing.length) { note.textContent = 'Please fill in: ' + missing.join(', '); return false; }
        return d;
      },
    },
  ]);
}

async function importAuthorFiles() {
  const files = await pickFiles('.xml,application/xml,text/xml', true);
  let last = null;
  const problems = [];
  for (const f of files) {
    try {
      const w = authorFromXml(await f.text());
      let key = /^author.*\.xml$/i.test(f.name) ? f.name : authorFilename(w);
      const existing = loadAuthors()[key];
      if (existing && fullName(existing) !== fullName(w)) key = newAuthorKey(w);
      if (storeAuthor(key, w)) last = [key, w];
    } catch (ex) { problems.push(`${f.name}: ${ex.message}`); }
  }
  if (problems.length) await info('Not an author file', problems.join('\n'));
  return last;
}

/** Choose an author identity or create one. Resolves to [key, writer] or null. */
function authorChooser(preselect) {
  const list = h('select', { class: 'listbox', size: 8 });
  const note = h('div', { class: 'note' });
  const refresh = sel => {
    const authors = listAuthors();
    list.replaceChildren(...authors.map(([k, w]) => h('option', { value: k }, `${fullName(w)}   (${k})`)));
    if (authors.length) {
      list.value = authors.some(([k]) => k === sel) ? sel : authors[0][0];
      note.textContent = '';
    } else {
      note.textContent = 'No author identities in this browser yet. Create one, or import an author file.';
    }
  };
  const selected = () => { const k = list.value; const w = loadAuthors()[k]; return k && w ? [k, w] : null; };
  const body = h('div', {},
    h('p', {}, 'Choose an author identity, or create a new one:'),
    list, note,
    h('div', { class: 'tool-row' },
      h('button', { type: 'button', onclick: async () => { const got = await importAuthorFiles(); if (got) refresh(got[0]); } }, 'Import author file…'),
      h('button', { type: 'button', onclick: () => { const s = selected(); if (s) download(s[0], authorXml(s[1]), 'application/xml'); } }, 'Export selected'),
      h('button', {
        type: 'button', class: 'danger', onclick: () => {
          const s = selected();
          if (!s || !confirm(`Remove "${fullName(s[1])}" from this browser?\n(Export it first if you want to keep a copy.)`)) return;
          const all = loadAuthors(); delete all[s[0]]; saveAuthors(all); refresh();
        },
      }, 'Remove from browser')),
    h('p', { class: 'small' }, 'Identities are stored in this browser only. Use Export to take one to another device; author files from the desktop program can be imported.'));
  refresh(preselect);
  const p = modal('Who is writing?', body, [
    { label: 'Cancel', value: null },
    {
      label: 'New identity…', action: async () => {
        const w = await writerDialog({}, 'New author identity');
        if (!w) return false;
        const key = newAuthorKey(w);
        return storeAuthor(key, w) ? [key, w] : false;
      },
    },
    { label: 'Use selected', cls: 'primary', action: () => selected() || false },
  ]);
  list.addEventListener('dblclick', () => { const s = selected(); if (s) list.closest('dialog')._close(s); });
  return p;
}

function castDialog() {
  const list = h('select', { class: 'listbox', size: 8 });
  const refresh = sel => {
    list.replaceChildren(...S.cast.map(n => h('option', { value: n }, n)));
    if (sel && S.cast.includes(sel)) list.value = sel;
  };
  const body = h('div', {}, list, h('div', { class: 'tool-row' },
    h('button', { type: 'button', onclick: async () => { const n = await addCharacter(); refresh(n); } }, 'Add'),
    h('button', {
      type: 'button', onclick: () => {
        const old = list.value;
        if (!old) return;
        const nn = (prompt('New name:', old) || '').trim();
        if (!nn || nn === old || S.cast.includes(nn)) return;
        pushUndo('rename character');
        S.cast[S.cast.indexOf(old)] = nn;
        for (const pg of S.pages) for (const pn of allPanels(pg)) for (const it of pn.items) {
          if (it.kind === 'caption' && it.character === old) it.character = nn;
        }
        touch(); render(); refresh(nn);
      },
    }, 'Rename'),
    h('button', {
      type: 'button', onclick: () => {
        const old = list.value;
        if (!old) return;
        pushUndo('remove character');
        S.cast.splice(S.cast.indexOf(old), 1);
        touch(); render(); refresh();
      },
    }, 'Remove')),
    h('p', { class: 'small' }, 'Renaming updates every caption for that character.'));
  refresh();
  return modal('Characters', body, [{ label: 'Close', value: null, cls: 'primary' }]);
}

/* ==========================================================================
 * Application state
 * ======================================================================== */
const S = {
  hasDoc: false, title: '', issue: '', authorKey: null, writer: {}, cast: [], pages: [],
  current: 0, selRow: 0, fileName: null, fileHandle: null, dirty: false,
  move: null,    // pending custom move: {page, r, c, kind, k, dest:[p,r,c]}
  flash: null,   // [p,r,c] of the panel that just received a move
};
let undoStack = [];
let editBase = null;
let loading = false;
let panelEls = new Map();
let rowEls = [];
const $ = id => document.getElementById(id);

function snapshot() {
  return { title: S.title, issue: S.issue, cast: S.cast.slice(), pages: structuredClone(S.pages), current: S.current, selRow: S.selRow };
}
const sameSnap = (a, b) => JSON.stringify(a) === JSON.stringify(b);
function pushStack(entry) { undoStack.push(entry); while (undoStack.length > UNDO_LIMIT) undoStack.shift(); }
/** Remember the script as it is now, just before an action called `label` changes it. */
function pushUndo(label) { if (!S.hasDoc) return; commitEdit(); pushStack([label, snapshot()]); }
/** A text box got focus: a whole typing session becomes one undo step. */
function beginEdit() { if (S.hasDoc && !editBase) editBase = snapshot(); }
function commitEdit() {
  const base = editBase; editBase = null;
  if (base && S.hasDoc && !sameSnap(base, snapshot())) pushStack(['typing', base]);
}
function undo() {
  if (!S.hasDoc) return;
  if (S.move) { cancelMove(); setStatus('Move cancelled'); return; }
  commitEdit();
  if (!undoStack.length) { setStatus('Nothing to undo'); return; }
  const [label, snap] = undoStack.pop();
  restore(snap);
  setStatus(`Undid: ${label}  (${undoStack.length} more)`);
}
function restore(snap) {
  S.move = null; S.flash = null; editBase = null;
  updateBanner();
  S.title = snap.title; S.issue = snap.issue; S.cast = snap.cast.slice();
  S.pages = structuredClone(snap.pages);
  S.current = clamp(snap.current, 0, S.pages.length - 1);
  S.selRow = snap.selRow;
  syncSpinners(); touch(); render();
}

let statusTimer = null;
function setStatus(text) {
  $('status').textContent = text;
  clearTimeout(statusTimer);
  statusTimer = setTimeout(() => { $('status').textContent = ''; }, 4000);
}

let draftTimer = null;
function touch() {
  if (loading) return;
  S.dirty = true;
  updateTitle();
  clearTimeout(draftTimer);
  draftTimer = setTimeout(saveDraft, 700);
}
/** Unsaved work is kept in the browser so a closed tab doesn't lose it. */
function saveDraft() {
  if (!S.hasDoc || !S.dirty) return;
  try {
    localStorage.setItem(LS_DRAFT, JSON.stringify({
      savedAt: new Date().toISOString(), fileName: S.fileName, authorKey: S.authorKey, writer: S.writer,
      title: S.title, issue: S.issue, cast: S.cast, pages: S.pages, current: S.current,
    }));
  } catch { /* storage full or blocked: nothing else to do */ }
}
const clearDraft = () => { try { localStorage.removeItem(LS_DRAFT); } catch { /* ignore */ } };

function updateTitle() {
  const name = S.fileName || 'untitled';
  const star = S.dirty ? '*' : '';
  const pg = S.hasDoc ? `  —  page ${S.current + 1}/${S.pages.length}` : '';
  document.title = `${APP_NAME} — ${S.hasDoc ? name + star : APP_VERSION}`;
  $('docname').textContent = S.hasDoc ? `— ${name}${star}${pg}` : '';
}

function needDoc() {
  if (!S.hasDoc) { info(APP_NAME, 'Create a new script (New) or open one first.'); return false; }
  return true;
}

function syncSpinners() {
  if (!S.hasDoc) return;
  const page = S.pages[S.current];
  ensurePage(page);
  S.selRow = clamp(S.selRow, 0, page.nrows - 1);
  $('rows').value = page.nrows;
  $('cols').value = page.rows[S.selRow].slices;
  $('slice-btn').textContent = `slice ${S.selRow + 1}`;
}

/* ==========================================================================
 * Rendering
 * ======================================================================== */
function autoGrow(t) {
  if (CSS.supports && CSS.supports('field-sizing', 'content')) return;
  t.style.height = 'auto';
  t.style.height = (t.scrollHeight + 2) + 'px';
}
function textBox(value, cls, oninput) {
  const t = h('textarea', { class: cls, rows: cls === 'scene' ? 4 : 2, value, spellcheck: 'true' });
  t.addEventListener('input', () => { oninput(t.value); touch(); autoGrow(t); });
  return t;
}

function render() {
  const scrollY = window.scrollY;
  const sheet = $('sheet');
  sheet.replaceChildren();
  panelEls = new Map();
  rowEls = [];
  if (!S.hasDoc) {
    sheet.append(h('div', { class: 'empty' },
      h('p', {}, 'Start a new comic script, or open a .comicxml file.'),
      h('div', { class: 'buttons' },
        h('button', { type: 'button', class: 'primary', onclick: newDocument }, 'New script'),
        h('button', { type: 'button', onclick: openFile }, 'Open a script…'))));
    updateTitle();
    return;
  }
  const page = S.pages[S.current];
  ensurePage(page);

  const title = h('input', { class: 'title', value: S.title, placeholder: 'Comic title' });
  title.addEventListener('input', () => { S.title = title.value; touch(); });
  const issue = h('input', { class: 'issue', value: S.issue, placeholder: '#' });
  issue.addEventListener('input', () => { S.issue = issue.value; touch(); });
  sheet.append(h('div', { class: 'head' }, h('label', {}, 'Title:'), title, h('label', {}, 'Issue #:'), issue));
  sheet.append(h('div', { class: 'writer', title: 'Click to edit the author details', onclick: editWriter },
    writerBlockLines(S.writer).join('\n')));
  sheet.append(h('div', { class: 'pagelabel' }, `PAGE ${S.current + 1} of ${S.pages.length}`));

  for (let r = 0; r < page.nrows; r++) {
    const row = page.rows[r];
    const div = h('div', { class: 'division', style: `--n:${row.slices}` });
    rowEls.push(div);
    for (let c = 0; c < row.slices; c++) div.append(buildPanel(r, c, row.panels[c]));
    sheet.append(div);
  }
  updateTitle();
  refreshFontList();
  sheet.querySelectorAll('textarea').forEach(autoGrow);
  window.scrollTo(0, scrollY);
}

function buildPanel(r, c, panel) {
  const sec = h('section', { class: 'panel', style: `border-color:${borderFor(r, c)}` });
  panelEls.set(`${r},${c}`, sec);
  sec.append(h('div', { class: 'panel-title' }, `DIVISION ${r + 1} · PANEL ${c + 1}`));
  const m = S.move;
  const isSource = m && m.page === S.current && m.r === r && m.c === c;
  if (m && !isSource) {  // tap / click alternative to steering the green border with the arrow keys
    sec.append(h('button', { type: 'button', class: 'move-here', onclick: () => pickDestination(r, c) }, '⬇ Move here'));
  }
  sec.append(h('div', { class: 'label' }, 'SCENE DESCRIPTION:'));
  sec.append(textBox(panel.scene, 'scene', v => { panel.scene = v; }));
  sec.append(moveRow(r, c, 'scene', null));

  const nums = captionNumbers(panel.items);
  panel.items.forEach((it, j) => {
    const top = h('div', { class: 'item-top' });
    if (it.kind === 'caption') {
      // [CHARACTER][number][Speech/Thought] — the number is automatic: this character's bubbles in this panel
      top.append(makeSelect(S.cast, it.character, e => changeItem(e, it, 'character')));
      top.append(h('span', { class: 'num', title: 'Caption number (automatic)' }, String(nums[j])));
      top.append(makeSelect(CAPTION_STYLES, it.style === 'thought' ? 'Thought' : 'Speech', e => changeItem(e, it, 'style')));
    } else if (it.kind === 'sfx') {
      // sound text: lettering placed in the panel with no bubble, in its own font
      top.append(h('span', { class: 'sfx-label' }, 'SOUND TEXT'));
      top.append(h('span', { class: 'num', title: 'Number (automatic)' }, String(nums[j])));
    } else {
      top.append(makeSelect(SOUND_TYPES, it.type, e => changeItem(e, it, 'type')));
      top.append(h('span', { class: 'num', title: 'Number (automatic)' }, String(nums[j])));
    }
    top.append(h('button', { type: 'button', class: 'del', title: 'Delete this row', onclick: () => removeItem(r, c, j) }, '×'));
    const tx = textBox(it.text, 'item-text' + (it.kind === 'sfx' ? ' sfx-text' : ''), v => { it.text = v; });
    tx.addEventListener('keydown', e => {
      if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); addItem(r, c, it.kind === 'sfx' ? 'sfx' : 'caption'); }
    });
    const fontRow = it.kind === 'sfx' ? fontControls(it, tx) : null;
    sec.append(h('div', { class: 'item' + (it.kind === 'sfx' ? ' sfx' : '') }, top, fontRow, tx, moveRow(r, c, 'item', j)));
  });

  sec.append(h('div', { class: 'add-buttons' },
    h('button', { type: 'button', onclick: () => addCharacter() }, '+ Character'),
    h('button', { type: 'button', onclick: () => addItem(r, c, 'caption') }, '+ Caption'),
    h('button', { type: 'button', onclick: () => addItem(r, c, 'thought') }, '+ Thought'),
    h('button', { type: 'button', onclick: () => addItem(r, c, 'sound') }, '+ Sound / Action'),
    h('button', { type: 'button', onclick: () => addItem(r, c, 'sfx') }, '+ Sound Text')));
  return sec;
}

/* ---------- sound text fonts ---------- */
const loadedFontFiles = new Set();   // font files loaded this session (previewable)
let systemFonts = [];                // filled from "My installed fonts" where the browser allows it

function usedFonts() {
  const set = new Set();
  for (const pg of S.pages) for (const pn of allPanels(pg)) for (const it of pn.items) {
    if (it.kind === 'sfx' && (it.font || '').trim()) set.add(it.font.trim());
  }
  return [...set].sort((a, b) => a.toLowerCase().localeCompare(b.toLowerCase()));
}
function lastSfxFont() {
  let last = '';
  for (const pg of S.pages) for (const pn of allPanels(pg)) for (const it of pn.items) if (it.kind === 'sfx') last = it.font || '';
  return last;
}
function refreshFontList() {
  let dl = $('font-list');
  if (!dl) { dl = h('datalist', { id: 'font-list' }); document.body.append(dl); }
  const names = [...new Set([...usedFonts(), ...loadedFontFiles, ...COMMON_FONTS, ...systemFonts])];
  dl.replaceChildren(...names.map(n => h('option', { value: n })));
}
const cssFamily = f => '"' + String(f).replace(/["\\]/g, '\\$&') + '"';
/** Show the sound text in its font, when the browser has it (installed, or a font file loaded this session). */
function previewFont(tx, font) {
  font = String(font || '').trim();
  tx.style.fontFamily = font ? `${cssFamily(font)}, ${cssFamily(fontLabel(font))}, system-ui, sans-serif` : '';
}
async function loadFontFile() {
  const [file] = await pickFiles('.ttf,.otf,.ttc,font/ttf,font/otf');
  if (!file) return null;
  try {
    const face = new FontFace(file.name, await file.arrayBuffer());
    await face.load();
    document.fonts.add(face);
    loadedFontFiles.add(file.name);
  } catch (ex) {
    await info('Font file', `${file.name} could not be previewed here (${ex.message}). Its name is still saved with the script.`);
  }
  return file.name;
}
async function loadSystemFonts() {
  if (typeof window.queryLocalFonts !== 'function') return false;
  try {
    const fonts = await window.queryLocalFonts();
    systemFonts = [...new Set(fonts.map(f => f.family))].sort((a, b) => a.toLowerCase().localeCompare(b.toLowerCase()));
    refreshFontList();
    return true;
  } catch { return false; }
}
function fontControls(it, tx) {
  const inp = h('input', { class: 'font-input', list: 'font-list', value: it.font || '', placeholder: '(default font)',
    spellcheck: 'false', autocomplete: 'off', title: 'Type a font name, pick one from the list, or use … for a font file' });
  inp.addEventListener('input', () => { it.font = inp.value.trim(); previewFont(tx, it.font); touch(); });
  inp.addEventListener('change', refreshFontList);
  previewFont(tx, it.font);
  const more = h('button', {
    type: 'button', title: 'Font file or installed fonts', onclick: async () => {
      const canList = typeof window.queryLocalFonts === 'function';
      const what = await modal('Sound text font', h('div', {},
        h('p', {}, 'Type any font name in the box, or:'),
        h('ul', { class: 'help' },
          h('li', {}, 'Font file… — use a .ttf / .otf file (e.g. the one Blender will load). Its file name is saved with the script.'),
          canList ? h('li', {}, 'My installed fonts — adds this computer’s fonts to the list (the browser asks first).') : null)),
        [{ label: 'Cancel', value: null },
          canList ? { label: 'My installed fonts', value: 'system' } : null,
          { label: 'Font file…', value: 'file', cls: 'primary' }].filter(Boolean));
      if (what === 'system') {
        if (await loadSystemFonts()) { setStatus(`${systemFonts.length} installed fonts added to the list`); inp.focus(); }
        else info('Installed fonts', 'This browser did not allow listing your installed fonts. You can still type a font name.');
      } else if (what === 'file') {
        const name = await loadFontFile();
        if (!name) return;
        pushUndo('choose font file');
        it.font = name;
        touch(); refreshFontList(); render();
      }
    },
  }, '…');
  return h('div', { class: 'font-row' }, h('label', {}, 'Font:', inp), more);
}

/** The 'Move  <  •  >' row after every scene description / caption / sound section. */
function moveRow(r, c, kind, k) {
  const m = S.move;
  const active = m && m.page === S.current && m.r === r && m.c === c && m.kind === kind && m.k === k;
  return h('div', { class: 'move-row' },
    h('span', { class: 'move-label' + (active ? ' active' : '') }, 'Move'),
    h('button', { type: 'button', title: 'Move to the previous panel now', onclick: () => quickMove(r, c, kind, k, 'left') }, '<'),
    h('button', { type: 'button', title: 'Choose where to move it, then confirm', onclick: () => startMove(r, c, kind, k) }, '•'),
    h('button', { type: 'button', title: 'Move to the next panel now', onclick: () => quickMove(r, c, kind, k, 'right') }, '>'));
}

/* ==========================================================================
 * Move (cut & paste between panels)
 * ======================================================================== */
function borderFor(r, c) {
  const m = S.move, here = [S.current, r, c];
  if (m) {
    if (samePos([m.page, m.r, m.c], here)) return RED;
    if (samePos(m.dest, here)) return GREEN;
  }
  if (samePos(S.flash, here)) return GREEN;
  return r === S.selRow ? ORANGE : PLAIN;
}
function setBorder(r, c) {
  const el = panelEls.get(`${r},${c}`);
  if (el) el.style.borderColor = borderFor(r, c);
}
function reveal(r, c) {
  const el = panelEls.get(`${r},${c}`);
  if (el) el.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
}
const panelLabel = (p, r, c) => `page ${p + 1}, division ${r + 1} panel ${c + 1}`;

function moveSourcePanel() {
  const m = S.move;
  const page = m && S.pages[m.page];
  if (!page) return null;
  ensurePage(page);
  if (m.r >= page.nrows || m.c >= page.rows[m.r].slices) return null;
  return page.rows[m.r].panels[m.c];
}
function describe(panel, kind, k) {
  if (kind === 'scene') return 'the scene description';
  const it = panel.items[k];
  if (!it) return null;
  const num = captionNumbers(panel.items)[k];
  if (it.kind === 'caption') return `${it.style === 'thought' ? 'thought' : 'caption'} ${num} (${it.character || 'no character'})`;
  if (it.kind === 'sfx') return `sound text ${num}`;
  return `${it.type.toLowerCase()} ${num}`;
}
function updateBanner() {
  const m = S.move;
  const src = m && moveSourcePanel();
  const desc = src && describe(src, m.kind, m.k);
  if (!desc) {
    S.move = null;
    $('banner').hidden = true;
    return;
  }
  const [dp, dr, dc] = m.dest;
  $('banner-text').textContent = `MOVE ${desc}:  ${panelLabel(m.page, m.r, m.c)} (red)  →  ${panelLabel(dp, dr, dc)} (green).   ` +
    'Arrow keys or “Move here” choose the destination · Enter confirms · Esc cancels';
  $('banner').hidden = false;
}

function startMove(r, c, kind, k) {
  if (!needDoc()) return;
  commitEdit();
  const panel = S.pages[S.current].rows[r].panels[c];
  if (kind === 'scene' && !panel.scene.trim()) { info(APP_NAME, "This panel's scene description is empty, so there is nothing to move."); return; }
  const src = [S.current, r, c];
  const dest = step(S.pages, src, 'right') || step(S.pages, src, 'left');
  if (!dest) { info(APP_NAME, 'There is no other panel to move to. Add panels first.'); return; }
  S.move = { page: S.current, r, c, kind, k, dest };
  if (dest[0] !== S.current) { S.current = dest[0]; syncSpinners(); }
  updateBanner();
  render();
  if (document.activeElement) document.activeElement.blur();
  reveal(dest[1], dest[2]);
}

function performMove(srcPos, kind, k, dest, desc) {
  const [sp, sr, sc] = srcPos, [dp, dr, dc] = dest;
  pushUndo(`move ${desc}`);
  const src = S.pages[sp].rows[sr].panels[sc], tgt = S.pages[dp].rows[dr].panels[dc];
  if (!moveContent(src, tgt, kind, k)) { undoStack.pop(); return false; }
  S.move = null;
  updateBanner();
  S.flash = dest;
  S.current = dp;
  syncSpinners(); touch(); render(); reveal(dr, dc);
  setStatus(`Moved ${desc} to ${panelLabel(dp, dr, dc)}`);
  setTimeout(clearFlash, 1500);
  return true;
}

function quickMove(r, c, kind, k, direction) {
  if (!needDoc()) return;
  commitEdit();
  const panel = S.pages[S.current].rows[r].panels[c];
  if (kind === 'scene' && !panel.scene.trim()) { info(APP_NAME, "This panel's scene description is empty, so there is nothing to move."); return; }
  const dest = step(S.pages, [S.current, r, c], direction);
  if (!dest) { info(APP_NAME, `There is no ${direction === 'left' ? 'previous' : 'next'} panel to move to.`); return; }
  performMove([S.current, r, c], kind, k, dest, describe(panel, kind, k));
}

function cancelMove() {
  if (!S.move) return;
  S.move = null;
  updateBanner();
  render();
}

function onArrow(direction) {
  const m = S.move;
  if (!m) return;
  const src = [m.page, m.r, m.c], old = m.dest;
  let nw = step(S.pages, old, direction);
  if (samePos(nw, src)) nw = step(S.pages, nw, direction);  // hop over the source panel
  if (!nw || samePos(nw, src)) return;
  m.dest = nw;
  if (nw[0] !== S.current) showPage(nw[0]);
  else {
    if (old[0] === S.current) setBorder(old[1], old[2]);
    setBorder(nw[1], nw[2]);
  }
  updateBanner();
  reveal(nw[1], nw[2]);
}

function pickDestination(r, c) {
  const m = S.move;
  if (!m) return;
  const old = m.dest;
  m.dest = [S.current, r, c];
  if (old[0] === S.current) setBorder(old[1], old[2]);
  setBorder(r, c);
  updateBanner();
  confirmMove();
}

function abortMove(message) {
  S.move = null;
  updateBanner();
  render();
  info(APP_NAME, message);
}

function confirmMove() {
  const m = S.move;
  if (!m) return;
  commitEdit();
  const src = moveSourcePanel();
  const [dp, dr, dc] = m.dest;
  const dpage = S.pages[dp];
  let ok = false;
  if (dpage) { ensurePage(dpage); ok = dr < dpage.nrows && dc < dpage.rows[dr].slices; }
  if (!src || !ok) { abortMove('The source or destination panel no longer exists, so the move was cancelled.'); return; }
  const tgt = dpage.rows[dr].panels[dc];
  if (tgt === src) { info(APP_NAME, 'Choose a different panel as the destination.'); return; }
  const desc = describe(src, m.kind, m.k);
  if (!confirm(`Move ${desc}\nfrom ${panelLabel(m.page, m.r, m.c)}  (red)\nto ${panelLabel(dp, dr, dc)}  (green)?`)) return;
  if (!performMove([m.page, m.r, m.c], m.kind, m.k, [dp, dr, dc], desc)) {
    abortMove('The item to move is no longer there, so the move was cancelled.');
  }
}

function clearFlash() {
  const old = S.flash;
  S.flash = null;
  if (old && old[0] === S.current) setBorder(old[1], old[2]);
}

/* ==========================================================================
 * Actions
 * ======================================================================== */
/** Character, bubble style or sound type changed: record undo, then recount the numbers. */
function changeItem(e, it, field) {
  const sel = e.target;
  const value = sel.value;
  pushUndo('change character / type / style');
  it[field] = field === 'style' ? value.toLowerCase() : value;
  sel._old = value;
  touch(); render();
}

async function addCharacter() {
  if (!needDoc()) return null;
  const name = (prompt('Character name:') || '').trim();
  if (!name) return null;
  if (S.cast.includes(name)) { await info(APP_NAME, `'${name}' is already in the cast.`); return name; }
  pushUndo('add character');
  S.cast.push(name);
  touch(); render();
  return name;
}

async function addItem(r, c, kind) {
  const panel = S.pages[S.current].rows[r].panels[c];
  if ((kind === 'caption' || kind === 'thought') && !S.cast.length && !(await addCharacter())) return;
  pushUndo({ caption: 'add caption', thought: 'add thought', sfx: 'add sound text' }[kind] || 'add sound / action');
  if (kind === 'caption' || kind === 'thought') {
    const prev = panel.items.filter(i => i.kind === 'caption');
    const who = prev.length ? prev[prev.length - 1].character : S.cast[0];
    panel.items.push({ kind: 'caption', character: who, style: kind === 'thought' ? 'thought' : 'speech', text: '' });
  } else if (kind === 'sfx') {  // start with the font of the most recent sound text in the script
    panel.items.push({ kind: 'sfx', font: lastSfxFont(), text: '' });
  } else {
    panel.items.push({ kind: 'sound', type: SOUND_TYPES[0], text: '' });
  }
  touch(); render();
  const boxes = panelEls.get(`${r},${c}`)?.querySelectorAll('textarea.item-text');
  if (boxes && boxes.length) boxes[boxes.length - 1].focus();
}

function removeItem(r, c, k) {
  const m = S.move;
  if (m && m.page === S.current && m.r === r && m.c === c) { S.move = null; updateBanner(); }  // row numbers shift
  pushUndo('delete row');
  S.pages[S.current].rows[r].panels[c].items.splice(k, 1);
  touch(); render();
}

function onLayout() {
  if (loading || !S.hasDoc) return;
  const r = clamp(int($('rows').value, 0), 1, MAX_ROWS), c = clamp(int($('cols').value, 0), 1, MAX_COLS);
  const page = S.pages[S.current];
  ensurePage(page);
  if (r !== page.nrows) {  // vertical divisions changed
    pushUndo('change vertical divisions');
    page.nrows = r;
    ensurePage(page);
    S.selRow = Math.min(S.selRow, r - 1);
  } else if (c !== page.rows[S.selRow].slices) {  // slices of the selected division only
    pushUndo('change slice divisions');
    page.rows[S.selRow].slices = c;
    ensurePage(page);
  } else { syncSpinners(); return; }
  syncSpinners();
  if (S.move) { S.move = null; updateBanner(); }  // the layout changed under the pending move
  touch(); render();
}

function selectRow(d) {
  if (!S.hasDoc) return;
  const page = S.pages[S.current];
  const n = clamp(S.selRow + d, 0, page.nrows - 1);
  if (n === S.selRow) return;
  S.selRow = n;
  syncSpinners(); render();
}
function showSelectedRow() {
  const el = rowEls[Math.min(S.selRow, rowEls.length - 1)];
  if (el) el.scrollIntoView({ block: 'start', behavior: 'smooth' });
}

function go(d) {
  if (!S.hasDoc) return;
  const n = S.current + d;
  if (n >= 0 && n < S.pages.length) showPage(n, true);
}
function showPage(n, toTop) {
  commitEdit();
  S.current = n;
  syncSpinners(); render();
  if (toTop) window.scrollTo(0, 0);
}
function addPage() {
  if (!needDoc()) return;
  pushUndo('add page');
  S.pages.push(newPage());
  touch();
  showPage(S.pages.length - 1, true);
}

async function chooseAuthor() {
  let pre = S.authorKey;
  if (!pre) try { pre = localStorage.getItem(LS_LAST_AUTHOR); } catch { /* ignore */ }
  const chosen = await authorChooser(pre);
  if (chosen) try { localStorage.setItem(LS_LAST_AUTHOR, chosen[0]); } catch { /* ignore */ }
  return chosen;
}

async function editWriter() {
  if (!needDoc()) return;
  commitEdit();
  const w = await writerDialog(S.writer, 'Author details');
  if (!w) return;
  S.writer = w;
  // keep the stored identity in step (same file name even if the name changed)
  if (!S.authorKey) S.authorKey = newAuthorKey(w);
  storeAuthor(S.authorKey, w);
  touch(); render();
}

async function manageCast() {
  if (!needDoc()) return;
  commitEdit();
  await castDialog();
}

/** Resolves true when it's fine to drop the current script. */
async function confirmDiscard() {
  if (!(S.hasDoc && S.dirty)) return true;
  commitEdit();
  const a = await modal(APP_NAME, h('p', {}, 'Save changes to this script first?'), [
    { label: 'Cancel', value: 'cancel' }, { label: "Don't save", value: 'no' }, { label: 'Save', value: 'yes', cls: 'primary' },
  ], { cancelValue: 'cancel' });
  if (a === 'cancel') return false;
  if (a === 'yes') return save();
  return true;
}

function loadDoc(d, author, fileName, handle, dirty) {
  loading = true;
  S.title = d.title; S.issue = d.issue;
  [S.authorKey, S.writer] = author;
  S.cast = d.cast; S.pages = d.pages; S.current = clamp(d.current || 0, 0, d.pages.length - 1);
  S.selRow = 0; S.move = null; S.flash = null;
  updateBanner();
  undoStack = []; editBase = null;
  S.fileName = fileName; S.fileHandle = handle || null;
  S.hasDoc = true;
  loading = false;
  S.dirty = dirty;
  syncSpinners(); render(); window.scrollTo(0, 0);
}

async function newDocument() {
  if (!(await confirmDiscard())) return;
  const chosen = await chooseAuthor();
  if (!chosen) return;
  clearDraft();
  loadDoc({ title: '', issue: '', cast: [], pages: [newPage()] }, chosen, null, null, false);
}

/* ---------- files ---------- */
const canPick = () => typeof window.showOpenFilePicker === 'function' && typeof window.showSaveFilePicker === 'function';
const PICKER_TYPES = [{ description: 'Comic script XML', accept: { 'application/xml': ['.comicxml', '.xml'], 'text/plain': ['.txt'] } }];

/** Pull in the author details a script refers to. Resolves to [key, writer] or null (cancelled). */
async function resolveAuthor(d) {
  if (d.authorFile || d.authorName) {
    const found = findAuthor(d.authorFile, d.authorName);
    if (found) return found;
    const ans = await modal('Author not found',
      h('p', {}, `The author file '${d.authorFile}' for '${d.authorName}' is not stored in this browser yet.`),
      [{ label: 'Cancel', value: 'cancel' }, { label: 'Choose or create another author', value: 'choose' },
        { label: 'Import the author file…', value: 'import', cls: 'primary' }], { cancelValue: 'cancel' });
    if (ans === 'cancel') return null;
    if (ans === 'import') {
      const got = await importAuthorFiles();
      if (!got) return null;
      return findAuthor(d.authorFile, d.authorName) || got;
    }
    return chooseAuthor();
  }
  if (d.writer) {  // older script with embedded details: adopt or create an identity
    const found = findAuthor('', fullName(d.writer));
    if (found) return found;
    const key = newAuthorKey(d.writer);
    return storeAuthor(key, d.writer) ? [key, d.writer] : null;
  }
  return chooseAuthor();
}

async function openFile() {
  if (!(await confirmDiscard())) return;
  let file, handle = null;
  if (canPick()) {
    try {
      [handle] = await window.showOpenFilePicker({ types: PICKER_TYPES, excludeAcceptAllOption: false });
      file = await handle.getFile();
    } catch (ex) { if (ex.name !== 'AbortError') info('Open failed', ex.message); return; }
  } else {
    [file] = await pickFiles('.comicxml,.xml,.txt,application/xml,text/xml,text/plain');
    if (!file) return;
  }
  let d;
  try { d = docFromXml(await file.text()); }
  catch (ex) { info('Open failed', `Could not read ${file.name}:\n${ex.message}`); return; }
  const author = await resolveAuthor(d);
  if (!author) return;
  clearDraft();
  // a different author file than the script named (or an upgraded old file) needs re-saving
  loadDoc(d, author, file.name, handle, author[0] !== d.authorFile);
  setStatus(`Opened ${file.name}`);
}

function scriptXml() {
  if (!S.authorKey || !loadAuthors()[S.authorKey]) {  // identity went missing: store it again
    S.authorKey = S.authorKey || newAuthorKey(S.writer);
    storeAuthor(S.authorKey, S.writer);
  }
  return docToXml({ title: S.title, issue: S.issue, authorFile: S.authorKey, writer: S.writer, cast: S.cast, pages: S.pages });
}
const defaultName = ext => (S.title.trim() || 'comic_script').replace(/[\\/:*?"<>|]+/g, '_') + ext;

function markSaved(name) {
  S.fileName = name;
  S.dirty = false;
  clearDraft();
  updateTitle();
  setStatus(`Saved ${name}`);
}

async function writeHandle(handle) {
  const w = await handle.createWritable();
  await w.write(new Blob([scriptXml()], { type: 'application/xml' }));
  await w.close();
}

async function save() {
  if (!needDoc()) return false;
  commitEdit();
  if (S.fileHandle) {
    try { await writeHandle(S.fileHandle); markSaved(S.fileHandle.name); return true; }
    catch (ex) { if (ex.name === 'AbortError') return false; await info('Save failed', `Could not save:\n${ex.message}`); return false; }
  }
  return saveAs();
}

async function saveAs() {
  if (!needDoc()) return false;
  commitEdit();
  if (canPick()) {
    try {
      const handle = await window.showSaveFilePicker({ suggestedName: S.fileName || defaultName('.comicxml'), types: PICKER_TYPES });
      await writeHandle(handle);
      S.fileHandle = handle;
      markSaved(handle.name);
      return true;
    } catch (ex) {
      if (ex.name === 'AbortError') return false;
      await info('Save failed', `Could not save:\n${ex.message}`);
      return false;
    }
  }
  // browsers without file access (Firefox, Safari, phones): download a copy
  let name = prompt('Save as (the file goes to your Downloads):', S.fileName || defaultName('.comicxml'));
  if (!name) return false;
  name = name.trim();
  if (!/\.(comicxml|xml)$/i.test(name)) name += '.comicxml';
  download(name, scriptXml(), 'application/xml');
  markSaved(name);
  return true;
}

/* ---------- share / download a copy (phone → PC hand-off) ---------- */
/** A File the browser is willing to share, or null. Android Chrome only shares some file
 *  types, so if .comicxml is refused the same text is offered as "<name>.txt". */
function shareableFile(name, xml) {
  if (typeof navigator.canShare !== 'function' || typeof navigator.share !== 'function') return null;
  const tries = [
    new File([xml], name, { type: 'application/xml' }),
    new File([xml], name, { type: 'text/xml' }),
    new File([xml], name + '.txt', { type: 'text/plain' }),
  ];
  for (const f of tries) {
    try { if (navigator.canShare({ files: [f] })) return f; } catch { /* try the next form */ }
  }
  return null;
}

async function sendScript() {
  if (!needDoc()) return;
  commitEdit();
  let name = S.fileName && /\.(comicxml|xml)$/i.test(S.fileName) ? S.fileName : defaultName('.comicxml');
  name = name.replace(/\.xml$/i, '.comicxml');
  const xml = scriptXml();
  const file = shareableFile(name, xml);
  const renamed = file && file.name !== name;
  const body = h('div', {},
    h('p', {}, h('strong', {}, name)),
    h('p', {}, file
      ? 'Share sends it to Google Drive, email, a chat app or another device. Download saves it to this device’s Downloads folder.'
      : 'This browser can’t share files directly, so Download saves it to your Downloads folder. From there you can move it to Drive, email it, and so on.'),
    renamed ? h('p', { class: 'small' }, `This device only shares text files, so it will be shared as “${file.name}”. On your PC, rename it to “${name}” (remove .txt) if Blender’s file browser doesn’t list it. The contents are unchanged.`) : null,
    h('p', { class: 'small' }, 'On your PC, open it in Comic Script Writer or load it into Blender. Your author file isn’t included — the PC already has it, or use Author details › Export.'));
  const buttons = [{ label: 'Cancel', value: null }, { label: 'Download', value: 'download', cls: file ? '' : 'primary' }];
  if (file) {
    buttons.push({
      label: 'Share…', cls: 'primary', action: async () => {
        try {
          await navigator.share({ files: [file], title: S.title.trim() || 'Comic script' });
          return 'shared';
        } catch (ex) {
          if (ex.name === 'AbortError') return false;  // share sheet closed: keep the dialog open
          await info('Sharing failed', `${ex.message}\n\nUse Download instead.`);
          return false;
        }
      },
    });
  }
  const what = await modal('Share or download the script', body, buttons);
  if (what === 'download') {
    download(name, xml, 'application/xml');
    markSaved(name);
  } else if (what === 'shared') {
    markSaved(name);
    setStatus(`Shared ${file.name}`);
  }
}

function makePdf() {
  if (!needDoc()) return null;
  commitEdit();
  if (!window.jspdf) { info('PDF export unavailable', 'The PDF library did not load. Check your connection and reload the page.'); return null; }
  try { return buildPdf(S.title, S.issue, S.writer, S.pages); }
  catch (ex) { info('Export failed', ex.message); return null; }
}
function exportPdf() {
  const doc = makePdf();
  if (!doc) return;
  const name = defaultName('.pdf');
  doc.save(name);
  setStatus(`Exported ${name}`);
}
function previewPdf() {
  const win = window.open('', '_blank');  // opened first so pop-up blockers allow it
  const doc = makePdf();
  if (!doc) { if (win) win.close(); return; }
  const url = doc.output('bloburl');
  if (win) win.location.href = url; else window.location.href = url;
}

function showHelp() {
  const body = h('div', { class: 'help' },
    h('p', {}, 'Write comic scripts page by page. Everything runs in your browser — nothing is uploaded.'),
    h('ul', {},
      h('li', {}, 'Vertical divisions split the page into strips; ▲ ▼ pick a strip (orange) and “vertical slice divisions” sets how many panels it has.'),
      h('li', {}, 'Each panel has a scene description and numbered captions, thoughts and sound / action / text rows. Ctrl+Enter in a caption adds another.'),
      h('li', {}, 'Sound Text is lettering placed straight in the panel with no bubble, in its own font: type a font name, pick one from the list, or use … to choose a font file (.ttf / .otf). It moves between panels like any other row.'),
      h('li', {}, 'Move: “<” and “>” move a section to the previous / next panel at once. “•” marks it red; pick the green destination with the arrow keys or “Move here”, then confirm.'),
      h('li', {}, 'Ctrl+Z undoes the last 10 actions. Ctrl+S saves, Ctrl+O opens, Ctrl+E exports the PDF.'),
      h('li', {}, 'Files are the same .comicxml format as the desktop program and the Blender add-on. In Chrome and Edge, Save writes straight back to the file; other browsers download a copy.'),
      h('li', {}, 'Share / Download sends the .comicxml to Google Drive, email, a chat app and so on, or saves it to Downloads — handy for writing on your phone and finishing on your PC. If the phone only allows text files, it is shared as “….comicxml.txt”: remove the .txt on your PC if a program filters by file type.'),
      h('li', {}, 'Unsaved work is kept in this browser and offered back next time you visit. Author identities stay in this browser — export them to use on another device.')),
    h('p', { class: 'small' }, `${APP_NAME} ${APP_VERSION}. PDF export uses jsPDF (MIT licence).`));
  modal('Help', body, [{ label: 'Close', value: null, cls: 'primary' }]);
}

/* ==========================================================================
 * Wiring
 * ======================================================================== */
function wire() {
  const on = (id, fn) => $(id).addEventListener('click', fn);
  on('btn-new', newDocument); on('btn-open', openFile); on('btn-save', save); on('btn-saveas', saveAs); on('btn-send', sendScript);
  on('btn-addpage', addPage); on('btn-pdf', exportPdf); on('btn-preview', previewPdf);
  on('btn-undo', undo); on('btn-cast', manageCast); on('btn-author', editWriter); on('btn-help', showHelp);
  on('btn-prev', () => go(-1)); on('btn-next', () => go(1));
  on('row-up', () => selectRow(-1)); on('row-down', () => selectRow(1)); on('slice-btn', showSelectedRow);
  on('banner-confirm', confirmMove); on('banner-cancel', cancelMove);
  for (const id of ['rows', 'cols']) {
    $(id).addEventListener('change', onLayout);
    $(id).addEventListener('keydown', e => { if (e.key === 'Enter') onLayout(); });
  }
  // typing sessions are grouped into single undo steps
  $('sheet').addEventListener('focusin', e => { if (e.target.matches('textarea, input')) beginEdit(); });
  $('sheet').addEventListener('focusout', e => { if (e.target.matches('textarea, input')) commitEdit(); });

  document.addEventListener('keydown', e => {
    if (document.querySelector('dialog[open]')) return;
    const mod = e.ctrlKey || e.metaKey, key = e.key.length === 1 ? e.key.toLowerCase() : e.key;
    if (mod && !e.altKey && !e.shiftKey && key === 'z') { e.preventDefault(); undo(); return; }
    if (mod && key === 's') { e.preventDefault(); if (e.shiftKey) saveAs(); else save(); return; }
    if (mod && key === 'o') { e.preventDefault(); openFile(); return; }
    if (mod && key === 'e') { e.preventDefault(); exportPdf(); return; }
    if (S.move) {  // while a move is pending the keys steer the green border
      const d = { ArrowLeft: 'left', ArrowRight: 'right', ArrowUp: 'up', ArrowDown: 'down' }[e.key];
      if (d) { e.preventDefault(); onArrow(d); return; }
      if (e.key === 'Enter') { e.preventDefault(); confirmMove(); return; }
      if (e.key === 'Escape') { e.preventDefault(); cancelMove(); }
    }
  }, true);

  window.addEventListener('beforeunload', e => {
    if (S.hasDoc && S.dirty) { saveDraft(); e.preventDefault(); e.returnValue = ''; }
  });
  const setBarHeight = () => document.documentElement.style.setProperty('--topbar-h',
    (getComputedStyle($('topbar')).position === 'sticky' ? $('topbar').offsetHeight : 0) + 'px');
  window.addEventListener('resize', setBarHeight);
  setBarHeight();
}

async function start() {
  wire();
  render();
  let draft = null;
  try { draft = JSON.parse(localStorage.getItem(LS_DRAFT) || 'null'); } catch { draft = null; }
  if (draft && Array.isArray(draft.pages) && draft.pages.length) {
    const when = new Date(draft.savedAt).toLocaleString();
    const ans = await modal('Unsaved script found',
      h('p', {}, `You have unsaved work from ${when}${draft.title ? ` (“${draft.title}”)` : ''}. Restore it?`),
      [{ label: 'Discard it', value: 'discard', cls: 'danger' }, { label: 'Restore', value: 'restore', cls: 'primary' }],
      { cancelValue: 'later' });
    if (ans === 'restore') {
      draft.pages.forEach(ensurePage);
      const author = findAuthor(draft.authorKey, fullName(draft.writer)) || [draft.authorKey || newAuthorKey(draft.writer), draft.writer];
      loadDoc(draft, author, draft.fileName, null, true);
      setStatus('Restored unsaved work — save it to keep it');
      return;
    }
    if (ans === 'discard') clearDraft();
    else return;  // dismissed: leave the draft for next time
  }
  newDocument();
}

if (typeof document !== 'undefined' && !window.__CSW_NO_START__) {
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', start) : start();
}
