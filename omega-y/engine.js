/* ω-Y, weak magma. Sparse ordinal rows, no extraction.
 * Written from the mountain/weak-magma rules; external programs are test oracles,
 * not bundled dependencies. See README.md for pinned sources and conventions.
 */
'use strict';
const YOmega = (() => {
    const LIMITS = Object.freeze({columns: 1500, nodes: 100000, operations: 3000000, digits: 1000});
    class Budget {
        constructor() { this.operations = 0; this.nodes = 0; }
        work(n = 1) {
            this.operations += n;
            if (this.operations > LIMITS.operations) throw new Error('计算量超过当前上限，请缩短序列或减少复制次数。');
        }
        node() {
            this.work();
            if (++this.nodes > LIMITS.nodes) throw new Error('山脉节点超过当前上限，请缩短序列或减少复制次数。');
        }
    }
    // Cantor coefficients in ascending exponent order; [] denotes zero.
    function normalize(a) { const b = a.slice(); while (b.length && !b[b.length - 1]) b.pop(); return b; }
    function compare(a, b) {
        for (let d = Math.max(a.length, b.length) - 1; d >= 0; --d) {
            if ((a[d] || 0) !== (b[d] || 0)) return (a[d] || 0) < (b[d] || 0) ? -1 : 1;
        }
        return 0;
    }
    function differenceDegree(a, b) {
        for (let d = Math.max(a.length, b.length) - 1; d >= 0; --d) {
            if ((a[d] || 0) !== (b[d] || 0)) return d;
        }
        return -1;
    }
    function bump(a, d) {
        const b = Array.from({length: Math.max(a.length, d + 1)}, (_, i) => i < d ? 0 : a[i] || 0);
        ++b[d];
        return b;
    }
    function add(a, b) {
        const d = normalize(b).length - 1;
        if (d < 0) return normalize(a);
        const out = a.slice();
        while (out.length <= d) out.push(0);
        out[d] += b[d];
        for (let i = 0; i < d; ++i) out[i] = b[i] || 0;
        return normalize(out);
    }
    function gap(a, b) {
        if (compare(a, b) > 0) throw new Error('序数行差的方向不正确。');
        const d = differenceDegree(a, b);
        if (d < 0) return [];
        const out = b.slice(0, d + 1);
        out[d] -= a[d] || 0;
        return normalize(out);
    }
    const superscript = n => String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(d)]);
    function format(a) {
        const terms = [];
        for (let d = a.length - 1; d >= 0; --d) {
            const coefficient = a[d] || 0;
            if (!coefficient) continue;
            if (!d) terms.push(String(coefficient));
            else terms.push('ω' + (d > 1 ? superscript(d) : '') + (coefficient > 1 ? '·' + coefficient : ''));
        }
        return terms.join('+') || '0';
    }
    const ordinal = Object.freeze({compare, format, key: a => normalize(a).join(','), degree: a => normalize(a).length - 1, add, gap});
    function parseSequence(text) {
        text = text.trim();
        if (!text || text === '∅') return [];
        const tokens = text.split(/[,，\s]+/);
        if (tokens.length > LIMITS.columns) throw new Error(`序列最多支持 ${LIMITS.columns} 项。`);
        const values = tokens.map(token => {
            if (!/^\d+$/.test(token) || token.length > LIMITS.digits) throw new Error('请输入正整数；单项最多 1000 位。');
            const value = BigInt(token);
            if (value < 1n) throw new Error('每一项必须是正整数。');
            return value;
        });
        if (values[0] !== 1n) throw new Error('合法的 ω-Y 序列必须以 1 开头。');
        return values;
    }
    function validate(seq) {
        if (seq.length > LIMITS.columns) throw new Error(`序列最多支持 ${LIMITS.columns} 项。`);
        const values = seq.map(value => {
            if (typeof value === 'number' && !Number.isSafeInteger(value)) throw new Error('数值已超出安全整数范围，请使用十进制文本或 BigInt。');
            const v = BigInt(value);
            if (v < 1n || v.toString().length > LIMITS.digits) throw new Error('每一项必须是至多 1000 位的正整数。');
            return v;
        });
        if (values.length && values[0] !== 1n) throw new Error('合法的 ω-Y 序列必须以 1 开头。');
        return values;
    }
    function makeNode(column, row, value, budget, kind = '') {
        budget.node();
        return {column, row, value, left: null, below: null, above: null, children: [], kind};
    }
    function connectLeft(node, parent) { node.left = parent; parent.children.push(node); }
    function connectRight(upper, lower) { upper.below = lower; lower.above = upper; }
    // Internally bottom=1 and a phantom row=0 gives the bottom row its ordinary
    // nearest-smaller search. The public diagram subtracts this initial 1 on
    // the left: finite rows shift down by 1; limit ordinal rows do not change.
    function publicRow(a) { return a.length <= 1 ? normalize([(a[0] || 0) - 1]) : a.slice(); }
    function makeMountain(values, budget) {
        const columns = [];
        for (let c = 0; c < values.length; ++c) {
            const phantom = makeNode(c, [], null, budget);
            const bottom = makeNode(c, [1], values[c], budget);
            connectRight(bottom, phantom);
            if (c) connectLeft(bottom, columns[c - 1].at(-1));
            const column = [bottom, phantom];
            columns.push(column);
            while (column[0].value > 1n) {
                const child = column[0];
                let candidate = child;
                do {
                    budget.work();
                    const ceiling = candidate.row;
                    candidate = candidate.left;
                    if (!candidate) throw new Error('没有找到合法的待定父项；无法继续构造山脉。');
                    while (candidate.above && compare(candidate.above.row, ceiling) <= 0) {
                        budget.work(); candidate = candidate.above;
                    }
                } while (candidate.value === null || candidate.value >= child.value);
                const row = bump(child.row, differenceDegree(candidate.row, child.row) + 1);
                const next = makeNode(c, row, child.value - candidate.value, budget);
                connectLeft(next, candidate);
                connectRight(next, child);
                column.unshift(next);
            }
        }
        return columns;
    }
    function findBelow(column, ceiling, budget) {
        for (const node of column) { budget.work(); if (compare(node.row, ceiling) < 0) return node; }
        throw new Error('复制边没有低于目标行的左端点。');
    }
    function nearestReference(references, row, budget) {
        let chosen = null;
        for (const node of references) { budget.work(); if (compare(node.row, row) >= 0) chosen = node; }
        if (!chosen) throw new Error('作用区域没有对应的参考高度。');
        return chosen;
    }
    function collectWeak(root, budget) {
        const seen = new Set(), queue = [root], found = [];
        for (let i = 0; i < queue.length; ++i) {
            const node = queue[i];
            for (const upper of node.children) {
                budget.work();
                const next = upper.below;
                if (!next || seen.has(next) || compare(next.row, node.row)) continue;
                seen.add(next); found.push(next); queue.push(next);
            }
        }
        return found;
    }
    function appendEdge(columns, source, shift, rootColumn, row, budget, kind) {
        const node = makeNode(source.column + shift, row.slice(), null, budget, kind);
        if (source.row.length) {
            const fixed = source.left.column < rootColumn;
            const parent = fixed ? source.left : findBelow(columns[source.left.column + shift], row, budget);
            connectLeft(node, parent);
            if (fixed) node.kind = 'fixed';
        }
        columns[node.column].push(node);
        return node;
    }
    function fillReference(columns, source, parent, budget) {
        if (!parent.above) throw new Error('极限行填充缺少右腿上端点。');
        const column = parent.column + source.column - source.left.column;
        const largest = differenceDegree(parent.row, parent.above.row);
        // Crossing ω^d inserts the intervening d,d-1,...,0 successor scales.
        // Each edge has the same left endpoint; its right endpoint is linked
        // only after the whole new column is sorted by ordinal row.
        for (let d = largest; d >= 0; --d) {
            const node = makeNode(column, bump(parent.row, d), null, budget, 'reference');
            connectLeft(node, parent);
            columns[column].push(node);
        }
    }
    function finishColumn(column, budget) {
        column.sort((a, b) => compare(b.row, a.row));
        if (!column.length || column.at(-1).row.length) throw new Error('复制列缺少底部连接。');
        for (let i = 0; i + 1 < column.length; ++i) {
            budget.work();
            if (!compare(column[i].row, column[i + 1].row)) throw new Error('复制在同一列同一行产生了重叠节点。');
            connectRight(column[i], column[i + 1]);
        }
        column[0].value = 1n;
        for (let i = 1; i + 1 < column.length; ++i) {
            const upper = column[i - 1];
            if (upper.left?.value === null || !upper.left) throw new Error('重建数值时父项尚未确定。');
            const value = upper.value + upper.left.value;
            if (value.toString().length > LIMITS.digits) throw new Error('展开结果的单项超过 1000 位，请减少复制次数。');
            column[i].value = value;
        }
    }
    function diagram(columns) {
        const rows = new Map();
        const point = node => ({column: node.column, row: publicRow(node.row)});
        const result = columns.map(column => column.slice(0, -1).reverse().map(node => {
            const row = publicRow(node.row); rows.set(ordinal.key(row), row);
            const isBottom = node.below?.value === null;
            return {value: node.value, row, left: isBottom ? null : point(node.left),
                right: isBottom ? null : point(node.below), kind: node.kind};
        }));
        return {columns: result, rows: [...rows.values()].sort(compare)};
    }
    function valuesOf(columns) { return columns.map(column => column.at(-2).value); }
    function build(sequence) { return diagram(makeMountain(validate(sequence), new Budget())); }
    function expand(sequence, copies) {
        const original = validate(sequence);
        if (!Number.isSafeInteger(copies) || copies < 0) throw new Error('复制次数 N 必须是非负整数。');
        const budget = new Budget(), initial = makeMountain(original, budget), before = diagram(initial);
        const x = original.length - 1;
        if (x < 0 || original[x] === 1n) {
            const result = original.slice(0, -1);
            return {original, result, before, after: diagram(initial.slice(0, -1)), root: null, badPartLength: 0, copies, regions: []};
        }
        const rootNode = initial[x][0].left, root = {column: rootNode.column, row: publicRow(rootNode.row)};
        const width = x - root.column, length = x + copies * width;
        if (!Number.isSafeInteger(length) || length + 1 > LIMITS.columns) throw new Error(`展开结果超过 ${LIMITS.columns - 1} 项，请减少复制次数。`);
        const boundaries = [initial[x][0].row];
        for (let node = rootNode; node.value !== null; node = node.below) boundaries.push(node.row);
        const regions = boundaries.slice(1).map((low, i) => ({low: publicRow(low), high: publicRow(boundaries[i]), column: root.column}));
        if (!copies) return {original, result: original.slice(0, -1), before, after: diagram(initial.slice(0, -1)), root, badPartLength: width, copies, regions};
        const reduced = original.slice(); --reduced[x];
        const mountain = makeMountain(reduced, budget);
        const restoredRoot = mountain[root.column].find(node => !compare(node.row, rootNode.row));
        if (!restoredRoot) throw new Error('末列减一后根元素的位置发生了不允许的变化。');
        const markers = Array.from({length: width + 1}, () => []);
        for (let node = restoredRoot; node; node = node.below) {
            for (const entry of collectWeak(node, budget)) markers[entry.column - root.column].push(entry);
        }
        const markerSets = markers.map(entries => new Set(entries));
        for (let block = 1; block <= copies; ++block) {
            const references = boundaries.map(row => findBelow(mountain.at(-1), row, budget));
            for (let offset = 1; offset <= width; ++offset) {
                const columnIndex = root.column + block * width + offset;
                mountain[columnIndex] = [];
                for (const marker of markers[offset]) {
                    budget.work();
                    appendEdge(mountain, marker, block * width, root.column, marker.row, budget, 'translation');
                    let target = nearestReference(references, marker.row, budget).row;
                    const gapTop = target;
                    let cursor = marker;
                    while (!(cursor.value !== null && cursor.value <= 1n) && !markerSets[offset].has(cursor.above)) {
                        budget.work();
                        if (!cursor.above) throw new Error('轮廓复制源缺少上方节点。');
                        target = bump(target, differenceDegree(cursor.row, cursor.above.row));
                        cursor = cursor.above;
                        appendEdge(mountain, cursor, block * width, root.column, target, budget, 'contour');
                    }
                    if (!marker.above?.left) throw new Error('填充边缺少对应的 weak magma 复制源。');
                    const parentColumn = mountain[marker.above.left.column + block * width];
                    const fillParents = parentColumn.filter(node => {
                        budget.work();
                        return compare(node.row, marker.row) >= 0 && compare(node.row, gapTop) < 0;
                    });
                    for (const parent of fillParents) fillReference(mountain, marker.above, parent, budget);
                }
                finishColumn(mountain[columnIndex], budget);
            }
        }
        // The display convention matches the previous 1-Y tool: remove the
        // original last column and append N bad blocks. A temporary final
        // boundary column is needed to construct the copied edges, then cut.
        const selected = mountain.slice(0, -1), result = valuesOf(selected);
        return {original, result, before, after: diagram(selected), root, badPartLength: width, copies, regions};
    }
    function seqCompare(a, b) {
        for (let i = 0; i < Math.min(a.length, b.length); ++i) if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
        return Math.sign(a.length - b.length);
    }
    function checkStandard(sequence) {
        const seq = validate(sequence), steps = [];
        const deadline = Date.now() + 1800;
        if (!seq.length || seq.length === 1) return {status: 'standard', steps: ['由标准种子 (1,2) 删除末项，再按需删除 1，即可得到该序列。']};
        if (seq.length === 2 && seq[1] >= 2n) return {status: 'standard', steps: ['输入本身就是标准种子。']};
        // Bounded witness search only. No failure is labelled nonstandard:
        // that would require additional reachability/comparison theorems.
        try {
            const start = seq[1] + 1n < 4n ? 4n : seq[1] + 1n;
            if (start > 24n || seq.length > 80) return {status: 'unknown', steps, reason: '超出当前生成路径搜索范围。'};
            let current = [1n, start];
            steps.push(`从标准种子 (${current.join(',')}) 出发。`);
            for (let step = 0; step < 60; ++step) {
                if (Date.now() > deadline) return {status: 'unknown', steps, reason: '达到当前生成路径搜索时间上限。'};
                if (!seqCompare(current, seq)) return {status: 'standard', steps};
                let next = null, used = 0;
                for (let n = 0; n <= Math.min(seq.length + 1, 24); ++n) {
                    if (Date.now() > deadline) return {status: 'unknown', steps, reason: '达到当前生成路径搜索时间上限。'};
                    const out = expand(current, n).result;
                    if (seqCompare(out, seq) >= 0 && seqCompare(out, current) < 0) { next = out; used = n; break; }
                }
                if (!next) break;
                steps.push(`(${current.join(',')}) [N=${used}] → (${next.join(',')})`);
                current = next;
            }
            return {status: 'unknown', steps, reason: '尚未找到完整生成路径；这不表示它不是标准式。'};
        } catch (error) { return {status: 'unknown', steps, reason: error.message}; }
    }
    return {parseSequence, build, expand, checkStandard, ordinal, LIMITS};
})();
if (typeof module !== 'undefined' && module.exports) module.exports = YOmega;
