#!/usr/bin/env python3
"""Turn the output of `lake build CapsetPaper.AllChecks` into a table of axioms.

Usage (from the project root):
    lake build CapsetPaper.AllChecks 2>&1 | python3 tools/axioms/axiom_table.py [--md OUT.md]
or  python3 tools/axioms/axiom_table.py LOGFILE [--md OUT.md]

Reads the `#print axioms` messages that Lean emits for `CapsetPaper/AllChecks.lean` (also when
Lake replays them from a cached build), matches them to the source lines of that file (each line
carries a trailing comment `-- <statement> [if <premise>]`), prints a table, and exits with status
1 if
  * some line reports an axiom other than `propext`, `Classical.choice`, `Quot.sound`
    (for example `sorryAx` or a declared `axiom`), or
  * some `#print axioms` line of AllChecks.lean produced no message (build failure, typo), or
  * the build reported an error.
Statements recorded as `-- MISSING` in AllChecks.lean are listed at the end (informational).
"""
import re
import sys

import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + '/'
SRC = 'CapsetPaper/AllChecks.lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def main(argv):
    md_out = None
    args = list(argv)
    if '--md' in args:
        i = args.index('--md')
        md_out = args[i + 1]
        del args[i:i + 2]
    log = open(args[0]).read() if args else sys.stdin.read()

    # join wrapped messages: a message starts with `info:`, `warning:`, `error:` or a path
    msgs = []
    for line in log.split('\n'):
        if re.match(r'^(info|warning|error|✖|⚠|✔|Build|trace)', line) or re.match(r'^\S+\.lean:\d+:\d+:', line):
            msgs.append(line.rstrip())
        elif msgs:
            msgs[-1] += ' ' + line.strip()
    errors = [m for m in msgs if m.startswith('error') or ': error' in m[:200]]

    src_lines = open(ROOT + SRC).read().split('\n')
    expected = {}
    missing_stmts = []
    for no, line in enumerate(src_lines, start=1):
        m = re.match(r'#print axioms (\S+)\s*(?:--\s*(.*))?$', line)
        if m:
            expected[no] = (m.group(1), (m.group(2) or '').strip())
        m = re.match(r'-- MISSING (\S+): (.*)$', line)
        if m:
            missing_stmts.append((m.group(1), m.group(2)))

    results = {}
    pat_dep = re.compile(re.escape(SRC) + r":(\d+):\d+: '([^']+)' depends on axioms: \[([^\]]*)\]")
    pat_none = re.compile(re.escape(SRC) + r":(\d+):\d+: '([^']+)' does not depend on any axioms")
    for msg in msgs:
        m = pat_dep.search(msg)
        if m:
            axs = [a.strip() for a in m.group(3).split(',') if a.strip()]
            results[int(m.group(1))] = (m.group(2), axs)
            continue
        m = pat_none.search(msg)
        if m:
            results[int(m.group(1))] = (m.group(2), [])

    rows, bad, absent = [], [], []
    for no in sorted(expected):
        thm, label = expected[no]
        if no not in results:
            absent.append((no, thm))
            rows.append((label, thm, '(no output)', 'MISSING OUTPUT'))
            continue
        name, axs = results[no]
        nonstd = [a for a in axs if a not in STANDARD]
        status = 'ok' if not nonstd else 'NON-STANDARD: ' + ', '.join(nonstd)
        if nonstd:
            bad.append((no, thm, nonstd))
        rows.append((label, thm, ', '.join(axs) if axs else '(none)', status))

    table = ['| statement | theorem | axioms | status |', '|---|---|---|---|']
    for label, thm, axs, status in rows:
        table.append('| %s | `%s` | %s | %s |' % (label, thm.replace('CapsetPaper.', ''), axs, status))
    text = '\n'.join(table)
    text += '\n\n%d `#print axioms` lines, %d reported, %d non-standard, %d without output.\n' % (
        len(expected), len(results), len(bad), len(absent))
    if missing_stmts:
        text += '\nStatements without an unconditional theorem (from AllChecks.lean):\n'
        for s, note in missing_stmts:
            text += '* `%s`: %s\n' % (s, note)
    if errors:
        text += '\nBuild errors:\n' + '\n'.join('    ' + e[:300] for e in errors) + '\n'
    print(text)
    if md_out:
        open(md_out, 'w').write(text)
    if bad or absent or errors:
        print('FAIL', file=sys.stderr)
        return 1
    print('PASS: all %d lines report only propext, Classical.choice, Quot.sound' % len(expected))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
