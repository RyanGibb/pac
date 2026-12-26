#!/usr/bin/env python3
"""Pages per NUMA node of each path's page cache, from numa_maps.
Run under PIN: a page the touch reads in lands on PIN's node, so a page
off it was left there by something else.

usage: numa.py <node> <path>...    exits 1 when a page sits off <node>
"""
import mmap
import os
import re
import stat
import sys
from collections import Counter

CAP = 4000
# files mapped at once: each mapping holds a descriptor
BATCH = 256


def files(p):
    if not os.path.isdir(p):
        return [p], 1
    fs = []
    for d, _, ns in os.walk(p):
        for n in ns:
            f = os.path.join(d, n)
            try:
                st = os.lstat(f)
            except OSError:
                continue
            if stat.S_ISREG(st.st_mode) and st.st_size:
                fs.append((st.st_size, f))
    fs.sort(reverse=True)
    return [f for _, f in fs[:CAP]], len(fs)


def unescape(s):
    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), s)


def pages(fs):
    maps = {}
    for f in fs:
        try:
            with open(f, "rb") as h:
                m = mmap.mmap(h.fileno(), 0, access=mmap.ACCESS_READ)
        except (OSError, ValueError):
            continue
        for i in range(0, len(m), mmap.PAGESIZE):
            m[i]
        maps[os.path.realpath(f)] = m
    got = {}
    with open("/proc/self/numa_maps") as h:
        for l in h:
            t = l.split()
            f = next((unescape(x[5:]) for x in t if x.startswith("file=")), None)
            if f in maps:
                got[f] = Counter({int(x[1:].split("=")[0]): int(x.split("=")[1])
                                  for x in t if re.fullmatch(r"N\d+=\d+", x)})
    for m in maps.values():
        m.close()
    return got


def main():
    node, off = int(sys.argv[1]), False
    for p in sys.argv[2:]:
        if not os.path.exists(p):
            print(f"{p}: absent")
            continue
        fs, n = files(p)
        c = Counter()
        for i in range(0, len(fs), BATCH):
            for v in pages(fs[i:i + BATCH]).values():
                c += v
        off = off or any(k != node and v for k, v in c.items())
        cap = f" ({len(fs)} of {n} files, the largest)" if len(fs) < n else ""
        print(f"{p}: " + (" ".join(f"N{k}={c[k]}" for k in sorted(c)) or "no pages") + cap)
    sys.exit(1 if off else 0)


if __name__ == "__main__":
    main()
