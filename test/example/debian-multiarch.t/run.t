libasound2-plugins asks for libasound2t64 (>= 1.2.5) and for
libjack-jackd2-0 (>= 1.9.10) | libjack-0.125, libasound2t64 for
libasound2-data (>= 1.2.14); libjack-jackd2-0 and libjack0 each provide
libjack-0.125 and conflict with it.  Every package is Multi-Arch: same
but libasound2-data, which is Architecture: all and Multi-Arch: foreign.
Packages.amd64 and Packages.i386 are the native and the foreign index,
which pac reads as one file, the native one first.

  $ . ../../frontends/untimed.sh
  $ cat Packages.amd64 Packages.i386 > Packages

The core both architectures' libasound2-plugins reach.  libasound2-data,
foreign, provides itself at both architectures, so <sel
libasound2-data:amd64 (>= 1.2.14)> holds its real version and its own
provide, and <sel libasound2-data:i386 (>= 1.2.14)> the provide alone.
Each JACK library conflicts with the other at both architectures, and
libasound2-plugins's conflict, matched only by libasound2-plugins, is no
edge.

  $ untimed ../../../bin/main.exe debian --check --core Packages libasound2-plugins:amd64 libasound2-plugins:i386
  core: 29 packages, 25 edges
  <alts libjack-jackd2-0:amd64 (>= 1.9.10) | libjack-0.125:amd64 (T)> alt:libjack-0.125:amd64 (T)
    -> <sel libjack-0.125:amd64 (T)> {ref:libjack-jackd2-0:amd64=1.9.22, ref:libjack0:amd64=0.126.0}
  <alts libjack-jackd2-0:amd64 (>= 1.9.10) | libjack-0.125:amd64 (T)> alt:libjack-jackd2-0:amd64 (>= 1.9.10)
    -> libjack-jackd2-0:amd64 {1.9.22}
  <alts libjack-jackd2-0:i386 (>= 1.9.10) | libjack-0.125:i386 (T)> alt:libjack-0.125:i386 (T)
    -> <sel libjack-0.125:i386 (T)> {ref:libjack-jackd2-0:i386=1.9.22, ref:libjack0:i386=0.126.0}
  <alts libjack-jackd2-0:i386 (>= 1.9.10) | libjack-0.125:i386 (T)> alt:libjack-jackd2-0:i386 (>= 1.9.10)
    -> libjack-jackd2-0:i386 {1.9.22}
  <sel libasound2-data:amd64 (>= 1.2.14)> real:1.2.14
    -> libasound2-data:amd64 {1.2.14}
  <sel libasound2-data:amd64 (>= 1.2.14)> ref:libasound2-data:amd64=1.2.14
    -> libasound2-data:amd64 {1.2.14}
  <sel libasound2-data:i386 (>= 1.2.14)> ref:libasound2-data:amd64=1.2.14
    -> libasound2-data:amd64 {1.2.14}
  <sel libjack-0.125:amd64 (T)> ref:libjack-jackd2-0:amd64=1.9.22
    -> libjack-jackd2-0:amd64 {1.9.22}
  <sel libjack-0.125:amd64 (T)> ref:libjack0:amd64=0.126.0
    -> libjack0:amd64 {0.126.0}
  <sel libjack-0.125:i386 (T)> ref:libjack-jackd2-0:i386=1.9.22
    -> libjack-jackd2-0:i386 {1.9.22}
  <sel libjack-0.125:i386 (T)> ref:libjack0:i386=0.126.0
    -> libjack0:i386 {0.126.0}
  libasound2-data:amd64 1.2.14
  libasound2-data:amd64 ⊥
  libasound2-plugins:amd64 1.2.12
    -> <alts libjack-jackd2-0:amd64 (>= 1.9.10) | libjack-0.125:amd64 (T)> {alt:libjack-0.125:amd64 (T), alt:libjack-jackd2-0:amd64 (>= 1.9.10)}
    -> libasound2t64:amd64 {1.2.14}
  libasound2-plugins:amd64 ⊥
  libasound2-plugins:i386 1.2.12
    -> <alts libjack-jackd2-0:i386 (>= 1.9.10) | libjack-0.125:i386 (T)> {alt:libjack-0.125:i386 (T), alt:libjack-jackd2-0:i386 (>= 1.9.10)}
    -> libasound2t64:i386 {1.2.14}
  libasound2-plugins:i386 ⊥
  libasound2t64:amd64 1.2.14
    -> <sel libasound2-data:amd64 (>= 1.2.14)> {real:1.2.14, ref:libasound2-data:amd64=1.2.14}
  libasound2t64:amd64 ⊥
  libasound2t64:i386 1.2.14
    -> <sel libasound2-data:i386 (>= 1.2.14)> {ref:libasound2-data:amd64=1.2.14}
  libasound2t64:i386 ⊥
  libjack-jackd2-0:amd64 1.9.22
    -> libjack0:amd64 {⊥}
    -> libjack0:i386 {⊥}
  libjack-jackd2-0:amd64 ⊥
  libjack-jackd2-0:i386 1.9.22
    -> libjack0:amd64 {⊥}
    -> libjack0:i386 {⊥}
  libjack-jackd2-0:i386 ⊥
  libjack0:amd64 0.126.0
    -> libjack-jackd2-0:amd64 {⊥}
    -> libjack-jackd2-0:i386 {⊥}
  libjack0:amd64 ⊥
  libjack0:i386 0.126.0
    -> libjack-jackd2-0:amd64 {⊥}
    -> libjack-jackd2-0:i386 {⊥}
  libjack0:i386 ⊥
  packages (7):
    libasound2-data:amd64 1.2.14
    libasound2-plugins:amd64 1.2.12
    libasound2-plugins:i386 1.2.12
    libasound2t64:amd64 1.2.14
    libasound2t64:i386 1.2.14
    libjack-jackd2-0:amd64 1.9.22
    libjack-jackd2-0:i386 1.9.22
  encoded solution: 13 core nodes (15 lookups)
  loaded: 5 names, 9 versions

The core answer and its decoding for libasound2-plugins:i386, the i386
libasound2t64 taking libasound2-data:amd64 through the i386 selector:

  $ between 'raw solution' 'encoded' ../../../bin/main.exe debian --debug --check Packages libasound2-plugins:i386
  raw solution (8):
    libjack0:i386 = ⊥
    libjack0:amd64 = ⊥
    libjack-jackd2-0:i386 = 1.9.22
    <alts> = alt:libjack-jackd2-0:i386 (>= 1.9.10)
    libasound2-data:amd64 = 1.2.14
    <sel libasound2-data:i386 (>= 1.2.14)> = ref:libasound2-data:amd64=1.2.14
    libasound2t64:i386 = 1.2.14
    libasound2-plugins:i386 = 1.2.12
  packages (4):
    libasound2-data:amd64 1.2.14
    libasound2-plugins:i386 1.2.12
    libasound2t64:i386 1.2.14
    libjack-jackd2-0:i386 1.9.22
  encoded solution: 8 core nodes (9 lookups)

and for both architectures, which take the one JACK library and the one
libasound2-data, the amd64 selector at the real version:

  $ between 'raw solution' 'encoded' ../../../bin/main.exe debian --debug --check Packages libasound2-plugins:amd64 libasound2-plugins:i386
  raw solution (13):
    libjack0:i386 = ⊥
    libjack0:amd64 = ⊥
    libjack-jackd2-0:i386 = 1.9.22
    <alts> = alt:libjack-jackd2-0:i386 (>= 1.9.10)
    libjack-jackd2-0:amd64 = 1.9.22
    <alts> = alt:libjack-jackd2-0:amd64 (>= 1.9.10)
    <sel libasound2-data:i386 (>= 1.2.14)> = ref:libasound2-data:amd64=1.2.14
    libasound2-data:amd64 = 1.2.14
    <sel libasound2-data:amd64 (>= 1.2.14)> = real:1.2.14
    libasound2t64:i386 = 1.2.14
    libasound2t64:amd64 = 1.2.14
    libasound2-plugins:i386 = 1.2.12
    libasound2-plugins:amd64 = 1.2.12
  packages (7):
    libasound2-data:amd64 1.2.14
    libasound2-plugins:amd64 1.2.12
    libasound2-plugins:i386 1.2.12
    libasound2t64:amd64 1.2.14
    libasound2t64:i386 1.2.14
    libjack-jackd2-0:amd64 1.9.22
    libjack-jackd2-0:i386 1.9.22
  encoded solution: 13 core nodes (15 lookups)
