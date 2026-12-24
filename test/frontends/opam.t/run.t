untimed (../untimed.sh) drops the timings from pac's output and keeps its
exit status:

  $ . ../untimed.sh

  $ untimed ../../../bin/main.exe opam --check . app
  packages (2):
    app 1
    c 1
  encoded solution: 4 core nodes (5 lookups)
  loaded: 2 names, 2 versions

A dependency constrained to the depender's own version takes that version,
not the newest one available:

  $ untimed ../../../bin/main.exe opam --check . tool
  packages (2):
    lib 2
    tool 2
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A parenthesised group conjoins its elements, as the top level of a brace
does, so both ends of (>= "2" < "4") bind and dep.9 is out of range:

  $ untimed ../../../bin/main.exe opam --check . grp
  packages (2):
    dep 3
    grp 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A version disjunction inside one brace offers 0install the alternatives of
the first clause of its CNF, here >= "1" and >= "5".  The first admits every
version the brace does, so dep takes the newest version in either range, not
the lower range's dep.3 for being written first:

  $ untimed ../../../bin/main.exe opam --check . bdisj
  packages (2):
    bdisj 1
    dep 9
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

Where the first alternative admits fewer, it is tried first, as 0install
tries it, so dep.3, written first, is taken over the newer dep.9:

  $ untimed ../../../bin/main.exe opam --check . beq
  packages (2):
    beq 1
    dep 3
  encoded solution: 4 core nodes (4 lookups)
  loaded: 2 names, 3 versions

A brace mixing a filter into the disjunction stays one atom, its brace a
tree that opam evaluates partially: without --with-test the filter is false
and < "5" is left, and with it the filter is true, and so is the brace, so
the atom takes any version, the newest:

  $ untimed ../../../bin/main.exe opam --check . bmix
  packages (2):
    bmix 1
    dep 3
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

  $ untimed ../../../bin/main.exe opam --check --with-test . bmix
  packages (2):
    bmix 1
    dep 9
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A conflict's brace is a tree too.  On linux ctr.1's evaluates to > "5",
so ctr.1 conflicts with dep.9 and takes dep.3:

  $ untimed ../../../bin/main.exe opam --check . ctr
  packages (2):
    ctr 1
    dep 3
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

pin-depends is read only when its owner is pinned, and nothing is pinned
here, so pind.1's entry for dep.dev constrains nothing:

  $ untimed ../../../bin/main.exe opam --check . pind
  packages (2):
    dep 9
    pind 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

Depexts constrain nothing: they are read off the finished resolution, so
what is reported is the union over the selected packages of the depext
entries whose
filter holds under the environment.  sys.1 asks for libfoo-dev and
pkg-config on a debian family and libbar-dev on alpine; helper.1 asks
unconditionally for pkg-config, which is named once:

  $ untimed ../../../bin/main.exe opam --check . sys
  packages (2):
    helper 1
    sys 1
  system packages (2):
    libfoo-dev
    pkg-config
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 2 versions

A depext's filter is read, as opam reads it, where only the package's own
name and version and the switch's and global variables are defined, so
with-test, with-doc and with-dev-setup are undefined there even for a
queried name and under the flags.  dxt.1 asks for sys-linux alone:

  $ all="--with-test --with-doc --with-dev-setup"
  $ untimed ../../../bin/main.exe opam --check $all . dxt
  packages (1):
    dxt 1
  system packages (1):
    sys-linux
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 1 versions

A depext's filter is one filter expression, which may be a disjunction.
dxor.1 asks for sys-or on macos or a debian family, and for sys-nor
on neither linux nor macos, so on Debian for sys-or alone:

  $ untimed ../../../bin/main.exe opam --check . dxor
  packages (1):
    dxor 1
  system packages (1):
    sys-or
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 1 versions

The avoid-version and deprecated flags say "select this only if nothing
else works", which is a preference and not a constraint.  A flagged
version is ranked below every unflagged version of its name, so the older
avoid.1 and depr.1 are taken over the newer flagged ones:

  $ untimed ../../../bin/main.exe opam --check . avoid
  packages (1):
    avoid 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

  $ untimed ../../../bin/main.exe opam --check . depr
  packages (1):
    depr 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

Nothing else works when a dependency pins the flagged version, and it is
selected:

  $ untimed ../../../bin/main.exe opam --check . needav
  packages (2):
    avoid 2
    needav 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

opam's builtin-0install takes a disjunction's first satisfiable alternative
(unless opam's CNF rewrite has reshaped it), so a dependency on three
installable packages selects the one written first.  The encoding
reverses the alternatives -- PubGrub decides the larger version and the
disjunct package's largest index selects the last alternative -- so that
this is what falls out:

  $ untimed ../../../bin/main.exe opam --check . pick
  packages (2):
    alt1 1
    pick 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 4 names, 4 versions

A conflict class admits at most one name.  cc-a.1, cc-b.1 and cc-b.2 all
declare the class "ccls"; the class package for it has one version per
declaring name, each declarer depends on it at its own name, and version
uniqueness does the excluding -- so two versions of cc-b never exclude each
other, exactly as opam's own rule, which removes the declarer's own name
from the member map, does not.  cc-pick prefers cc-b, being the alternative
written first, but cannot have it beside cc-a and falls back to cc-plain.
The class name is also a package name here, and ccls.1 is installed
regardless: a class and a real package of the same name are separate
dependee names, as opam's ocaml-system -- both a class and a package --
requires.

  $ untimed ../../../bin/main.exe opam --check . cc-pick
  packages (4):
    cc-a 1
    cc-pick 1
    cc-plain 1
    ccls 1
  encoded solution: 7 core nodes (10 lookups)
  loaded: 5 names, 6 versions

Asking for both names of the class outright has no resolution, and the
class package is what the explanation names:

  $ untimed ../../../bin/main.exe opam --check . cc-both
  unsatisfiable:
  Because cc-a 1 -> conflict-class:ccls cc-a and cc-b 1 ∪ 2 -> conflict-class:ccls cc-b, cc-a 1 or cc-b 1 ∪ 2 is forbidden.
  And because cc-both 1 -> cc-a 1 and cc-both 1 -> cc-b 1 ∪ 2, cc-both 1 is forbidden.
  And because (root) 0 -> cc-both 1 and root -> (root) 0, version solving failed.
  loaded: 3 names, 4 versions
  [1]

A conflict holds whichever side of it the solver decides first.  cfl-a.1
conflicts with cfl-b and cfl-c.1 depends on cfl-a; asking for cfl-c and
cfl-b.1 has PubGrub decide cfl-b before it reaches cfl-c, let alone cfl-a.
The conflict is cfl-a's own edge: every name has an absent version ⊥
besides its real ones, and a conflict on cfl-b is a dependency on cfl-b at
the versions the conflict does not name, or absent -- here ⊥ alone, the
conflict naming every version.  Nothing hangs on cfl-b's side, so the order
in which the two are decided cannot lose it:

  $ untimed ../../../bin/main.exe opam --check . cfl-c cfl-b.1
  unsatisfiable:
  Because cfl-c 1 -> cfl-a 1 and cfl-a 1 -> cfl-b ⊥, cfl-c 1 requires cfl-b ⊥.
  And because (root) 0 -> cfl-b 1, (root) 0 or cfl-c 1 is forbidden.
  And because (root) 0 -> cfl-c 1 and root -> (root) 0, version solving failed.
  loaded: 3 names, 4 versions
  [1]

A name only a conflict reaches is left absent rather than installed: ⊥ is
the greatest version, and PubGrub decides the greatest:

  $ untimed ../../../bin/main.exe opam --check . cfl-c
  packages (2):
    cfl-a 1
    cfl-c 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 4 versions

A request is a query -- a set of names, each with a set of acceptable
versions -- realised as the dependencies of a root package.  Naming
two packages asks for both, and each is solved against the same
repository:

  $ untimed ../../../bin/main.exe opam --check . app tool
  packages (4):
    app 1
    c 1
    lib 2
    tool 2
  encoded solution: 6 core nodes (7 lookups)
  loaded: 4 names, 5 versions

An atom's version constraint is the set of versions its name is accepted
at.  Unconstrained, dep takes its newest version:

  $ untimed ../../../bin/main.exe opam --check . dep
  packages (1):
    dep 9
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

An operator narrows that set, in opam's own command-line syntax:

  $ untimed ../../../bin/main.exe opam --check . 'dep<9'
  packages (1):
    dep 3
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

and NAME.VERSION is opam's shorthand for the =-constraint:

  $ untimed ../../../bin/main.exe opam --check . dep.3
  packages (1):
    dep 3
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

Constraints and several names compose, the query being one per name:

  $ untimed ../../../bin/main.exe opam --check . 'dep<9' app
  packages (3):
    app 1
    c 1
    dep 3
  encoded solution: 5 core nodes (6 lookups)
  loaded: 3 names, 4 versions

An element opam's command line cannot read is refused, with status 2, as
opam refuses it, rather than solved as the name of nothing: an operator
left without a version, an empty name, a character no name may hold, and
a path, which opam install takes for a local package to pin:

  $ ../../../bin/main.exe opam --check . 'dep>='
  error: "dep>=": "=" is not a version
  [2]
  $ ../../../bin/main.exe opam --check . ''
  error: "": not a package name or atom
  [2]
  $ ../../../bin/main.exe opam --check . 'dep!1'
  error: "dep!1": not a package name or atom
  [2]
  $ ../../../bin/main.exe opam --check . ./packages/dep
  error: "./packages/dep": a local package, which is not a query
  [2]

with-test, with-doc and with-dev-setup are query-scoped: each flag turns
its variable on for the names the query asks for and leaves every package
they pull in at false, which is what opam does (opamSwitchState.ml, the
universe's [requested_allpkgs]).  tst.1 asks for tlib under with-test,
tdoc under with-doc and dsetup under with-dev-setup, and mid.1 asks for
mlib under with-test.  Off, none of the four is in:

  $ untimed ../../../bin/main.exe opam --check . tst
  packages (2):
    mid 1
    tst 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 2 versions

--with-test brings in tlib, the queried package's own test dependency, and
not mlib, which belongs to a package the query merely reaches:

  $ untimed ../../../bin/main.exe opam --check --with-test . tst
  packages (3):
    mid 1
    tlib 1
    tst 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 3 versions

The other two flags scope the same way, each over its own variable:

  $ untimed ../../../bin/main.exe opam --check --with-doc . tst
  packages (3):
    mid 1
    tdoc 1
    tst 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 3 versions

  $ untimed ../../../bin/main.exe opam --check --with-dev-setup . tst
  packages (3):
    dsetup 1
    mid 1
    tst 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 3 versions

Naming mid too puts it in the query, so with-test holds of it as well and
mlib comes in beside tlib.  mlib's own test dependency mleaf stays out:
mlib is reached, not asked for.

  $ untimed ../../../bin/main.exe opam --check --with-test . tst mid
  packages (4):
    mid 1
    mlib 1
    tlib 1
    tst 1
  encoded solution: 5 core nodes (5 lookups)
  loaded: 4 names, 4 versions

In opam a conflict's filter sees only switch and global variables and the
package's own name and version.  So with-test is undefined there even for
a queried name, and cflt.1's conflict
on dep >= "5" under with-test is void, while its conflict on lib >= "3" on
linux holds:

  $ untimed ../../../bin/main.exe opam --check --with-test . cflt
  packages (3):
    cflt 1
    dep 9
    lib 2
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 5 versions

opam-version is the one global variable opam answers with its own version
(unless OPAMVAR_opam_version or a variable overrides it), so the valuation
carries the version of the opam whose answers are being matched, 2.6.1
unless told otherwise.  ov.1 is available
below 2.3 and ov.2 from 2.3 on:

  $ untimed ../../../bin/main.exe opam --check . ov
  packages (1):
    ov 2
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

--opam-version asks the same question as another opam would:

  $ untimed ../../../bin/main.exe opam --check --opam-version 2.2.0 . ov
  packages (1):
    ov 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

The platform variables are Debian 12 on x86_64 unless --environment binds
them, as opam admin's option of that name does.  plat.2 is available only
on macos on arm64, so by default plat.1 is the newest available:

  $ untimed ../../../bin/main.exe opam --check . plat
  packages (1):
    plat 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

  $ untimed ../../../bin/main.exe opam --check --environment os=macos,arch=arm64 . plat
  packages (1):
    plat 2
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

A variable the option leaves out keeps its default, so on macos arch is
still x86_64 and plat.2 still unavailable:

  $ untimed ../../../bin/main.exe opam --check --environment os=macos . plat
  packages (1):
    plat 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

Depext filters read the same variables, so sys.1 on the alpine family asks
for libbar-dev rather than libfoo-dev:

  $ untimed ../../../bin/main.exe opam --check --environment os-family=alpine . sys
  packages (2):
    helper 1
    sys 1
  system packages (2):
    libbar-dev
    pkg-config
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 2 versions

A variable alone in a filter is true or false where it holds the string
true or false, and undefined otherwise, as opam reads it.  So with os bound
to linux, !os is undefined and bvar.1's dependency on dep is removed:

  $ untimed ../../../bin/main.exe opam --check . bvar
  packages (1):
    bvar 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 1 versions

and with os bound to false, !os holds:

  $ untimed ../../../bin/main.exe opam --check --environment os=false . bvar
  packages (2):
    bvar 1
    dep 9
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A binding of any other variable, one without a value, and a variable bound
twice are refused:

  $ ../../../bin/main.exe opam --check --environment opam-version=2.2.0 . plat
  Usage: pac opam [--help] [OPTION]… REPO PACKAGES…
  pac: --environment: "opam-version" is not one of os, os-family,
       os-distribution, os-version, arch
  [2]
  $ ../../../bin/main.exe opam --check --environment os . plat
  Usage: pac opam [--help] [OPTION]… REPO PACKAGES…
  pac: --environment: "os" is not VAR=VALUE
  [2]
  $ ../../../bin/main.exe opam --check --environment os=macos,os=linux . plat
  Usage: pac opam [--help] [OPTION]… REPO PACKAGES…
  pac: --environment: os is bound twice
  [2]

In builtin-0install's order, the default, the query's atoms are walked
last first, as opam hands them to 0install (create_spec conses each onto
the list it builds).  ord-p.2 and ord-q.2 each need ord-r on the other side
of 2, so whichever name is decided first keeps its newest: asked for ord-p
then ord-q, opam installs ord-q.2, ord-p.1 and ord-r.1:

  $ untimed ../../../bin/main.exe opam --check . ord-p ord-q
  packages (3):
    ord-p 1
    ord-q 2
    ord-r 1
  encoded solution: 4 core nodes (5 lookups)
  loaded: 3 names, 6 versions

In PubGrub's own order the answer is as valid, but which name keeps its
newest is PubGrub's choice:

  $ untimed ../../../bin/main.exe opam --check --order=pubgrub . ord-p ord-q
  packages (3):
    ord-p 2
    ord-q 1
    ord-r 2
  encoded solution: 4 core nodes (5 lookups)
  loaded: 3 names, 6 versions

--order=random picks the next name and the version to try uniformly, from
a generator seeded by --seed: the same seed gives the same answer, and
another seed may give another, a resolution all the same:

  $ seed0() { untimed ../../../bin/main.exe opam --check --order=random --seed 0 . ord-p ord-q; }; [ "$(seed0)" = "$(seed0)" ] && seed0
  packages (3):
    ord-p 2
    ord-q 1
    ord-r 2
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 6 versions
  $ untimed ../../../bin/main.exe opam --check --order=random --seed 2 . ord-p ord-q
  packages (3):
    ord-p 1
    ord-q 2
    ord-r 1
  encoded solution: 4 core nodes (5 lookups)
  loaded: 3 names, 6 versions

Every filter reads the package's own version as version, _:version or
<name>:version: svd.2 is available from 2 on, its dependency on svl holds
at 2, and its conflict with svl >= "2" too, so opam installs svd.2 beside
svl.1:

  $ untimed ../../../bin/main.exe opam --check . svd
  packages (2):
    svd 2
    svl 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 4 versions

opam ignores a field it cannot read.  available: is one filter
expression, so two leave avm.1 available; flags: are idents, so a string
leaves flg.2 unflagged, while a tags: entry flags:avoid-version flags tg.2;
and brk.2, which does not parse, is skipped:

  $ untimed ../../../bin/main.exe opam --check . avm
  packages (1):
    avm 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 1 versions
  parser dropped 1 declarations

  $ untimed ../../../bin/main.exe opam --check . flg
  packages (1):
    flg 2
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions
  parser dropped 1 declarations

  $ untimed ../../../bin/main.exe opam --check . tg
  packages (1):
    tg 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

  $ untimed ../../../bin/main.exe opam --check . brk
  packages (1):
    brk 1
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 1 versions
  parser dropped 1 declarations

opam expands a %%, or a %{...}% closed on its line, in a string it reads
from a filter or a version constraint, and so does the frontend.  itp.1's
dependency on dep at its own version needs dep.1, which does not exist,
its dependency on lib off linux is removed, and the unclosed "50%{" opam
reads as written, and so does the frontend.  So itp.1 is refused, as opam
refuses it:

  $ untimed ../../../bin/main.exe opam --check . itp
  unsatisfiable:
  Because (root) 0 -> itp 1 and itp 1 -> dep ∅, (root) 0 is forbidden.
  And because root -> (root) 0, version solving failed.
  loaded: 3 names, 4 versions
  [1]

In a conflict, a variable opam leaves undefined in a version constraint
expands to "", so ctpl.1 conflicts with dep above 5, and takes dep.3:

  $ untimed ../../../bin/main.exe opam --check . ctpl
  packages (2):
    ctpl 1
    dep 3
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

In a filter a variable opam leaves undefined expands to "", or to the
converter's else-branch, so itf.1 takes dep and lib.  Under ? in a
dependency opam expands in its partial pass, where an undefined variable
leaves the string undefined, so ?"%{nosuch}%" is false and app removed:

  $ untimed ../../../bin/main.exe opam --check . itf
  packages (3):
    dep 9
    itf 1
    lib 3
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 5 versions

A version constraint may name a variable.  drop.1's dependency on dep
under != opam-version, a global variable, is read at its value, so dep.9
is taken, as opam takes it.  Its dependency on lib under !"x", the
negation of a literal, is undefined, "x" being no Boolean, and is removed,
as opam removes it:

  $ untimed ../../../bin/main.exe opam --check . drop
  packages (2):
    dep 9
    drop 1
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A constraint by an undefined variable is false where it stands in a
dependency, and in a conflict is dropped from the disjunction it is in, as
opam has it.  So vcon.1 needs dep.3, and conflicts with lib.3:

  $ untimed ../../../bin/main.exe opam --check . vcon
  packages (3):
    dep 3
    lib 2
    vcon 1
  encoded solution: 4 core nodes (4 lookups)
  loaded: 3 names, 5 versions

A filter compares any two operands, tests whether any filter is defined,
and may be a literal, and another package's enable is the string
"disable".  On Debian, flt.1's os-family = os-distribution holds, as does
?(os = "linux"), b:enable = "disable", and "true", so it takes dep, lib
and c.  Under ? in a dependency opam has not yet bound build, so ?build is
false, and !"true" is too, so app is removed:

  $ untimed ../../../bin/main.exe opam --check . flt
  packages (4):
    c 1
    dep 9
    flt 1
    lib 3
  encoded solution: 5 core nodes (5 lookups)
  loaded: 4 names, 6 versions

opam reads an unquoted integer in a filter as the string of its digits and
compares it as a version, so on Debian 12 os-version >= 8 holds, where a
comparison of strings byte by byte would not, and 13 <= os-version does
not; osv.2 is the newest version available:

  $ untimed ../../../bin/main.exe opam --check . osv
  packages (1):
    osv 2
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 3 versions

opam keys a package by its version's order, so eqv.1.0 and eqv.1.00,
whose versions compare equal, are one package to it: the directory it
reads last, the later in byte order, and that directory's opam file.
eqv.1.00 needs dep.3 where eqv.1.0 needs dep.9, and asking for either
version installs eqv.1.00 with dep.3:

  $ untimed ../../../bin/main.exe opam --check . eqv.1.0
  packages (2):
    dep 3
    eqv 1.00
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

  $ untimed ../../../bin/main.exe opam --check . eqv.1.00
  packages (2):
    dep 3
    eqv 1.00
  encoded solution: 3 core nodes (3 lookups)
  loaded: 2 names, 3 versions

A repository that cannot be read is a read error, not a refused query:

  $ ../../../bin/main.exe opam --check nope eqv
  error: nope: No such file or directory
  [3]
  $ ../../../bin/main.exe opam --check packages/eqv/eqv.1.0/opam eqv
  error: packages/eqv/eqv.1.0/opam: Not a directory
  [3]

and so is an opam file of the repository that cannot be read, which would
otherwise read as a version the name does not have:

  $ mkdir -p unread/packages/u/u.1 && printf 'opam-version: "2.0"\n' > unread/packages/u/u.1/opam && chmod 000 unread/packages/u/u.1/opam
  $ ../../../bin/main.exe opam --check unread u
  error: unread/packages/u/u.1/opam: Permission denied
  [3]
  $ chmod 644 unread/packages/u/u.1/opam

opam install refuses an atom no package of the repository meets, whether
or not it is available, and first matches a name that differs only in case
from one other name:

  $ ../../../bin/main.exe opam --check . nosuch
  error: No package named nosuch found.
  [2]
  $ ../../../bin/main.exe opam --check . dep nosuch.1
  error: No package named nosuch found.
  [2]
  $ ../../../bin/main.exe opam --check . dep.99
  error: Package dep has no version 99.
  [2]
  $ ../../../bin/main.exe opam --check . 'dep>=99'
  error: Package dep has no version >=99.
  [2]
  $ ../../../bin/main.exe opam --check . 'dep<3'
  error: Package dep has no version <3.
  [2]
  $ untimed ../../../bin/main.exe opam --check . Dep
  packages (1):
    dep 9
  encoded solution: 2 core nodes (2 lookups)
  loaded: 1 names, 2 versions

selfdep 2 depends on selfdep 1, another version of its own name, so it is
never installed, and selfdep 1 is:

  $ untimed timeout 60 ../../../bin/main.exe opam --check . selfdep
  packages (1):
    selfdep 1
  encoded solution: 2 core nodes (3 lookups)
  loaded: 1 names, 2 versions
