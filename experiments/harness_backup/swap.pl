#!/usr/bin/env perl
# grind -> egrind corpus/mathlib swap transform (reconstructed 2026-08-16).
#  - drop a bare `module` line
#  - strip module-system `public ` from imports / sections / decls
#  - insert `import Egrind` + `open Egrind` after the last import
#  - swap tactic-position `grind` -> `egrind`, attribute-aware:
#      NOT @[grind ...], NOT `[grind` attribute lists, NOT grind_pattern / reset_grind_attrs /
#      grind_norm / any `grind_*` or `*_grind` identifier, NOT capitalised `Grind` namespace.
use strict; use warnings;
my @lines = <STDIN>;
# An import statement may carry module-system modifiers (`public`/`meta`/`private`/`protected`)
# and the `import all` form. The Egrind header must land after the LAST such line.
my $imp_re = qr/^\s*((public|meta|private|protected)\s+)*import\b/;
my $last_import = -1;
for my $i (0..$#lines) {
  $last_import = $i if $lines[$i] =~ $imp_re;
}
my @out;
for my $i (0..$#lines) {
  my $l = $lines[$i];
  if ($l =~ /^module\s*$/) {
    # still may need the header if there are no imports at all
    if ($last_import == -1 && !grep { $_ eq "import Egrind\n" } @out) {
      push @out, "import Egrind\n", "open Egrind\n";
    }
    next;
  }
  $l =~ s/^((public|meta|private|protected)\s+)*import /import /;
  $l =~ s/^\@\[expose\] public section/section/;
  $l =~ s/^public section/section/;
  $l =~ s/^public //;
  push @out, $l;
  if ($i == $last_import) {
    push @out, "import Egrind\n", "open Egrind\n";
  }
}
my $txt = join('', @out);
# If nothing triggered the header (no module, no import), prepend it.
unless ($txt =~ /^import Egrind$/m) {
  $txt = "import Egrind\nopen Egrind\n" . $txt;
}
# Tactic-position grind -> egrind. Attribute occurrences of `grind` must stay: mask `@[ ... ]` and
# `attribute [ ... ]` regions (which may list `grind`, `grind ext`, `grind =`, `-grind`, after a
# comma), swap in the remainder, then restore. The lookbehind/ahead additionally protect
# `grind_pattern`/`reset_grind_attrs%` (`_`), `grind.debug`/`trace.grind.*` (`.`), and `Grind.`.
my @lout;
for my $l (split /\n/, $txt, -1) {
  my @saved;
  $l =~ s/(\@\[[^\]]*\])/push @saved, $1; "\x00" . $#saved . "\x00"/ge;
  $l =~ s/(\battribute\s*\[[^\]]*\])/push @saved, $1; "\x00" . $#saved . "\x00"/ge;
  $l =~ s/(?<![\w\@\[.\-])grind(?![\w.])/egrind/g;
  $l =~ s/\x00(\d+)\x00/$saved[$1]/ge;
  push @lout, $l;
}
print join("\n", @lout);
