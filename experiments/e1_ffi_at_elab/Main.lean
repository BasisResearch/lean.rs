import Probe

-- Staged FFI-at-elaboration-time probes, simplest first. Uncomment upward until one crashes.
#probe_atom
-- #probe_app
-- #probe_egg

def main : IO Unit :=
  IO.println "e1 staged probe"
