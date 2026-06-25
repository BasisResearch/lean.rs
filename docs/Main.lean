/-
Entry point that renders the Verso manual (`Tutorial.lean`) to HTML.

  cd docs && lake exe docs --output _out

writes a multi-page site under `_out/html-multi/`. The GitHub Pages workflow
(`.github/workflows/docs.yml`) runs exactly this and uploads the result.
-/
import VersoManual
import Tutorial

open Verso.Genre Manual

def config : Config where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2

def main := manualMain (%doc Tutorial) (config := { config with })
