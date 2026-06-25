# docs — the Verso manual

The narrative documentation for lean.rs, written in
[Verso](https://github.com/leanprover/verso), Lean's documentation authoring
system.

This is its **own Lake project** with its own `lean-toolchain`, kept separate from
the library on purpose: Verso pulls in a large toolchain, and decoupling it means
the heavy doc build never slows down `lake exe lean_rs`.

## Build

```bash
cd docs
lake exe docs --output _out
```

The first build clones and compiles Verso and its dependencies (slow, cached
afterwards in `.lake/`). The rendered multi-page site lands in
`_out/html-multi/`; open `_out/html-multi/index.html`.

## Layout

```
lakefile.toml    requires Verso; declares the `Tutorial` lib + `docs` exe
lean-toolchain   the Verso-matching Lean version (independent of the library's)
Tutorial.lean    the manual itself — a Verso `#doc (Manual) …`
Main.lean        the entry point: renders the manual to HTML via manualMain
```

## Publishing

`.github/workflows/docs.yml` builds this manual and the Rust API reference
(`cargo doc`) on every push to `main`, places the rustdoc under `api/`, and
deploys the combined site to GitHub Pages. The manual links to the API reference
at `api/lean_rs/index.html`.
