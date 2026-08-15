# lean.rs examples

Each entry is a walkthrough of one thing lean.rs does, paired with runnable code in
the repository. Read them in order for a guided tour, or jump to the one you need.
[`GETTING_STARTED.md`](../GETTING_STARTED.md) strings them into a single narrative.

The runnable projects live under [`tests/integration/`](../tests/integration) (built
and asserted by `tests/integration/run.sh`), the kernel embedding under
[`rust/tests/kernel.rs`](../rust/tests/kernel.rs), and the kernel swap under
[`tests/NanodaTest/`](../tests/NanodaTest) and the `nanoda_check` binary.

| Example | Direction | Demonstrates |
| --- | --- | --- |
| [01_scalar](./01_scalar) | Rust from Lean | The smallest call: an `@[extern]` scalar function computed in Rust |
| [02_handle](./02_handle) | Rust from Lean | Holding a live Rust value in Lean as an opaque handle, with generated bindings |
| [03_reflect](./03_reflect) | Lean into Rust | Reading an arbitrary Lean inductive in Rust, field by field, from a derived layout |
| [04_kernel](./04_kernel) | Lean from Rust | Embedding the elaborator and kernel: import, elaborate, eval, add declarations |
| [05_nanoda](./05_nanoda) | Kernel swap | Checking declarations with nanoda instead of Lean: `@[nanoda]`, `#certify_module`, whole libraries |
| [06_egg](./06_egg) | Both | The case study: an s-expression built in Lean drives the real `egg`/`egglog` libraries as a live object |
