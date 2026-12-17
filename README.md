# Lean proofs for Toda (2019, JET) and its corrigendum

Machine-checked proofs (Lean 4 + Mathlib) of results in

* Toda, *Journal of Economic Theory* (2019), https://doi.org/10.1016/j.jet.2019.04.001
* Corrigendum (2020), https://doi.org/10.1016/j.jet.2020.105066

Where the corrigendum corrects a statement, the corrected statement is formalized and the
change is noted in `ROADMAP.md`.

Work in progress: the scope is being set.

## How to build (Windows)

Clone the repository into a folder outside Dropbox, for example `C:\lean\wealth-impossibility`:
the build folder `.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/wealth-impossibility-lean wealth-impossibility
cd C:\lean\wealth-impossibility
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Dependencies

* Mathlib (tag v4.35.0).
