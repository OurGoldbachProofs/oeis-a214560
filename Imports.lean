import Lean.Elab.Import

-- Parse headers with the pinned toolchain, without loading Mathlib.
def main (args : List String) : IO Unit := do
  for file in args do
    let (imports, _, msgs) ← Lean.Elab.parseImports (← IO.FS.readFile file) (some file)
    if msgs.hasErrors then throw (IO.userError s!"Bad header: {file}")
    let names := imports.toList.map (fun i => i.module.toString)
    IO.println (String.intercalate "\t" (file :: names))
