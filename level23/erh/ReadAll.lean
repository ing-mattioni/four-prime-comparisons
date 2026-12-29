import Lean
import LeanExport.Parse
open Lean
def main : IO Unit := do
  let h ← IO.FS.Handle.mk "sol.ndjson" .read
  let parsed ← LeanExport.parseStream (IO.FS.Stream.ofHandle h)
  IO.println s!"Read {parsed.constOrder.size} constants"
  let cs := parsed.constOrder.map fun n => parsed.constMap[n]!
  let data : ModuleData := {(default : ModuleData) with constants := cs, constNames := parsed.constOrder }
  saveModuleData "full.bin" `ImportedTerms data
