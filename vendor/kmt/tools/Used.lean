import Lean
open Lean
/-- usage: lake env lean --run Used.lean MODULE THEOREM OUT PREFIX...
Writes module, first line, last line and name of every declaration in modules with the given
prefixes that the theorem uses, directly or not. -/
partial def go (env : Environment) (keep : Name → Bool) (todo : Array Name) : NameSet := Id.run do
  let mut st : NameSet := {}; let mut todo := todo
  while todo.size > 0 do
    let n := todo.back!; todo := todo.pop
    if st.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    if !keep env.header.moduleNames[i]! then continue
    st := st.insert n
    if let some c := env.find? n then
      for d in c.getUsedConstantsAsSet do todo := todo.push d
      if let .inductInfo v := c then for d in v.ctors do todo := todo.push d
      if let .ctorInfo v := c then todo := todo.push v.induct
      if let .recInfo v := c then for d in v.all do todo := todo.push d
  return st
partial def rng (env : Environment) (n : Name) : Option DeclarationRanges :=
  match declRangeExt.find? (level := .server) env n with
  | some r => some r
  | none => match n with | .str p _ => rng env p | .num p _ => rng env p | _ => none
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{module := a[0]!.toName, importAll := true}] {} (loadExts := true) (level := .private)
  let pre := (a.drop 3).map String.toName
  let s := go env (fun m => pre.contains m.getRoot) #[a[1]!.toName]
  let h ← IO.FS.Handle.mk a[2]! .write
  let mut miss := 0
  for n in s do
    let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!]!
    match rng env n with
    | some r => h.putStrLn s!"{m}\t{r.range.pos.line}\t{r.range.endPos.line}\t{n}"
    | none => miss := miss + 1; h.putStrLn s!"{m}\t0\t0\t{n}"
  IO.println s!"{s.size} used declarations, {miss} without range"
