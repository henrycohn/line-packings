module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_7_gram180_run : box18909_7_gram148_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram148_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram148_right

private def box18909_7_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram148_right 0 0 5 9 (94538186366529) false).map Grid.toRows)
private def box18909_7_gram180_left : Option (Grid 12) := box18909_7_gram180_leftRows.map Grid.ofRows
private theorem box18909_7_gram180_left_eq : splitChild? row18909Orientation.signs box18909_7_gram148_right 0 0 5 9 (94538186366529) false = box18909_7_gram180_left := by decide +kernel

private def box18909_7_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram148_right 0 0 5 9 (94538186366529) true).map Grid.toRows)
private def box18909_7_gram180_right : Option (Grid 12) := box18909_7_gram180_rightRows.map Grid.ofRows
private theorem box18909_7_gram180_right_eq : splitChild? row18909Orientation.signs box18909_7_gram148_right 0 0 5 9 (94538186366529) true = box18909_7_gram180_right := by decide +kernel

private theorem box18909_7_gram181_run : box18909_7_gram180_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram180_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram180_left

private def box18909_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram180_left 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram181_left : Option (Grid 12) := box18909_7_gram181_leftRows.map Grid.ofRows
private theorem box18909_7_gram181_left_eq : splitChild? row18909Orientation.signs box18909_7_gram180_left 0 0 1 9 (51736125059987) false = box18909_7_gram181_left := by decide +kernel

private def box18909_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram180_left 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram181_right : Option (Grid 12) := box18909_7_gram181_rightRows.map Grid.ofRows
private theorem box18909_7_gram181_right_eq : splitChild? row18909Orientation.signs box18909_7_gram180_left 0 0 1 9 (51736125059987) true = box18909_7_gram181_right := by decide +kernel

private def box18909_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram181_left.bind (run row18909Orientation.signs 16 0x6194649363926192915261529251923121306320321021936592329192519231))).map Grid.toRows)
private def box18909_7_gram182_run0 : Option (Grid 12) := box18909_7_gram182_run0Rows.map Grid.ofRows
private theorem box18909_7_gram182_run0_eq : (box18909_7_gram181_left.bind (run row18909Orientation.signs 16 0x6194649363926192915261529251923121306320321021936592329192519231)) = box18909_7_gram182_run0 := by decide +kernel

private theorem box18909_7_gram182_run : box18909_7_gram181_left.bind (run row18909Orientation.signs 16 0x6194649363926192915261529251923121306320321021936592329192519231) = box18909_7_gram182_run0 :=
  box18909_7_gram182_run0_eq

def box18909_7_gram182 : Tree 12 := .close 16 0x6194649363926192915261529251923121306320321021936592329192519231
private theorem box18909_7_gram182_checked : box18909_7_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram182_run (by decide +kernel)

private def box18909_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram181_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_7_gram183_run0 : Option (Grid 12) := box18909_7_gram183_run0Rows.map Grid.ofRows
private theorem box18909_7_gram183_run0_eq : (box18909_7_gram181_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_7_gram183_run0 := by decide +kernel

private theorem box18909_7_gram183_run : box18909_7_gram181_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_7_gram183_run0 :=
  box18909_7_gram183_run0_eq

private def box18909_7_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram183_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram183_left : Option (Grid 12) := box18909_7_gram183_leftRows.map Grid.ofRows
private theorem box18909_7_gram183_left_eq : splitChild? row18909Orientation.signs box18909_7_gram183_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram183_left := by decide +kernel

private def box18909_7_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram183_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram183_right : Option (Grid 12) := box18909_7_gram183_rightRows.map Grid.ofRows
private theorem box18909_7_gram183_right_eq : splitChild? row18909Orientation.signs box18909_7_gram183_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram183_right := by decide +kernel

private def box18909_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram183_left.bind (run row18909Orientation.signs 2 0x90316390))).map Grid.toRows)
private def box18909_7_gram184_run0 : Option (Grid 12) := box18909_7_gram184_run0Rows.map Grid.ofRows
private theorem box18909_7_gram184_run0_eq : (box18909_7_gram183_left.bind (run row18909Orientation.signs 2 0x90316390)) = box18909_7_gram184_run0 := by decide +kernel

private theorem box18909_7_gram184_run : box18909_7_gram183_left.bind (run row18909Orientation.signs 2 0x90316390) = box18909_7_gram184_run0 :=
  box18909_7_gram184_run0_eq

private def box18909_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram184_run0 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram184_left : Option (Grid 12) := box18909_7_gram184_leftRows.map Grid.ofRows
private theorem box18909_7_gram184_left_eq : splitChild? row18909Orientation.signs box18909_7_gram184_run0 0 0 5 9 (76890303601881) false = box18909_7_gram184_left := by decide +kernel

private def box18909_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram184_run0 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram184_right : Option (Grid 12) := box18909_7_gram184_rightRows.map Grid.ofRows
private theorem box18909_7_gram184_right_eq : splitChild? row18909Orientation.signs box18909_7_gram184_run0 0 0 5 9 (76890303601881) true = box18909_7_gram184_right := by decide +kernel

private def box18909_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram184_left.bind (run row18909Orientation.signs 32 0x21966195619464539253639265326391213032102196619464936392615265326391213032106194659364939253215363926390321060924391905143959253215354915391))).map Grid.toRows)
private def box18909_7_gram185_run0 : Option (Grid 12) := box18909_7_gram185_run0Rows.map Grid.ofRows
private theorem box18909_7_gram185_run0_eq : (box18909_7_gram184_left.bind (run row18909Orientation.signs 32 0x21966195619464539253639265326391213032102196619464936392615265326391213032106194659364939253215363926390321060924391905143959253215354915391)) = box18909_7_gram185_run0 := by decide +kernel

private def box18909_7_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram185_run0.bind (run row18909Orientation.signs 3 0x219661956194))).map Grid.toRows)
private def box18909_7_gram185_run32 : Option (Grid 12) := box18909_7_gram185_run32Rows.map Grid.ofRows
private theorem box18909_7_gram185_run32_eq : (box18909_7_gram185_run0.bind (run row18909Orientation.signs 3 0x219661956194)) = box18909_7_gram185_run32 := by decide +kernel

private theorem box18909_7_gram185_run : box18909_7_gram184_left.bind (run row18909Orientation.signs 35 0x21966195619464539253639265326391213032102196619464936392615265326391213032106194659364939253215363926390321060924391905143959253215354915391) = box18909_7_gram185_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x21966195619464539253639265326391213032102196619464936392615265326391213032106194659364939253215363926390321060924391905143959253215354915391 box18909_7_gram185_run0_eq (box18909_7_gram185_run32_eq)

def box18909_7_gram185 : Tree 12 := .close 35 0x21966195619464539253639265326391213032102196619464936392615265326391213032106194659364939253215363926390321060924391905143959253215354915391
private theorem box18909_7_gram185_checked : box18909_7_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram184_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram185_run (by decide +kernel)

private def box18909_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram184_right.bind (run row18909Orientation.signs 31 0x3120219661946152653264326391423143212130321042962196619464936392615265323210219392534391639021303210639543956593215353919051))).map Grid.toRows)
private def box18909_7_gram186_run0 : Option (Grid 12) := box18909_7_gram186_run0Rows.map Grid.ofRows
private theorem box18909_7_gram186_run0_eq : (box18909_7_gram184_right.bind (run row18909Orientation.signs 31 0x3120219661946152653264326391423143212130321042962196619464936392615265323210219392534391639021303210639543956593215353919051)) = box18909_7_gram186_run0 := by decide +kernel

private theorem box18909_7_gram186_run : box18909_7_gram184_right.bind (run row18909Orientation.signs 31 0x3120219661946152653264326391423143212130321042962196619464936392615265323210219392534391639021303210639543956593215353919051) = box18909_7_gram186_run0 :=
  box18909_7_gram186_run0_eq

def box18909_7_gram186 : Tree 12 := .close 31 0x3120219661946152653264326391423143212130321042962196619464936392615265323210219392534391639021303210639543956593215353919051
private theorem box18909_7_gram186_checked : box18909_7_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram184_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram186_run (by decide +kernel)

def box18909_7_gram184 : Tree 12 := .split 2 0x90316390 5 9 (76890303601881) box18909_7_gram185 box18909_7_gram186
private theorem box18909_7_gram184_checked : box18909_7_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram183_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram184_run box18909_7_gram184_left_eq box18909_7_gram184_right_eq box18909_7_gram185_checked box18909_7_gram186_checked

private def box18909_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram183_right.bind (run row18909Orientation.signs 16 0x3120219661946493619392536392439192316390213032104395219392535391))).map Grid.toRows)
private def box18909_7_gram187_run0 : Option (Grid 12) := box18909_7_gram187_run0Rows.map Grid.ofRows
private theorem box18909_7_gram187_run0_eq : (box18909_7_gram183_right.bind (run row18909Orientation.signs 16 0x3120219661946493619392536392439192316390213032104395219392535391)) = box18909_7_gram187_run0 := by decide +kernel

private theorem box18909_7_gram187_run : box18909_7_gram183_right.bind (run row18909Orientation.signs 16 0x3120219661946493619392536392439192316390213032104395219392535391) = box18909_7_gram187_run0 :=
  box18909_7_gram187_run0_eq

def box18909_7_gram187 : Tree 12 := .close 16 0x3120219661946493619392536392439192316390213032104395219392535391
private theorem box18909_7_gram187_checked : box18909_7_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram183_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram187_run (by decide +kernel)

def box18909_7_gram183 : Tree 12 := .split 2 0x54919051 3 9 (-44346197587930) box18909_7_gram184 box18909_7_gram187
private theorem box18909_7_gram183_checked : box18909_7_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram181_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram183_run box18909_7_gram183_left_eq box18909_7_gram183_right_eq box18909_7_gram184_checked box18909_7_gram187_checked

def box18909_7_gram181 : Tree 12 := .split 0 0x0 1 9 (51736125059987) box18909_7_gram182 box18909_7_gram183
private theorem box18909_7_gram181_checked : box18909_7_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram181_run box18909_7_gram181_left_eq box18909_7_gram181_right_eq box18909_7_gram182_checked box18909_7_gram183_checked

private def box18909_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram180_right.bind (run row18909Orientation.signs 32 0x61946192647291629132769192514251923121303210219661946493729363924392619261529132925192314231932121303210429643957693659364932193913274915491729192519231932121303210219363929132925192316390213032102193605291329251905192319031502121303210219392537253913292519051923121303210659321939253))).map Grid.toRows)
private def box18909_7_gram188_run0 : Option (Grid 12) := box18909_7_gram188_run0Rows.map Grid.ofRows
private theorem box18909_7_gram188_run0_eq : (box18909_7_gram180_right.bind (run row18909Orientation.signs 32 0x61946192647291629132769192514251923121303210219661946493729363924392619261529132925192314231932121303210429643957693659364932193913274915491729192519231932121303210219363929132925192316390213032102193605291329251905192319031502121303210219392537253913292519051923121303210659321939253)) = box18909_7_gram188_run0 := by decide +kernel

private def box18909_7_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram188_run0.bind (run row18909Orientation.signs 32 0x619461926472916291327691925142519231213032102196619464937293639243926192615291329251923142319321213032104296439576936593649321939132749154917291925192319321))).map Grid.toRows)
private def box18909_7_gram188_run32 : Option (Grid 12) := box18909_7_gram188_run32Rows.map Grid.ofRows
private theorem box18909_7_gram188_run32_eq : (box18909_7_gram188_run0.bind (run row18909Orientation.signs 32 0x619461926472916291327691925142519231213032102196619464937293639243926192615291329251923142319321213032104296439576936593649321939132749154917291925192319321)) = box18909_7_gram188_run32 := by decide +kernel

private def box18909_7_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram188_run32.bind (run row18909Orientation.signs 7 0x6194619264729162913276919251))).map Grid.toRows)
private def box18909_7_gram188_run64 : Option (Grid 12) := box18909_7_gram188_run64Rows.map Grid.ofRows
private theorem box18909_7_gram188_run64_eq : (box18909_7_gram188_run32.bind (run row18909Orientation.signs 7 0x6194619264729162913276919251)) = box18909_7_gram188_run64 := by decide +kernel

private theorem box18909_7_gram188_run : box18909_7_gram180_right.bind (run row18909Orientation.signs 71 0x61946192647291629132769192514251923121303210219661946493729363924392619261529132925192314231932121303210429643957693659364932193913274915491729192519231932121303210219363929132925192316390213032102193605291329251905192319031502121303210219392537253913292519051923121303210659321939253) = box18909_7_gram188_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x61946192647291629132769192514251923121303210219661946493729363924392619261529132925192314231932121303210429643957693659364932193913274915491729192519231932121303210219363929132925192316390213032102193605291329251905192319031502121303210219392537253913292519051923121303210659321939253 box18909_7_gram188_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x619461926472916291327691925142519231213032102196619464937293639243926192615291329251923142319321213032104296439576936593649321939132749154917291925192319321 box18909_7_gram188_run32_eq (box18909_7_gram188_run64_eq))

def box18909_7_gram188 : Tree 12 := .close 71 0x61946192647291629132769192514251923121303210219661946493729363924392619261529132925192314231932121303210429643957693659364932193913274915491729192519231932121303210219363929132925192316390213032102193605291329251905192319031502121303210219392537253913292519051923121303210659321939253
private theorem box18909_7_gram188_checked : box18909_7_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram180_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram188_run (by decide +kernel)

def box18909_7_gram180 : Tree 12 := .split 0 0x0 5 9 (94538186366529) box18909_7_gram181 box18909_7_gram188
theorem box18909_7_gram180_checked : box18909_7_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram148_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram180_run box18909_7_gram180_left_eq box18909_7_gram180_right_eq box18909_7_gram181_checked box18909_7_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
