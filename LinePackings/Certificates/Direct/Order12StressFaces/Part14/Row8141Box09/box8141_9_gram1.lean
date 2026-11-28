module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.Bounds

/-! # Gram checks for row 8141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram0_left.bind (run row8141Orientation.signs 3 0x76b996b776b9))).map Grid.toRows)
private def box8141_9_gram1_run0 : Option (Grid 12) := box8141_9_gram1_run0Rows.map Grid.ofRows
private theorem box8141_9_gram1_run0_eq : (box8141_9_gram0_left.bind (run row8141Orientation.signs 3 0x76b996b776b9)) = box8141_9_gram1_run0 := by decide +kernel

private theorem box8141_9_gram1_run : box8141_9_gram0_left.bind (run row8141Orientation.signs 3 0x76b996b776b9) = box8141_9_gram1_run0 :=
  box8141_9_gram1_run0_eq

private def box8141_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram1_run0 0 0 1 7 (80480235959032) false).map Grid.toRows)
private def box8141_9_gram1_left : Option (Grid 12) := box8141_9_gram1_leftRows.map Grid.ofRows
private theorem box8141_9_gram1_left_eq : splitChild? row8141Orientation.signs box8141_9_gram1_run0 0 0 1 7 (80480235959032) false = box8141_9_gram1_left := by decide +kernel

private def box8141_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram1_run0 0 0 1 7 (80480235959032) true).map Grid.toRows)
private def box8141_9_gram1_right : Option (Grid 12) := box8141_9_gram1_rightRows.map Grid.ofRows
private theorem box8141_9_gram1_right_eq : splitChild? row8141Orientation.signs box8141_9_gram1_run0 0 0 1 7 (80480235959032) true = box8141_9_gram1_right := by decide +kernel

private def box8141_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram1_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b996b7))).map Grid.toRows)
private def box8141_9_gram2_run0 : Option (Grid 12) := box8141_9_gram2_run0Rows.map Grid.ofRows
private theorem box8141_9_gram2_run0_eq : (box8141_9_gram1_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b996b7)) = box8141_9_gram2_run0 := by decide +kernel

private theorem box8141_9_gram2_run : box8141_9_gram1_left.bind (run row8141Orientation.signs 6 0x76b996b776b996b776b996b7) = box8141_9_gram2_run0 :=
  box8141_9_gram2_run0_eq

private def box8141_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram2_run0 0 0 1 9 (77885273274602) false).map Grid.toRows)
private def box8141_9_gram2_left : Option (Grid 12) := box8141_9_gram2_leftRows.map Grid.ofRows
private theorem box8141_9_gram2_left_eq : splitChild? row8141Orientation.signs box8141_9_gram2_run0 0 0 1 9 (77885273274602) false = box8141_9_gram2_left := by decide +kernel

private def box8141_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram2_run0 0 0 1 9 (77885273274602) true).map Grid.toRows)
private def box8141_9_gram2_right : Option (Grid 12) := box8141_9_gram2_rightRows.map Grid.ofRows
private theorem box8141_9_gram2_right_eq : splitChild? row8141Orientation.signs box8141_9_gram2_run0 0 0 1 9 (77885273274602) true = box8141_9_gram2_right := by decide +kernel

private def box8141_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641))).map Grid.toRows)
private def box8141_9_gram3_run0 : Option (Grid 12) := box8141_9_gram3_run0Rows.map Grid.ofRows
private theorem box8141_9_gram3_run0_eq : (box8141_9_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641)) = box8141_9_gram3_run0 := by decide +kernel

private theorem box8141_9_gram3_run : box8141_9_gram2_left.bind (run row8141Orientation.signs 6 0x967176b996b7769196719641) = box8141_9_gram3_run0 :=
  box8141_9_gram3_run0_eq

def box8141_9_gram3 : Tree 12 := .close 6 0x967176b996b7769196719641
private theorem box8141_9_gram3_checked : box8141_9_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram3_run (by decide +kernel)

private def box8141_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram2_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_9_gram4_run0 : Option (Grid 12) := box8141_9_gram4_run0Rows.map Grid.ofRows
private theorem box8141_9_gram4_run0_eq : (box8141_9_gram2_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_9_gram4_run0 := by decide +kernel

private theorem box8141_9_gram4_run : box8141_9_gram2_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_9_gram4_run0 :=
  box8141_9_gram4_run0_eq

private def box8141_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram4_run0 0 0 1 7 (51898821410473) false).map Grid.toRows)
private def box8141_9_gram4_left : Option (Grid 12) := box8141_9_gram4_leftRows.map Grid.ofRows
private theorem box8141_9_gram4_left_eq : splitChild? row8141Orientation.signs box8141_9_gram4_run0 0 0 1 7 (51898821410473) false = box8141_9_gram4_left := by decide +kernel

private def box8141_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram4_run0 0 0 1 7 (51898821410473) true).map Grid.toRows)
private def box8141_9_gram4_right : Option (Grid 12) := box8141_9_gram4_rightRows.map Grid.ofRows
private theorem box8141_9_gram4_right_eq : splitChild? row8141Orientation.signs box8141_9_gram4_run0 0 0 1 7 (51898821410473) true = box8141_9_gram4_right := by decide +kernel

private def box8141_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197))).map Grid.toRows)
private def box8141_9_gram5_run0 : Option (Grid 12) := box8141_9_gram5_run0Rows.map Grid.ofRows
private theorem box8141_9_gram5_run0_eq : (box8141_9_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197)) = box8141_9_gram5_run0 := by decide +kernel

private theorem box8141_9_gram5_run : box8141_9_gram4_left.bind (run row8141Orientation.signs 10 0x97b67691967176b996b77691967176b996b1b197) = box8141_9_gram5_run0 :=
  box8141_9_gram5_run0_eq

def box8141_9_gram5 : Tree 12 := .close 10 0x97b67691967176b996b77691967176b996b1b197
private theorem box8141_9_gram5_checked : box8141_9_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram5_run (by decide +kernel)

private def box8141_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram4_right.bind (run row8141Orientation.signs 12 0xb062b2a5a285213082b6b276724090734371607140717031))).map Grid.toRows)
private def box8141_9_gram6_run0 : Option (Grid 12) := box8141_9_gram6_run0Rows.map Grid.ofRows
private theorem box8141_9_gram6_run0_eq : (box8141_9_gram4_right.bind (run row8141Orientation.signs 12 0xb062b2a5a285213082b6b276724090734371607140717031)) = box8141_9_gram6_run0 := by decide +kernel

private theorem box8141_9_gram6_run : box8141_9_gram4_right.bind (run row8141Orientation.signs 12 0xb062b2a5a285213082b6b276724090734371607140717031) = box8141_9_gram6_run0 :=
  box8141_9_gram6_run0_eq

private def box8141_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram6_run0 0 0 1 9 (99308945709167) false).map Grid.toRows)
private def box8141_9_gram6_left : Option (Grid 12) := box8141_9_gram6_leftRows.map Grid.ofRows
private theorem box8141_9_gram6_left_eq : splitChild? row8141Orientation.signs box8141_9_gram6_run0 0 0 1 9 (99308945709167) false = box8141_9_gram6_left := by decide +kernel

private def box8141_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram6_run0 0 0 1 9 (99308945709167) true).map Grid.toRows)
private def box8141_9_gram6_right : Option (Grid 12) := box8141_9_gram6_rightRows.map Grid.ofRows
private theorem box8141_9_gram6_right_eq : splitChild? row8141Orientation.signs box8141_9_gram6_run0 0 0 1 9 (99308945709167) true = box8141_9_gram6_right := by decide +kernel

private def box8141_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_9_gram7_run0 : Option (Grid 12) := box8141_9_gram7_run0Rows.map Grid.ofRows
private theorem box8141_9_gram7_run0_eq : (box8141_9_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_9_gram7_run0 := by decide +kernel

private theorem box8141_9_gram7_run : box8141_9_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_9_gram7_run0 :=
  box8141_9_gram7_run0_eq

def box8141_9_gram7 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_9_gram7_checked : box8141_9_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram7_run (by decide +kernel)

private def box8141_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram6_right.bind (run row8141Orientation.signs 6 0x72b6b1739031b19890434391))).map Grid.toRows)
private def box8141_9_gram8_run0 : Option (Grid 12) := box8141_9_gram8_run0Rows.map Grid.ofRows
private theorem box8141_9_gram8_run0_eq : (box8141_9_gram6_right.bind (run row8141Orientation.signs 6 0x72b6b1739031b19890434391)) = box8141_9_gram8_run0 := by decide +kernel

private theorem box8141_9_gram8_run : box8141_9_gram6_right.bind (run row8141Orientation.signs 6 0x72b6b1739031b19890434391) = box8141_9_gram8_run0 :=
  box8141_9_gram8_run0_eq

private def box8141_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram8_run0 0 0 1 7 (66189528684752) false).map Grid.toRows)
private def box8141_9_gram8_left : Option (Grid 12) := box8141_9_gram8_leftRows.map Grid.ofRows
private theorem box8141_9_gram8_left_eq : splitChild? row8141Orientation.signs box8141_9_gram8_run0 0 0 1 7 (66189528684752) false = box8141_9_gram8_left := by decide +kernel

private def box8141_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram8_run0 0 0 1 7 (66189528684752) true).map Grid.toRows)
private def box8141_9_gram8_right : Option (Grid 12) := box8141_9_gram8_rightRows.map Grid.ofRows
private theorem box8141_9_gram8_right_eq : splitChild? row8141Orientation.signs box8141_9_gram8_run0 0 0 1 7 (66189528684752) true = box8141_9_gram8_right := by decide +kernel

private def box8141_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031))).map Grid.toRows)
private def box8141_9_gram9_run0 : Option (Grid 12) := box8141_9_gram9_run0Rows.map Grid.ofRows
private theorem box8141_9_gram9_run0_eq : (box8141_9_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031)) = box8141_9_gram9_run0 := by decide +kernel

private theorem box8141_9_gram9_run : box8141_9_gram8_left.bind (run row8141Orientation.signs 4 0x1094907140717031) = box8141_9_gram9_run0 :=
  box8141_9_gram9_run0_eq

def box8141_9_gram9 : Tree 12 := .close 4 0x1094907140717031
private theorem box8141_9_gram9_checked : box8141_9_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram9_run (by decide +kernel)

private def box8141_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram8_right.bind (run row8141Orientation.signs 32 0xb172b162b2612170721072b621b6b2a5b173a271b370217072b6a1b5b2a5a28551b2b071b2618241217081b951b872b6b2a5a285b194b473b1738241b37021707240b09781744371b07140717031))).map Grid.toRows)
private def box8141_9_gram10_run0 : Option (Grid 12) := box8141_9_gram10_run0Rows.map Grid.ofRows
private theorem box8141_9_gram10_run0_eq : (box8141_9_gram8_right.bind (run row8141Orientation.signs 32 0xb172b162b2612170721072b621b6b2a5b173a271b370217072b6a1b5b2a5a28551b2b071b2618241217081b951b872b6b2a5a285b194b473b1738241b37021707240b09781744371b07140717031)) = box8141_9_gram10_run0 := by decide +kernel

private def box8141_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram10_run0.bind (run row8141Orientation.signs 7 0xb172b162b2612170721072b621b6))).map Grid.toRows)
private def box8141_9_gram10_run32 : Option (Grid 12) := box8141_9_gram10_run32Rows.map Grid.ofRows
private theorem box8141_9_gram10_run32_eq : (box8141_9_gram10_run0.bind (run row8141Orientation.signs 7 0xb172b162b2612170721072b621b6)) = box8141_9_gram10_run32 := by decide +kernel

private theorem box8141_9_gram10_run : box8141_9_gram8_right.bind (run row8141Orientation.signs 39 0xb172b162b2612170721072b621b6b2a5b173a271b370217072b6a1b5b2a5a28551b2b071b2618241217081b951b872b6b2a5a285b194b473b1738241b37021707240b09781744371b07140717031) = box8141_9_gram10_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0xb172b162b2612170721072b621b6b2a5b173a271b370217072b6a1b5b2a5a28551b2b071b2618241217081b951b872b6b2a5a285b194b473b1738241b37021707240b09781744371b07140717031 box8141_9_gram10_run0_eq (box8141_9_gram10_run32_eq)

def box8141_9_gram10 : Tree 12 := .close 39 0xb172b162b2612170721072b621b6b2a5b173a271b370217072b6a1b5b2a5a28551b2b071b2618241217081b951b872b6b2a5a285b194b473b1738241b37021707240b09781744371b07140717031
private theorem box8141_9_gram10_checked : box8141_9_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram10_run (by decide +kernel)

def box8141_9_gram8 : Tree 12 := .split 6 0x72b6b1739031b19890434391 1 7 (66189528684752) box8141_9_gram9 box8141_9_gram10
private theorem box8141_9_gram8_checked : box8141_9_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram8_run box8141_9_gram8_left_eq box8141_9_gram8_right_eq box8141_9_gram9_checked box8141_9_gram10_checked

def box8141_9_gram6 : Tree 12 := .split 12 0xb062b2a5a285213082b6b276724090734371607140717031 1 9 (99308945709167) box8141_9_gram7 box8141_9_gram8
private theorem box8141_9_gram6_checked : box8141_9_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram6_run box8141_9_gram6_left_eq box8141_9_gram6_right_eq box8141_9_gram7_checked box8141_9_gram8_checked

def box8141_9_gram4 : Tree 12 := .split 1 0xb194 1 7 (51898821410473) box8141_9_gram5 box8141_9_gram6
private theorem box8141_9_gram4_checked : box8141_9_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram4_run box8141_9_gram4_left_eq box8141_9_gram4_right_eq box8141_9_gram5_checked box8141_9_gram6_checked

def box8141_9_gram2 : Tree 12 := .split 6 0x76b996b776b996b776b996b7 1 9 (77885273274602) box8141_9_gram3 box8141_9_gram4
private theorem box8141_9_gram2_checked : box8141_9_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram2_run box8141_9_gram2_left_eq box8141_9_gram2_right_eq box8141_9_gram3_checked box8141_9_gram4_checked

private def box8141_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram1_right.bind (run row8141Orientation.signs 5 0x90734371703181747143))).map Grid.toRows)
private def box8141_9_gram11_run0 : Option (Grid 12) := box8141_9_gram11_run0Rows.map Grid.ofRows
private theorem box8141_9_gram11_run0_eq : (box8141_9_gram1_right.bind (run row8141Orientation.signs 5 0x90734371703181747143)) = box8141_9_gram11_run0 := by decide +kernel

private theorem box8141_9_gram11_run : box8141_9_gram1_right.bind (run row8141Orientation.signs 5 0x90734371703181747143) = box8141_9_gram11_run0 :=
  box8141_9_gram11_run0_eq

private def box8141_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram11_run0 0 0 1 9 (77885273274602) false).map Grid.toRows)
private def box8141_9_gram11_left : Option (Grid 12) := box8141_9_gram11_leftRows.map Grid.ofRows
private theorem box8141_9_gram11_left_eq : splitChild? row8141Orientation.signs box8141_9_gram11_run0 0 0 1 9 (77885273274602) false = box8141_9_gram11_left := by decide +kernel

private def box8141_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram11_run0 0 0 1 9 (77885273274602) true).map Grid.toRows)
private def box8141_9_gram11_right : Option (Grid 12) := box8141_9_gram11_rightRows.map Grid.ofRows
private theorem box8141_9_gram11_right_eq : splitChild? row8141Orientation.signs box8141_9_gram11_run0 0 0 1 9 (77885273274602) true = box8141_9_gram11_right := by decide +kernel

private def box8141_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031))).map Grid.toRows)
private def box8141_9_gram12_run0 : Option (Grid 12) := box8141_9_gram12_run0Rows.map Grid.ofRows
private theorem box8141_9_gram12_run0_eq : (box8141_9_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031)) = box8141_9_gram12_run0 := by decide +kernel

private theorem box8141_9_gram12_run : box8141_9_gram11_left.bind (run row8141Orientation.signs 8 0x10939341904140314310409190314031) = box8141_9_gram12_run0 :=
  box8141_9_gram12_run0_eq

def box8141_9_gram12 : Tree 12 := .close 8 0x10939341904140314310409190314031
private theorem box8141_9_gram12_checked : box8141_9_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram12_run (by decide +kernel)

private def box8141_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram11_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140))).map Grid.toRows)
private def box8141_9_gram13_run0 : Option (Grid 12) := box8141_9_gram13_run0Rows.map Grid.ofRows
private theorem box8141_9_gram13_run0_eq : (box8141_9_gram11_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140)) = box8141_9_gram13_run0 := by decide +kernel

private theorem box8141_9_gram13_run : box8141_9_gram11_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140) = box8141_9_gram13_run0 :=
  box8141_9_gram13_run0_eq

private def box8141_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram13_run0 0 0 1 7 (103529043618039) false).map Grid.toRows)
private def box8141_9_gram13_left : Option (Grid 12) := box8141_9_gram13_leftRows.map Grid.ofRows
private theorem box8141_9_gram13_left_eq : splitChild? row8141Orientation.signs box8141_9_gram13_run0 0 0 1 7 (103529043618039) false = box8141_9_gram13_left := by decide +kernel

private def box8141_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram13_run0 0 0 1 7 (103529043618039) true).map Grid.toRows)
private def box8141_9_gram13_right : Option (Grid 12) := box8141_9_gram13_rightRows.map Grid.ofRows
private theorem box8141_9_gram13_right_eq : splitChild? row8141Orientation.signs box8141_9_gram13_run0 0 0 1 7 (103529043618039) true = box8141_9_gram13_right := by decide +kernel

private def box8141_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram13_left.bind (run row8141Orientation.signs 18 0xb062b2a592a5a285607196b782b6b27676b1b0718041724051b8b1737243437140717031))).map Grid.toRows)
private def box8141_9_gram14_run0 : Option (Grid 12) := box8141_9_gram14_run0Rows.map Grid.ofRows
private theorem box8141_9_gram14_run0_eq : (box8141_9_gram13_left.bind (run row8141Orientation.signs 18 0xb062b2a592a5a285607196b782b6b27676b1b0718041724051b8b1737243437140717031)) = box8141_9_gram14_run0 := by decide +kernel

private theorem box8141_9_gram14_run : box8141_9_gram13_left.bind (run row8141Orientation.signs 18 0xb062b2a592a5a285607196b782b6b27676b1b0718041724051b8b1737243437140717031) = box8141_9_gram14_run0 :=
  box8141_9_gram14_run0_eq

private def box8141_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram14_run0 0 0 1 9 (99308945709167) false).map Grid.toRows)
private def box8141_9_gram14_left : Option (Grid 12) := box8141_9_gram14_leftRows.map Grid.ofRows
private theorem box8141_9_gram14_left_eq : splitChild? row8141Orientation.signs box8141_9_gram14_run0 0 0 1 9 (99308945709167) false = box8141_9_gram14_left := by decide +kernel

private def box8141_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram14_run0 0 0 1 9 (99308945709167) true).map Grid.toRows)
private def box8141_9_gram14_right : Option (Grid 12) := box8141_9_gram14_rightRows.map Grid.ofRows
private theorem box8141_9_gram14_right_eq : splitChild? row8141Orientation.signs box8141_9_gram14_run0 0 0 1 9 (99308945709167) true = box8141_9_gram14_right := by decide +kernel

private def box8141_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram14_left.bind (run row8141Orientation.signs 30 0x219551b2b26121303210b2a5a295a285b17382913291925151902190b3709210a9b850b8b1985198b097b08581948074986480914091964190419031))).map Grid.toRows)
private def box8141_9_gram15_run0 : Option (Grid 12) := box8141_9_gram15_run0Rows.map Grid.ofRows
private theorem box8141_9_gram15_run0_eq : (box8141_9_gram14_left.bind (run row8141Orientation.signs 30 0x219551b2b26121303210b2a5a295a285b17382913291925151902190b3709210a9b850b8b1985198b097b08581948074986480914091964190419031)) = box8141_9_gram15_run0 := by decide +kernel

private theorem box8141_9_gram15_run : box8141_9_gram14_left.bind (run row8141Orientation.signs 30 0x219551b2b26121303210b2a5a295a285b17382913291925151902190b3709210a9b850b8b1985198b097b08581948074986480914091964190419031) = box8141_9_gram15_run0 :=
  box8141_9_gram15_run0_eq

def box8141_9_gram15 : Tree 12 := .close 30 0x219551b2b26121303210b2a5a295a285b17382913291925151902190b3709210a9b850b8b1985198b097b08581948074986480914091964190419031
private theorem box8141_9_gram15_checked : box8141_9_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram15_run (by decide +kernel)

private theorem box8141_9_gram16_run : box8141_9_gram14_right.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram14_right :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram14_right

private def box8141_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram14_right 0 0 1 7 (92004639788535) false).map Grid.toRows)
private def box8141_9_gram16_left : Option (Grid 12) := box8141_9_gram16_leftRows.map Grid.ofRows
private theorem box8141_9_gram16_left_eq : splitChild? row8141Orientation.signs box8141_9_gram14_right 0 0 1 7 (92004639788535) false = box8141_9_gram16_left := by decide +kernel

private def box8141_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram14_right 0 0 1 7 (92004639788535) true).map Grid.toRows)
private def box8141_9_gram16_right : Option (Grid 12) := box8141_9_gram16_rightRows.map Grid.ofRows
private theorem box8141_9_gram16_right_eq : splitChild? row8141Orientation.signs box8141_9_gram14_right 0 0 1 7 (92004639788535) true = box8141_9_gram16_right := by decide +kernel

private def box8141_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram16_left.bind (run row8141Orientation.signs 32 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5b2a551b2a2b1b261217072b6a1b5b2a5a285b194b173b471b37081b951b882b6b276b473b17376b1b071b3707240b0858074b173b06243718071607140717031))).map Grid.toRows)
private def box8141_9_gram17_run0 : Option (Grid 12) := box8141_9_gram17_run0Rows.map Grid.ofRows
private theorem box8141_9_gram17_run0_eq : (box8141_9_gram16_left.bind (run row8141Orientation.signs 32 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5b2a551b2a2b1b261217072b6a1b5b2a5a285b194b173b471b37081b951b882b6b276b473b17376b1b071b3707240b0858074b173b06243718071607140717031)) = box8141_9_gram17_run0 := by decide +kernel

private def box8141_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram17_run0.bind (run row8141Orientation.signs 10 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5))).map Grid.toRows)
private def box8141_9_gram17_run32 : Option (Grid 12) := box8141_9_gram17_run32Rows.map Grid.ofRows
private theorem box8141_9_gram17_run32_eq : (box8141_9_gram17_run0.bind (run row8141Orientation.signs 10 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5)) = box8141_9_gram17_run32 := by decide +kernel

private theorem box8141_9_gram17_run : box8141_9_gram16_left.bind (run row8141Orientation.signs 42 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5b2a551b2a2b1b261217072b6a1b5b2a5a285b194b173b471b37081b951b882b6b276b473b17376b1b071b3707240b0858074b173b06243718071607140717031) = box8141_9_gram17_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5b2a551b2a2b1b261217072b6a1b5b2a5a285b194b173b471b37081b951b882b6b276b473b17376b1b071b3707240b0858074b173b06243718071607140717031 box8141_9_gram17_run0_eq (box8141_9_gram17_run32_eq)

def box8141_9_gram17 : Tree 12 := .close 42 0xa5b2ba52a2b1b26121707210a1b872b621b6a1b5b2a551b2a2b1b261217072b6a1b5b2a5a285b194b173b471b37081b951b882b6b276b473b17376b1b071b3707240b0858074b173b06243718071607140717031
private theorem box8141_9_gram17_checked : box8141_9_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram17_run (by decide +kernel)

private def box8141_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram16_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b2612170a1b872b6a1b5b2a5a285816451b882b6b2766194b17396b1b371b194b473b173b3707240b085b06280624371807160717031))).map Grid.toRows)
private def box8141_9_gram18_run0 : Option (Grid 12) := box8141_9_gram18_run0Rows.map Grid.ofRows
private theorem box8141_9_gram18_run0_eq : (box8141_9_gram16_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b2612170a1b872b6a1b5b2a5a285816451b882b6b2766194b17396b1b371b194b473b173b3707240b085b06280624371807160717031)) = box8141_9_gram18_run0 := by decide +kernel

private theorem box8141_9_gram18_run : box8141_9_gram16_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b2612170a1b872b6a1b5b2a5a285816451b882b6b2766194b17396b1b371b194b473b173b3707240b085b06280624371807160717031) = box8141_9_gram18_run0 :=
  box8141_9_gram18_run0_eq

def box8141_9_gram18 : Tree 12 := .close 32 0x721072b621b6b2a5a2b1b2612170a1b872b6a1b5b2a5a285816451b882b6b2766194b17396b1b371b194b473b173b3707240b085b06280624371807160717031
private theorem box8141_9_gram18_checked : box8141_9_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram18_run (by decide +kernel)

def box8141_9_gram16 : Tree 12 := .split 0 0x0 1 7 (92004639788535) box8141_9_gram17 box8141_9_gram18
private theorem box8141_9_gram16_checked : box8141_9_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram16_run box8141_9_gram16_left_eq box8141_9_gram16_right_eq box8141_9_gram17_checked box8141_9_gram18_checked

def box8141_9_gram14 : Tree 12 := .split 18 0xb062b2a592a5a285607196b782b6b27676b1b0718041724051b8b1737243437140717031 1 9 (99308945709167) box8141_9_gram15 box8141_9_gram16
private theorem box8141_9_gram14_checked : box8141_9_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram14_run box8141_9_gram14_left_eq box8141_9_gram14_right_eq box8141_9_gram15_checked box8141_9_gram16_checked

private def box8141_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram13_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_9_gram19_run0 : Option (Grid 12) := box8141_9_gram19_run0Rows.map Grid.ofRows
private theorem box8141_9_gram19_run0_eq : (box8141_9_gram13_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_9_gram19_run0 := by decide +kernel

private theorem box8141_9_gram19_run : box8141_9_gram13_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_9_gram19_run0 :=
  box8141_9_gram19_run0_eq

def box8141_9_gram19 : Tree 12 := .close 1 0x1073
private theorem box8141_9_gram19_checked : box8141_9_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram19_run (by decide +kernel)

def box8141_9_gram13 : Tree 12 := .split 4 0x3210b198b1942140 1 7 (103529043618039) box8141_9_gram14 box8141_9_gram19
private theorem box8141_9_gram13_checked : box8141_9_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram13_run box8141_9_gram13_left_eq box8141_9_gram13_right_eq box8141_9_gram14_checked box8141_9_gram19_checked

def box8141_9_gram11 : Tree 12 := .split 5 0x90734371703181747143 1 9 (77885273274602) box8141_9_gram12 box8141_9_gram13
private theorem box8141_9_gram11_checked : box8141_9_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram11_run box8141_9_gram11_left_eq box8141_9_gram11_right_eq box8141_9_gram12_checked box8141_9_gram13_checked

def box8141_9_gram1 : Tree 12 := .split 3 0x76b996b776b9 1 7 (80480235959032) box8141_9_gram2 box8141_9_gram11
theorem box8141_9_gram1_checked : box8141_9_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram1_run box8141_9_gram1_left_eq box8141_9_gram1_right_eq box8141_9_gram2_checked box8141_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
