module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27135_13_start : Option (Grid 12) := box27135_13_startRows.map Grid.ofRows
private theorem box27135_13_start_eq : (some (angleStart row27135Pattern row27135Cuts (208590549928640, 208959985835573))) = box27135_13_start := by decide +kernel

private def box27135_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_start.bind (run row27135Orientation.signs 12 0x21303210213032102130321021303210213064a9a0439041))).map Grid.toRows)
private def box27135_13_gram0_run0 : Option (Grid 12) := box27135_13_gram0_run0Rows.map Grid.ofRows
private theorem box27135_13_gram0_run0_eq : (box27135_13_start.bind (run row27135Orientation.signs 12 0x21303210213032102130321021303210213064a9a0439041)) = box27135_13_gram0_run0 := by decide +kernel

private theorem box27135_13_gram0_run : box27135_13_start.bind (run row27135Orientation.signs 12 0x21303210213032102130321021303210213064a9a0439041) = box27135_13_gram0_run0 :=
  box27135_13_gram0_run0_eq

private def box27135_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram0_run0 0 0 0 9 (-62626521416163) false).map Grid.toRows)
private def box27135_13_gram0_left : Option (Grid 12) := box27135_13_gram0_leftRows.map Grid.ofRows
private theorem box27135_13_gram0_left_eq : splitChild? row27135Orientation.signs box27135_13_gram0_run0 0 0 0 9 (-62626521416163) false = box27135_13_gram0_left := by decide +kernel

private def box27135_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram0_run0 0 0 0 9 (-62626521416163) true).map Grid.toRows)
private def box27135_13_gram0_right : Option (Grid 12) := box27135_13_gram0_rightRows.map Grid.ofRows
private theorem box27135_13_gram0_right_eq : splitChild? row27135Orientation.signs box27135_13_gram0_run0 0 0 0 9 (-62626521416163) true = box27135_13_gram0_right := by decide +kernel

private theorem box27135_13_gram1_run : box27135_13_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_13_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_13_gram0_left

private def box27135_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram0_left 0 0 4 6 (-103107571433115) false).map Grid.toRows)
private def box27135_13_gram1_left : Option (Grid 12) := box27135_13_gram1_leftRows.map Grid.ofRows
private theorem box27135_13_gram1_left_eq : splitChild? row27135Orientation.signs box27135_13_gram0_left 0 0 4 6 (-103107571433115) false = box27135_13_gram1_left := by decide +kernel

private def box27135_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram0_left 0 0 4 6 (-103107571433115) true).map Grid.toRows)
private def box27135_13_gram1_right : Option (Grid 12) := box27135_13_gram1_rightRows.map Grid.ofRows
private theorem box27135_13_gram1_right_eq : splitChild? row27135Orientation.signs box27135_13_gram0_left 0 0 4 6 (-103107571433115) true = box27135_13_gram1_right := by decide +kernel

private def box27135_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694))).map Grid.toRows)
private def box27135_13_gram2_run0 : Option (Grid 12) := box27135_13_gram2_run0Rows.map Grid.ofRows
private theorem box27135_13_gram2_run0_eq : (box27135_13_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694)) = box27135_13_gram2_run0 := by decide +kernel

private theorem box27135_13_gram2_run : box27135_13_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694) = box27135_13_gram2_run0 :=
  box27135_13_gram2_run0_eq

def box27135_13_gram2 : Tree 12 := .close 10 0x43213240214042a6429664a992a6a69464a9a694
private theorem box27135_13_gram2_checked : box27135_13_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram2_run (by decide +kernel)

private theorem box27135_13_gram3_run : box27135_13_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_13_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_13_gram1_right

private def box27135_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram1_right 0 0 0 9 (-111688681562363) false).map Grid.toRows)
private def box27135_13_gram3_left : Option (Grid 12) := box27135_13_gram3_leftRows.map Grid.ofRows
private theorem box27135_13_gram3_left_eq : splitChild? row27135Orientation.signs box27135_13_gram1_right 0 0 0 9 (-111688681562363) false = box27135_13_gram3_left := by decide +kernel

private def box27135_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram1_right 0 0 0 9 (-111688681562363) true).map Grid.toRows)
private def box27135_13_gram3_right : Option (Grid 12) := box27135_13_gram3_rightRows.map Grid.ofRows
private theorem box27135_13_gram3_right_eq : splitChild? row27135Orientation.signs box27135_13_gram1_right 0 0 0 9 (-111688681562363) true = box27135_13_gram3_right := by decide +kernel

private def box27135_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_13_gram4_run0 : Option (Grid 12) := box27135_13_gram4_run0Rows.map Grid.ofRows
private theorem box27135_13_gram4_run0_eq : (box27135_13_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_13_gram4_run0 := by decide +kernel

private theorem box27135_13_gram4_run : box27135_13_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_13_gram4_run0 :=
  box27135_13_gram4_run0_eq

private def box27135_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram4_run0 0 0 4 6 (-65394931767722) false).map Grid.toRows)
private def box27135_13_gram4_left : Option (Grid 12) := box27135_13_gram4_leftRows.map Grid.ofRows
private theorem box27135_13_gram4_left_eq : splitChild? row27135Orientation.signs box27135_13_gram4_run0 0 0 4 6 (-65394931767722) false = box27135_13_gram4_left := by decide +kernel

private def box27135_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram4_run0 0 0 4 6 (-65394931767722) true).map Grid.toRows)
private def box27135_13_gram4_right : Option (Grid 12) := box27135_13_gram4_rightRows.map Grid.ofRows
private theorem box27135_13_gram4_right_eq : splitChild? row27135Orientation.signs box27135_13_gram4_run0 0 0 4 6 (-65394931767722) true = box27135_13_gram4_right := by decide +kernel

private def box27135_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram4_left.bind (run row27135Orientation.signs 5 0xa193934092a6a6946140))).map Grid.toRows)
private def box27135_13_gram5_run0 : Option (Grid 12) := box27135_13_gram5_run0Rows.map Grid.ofRows
private theorem box27135_13_gram5_run0_eq : (box27135_13_gram4_left.bind (run row27135Orientation.signs 5 0xa193934092a6a6946140)) = box27135_13_gram5_run0 := by decide +kernel

private theorem box27135_13_gram5_run : box27135_13_gram4_left.bind (run row27135Orientation.signs 5 0xa193934092a6a6946140) = box27135_13_gram5_run0 :=
  box27135_13_gram5_run0_eq

private def box27135_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram5_run0 0 0 4 6 (-84251251600419) false).map Grid.toRows)
private def box27135_13_gram5_left : Option (Grid 12) := box27135_13_gram5_leftRows.map Grid.ofRows
private theorem box27135_13_gram5_left_eq : splitChild? row27135Orientation.signs box27135_13_gram5_run0 0 0 4 6 (-84251251600419) false = box27135_13_gram5_left := by decide +kernel

private def box27135_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram5_run0 0 0 4 6 (-84251251600419) true).map Grid.toRows)
private def box27135_13_gram5_right : Option (Grid 12) := box27135_13_gram5_rightRows.map Grid.ofRows
private theorem box27135_13_gram5_right_eq : splitChild? row27135Orientation.signs box27135_13_gram5_run0 0 0 4 6 (-84251251600419) true = box27135_13_gram5_right := by decide +kernel

private def box27135_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram5_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694))).map Grid.toRows)
private def box27135_13_gram6_run0 : Option (Grid 12) := box27135_13_gram6_run0Rows.map Grid.ofRows
private theorem box27135_13_gram6_run0_eq : (box27135_13_gram5_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694)) = box27135_13_gram6_run0 := by decide +kernel

private theorem box27135_13_gram6_run : box27135_13_gram5_left.bind (run row27135Orientation.signs 7 0x906260a4a062a264429692a6a694) = box27135_13_gram6_run0 :=
  box27135_13_gram6_run0_eq

def box27135_13_gram6 : Tree 12 := .close 7 0x906260a4a062a264429692a6a694
private theorem box27135_13_gram6_checked : box27135_13_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram6_run (by decide +kernel)

private def box27135_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram5_right.bind (run row27135Orientation.signs 20 0xa0323241423142a032a0a290a2602160a3404296a0946094a264906292a6429661a4a6946094a064))).map Grid.toRows)
private def box27135_13_gram7_run0 : Option (Grid 12) := box27135_13_gram7_run0Rows.map Grid.ofRows
private theorem box27135_13_gram7_run0_eq : (box27135_13_gram5_right.bind (run row27135Orientation.signs 20 0xa0323241423142a032a0a290a2602160a3404296a0946094a264906292a6429661a4a6946094a064)) = box27135_13_gram7_run0 := by decide +kernel

private theorem box27135_13_gram7_run : box27135_13_gram5_right.bind (run row27135Orientation.signs 20 0xa0323241423142a032a0a290a2602160a3404296a0946094a264906292a6429661a4a6946094a064) = box27135_13_gram7_run0 :=
  box27135_13_gram7_run0_eq

def box27135_13_gram7 : Tree 12 := .close 20 0xa0323241423142a032a0a290a2602160a3404296a0946094a264906292a6429661a4a6946094a064
private theorem box27135_13_gram7_checked : box27135_13_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram7_run (by decide +kernel)

def box27135_13_gram5 : Tree 12 := .split 5 0xa193934092a6a6946140 4 6 (-84251251600419) box27135_13_gram6 box27135_13_gram7
private theorem box27135_13_gram5_checked : box27135_13_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram5_run box27135_13_gram5_left_eq box27135_13_gram5_right_eq box27135_13_gram6_checked box27135_13_gram7_checked

private def box27135_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_13_gram8_run0 : Option (Grid 12) := box27135_13_gram8_run0Rows.map Grid.ofRows
private theorem box27135_13_gram8_run0_eq : (box27135_13_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_13_gram8_run0 := by decide +kernel

private theorem box27135_13_gram8_run : box27135_13_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_13_gram8_run0 :=
  box27135_13_gram8_run0_eq

private def box27135_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram8_run0 0 0 0 9 (-136219761635463) false).map Grid.toRows)
private def box27135_13_gram8_left : Option (Grid 12) := box27135_13_gram8_leftRows.map Grid.ofRows
private theorem box27135_13_gram8_left_eq : splitChild? row27135Orientation.signs box27135_13_gram8_run0 0 0 0 9 (-136219761635463) false = box27135_13_gram8_left := by decide +kernel

private def box27135_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram8_run0 0 0 0 9 (-136219761635463) true).map Grid.toRows)
private def box27135_13_gram8_right : Option (Grid 12) := box27135_13_gram8_rightRows.map Grid.ofRows
private theorem box27135_13_gram8_right_eq : splitChild? row27135Orientation.signs box27135_13_gram8_run0 0 0 0 9 (-136219761635463) true = box27135_13_gram8_right := by decide +kernel

private def box27135_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_13_gram9_run0 : Option (Grid 12) := box27135_13_gram9_run0Rows.map Grid.ofRows
private theorem box27135_13_gram9_run0_eq : (box27135_13_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_13_gram9_run0 := by decide +kernel

private theorem box27135_13_gram9_run : box27135_13_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_13_gram9_run0 :=
  box27135_13_gram9_run0_eq

def box27135_13_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_13_gram9_checked : box27135_13_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram9_run (by decide +kernel)

private def box27135_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram8_right.bind (run row27135Orientation.signs 3 0xa094a1939340))).map Grid.toRows)
private def box27135_13_gram10_run0 : Option (Grid 12) := box27135_13_gram10_run0Rows.map Grid.ofRows
private theorem box27135_13_gram10_run0_eq : (box27135_13_gram8_right.bind (run row27135Orientation.signs 3 0xa094a1939340)) = box27135_13_gram10_run0 := by decide +kernel

private theorem box27135_13_gram10_run : box27135_13_gram8_right.bind (run row27135Orientation.signs 3 0xa094a1939340) = box27135_13_gram10_run0 :=
  box27135_13_gram10_run0_eq

private def box27135_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram10_run0 0 0 4 6 (-46538611935025) false).map Grid.toRows)
private def box27135_13_gram10_left : Option (Grid 12) := box27135_13_gram10_leftRows.map Grid.ofRows
private theorem box27135_13_gram10_left_eq : splitChild? row27135Orientation.signs box27135_13_gram10_run0 0 0 4 6 (-46538611935025) false = box27135_13_gram10_left := by decide +kernel

private def box27135_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram10_run0 0 0 4 6 (-46538611935025) true).map Grid.toRows)
private def box27135_13_gram10_right : Option (Grid 12) := box27135_13_gram10_rightRows.map Grid.ofRows
private theorem box27135_13_gram10_right_eq : splitChild? row27135Orientation.signs box27135_13_gram10_run0 0 0 4 6 (-46538611935025) true = box27135_13_gram10_right := by decide +kernel

private def box27135_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram10_left.bind (run row27135Orientation.signs 5 0x91a4a140a06492a6a694))).map Grid.toRows)
private def box27135_13_gram11_run0 : Option (Grid 12) := box27135_13_gram11_run0Rows.map Grid.ofRows
private theorem box27135_13_gram11_run0_eq : (box27135_13_gram10_left.bind (run row27135Orientation.signs 5 0x91a4a140a06492a6a694)) = box27135_13_gram11_run0 := by decide +kernel

private theorem box27135_13_gram11_run : box27135_13_gram10_left.bind (run row27135Orientation.signs 5 0x91a4a140a06492a6a694) = box27135_13_gram11_run0 :=
  box27135_13_gram11_run0_eq

private def box27135_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram11_run0 0 0 0 9 (-123954221598913) false).map Grid.toRows)
private def box27135_13_gram11_left : Option (Grid 12) := box27135_13_gram11_leftRows.map Grid.ofRows
private theorem box27135_13_gram11_left_eq : splitChild? row27135Orientation.signs box27135_13_gram11_run0 0 0 0 9 (-123954221598913) false = box27135_13_gram11_left := by decide +kernel

private def box27135_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram11_run0 0 0 0 9 (-123954221598913) true).map Grid.toRows)
private def box27135_13_gram11_right : Option (Grid 12) := box27135_13_gram11_rightRows.map Grid.ofRows
private theorem box27135_13_gram11_right_eq : splitChild? row27135Orientation.signs box27135_13_gram11_run0 0 0 0 9 (-123954221598913) true = box27135_13_gram11_right := by decide +kernel

private def box27135_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram11_left.bind (run row27135Orientation.signs 2 0x20966094))).map Grid.toRows)
private def box27135_13_gram12_run0 : Option (Grid 12) := box27135_13_gram12_run0Rows.map Grid.ofRows
private theorem box27135_13_gram12_run0_eq : (box27135_13_gram11_left.bind (run row27135Orientation.signs 2 0x20966094)) = box27135_13_gram12_run0 := by decide +kernel

private theorem box27135_13_gram12_run : box27135_13_gram11_left.bind (run row27135Orientation.signs 2 0x20966094) = box27135_13_gram12_run0 :=
  box27135_13_gram12_run0_eq

def box27135_13_gram12 : Tree 12 := .close 2 0x20966094
private theorem box27135_13_gram12_checked : box27135_13_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram12_run (by decide +kernel)

private def box27135_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram11_right.bind (run row27135Orientation.signs 32 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a26392535391509152613250631052b665a461a495a365a3a193549153915091526121609140631065a491a461a495a350a3a193539154a0a340a14091a46394a09495a3a19353919340))).map Grid.toRows)
private def box27135_13_gram13_run0 : Option (Grid 12) := box27135_13_gram13_run0Rows.map Grid.ofRows
private theorem box27135_13_gram13_run0_eq : (box27135_13_gram11_right.bind (run row27135Orientation.signs 32 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a26392535391509152613250631052b665a461a495a365a3a193549153915091526121609140631065a491a461a495a350a3a193539154a0a340a14091a46394a09495a3a19353919340)) = box27135_13_gram13_run0 := by decide +kernel

private def box27135_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram13_run0.bind (run row27135Orientation.signs 21 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a2639253539150915261))).map Grid.toRows)
private def box27135_13_gram13_run32 : Option (Grid 12) := box27135_13_gram13_run32Rows.map Grid.ofRows
private theorem box27135_13_gram13_run32_eq : (box27135_13_gram13_run0.bind (run row27135Orientation.signs 21 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a2639253539150915261)) = box27135_13_gram13_run32 := by decide +kernel

private theorem box27135_13_gram13_run : box27135_13_gram11_right.bind (run row27135Orientation.signs 53 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a26392535391509152613250631052b665a461a495a365a3a193549153915091526121609140631065a491a461a495a350a3a193539154a0a340a14091a46394a09495a3a19353919340) = box27135_13_gram13_run32 :=
  run_from_eq row27135Orientation.signs 32 21 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a26392535391509152613250631052b665a461a495a365a3a193549153915091526121609140631065a491a461a495a350a3a193539154a0a340a14091a46394a09495a3a19353919340 box27135_13_gram13_run0_eq (box27135_13_gram13_run32_eq)

def box27135_13_gram13 : Tree 12 := .close 53 0xa076a094609470649062706276426042423192503250213052b642a6429665a3a26392535391509152613250631052b665a461a495a365a3a193549153915091526121609140631065a491a461a495a350a3a193539154a0a340a14091a46394a09495a3a19353919340
private theorem box27135_13_gram13_checked : box27135_13_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram13_run (by decide +kernel)

def box27135_13_gram11 : Tree 12 := .split 5 0x91a4a140a06492a6a694 0 9 (-123954221598913) box27135_13_gram12 box27135_13_gram13
private theorem box27135_13_gram11_checked : box27135_13_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram11_run box27135_13_gram11_left_eq box27135_13_gram11_right_eq box27135_13_gram12_checked box27135_13_gram13_checked

private def box27135_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram10_right.bind (run row27135Orientation.signs 8 0x2096923132102160614061a4a6946094))).map Grid.toRows)
private def box27135_13_gram14_run0 : Option (Grid 12) := box27135_13_gram14_run0Rows.map Grid.ofRows
private theorem box27135_13_gram14_run0_eq : (box27135_13_gram10_right.bind (run row27135Orientation.signs 8 0x2096923132102160614061a4a6946094)) = box27135_13_gram14_run0 := by decide +kernel

private theorem box27135_13_gram14_run : box27135_13_gram10_right.bind (run row27135Orientation.signs 8 0x2096923132102160614061a4a6946094) = box27135_13_gram14_run0 :=
  box27135_13_gram14_run0_eq

def box27135_13_gram14 : Tree 12 := .close 8 0x2096923132102160614061a4a6946094
private theorem box27135_13_gram14_checked : box27135_13_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram14_run (by decide +kernel)

def box27135_13_gram10 : Tree 12 := .split 3 0xa094a1939340 4 6 (-46538611935025) box27135_13_gram11 box27135_13_gram14
private theorem box27135_13_gram10_checked : box27135_13_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram10_run box27135_13_gram10_left_eq box27135_13_gram10_right_eq box27135_13_gram11_checked box27135_13_gram14_checked

def box27135_13_gram8 : Tree 12 := .split 2 0x61946094 0 9 (-136219761635463) box27135_13_gram9 box27135_13_gram10
private theorem box27135_13_gram8_checked : box27135_13_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram8_run box27135_13_gram8_left_eq box27135_13_gram8_right_eq box27135_13_gram9_checked box27135_13_gram10_checked

def box27135_13_gram4 : Tree 12 := .split 1 0x6094 4 6 (-65394931767722) box27135_13_gram5 box27135_13_gram8
private theorem box27135_13_gram4_checked : box27135_13_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram4_run box27135_13_gram4_left_eq box27135_13_gram4_right_eq box27135_13_gram5_checked box27135_13_gram8_checked

private def box27135_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094))).map Grid.toRows)
private def box27135_13_gram15_run0 : Option (Grid 12) := box27135_13_gram15_run0Rows.map Grid.ofRows
private theorem box27135_13_gram15_run0_eq : (box27135_13_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094)) = box27135_13_gram15_run0 := by decide +kernel

private theorem box27135_13_gram15_run : box27135_13_gram3_right.bind (run row27135Orientation.signs 2 0x50a4a094) = box27135_13_gram15_run0 :=
  box27135_13_gram15_run0_eq

private def box27135_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram15_run0 0 0 4 6 (-65394931767722) false).map Grid.toRows)
private def box27135_13_gram15_left : Option (Grid 12) := box27135_13_gram15_leftRows.map Grid.ofRows
private theorem box27135_13_gram15_left_eq : splitChild? row27135Orientation.signs box27135_13_gram15_run0 0 0 4 6 (-65394931767722) false = box27135_13_gram15_left := by decide +kernel

private def box27135_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram15_run0 0 0 4 6 (-65394931767722) true).map Grid.toRows)
private def box27135_13_gram15_right : Option (Grid 12) := box27135_13_gram15_rightRows.map Grid.ofRows
private theorem box27135_13_gram15_right_eq : splitChild? row27135Orientation.signs box27135_13_gram15_run0 0 0 4 6 (-65394931767722) true = box27135_13_gram15_right := by decide +kernel

private def box27135_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram15_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_13_gram16_run0 : Option (Grid 12) := box27135_13_gram16_run0Rows.map Grid.ofRows
private theorem box27135_13_gram16_run0_eq : (box27135_13_gram15_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_13_gram16_run0 := by decide +kernel

private theorem box27135_13_gram16_run : box27135_13_gram15_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_13_gram16_run0 :=
  box27135_13_gram16_run0_eq

private def box27135_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram16_run0 0 0 0 9 (-87157601489263) false).map Grid.toRows)
private def box27135_13_gram16_left : Option (Grid 12) := box27135_13_gram16_leftRows.map Grid.ofRows
private theorem box27135_13_gram16_left_eq : splitChild? row27135Orientation.signs box27135_13_gram16_run0 0 0 0 9 (-87157601489263) false = box27135_13_gram16_left := by decide +kernel

private def box27135_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram16_run0 0 0 0 9 (-87157601489263) true).map Grid.toRows)
private def box27135_13_gram16_right : Option (Grid 12) := box27135_13_gram16_rightRows.map Grid.ofRows
private theorem box27135_13_gram16_right_eq : splitChild? row27135Orientation.signs box27135_13_gram16_run0 0 0 0 9 (-87157601489263) true = box27135_13_gram16_right := by decide +kernel

private def box27135_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140))).map Grid.toRows)
private def box27135_13_gram17_run0 : Option (Grid 12) := box27135_13_gram17_run0Rows.map Grid.ofRows
private theorem box27135_13_gram17_run0_eq : (box27135_13_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140)) = box27135_13_gram17_run0 := by decide +kernel

private theorem box27135_13_gram17_run : box27135_13_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140) = box27135_13_gram17_run0 :=
  box27135_13_gram17_run0_eq

private def box27135_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram17_run0 0 0 4 6 (-84251251600419) false).map Grid.toRows)
private def box27135_13_gram17_left : Option (Grid 12) := box27135_13_gram17_leftRows.map Grid.ofRows
private theorem box27135_13_gram17_left_eq : splitChild? row27135Orientation.signs box27135_13_gram17_run0 0 0 4 6 (-84251251600419) false = box27135_13_gram17_left := by decide +kernel

private def box27135_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram17_run0 0 0 4 6 (-84251251600419) true).map Grid.toRows)
private def box27135_13_gram17_right : Option (Grid 12) := box27135_13_gram17_rightRows.map Grid.ofRows
private theorem box27135_13_gram17_right_eq : splitChild? row27135Orientation.signs box27135_13_gram17_run0 0 0 4 6 (-84251251600419) true = box27135_13_gram17_right := by decide +kernel

private def box27135_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram17_left.bind (run row27135Orientation.signs 16 0xa09770a697a476a46094a07460747042742070a997a642a6429676a460a4a694))).map Grid.toRows)
private def box27135_13_gram18_run0 : Option (Grid 12) := box27135_13_gram18_run0Rows.map Grid.ofRows
private theorem box27135_13_gram18_run0_eq : (box27135_13_gram17_left.bind (run row27135Orientation.signs 16 0xa09770a697a476a46094a07460747042742070a997a642a6429676a460a4a694)) = box27135_13_gram18_run0 := by decide +kernel

private theorem box27135_13_gram18_run : box27135_13_gram17_left.bind (run row27135Orientation.signs 16 0xa09770a697a476a46094a07460747042742070a997a642a6429676a460a4a694) = box27135_13_gram18_run0 :=
  box27135_13_gram18_run0_eq

def box27135_13_gram18 : Tree 12 := .close 16 0xa09770a697a476a46094a07460747042742070a997a642a6429676a460a4a694
private theorem box27135_13_gram18_checked : box27135_13_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram18_run (by decide +kernel)

private def box27135_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram17_right.bind (run row27135Orientation.signs 12 0x7640762060946074906270a997a692a676a4a69460946043))).map Grid.toRows)
private def box27135_13_gram19_run0 : Option (Grid 12) := box27135_13_gram19_run0Rows.map Grid.ofRows
private theorem box27135_13_gram19_run0_eq : (box27135_13_gram17_right.bind (run row27135Orientation.signs 12 0x7640762060946074906270a997a692a676a4a69460946043)) = box27135_13_gram19_run0 := by decide +kernel

private theorem box27135_13_gram19_run : box27135_13_gram17_right.bind (run row27135Orientation.signs 12 0x7640762060946074906270a997a692a676a4a69460946043) = box27135_13_gram19_run0 :=
  box27135_13_gram19_run0_eq

def box27135_13_gram19 : Tree 12 := .close 12 0x7640762060946074906270a997a692a676a4a69460946043
private theorem box27135_13_gram19_checked : box27135_13_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram19_run (by decide +kernel)

def box27135_13_gram17 : Tree 12 := .split 5 0x639493409310a0949140 4 6 (-84251251600419) box27135_13_gram18 box27135_13_gram19
private theorem box27135_13_gram17_checked : box27135_13_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram17_run box27135_13_gram17_left_eq box27135_13_gram17_right_eq box27135_13_gram18_checked box27135_13_gram19_checked

private def box27135_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram16_right.bind (run row27135Orientation.signs 20 0xa672a231216032507640a1406140521052b665a46094706461436043504154a06394a09493409310))).map Grid.toRows)
private def box27135_13_gram20_run0 : Option (Grid 12) := box27135_13_gram20_run0Rows.map Grid.ofRows
private theorem box27135_13_gram20_run0_eq : (box27135_13_gram16_right.bind (run row27135Orientation.signs 20 0xa672a231216032507640a1406140521052b665a46094706461436043504154a06394a09493409310)) = box27135_13_gram20_run0 := by decide +kernel

private theorem box27135_13_gram20_run : box27135_13_gram16_right.bind (run row27135Orientation.signs 20 0xa672a231216032507640a1406140521052b665a46094706461436043504154a06394a09493409310) = box27135_13_gram20_run0 :=
  box27135_13_gram20_run0_eq

def box27135_13_gram20 : Tree 12 := .close 20 0xa672a231216032507640a1406140521052b665a46094706461436043504154a06394a09493409310
private theorem box27135_13_gram20_checked : box27135_13_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram20_run (by decide +kernel)

def box27135_13_gram16 : Tree 12 := .split 2 0x92a6a694 0 9 (-87157601489263) box27135_13_gram17 box27135_13_gram20
private theorem box27135_13_gram16_checked : box27135_13_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram16_run box27135_13_gram16_left_eq box27135_13_gram16_right_eq box27135_13_gram17_checked box27135_13_gram20_checked

private theorem box27135_13_gram21_run : box27135_13_gram15_right.bind (run row27135Orientation.signs 0 0x0) = box27135_13_gram15_right :=
  run_from_zero row27135Orientation.signs 0 box27135_13_gram15_right

private def box27135_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram15_right 0 0 0 9 (-87157601489263) false).map Grid.toRows)
private def box27135_13_gram21_left : Option (Grid 12) := box27135_13_gram21_leftRows.map Grid.ofRows
private theorem box27135_13_gram21_left_eq : splitChild? row27135Orientation.signs box27135_13_gram15_right 0 0 0 9 (-87157601489263) false = box27135_13_gram21_left := by decide +kernel

private def box27135_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram15_right 0 0 0 9 (-87157601489263) true).map Grid.toRows)
private def box27135_13_gram21_right : Option (Grid 12) := box27135_13_gram21_rightRows.map Grid.ofRows
private theorem box27135_13_gram21_right_eq : splitChild? row27135Orientation.signs box27135_13_gram15_right 0 0 0 9 (-87157601489263) true = box27135_13_gram21_right := by decide +kernel

private def box27135_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram21_left.bind (run row27135Orientation.signs 9 0x54a0934093105210a0945391509193409140))).map Grid.toRows)
private def box27135_13_gram22_run0 : Option (Grid 12) := box27135_13_gram22_run0Rows.map Grid.ofRows
private theorem box27135_13_gram22_run0_eq : (box27135_13_gram21_left.bind (run row27135Orientation.signs 9 0x54a0934093105210a0945391509193409140)) = box27135_13_gram22_run0 := by decide +kernel

private theorem box27135_13_gram22_run : box27135_13_gram21_left.bind (run row27135Orientation.signs 9 0x54a0934093105210a0945391509193409140) = box27135_13_gram22_run0 :=
  box27135_13_gram22_run0_eq

private def box27135_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram22_run0 0 0 4 6 (-46538611935025) false).map Grid.toRows)
private def box27135_13_gram22_left : Option (Grid 12) := box27135_13_gram22_leftRows.map Grid.ofRows
private theorem box27135_13_gram22_left_eq : splitChild? row27135Orientation.signs box27135_13_gram22_run0 0 0 4 6 (-46538611935025) false = box27135_13_gram22_left := by decide +kernel

private def box27135_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram22_run0 0 0 4 6 (-46538611935025) true).map Grid.toRows)
private def box27135_13_gram22_right : Option (Grid 12) := box27135_13_gram22_rightRows.map Grid.ofRows
private theorem box27135_13_gram22_right_eq : splitChild? row27135Orientation.signs box27135_13_gram22_run0 0 0 4 6 (-46538611935025) true = box27135_13_gram22_right := by decide +kernel

private def box27135_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram22_left.bind (run row27135Orientation.signs 19 0x6420607476424231423021303250521052b6429665a32130a364325052b692a665a4a6946394))).map Grid.toRows)
private def box27135_13_gram23_run0 : Option (Grid 12) := box27135_13_gram23_run0Rows.map Grid.ofRows
private theorem box27135_13_gram23_run0_eq : (box27135_13_gram22_left.bind (run row27135Orientation.signs 19 0x6420607476424231423021303250521052b6429665a32130a364325052b692a665a4a6946394)) = box27135_13_gram23_run0 := by decide +kernel

private theorem box27135_13_gram23_run : box27135_13_gram22_left.bind (run row27135Orientation.signs 19 0x6420607476424231423021303250521052b6429665a32130a364325052b692a665a4a6946394) = box27135_13_gram23_run0 :=
  box27135_13_gram23_run0_eq

def box27135_13_gram23 : Tree 12 := .close 19 0x6420607476424231423021303250521052b6429665a32130a364325052b692a665a4a6946394
private theorem box27135_13_gram23_checked : box27135_13_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram23_run (by decide +kernel)

private def box27135_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram22_right.bind (run row27135Orientation.signs 2 0x70626094))).map Grid.toRows)
private def box27135_13_gram24_run0 : Option (Grid 12) := box27135_13_gram24_run0Rows.map Grid.ofRows
private theorem box27135_13_gram24_run0_eq : (box27135_13_gram22_right.bind (run row27135Orientation.signs 2 0x70626094)) = box27135_13_gram24_run0 := by decide +kernel

private theorem box27135_13_gram24_run : box27135_13_gram22_right.bind (run row27135Orientation.signs 2 0x70626094) = box27135_13_gram24_run0 :=
  box27135_13_gram24_run0_eq

private def box27135_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram24_run0 0 0 0 9 (-99423141525813) false).map Grid.toRows)
private def box27135_13_gram24_left : Option (Grid 12) := box27135_13_gram24_leftRows.map Grid.ofRows
private theorem box27135_13_gram24_left_eq : splitChild? row27135Orientation.signs box27135_13_gram24_run0 0 0 0 9 (-99423141525813) false = box27135_13_gram24_left := by decide +kernel

private def box27135_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram24_run0 0 0 0 9 (-99423141525813) true).map Grid.toRows)
private def box27135_13_gram24_right : Option (Grid 12) := box27135_13_gram24_rightRows.map Grid.ofRows
private theorem box27135_13_gram24_right_eq : splitChild? row27135Orientation.signs box27135_13_gram24_run0 0 0 0 9 (-99423141525813) true = box27135_13_gram24_right := by decide +kernel

private def box27135_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram24_left.bind (run row27135Orientation.signs 32 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5b06495a370a353916590b4507540521073a5b0645091543154a0b450754095a353915091543195a3b0a3b463b0627062539170a4a3946394a094609493409140))).map Grid.toRows)
private def box27135_13_gram25_run0 : Option (Grid 12) := box27135_13_gram25_run0Rows.map Grid.ofRows
private theorem box27135_13_gram25_run0_eq : (box27135_13_gram24_left.bind (run row27135Orientation.signs 32 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5b06495a370a353916590b4507540521073a5b0645091543154a0b450754095a353915091543195a3b0a3b463b0627062539170a4a3946394a094609493409140)) = box27135_13_gram25_run0 := by decide +kernel

private def box27135_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram25_run0.bind (run row27135Orientation.signs 32 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5))).map Grid.toRows)
private def box27135_13_gram25_run32 : Option (Grid 12) := box27135_13_gram25_run32Rows.map Grid.ofRows
private theorem box27135_13_gram25_run32_eq : (box27135_13_gram25_run0.bind (run row27135Orientation.signs 32 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5)) = box27135_13_gram25_run32 := by decide +kernel

private def box27135_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram25_run32.bind (run row27135Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27135_13_gram25_run64 : Option (Grid 12) := box27135_13_gram25_run64Rows.map Grid.ofRows
private theorem box27135_13_gram25_run64_eq : (box27135_13_gram25_run32.bind (run row27135Orientation.signs 1 0x9062)) = box27135_13_gram25_run64 := by decide +kernel

private theorem box27135_13_gram25_run : box27135_13_gram24_left.bind (run row27135Orientation.signs 65 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5b06495a370a353916590b4507540521073a5b0645091543154a0b450754095a353915091543195a3b0a3b463b0627062539170a4a3946394a094609493409140) = box27135_13_gram25_run64 :=
  run_from_eq row27135Orientation.signs 32 33 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5b06495a370a353916590b4507540521073a5b0645091543154a0b450754095a353915091543195a3b0a3b463b0627062539170a4a3946394a094609493409140 box27135_13_gram25_run0_eq (run_from_eq row27135Orientation.signs 32 1 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5 box27135_13_gram25_run32_eq (box27135_13_gram25_run64_eq))

def box27135_13_gram25 : Tree 12 := .close 65 0x906292709760976470649253706252b07640762052b6b296b064706495a370a392537062539152b06590b4507620b29673a5b06470a39253b950b450754052b673a5b06495a370a353916590b4507540521073a5b0645091543154a0b450754095a353915091543195a3b0a3b463b0627062539170a4a3946394a094609493409140
private theorem box27135_13_gram25_checked : box27135_13_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram25_run (by decide +kernel)

private def box27135_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram24_right.bind (run row27135Orientation.signs 24 0x764060727062607470646072764076207064607276207064607276207064762070647620706476207064762070a4a094))).map Grid.toRows)
private def box27135_13_gram26_run0 : Option (Grid 12) := box27135_13_gram26_run0Rows.map Grid.ofRows
private theorem box27135_13_gram26_run0_eq : (box27135_13_gram24_right.bind (run row27135Orientation.signs 24 0x764060727062607470646072764076207064607276207064607276207064762070647620706476207064762070a4a094)) = box27135_13_gram26_run0 := by decide +kernel

private theorem box27135_13_gram26_run : box27135_13_gram24_right.bind (run row27135Orientation.signs 24 0x764060727062607470646072764076207064607276207064607276207064762070647620706476207064762070a4a094) = box27135_13_gram26_run0 :=
  box27135_13_gram26_run0_eq

def box27135_13_gram26 : Tree 12 := .close 24 0x764060727062607470646072764076207064607276207064607276207064762070647620706476207064762070a4a094
private theorem box27135_13_gram26_checked : box27135_13_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram26_run (by decide +kernel)

def box27135_13_gram24 : Tree 12 := .split 2 0x70626094 0 9 (-99423141525813) box27135_13_gram25 box27135_13_gram26
private theorem box27135_13_gram24_checked : box27135_13_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram24_run box27135_13_gram24_left_eq box27135_13_gram24_right_eq box27135_13_gram25_checked box27135_13_gram26_checked

def box27135_13_gram22 : Tree 12 := .split 9 0x54a0934093105210a0945391509193409140 4 6 (-46538611935025) box27135_13_gram23 box27135_13_gram24
private theorem box27135_13_gram22_checked : box27135_13_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram22_run box27135_13_gram22_left_eq box27135_13_gram22_right_eq box27135_13_gram23_checked box27135_13_gram24_checked

private def box27135_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram21_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094))).map Grid.toRows)
private def box27135_13_gram27_run0 : Option (Grid 12) := box27135_13_gram27_run0Rows.map Grid.ofRows
private theorem box27135_13_gram27_run0_eq : (box27135_13_gram21_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094)) = box27135_13_gram27_run0 := by decide +kernel

private theorem box27135_13_gram27_run : box27135_13_gram21_right.bind (run row27135Orientation.signs 4 0x5210504154a0a094) = box27135_13_gram27_run0 :=
  box27135_13_gram27_run0_eq

private def box27135_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram27_run0 0 0 4 6 (-46538611935025) false).map Grid.toRows)
private def box27135_13_gram27_left : Option (Grid 12) := box27135_13_gram27_leftRows.map Grid.ofRows
private theorem box27135_13_gram27_left_eq : splitChild? row27135Orientation.signs box27135_13_gram27_run0 0 0 4 6 (-46538611935025) false = box27135_13_gram27_left := by decide +kernel

private def box27135_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram27_run0 0 0 4 6 (-46538611935025) true).map Grid.toRows)
private def box27135_13_gram27_right : Option (Grid 12) := box27135_13_gram27_rightRows.map Grid.ofRows
private theorem box27135_13_gram27_right_eq : splitChild? row27135Orientation.signs box27135_13_gram27_run0 0 0 4 6 (-46538611935025) true = box27135_13_gram27_right := by decide +kernel

private def box27135_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram27_left.bind (run row27135Orientation.signs 13 0x70424231214042302130429670649250325060a952b665a4a694))).map Grid.toRows)
private def box27135_13_gram28_run0 : Option (Grid 12) := box27135_13_gram28_run0Rows.map Grid.ofRows
private theorem box27135_13_gram28_run0_eq : (box27135_13_gram27_left.bind (run row27135Orientation.signs 13 0x70424231214042302130429670649250325060a952b665a4a694)) = box27135_13_gram28_run0 := by decide +kernel

private theorem box27135_13_gram28_run : box27135_13_gram27_left.bind (run row27135Orientation.signs 13 0x70424231214042302130429670649250325060a952b665a4a694) = box27135_13_gram28_run0 :=
  box27135_13_gram28_run0_eq

def box27135_13_gram28 : Tree 12 := .close 13 0x70424231214042302130429670649250325060a952b665a4a694
private theorem box27135_13_gram28_checked : box27135_13_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram28_run (by decide +kernel)

private def box27135_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram27_right.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_13_gram29_run0 : Option (Grid 12) := box27135_13_gram29_run0Rows.map Grid.ofRows
private theorem box27135_13_gram29_run0_eq : (box27135_13_gram27_right.bind (run row27135Orientation.signs 1 0xa694)) = box27135_13_gram29_run0 := by decide +kernel

private theorem box27135_13_gram29_run : box27135_13_gram27_right.bind (run row27135Orientation.signs 1 0xa694) = box27135_13_gram29_run0 :=
  box27135_13_gram29_run0_eq

private def box27135_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram29_run0 0 0 0 9 (-74892061452713) false).map Grid.toRows)
private def box27135_13_gram29_left : Option (Grid 12) := box27135_13_gram29_leftRows.map Grid.ofRows
private theorem box27135_13_gram29_left_eq : splitChild? row27135Orientation.signs box27135_13_gram29_run0 0 0 0 9 (-74892061452713) false = box27135_13_gram29_left := by decide +kernel

private def box27135_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram29_run0 0 0 0 9 (-74892061452713) true).map Grid.toRows)
private def box27135_13_gram29_right : Option (Grid 12) := box27135_13_gram29_rightRows.map Grid.ofRows
private theorem box27135_13_gram29_right_eq : splitChild? row27135Orientation.signs box27135_13_gram29_run0 0 0 0 9 (-74892061452713) true = box27135_13_gram29_right := by decide +kernel

private def box27135_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram29_left.bind (run row27135Orientation.signs 9 0x521070a4a394a09460945091934091409310))).map Grid.toRows)
private def box27135_13_gram30_run0 : Option (Grid 12) := box27135_13_gram30_run0Rows.map Grid.ofRows
private theorem box27135_13_gram30_run0_eq : (box27135_13_gram29_left.bind (run row27135Orientation.signs 9 0x521070a4a394a09460945091934091409310)) = box27135_13_gram30_run0 := by decide +kernel

private theorem box27135_13_gram30_run : box27135_13_gram29_left.bind (run row27135Orientation.signs 9 0x521070a4a394a09460945091934091409310) = box27135_13_gram30_run0 :=
  box27135_13_gram30_run0_eq

private def box27135_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram30_run0 0 0 4 6 (-37110452018677) false).map Grid.toRows)
private def box27135_13_gram30_left : Option (Grid 12) := box27135_13_gram30_leftRows.map Grid.ofRows
private theorem box27135_13_gram30_left_eq : splitChild? row27135Orientation.signs box27135_13_gram30_run0 0 0 4 6 (-37110452018677) false = box27135_13_gram30_left := by decide +kernel

private def box27135_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram30_run0 0 0 4 6 (-37110452018677) true).map Grid.toRows)
private def box27135_13_gram30_right : Option (Grid 12) := box27135_13_gram30_rightRows.map Grid.ofRows
private theorem box27135_13_gram30_right_eq : splitChild? row27135Orientation.signs box27135_13_gram30_run0 0 0 4 6 (-37110452018677) true = box27135_13_gram30_right := by decide +kernel

private def box27135_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram30_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694))).map Grid.toRows)
private def box27135_13_gram31_run0 : Option (Grid 12) := box27135_13_gram31_run0Rows.map Grid.ofRows
private theorem box27135_13_gram31_run0_eq : (box27135_13_gram30_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694)) = box27135_13_gram31_run0 := by decide +kernel

private theorem box27135_13_gram31_run : box27135_13_gram30_left.bind (run row27135Orientation.signs 6 0x9062925060a952b665a4a694) = box27135_13_gram31_run0 :=
  box27135_13_gram31_run0_eq

def box27135_13_gram31 : Tree 12 := .close 6 0x9062925060a952b665a4a694
private theorem box27135_13_gram31_checked : box27135_13_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram31_run (by decide +kernel)

private def box27135_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram30_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094))).map Grid.toRows)
private def box27135_13_gram32_run0 : Option (Grid 12) := box27135_13_gram32_run0Rows.map Grid.ofRows
private theorem box27135_13_gram32_run0_eq : (box27135_13_gram30_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094)) = box27135_13_gram32_run0 := by decide +kernel

private theorem box27135_13_gram32_run : box27135_13_gram30_right.bind (run row27135Orientation.signs 11 0xa0727064a26370623250762052b665a4a69463946094) = box27135_13_gram32_run0 :=
  box27135_13_gram32_run0_eq

def box27135_13_gram32 : Tree 12 := .close 11 0xa0727064a26370623250762052b665a4a69463946094
private theorem box27135_13_gram32_checked : box27135_13_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram32_run (by decide +kernel)

def box27135_13_gram30 : Tree 12 := .split 9 0x521070a4a394a09460945091934091409310 4 6 (-37110452018677) box27135_13_gram31 box27135_13_gram32
private theorem box27135_13_gram30_checked : box27135_13_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram30_run box27135_13_gram30_left_eq box27135_13_gram30_right_eq box27135_13_gram31_checked box27135_13_gram32_checked

private def box27135_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram29_right.bind (run row27135Orientation.signs 18 0x90a4a072a2313250a1402130a195509195a03250521052b665a4504154a070a4a0949140))).map Grid.toRows)
private def box27135_13_gram33_run0 : Option (Grid 12) := box27135_13_gram33_run0Rows.map Grid.ofRows
private theorem box27135_13_gram33_run0_eq : (box27135_13_gram29_right.bind (run row27135Orientation.signs 18 0x90a4a072a2313250a1402130a195509195a03250521052b665a4504154a070a4a0949140)) = box27135_13_gram33_run0 := by decide +kernel

private theorem box27135_13_gram33_run : box27135_13_gram29_right.bind (run row27135Orientation.signs 18 0x90a4a072a2313250a1402130a195509195a03250521052b665a4504154a070a4a0949140) = box27135_13_gram33_run0 :=
  box27135_13_gram33_run0_eq

def box27135_13_gram33 : Tree 12 := .close 18 0x90a4a072a2313250a1402130a195509195a03250521052b665a4504154a070a4a0949140
private theorem box27135_13_gram33_checked : box27135_13_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram33_run (by decide +kernel)

def box27135_13_gram29 : Tree 12 := .split 1 0xa694 0 9 (-74892061452713) box27135_13_gram30 box27135_13_gram33
private theorem box27135_13_gram29_checked : box27135_13_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram29_run box27135_13_gram29_left_eq box27135_13_gram29_right_eq box27135_13_gram30_checked box27135_13_gram33_checked

def box27135_13_gram27 : Tree 12 := .split 4 0x5210504154a0a094 4 6 (-46538611935025) box27135_13_gram28 box27135_13_gram29
private theorem box27135_13_gram27_checked : box27135_13_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram27_run box27135_13_gram27_left_eq box27135_13_gram27_right_eq box27135_13_gram28_checked box27135_13_gram29_checked

def box27135_13_gram21 : Tree 12 := .split 0 0x0 0 9 (-87157601489263) box27135_13_gram22 box27135_13_gram27
private theorem box27135_13_gram21_checked : box27135_13_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram21_run box27135_13_gram21_left_eq box27135_13_gram21_right_eq box27135_13_gram22_checked box27135_13_gram27_checked

def box27135_13_gram15 : Tree 12 := .split 2 0x50a4a094 4 6 (-65394931767722) box27135_13_gram16 box27135_13_gram21
private theorem box27135_13_gram15_checked : box27135_13_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram15_run box27135_13_gram15_left_eq box27135_13_gram15_right_eq box27135_13_gram16_checked box27135_13_gram21_checked

def box27135_13_gram3 : Tree 12 := .split 0 0x0 0 9 (-111688681562363) box27135_13_gram4 box27135_13_gram15
private theorem box27135_13_gram3_checked : box27135_13_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram3_run box27135_13_gram3_left_eq box27135_13_gram3_right_eq box27135_13_gram4_checked box27135_13_gram15_checked

def box27135_13_gram1 : Tree 12 := .split 0 0x0 4 6 (-103107571433115) box27135_13_gram2 box27135_13_gram3
private theorem box27135_13_gram1_checked : box27135_13_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_13_gram1_run box27135_13_gram1_left_eq box27135_13_gram1_right_eq box27135_13_gram2_checked box27135_13_gram3_checked

private def box27135_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535041549090a5a09490a5a0945041549090a5a0945091))).map Grid.toRows)
private def box27135_13_gram34_run0 : Option (Grid 12) := box27135_13_gram34_run0Rows.map Grid.ofRows
private theorem box27135_13_gram34_run0_eq : (box27135_13_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535041549090a5a09490a5a0945041549090a5a0945091)) = box27135_13_gram34_run0 := by decide +kernel

private def box27135_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram34_run0.bind (run row27135Orientation.signs 31 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0))).map Grid.toRows)
private def box27135_13_gram34_run32 : Option (Grid 12) := box27135_13_gram34_run32Rows.map Grid.ofRows
private theorem box27135_13_gram34_run32_eq : (box27135_13_gram34_run0.bind (run row27135Orientation.signs 31 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0)) = box27135_13_gram34_run32 := by decide +kernel

private theorem box27135_13_gram34_run : box27135_13_gram0_right.bind (run row27135Orientation.signs 63 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535041549090a5a09490a5a0945041549090a5a0945091) = box27135_13_gram34_run32 :=
  run_from_eq row27135Orientation.signs 32 31 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535041549090a5a09490a5a0945041549090a5a0945091 box27135_13_gram34_run0_eq (box27135_13_gram34_run32_eq)

private def box27135_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram34_run32 0 0 4 6 (-103107571433115) false).map Grid.toRows)
private def box27135_13_gram34_left : Option (Grid 12) := box27135_13_gram34_leftRows.map Grid.ofRows
private theorem box27135_13_gram34_left_eq : splitChild? row27135Orientation.signs box27135_13_gram34_run32 0 0 4 6 (-103107571433115) false = box27135_13_gram34_left := by decide +kernel

private def box27135_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_13_gram34_run32 0 0 4 6 (-103107571433115) true).map Grid.toRows)
private def box27135_13_gram34_right : Option (Grid 12) := box27135_13_gram34_rightRows.map Grid.ofRows
private theorem box27135_13_gram34_right_eq : splitChild? row27135Orientation.signs box27135_13_gram34_run32 0 0 4 6 (-103107571433115) true = box27135_13_gram34_right := by decide +kernel

private def box27135_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram34_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_13_gram35_run0 : Option (Grid 12) := box27135_13_gram35_run0Rows.map Grid.ofRows
private theorem box27135_13_gram35_run0_eq : (box27135_13_gram34_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_13_gram35_run0 := by decide +kernel

private theorem box27135_13_gram35_run : box27135_13_gram34_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_13_gram35_run0 :=
  box27135_13_gram35_run0_eq

def box27135_13_gram35 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_13_gram35_checked : box27135_13_gram35.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27135_13_gram35_run (by decide +kernel)

private def box27135_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram34_right.bind (run row27135Orientation.signs 32 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954090a5a094504195a05490954090a5a094a0535341504195a054909540))).map Grid.toRows)
private def box27135_13_gram36_run0 : Option (Grid 12) := box27135_13_gram36_run0Rows.map Grid.ofRows
private theorem box27135_13_gram36_run0_eq : (box27135_13_gram34_right.bind (run row27135Orientation.signs 32 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954090a5a094504195a05490954090a5a094a0535341504195a054909540)) = box27135_13_gram36_run0 := by decide +kernel

private def box27135_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_13_gram36_run0.bind (run row27135Orientation.signs 7 0xa095a09495a0954050a990a5a095))).map Grid.toRows)
private def box27135_13_gram36_run32 : Option (Grid 12) := box27135_13_gram36_run32Rows.map Grid.ofRows
private theorem box27135_13_gram36_run32_eq : (box27135_13_gram36_run0.bind (run row27135Orientation.signs 7 0xa095a09495a0954050a990a5a095)) = box27135_13_gram36_run32 := by decide +kernel

private theorem box27135_13_gram36_run : box27135_13_gram34_right.bind (run row27135Orientation.signs 39 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954090a5a094504195a05490954090a5a094a0535341504195a054909540) = box27135_13_gram36_run32 :=
  run_from_eq row27135Orientation.signs 32 7 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954090a5a094504195a05490954090a5a094a0535341504195a054909540 box27135_13_gram36_run0_eq (box27135_13_gram36_run32_eq)

def box27135_13_gram36 : Tree 12 := .close 39 0xa095a09495a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954090a5a094504195a05490954090a5a094a0535341504195a054909540
private theorem box27135_13_gram36_checked : box27135_13_gram36.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27135_13_gram36_run (by decide +kernel)

def box27135_13_gram34 : Tree 12 := .split 63 0x90a5a094a0535341504195a05490954090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535041549090a5a09490a5a0945041549090a5a0945091 4 6 (-103107571433115) box27135_13_gram35 box27135_13_gram36
private theorem box27135_13_gram34_checked : box27135_13_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_13_gram34_run box27135_13_gram34_left_eq box27135_13_gram34_right_eq box27135_13_gram35_checked box27135_13_gram36_checked

def box27135_13_gram0 : Tree 12 := .split 12 0x21303210213032102130321021303210213064a9a0439041 0 9 (-62626521416163) box27135_13_gram1 box27135_13_gram34
private theorem box27135_13_gram0_checked : box27135_13_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_13_start = true :=
  Tree.checkToFrom_split_eq box27135_13_gram0_run box27135_13_gram0_left_eq box27135_13_gram0_right_eq box27135_13_gram1_checked box27135_13_gram34_checked

def box27135_13 : CoherenceTree 12 := .box box27135_13_gram0

theorem box27135_13_checked : box27135_13.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27135_13_gram0)
    box27135_13_start_eq box27135_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
