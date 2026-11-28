module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12587_8_start : Option (Grid 12) := box12587_8_startRows.map Grid.ofRows
private theorem box12587_8_start_eq : (some (angleStart row12587Pattern row12587Cuts (206743370393976, 207112806300908))) = box12587_8_start := by decide +kernel

private def box12587_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_start.bind (run row12587Orientation.signs 19 0x3240439842a5a265b493984365a2403132104398b38498434398a386a2655394908398434381))).map Grid.toRows)
private def box12587_8_gram0_run0 : Option (Grid 12) := box12587_8_gram0_run0Rows.map Grid.ofRows
private theorem box12587_8_gram0_run0_eq : (box12587_8_start.bind (run row12587Orientation.signs 19 0x3240439842a5a265b493984365a2403132104398b38498434398a386a2655394908398434381)) = box12587_8_gram0_run0 := by decide +kernel

private theorem box12587_8_gram0_run : box12587_8_start.bind (run row12587Orientation.signs 19 0x3240439842a5a265b493984365a2403132104398b38498434398a386a2655394908398434381) = box12587_8_gram0_run0 :=
  box12587_8_gram0_run0_eq

private def box12587_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram0_run0 0 0 3 10 (-120600905829185) false).map Grid.toRows)
private def box12587_8_gram0_left : Option (Grid 12) := box12587_8_gram0_leftRows.map Grid.ofRows
private theorem box12587_8_gram0_left_eq : splitChild? row12587Orientation.signs box12587_8_gram0_run0 0 0 3 10 (-120600905829185) false = box12587_8_gram0_left := by decide +kernel

private def box12587_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram0_run0 0 0 3 10 (-120600905829185) true).map Grid.toRows)
private def box12587_8_gram0_right : Option (Grid 12) := box12587_8_gram0_rightRows.map Grid.ofRows
private theorem box12587_8_gram0_right_eq : splitChild? row12587Orientation.signs box12587_8_gram0_run0 0 0 3 10 (-120600905829185) true = box12587_8_gram0_right := by decide +kernel

private def box12587_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram0_left.bind (run row12587Orientation.signs 2 0x64a5a943))).map Grid.toRows)
private def box12587_8_gram1_run0 : Option (Grid 12) := box12587_8_gram1_run0Rows.map Grid.ofRows
private theorem box12587_8_gram1_run0_eq : (box12587_8_gram0_left.bind (run row12587Orientation.signs 2 0x64a5a943)) = box12587_8_gram1_run0 := by decide +kernel

private theorem box12587_8_gram1_run : box12587_8_gram0_left.bind (run row12587Orientation.signs 2 0x64a5a943) = box12587_8_gram1_run0 :=
  box12587_8_gram1_run0_eq

private def box12587_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram1_run0 0 0 3 10 (-163856856065047) false).map Grid.toRows)
private def box12587_8_gram1_left : Option (Grid 12) := box12587_8_gram1_leftRows.map Grid.ofRows
private theorem box12587_8_gram1_left_eq : splitChild? row12587Orientation.signs box12587_8_gram1_run0 0 0 3 10 (-163856856065047) false = box12587_8_gram1_left := by decide +kernel

private def box12587_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram1_run0 0 0 3 10 (-163856856065047) true).map Grid.toRows)
private def box12587_8_gram1_right : Option (Grid 12) := box12587_8_gram1_rightRows.map Grid.ofRows
private theorem box12587_8_gram1_right_eq : splitChild? row12587Orientation.signs box12587_8_gram1_run0 0 0 3 10 (-163856856065047) true = box12587_8_gram1_right := by decide +kernel

private def box12587_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram1_left.bind (run row12587Orientation.signs 9 0x64a542a5a2656597817396ba95a487a3a943))).map Grid.toRows)
private def box12587_8_gram2_run0 : Option (Grid 12) := box12587_8_gram2_run0Rows.map Grid.ofRows
private theorem box12587_8_gram2_run0_eq : (box12587_8_gram1_left.bind (run row12587Orientation.signs 9 0x64a542a5a2656597817396ba95a487a3a943)) = box12587_8_gram2_run0 := by decide +kernel

private theorem box12587_8_gram2_run : box12587_8_gram1_left.bind (run row12587Orientation.signs 9 0x64a542a5a2656597817396ba95a487a3a943) = box12587_8_gram2_run0 :=
  box12587_8_gram2_run0_eq

private def box12587_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram2_run0 0 0 3 4 (46198033995610) false).map Grid.toRows)
private def box12587_8_gram2_left : Option (Grid 12) := box12587_8_gram2_leftRows.map Grid.ofRows
private theorem box12587_8_gram2_left_eq : splitChild? row12587Orientation.signs box12587_8_gram2_run0 0 0 3 4 (46198033995610) false = box12587_8_gram2_left := by decide +kernel

private def box12587_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram2_run0 0 0 3 4 (46198033995610) true).map Grid.toRows)
private def box12587_8_gram2_right : Option (Grid 12) := box12587_8_gram2_rightRows.map Grid.ofRows
private theorem box12587_8_gram2_right_eq : splitChild? row12587Orientation.signs box12587_8_gram2_run0 0 0 3 4 (46198033995610) true = box12587_8_gram2_right := by decide +kernel

private def box12587_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram2_left.bind (run row12587Orientation.signs 32 0x9364635464939643536263a161a06430632060523240659750734253954360435362643296a163a161a06152605260a12130a0735073615270813240213064b9b49861a753a451a4519471839843a14391438143a0434031))).map Grid.toRows)
private def box12587_8_gram3_run0 : Option (Grid 12) := box12587_8_gram3_run0Rows.map Grid.ofRows
private theorem box12587_8_gram3_run0_eq : (box12587_8_gram2_left.bind (run row12587Orientation.signs 32 0x9364635464939643536263a161a06430632060523240659750734253954360435362643296a163a161a06152605260a12130a0735073615270813240213064b9b49861a753a451a4519471839843a14391438143a0434031)) = box12587_8_gram3_run0 := by decide +kernel

private def box12587_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram3_run0.bind (run row12587Orientation.signs 12 0x9364635464939643536263a161a064306320605232406597))).map Grid.toRows)
private def box12587_8_gram3_run32 : Option (Grid 12) := box12587_8_gram3_run32Rows.map Grid.ofRows
private theorem box12587_8_gram3_run32_eq : (box12587_8_gram3_run0.bind (run row12587Orientation.signs 12 0x9364635464939643536263a161a064306320605232406597)) = box12587_8_gram3_run32 := by decide +kernel

private theorem box12587_8_gram3_run : box12587_8_gram2_left.bind (run row12587Orientation.signs 44 0x9364635464939643536263a161a06430632060523240659750734253954360435362643296a163a161a06152605260a12130a0735073615270813240213064b9b49861a753a451a4519471839843a14391438143a0434031) = box12587_8_gram3_run32 :=
  run_from_eq row12587Orientation.signs 32 12 0x9364635464939643536263a161a06430632060523240659750734253954360435362643296a163a161a06152605260a12130a0735073615270813240213064b9b49861a753a451a4519471839843a14391438143a0434031 box12587_8_gram3_run0_eq (box12587_8_gram3_run32_eq)

def box12587_8_gram3 : Tree 12 := .close 44 0x9364635464939643536263a161a06430632060523240659750734253954360435362643296a163a161a06152605260a12130a0735073615270813240213064b9b49861a753a451a4519471839843a14391438143a0434031
private theorem box12587_8_gram3_checked : box12587_8_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12587_8_gram3_run (by decide +kernel)

private def box12587_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram2_right.bind (run row12587Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12587_8_gram4_run0 : Option (Grid 12) := box12587_8_gram4_run0Rows.map Grid.ofRows
private theorem box12587_8_gram4_run0_eq : (box12587_8_gram2_right.bind (run row12587Orientation.signs 1 0xa043)) = box12587_8_gram4_run0 := by decide +kernel

private theorem box12587_8_gram4_run : box12587_8_gram2_right.bind (run row12587Orientation.signs 1 0xa043) = box12587_8_gram4_run0 :=
  box12587_8_gram4_run0_eq

def box12587_8_gram4 : Tree 12 := .close 1 0xa043
private theorem box12587_8_gram4_checked : box12587_8_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12587_8_gram4_run (by decide +kernel)

def box12587_8_gram2 : Tree 12 := .split 9 0x64a542a5a2656597817396ba95a487a3a943 3 4 (46198033995610) box12587_8_gram3 box12587_8_gram4
private theorem box12587_8_gram2_checked : box12587_8_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_8_gram2_run box12587_8_gram2_left_eq box12587_8_gram2_right_eq box12587_8_gram3_checked box12587_8_gram4_checked

private def box12587_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram1_right.bind (run row12587Orientation.signs 4 0x819393a763a787a3))).map Grid.toRows)
private def box12587_8_gram5_run0 : Option (Grid 12) := box12587_8_gram5_run0Rows.map Grid.ofRows
private theorem box12587_8_gram5_run0_eq : (box12587_8_gram1_right.bind (run row12587Orientation.signs 4 0x819393a763a787a3)) = box12587_8_gram5_run0 := by decide +kernel

private theorem box12587_8_gram5_run : box12587_8_gram1_right.bind (run row12587Orientation.signs 4 0x819393a763a787a3) = box12587_8_gram5_run0 :=
  box12587_8_gram5_run0_eq

private def box12587_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram5_run0 0 0 3 4 (55743935443884) false).map Grid.toRows)
private def box12587_8_gram5_left : Option (Grid 12) := box12587_8_gram5_leftRows.map Grid.ofRows
private theorem box12587_8_gram5_left_eq : splitChild? row12587Orientation.signs box12587_8_gram5_run0 0 0 3 4 (55743935443884) false = box12587_8_gram5_left := by decide +kernel

private def box12587_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram5_run0 0 0 3 4 (55743935443884) true).map Grid.toRows)
private def box12587_8_gram5_right : Option (Grid 12) := box12587_8_gram5_rightRows.map Grid.ofRows
private theorem box12587_8_gram5_right_eq : splitChild? row12587Orientation.signs box12587_8_gram5_run0 0 0 3 4 (55743935443884) true = box12587_8_gram5_right := by decide +kernel

private def box12587_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram5_left.bind (run row12587Orientation.signs 9 0x9043908170813240b4989843914381434031))).map Grid.toRows)
private def box12587_8_gram6_run0 : Option (Grid 12) := box12587_8_gram6_run0Rows.map Grid.ofRows
private theorem box12587_8_gram6_run0_eq : (box12587_8_gram5_left.bind (run row12587Orientation.signs 9 0x9043908170813240b4989843914381434031)) = box12587_8_gram6_run0 := by decide +kernel

private theorem box12587_8_gram6_run : box12587_8_gram5_left.bind (run row12587Orientation.signs 9 0x9043908170813240b4989843914381434031) = box12587_8_gram6_run0 :=
  box12587_8_gram6_run0_eq

private def box12587_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram6_run0 0 0 3 10 (-142228880947116) false).map Grid.toRows)
private def box12587_8_gram6_left : Option (Grid 12) := box12587_8_gram6_leftRows.map Grid.ofRows
private theorem box12587_8_gram6_left_eq : splitChild? row12587Orientation.signs box12587_8_gram6_run0 0 0 3 10 (-142228880947116) false = box12587_8_gram6_left := by decide +kernel

private def box12587_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_8_gram6_run0 0 0 3 10 (-142228880947116) true).map Grid.toRows)
private def box12587_8_gram6_right : Option (Grid 12) := box12587_8_gram6_rightRows.map Grid.ofRows
private theorem box12587_8_gram6_right_eq : splitChild? row12587Orientation.signs box12587_8_gram6_run0 0 0 3 10 (-142228880947116) true = box12587_8_gram6_right := by decide +kernel

private def box12587_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram6_left.bind (run row12587Orientation.signs 32 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a48593a093a983a073904365a253626052324053a893a761a7659742a5a26595a450a485937093a9837183a0735362708196ba63a893a786976597968787a3a943))).map Grid.toRows)
private def box12587_8_gram7_run0 : Option (Grid 12) := box12587_8_gram7_run0Rows.map Grid.ofRows
private theorem box12587_8_gram7_run0_eq : (box12587_8_gram6_left.bind (run row12587Orientation.signs 32 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a48593a093a983a073904365a253626052324053a893a761a7659742a5a26595a450a485937093a9837183a0735362708196ba63a893a786976597968787a3a943)) = box12587_8_gram7_run0 := by decide +kernel

private def box12587_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram7_run0.bind (run row12587Orientation.signs 26 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a4))).map Grid.toRows)
private def box12587_8_gram7_run32 : Option (Grid 12) := box12587_8_gram7_run32Rows.map Grid.ofRows
private theorem box12587_8_gram7_run32_eq : (box12587_8_gram7_run0.bind (run row12587Orientation.signs 26 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a4)) = box12587_8_gram7_run32 := by decide +kernel

private theorem box12587_8_gram7_run : box12587_8_gram6_left.bind (run row12587Orientation.signs 58 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a48593a093a983a073904365a253626052324053a893a761a7659742a5a26595a450a485937093a9837183a0735362708196ba63a893a786976597968787a3a943) = box12587_8_gram7_run32 :=
  run_from_eq row12587Orientation.signs 32 26 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a48593a093a983a073904365a253626052324053a893a761a7659742a5a26595a450a485937093a9837183a0735362708196ba63a893a786976597968787a3a943 box12587_8_gram7_run0_eq (box12587_8_gram7_run32_eq)

def box12587_8_gram7 : Tree 12 := .close 58 0xa09690769675906595a4a954a05495436043536250626052653296a163a160a1a67161a032406130632064b953a842a5a26550a48593a093a983a073904365a253626052324053a893a761a7659742a5a26595a450a485937093a9837183a0735362708196ba63a893a786976597968787a3a943
private theorem box12587_8_gram7_checked : box12587_8_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12587_8_gram7_run (by decide +kernel)

private def box12587_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram6_right.bind (run row12587Orientation.signs 27 0x403143606340643064b9b498609898a786a7a6979084a9544063954353626052603264b963a863a76597968750a487a3a983a073a043))).map Grid.toRows)
private def box12587_8_gram8_run0 : Option (Grid 12) := box12587_8_gram8_run0Rows.map Grid.ofRows
private theorem box12587_8_gram8_run0_eq : (box12587_8_gram6_right.bind (run row12587Orientation.signs 27 0x403143606340643064b9b498609898a786a7a6979084a9544063954353626052603264b963a863a76597968750a487a3a983a073a043)) = box12587_8_gram8_run0 := by decide +kernel

private theorem box12587_8_gram8_run : box12587_8_gram6_right.bind (run row12587Orientation.signs 27 0x403143606340643064b9b498609898a786a7a6979084a9544063954353626052603264b963a863a76597968750a487a3a983a073a043) = box12587_8_gram8_run0 :=
  box12587_8_gram8_run0_eq

def box12587_8_gram8 : Tree 12 := .close 27 0x403143606340643064b9b498609898a786a7a6979084a9544063954353626052603264b963a863a76597968750a487a3a983a073a043
private theorem box12587_8_gram8_checked : box12587_8_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12587_8_gram8_run (by decide +kernel)

def box12587_8_gram6 : Tree 12 := .split 9 0x9043908170813240b4989843914381434031 3 10 (-142228880947116) box12587_8_gram7 box12587_8_gram8
private theorem box12587_8_gram6_checked : box12587_8_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12587_8_gram6_run box12587_8_gram6_left_eq box12587_8_gram6_right_eq box12587_8_gram7_checked box12587_8_gram8_checked

private def box12587_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram5_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_8_gram9_run0 : Option (Grid 12) := box12587_8_gram9_run0Rows.map Grid.ofRows
private theorem box12587_8_gram9_run0_eq : (box12587_8_gram5_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_8_gram9_run0 := by decide +kernel

private theorem box12587_8_gram9_run : box12587_8_gram5_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_8_gram9_run0 :=
  box12587_8_gram9_run0_eq

def box12587_8_gram9 : Tree 12 := .close 2 0x43204031
private theorem box12587_8_gram9_checked : box12587_8_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12587_8_gram9_run (by decide +kernel)

def box12587_8_gram5 : Tree 12 := .split 4 0x819393a763a787a3 3 4 (55743935443884) box12587_8_gram6 box12587_8_gram9
private theorem box12587_8_gram5_checked : box12587_8_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_8_gram5_run box12587_8_gram5_left_eq box12587_8_gram5_right_eq box12587_8_gram6_checked box12587_8_gram9_checked

def box12587_8_gram1 : Tree 12 := .split 2 0x64a5a943 3 10 (-163856856065047) box12587_8_gram2 box12587_8_gram5
private theorem box12587_8_gram1_checked : box12587_8_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_8_gram1_run box12587_8_gram1_left_eq box12587_8_gram1_right_eq box12587_8_gram2_checked box12587_8_gram5_checked

private def box12587_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_8_gram0_right.bind (run row12587Orientation.signs 15 0x53a993a595a45394a95495a3a9539543536263a863a76597968787a3a983))).map Grid.toRows)
private def box12587_8_gram10_run0 : Option (Grid 12) := box12587_8_gram10_run0Rows.map Grid.ofRows
private theorem box12587_8_gram10_run0_eq : (box12587_8_gram0_right.bind (run row12587Orientation.signs 15 0x53a993a595a45394a95495a3a9539543536263a863a76597968787a3a983)) = box12587_8_gram10_run0 := by decide +kernel

private theorem box12587_8_gram10_run : box12587_8_gram0_right.bind (run row12587Orientation.signs 15 0x53a993a595a45394a95495a3a9539543536263a863a76597968787a3a983) = box12587_8_gram10_run0 :=
  box12587_8_gram10_run0_eq

def box12587_8_gram10 : Tree 12 := .close 15 0x53a993a595a45394a95495a3a9539543536263a863a76597968787a3a983
private theorem box12587_8_gram10_checked : box12587_8_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_8_gram10_run (by decide +kernel)

def box12587_8_gram0 : Tree 12 := .split 19 0x3240439842a5a265b493984365a2403132104398b38498434398a386a2655394908398434381 3 10 (-120600905829185) box12587_8_gram1 box12587_8_gram10
private theorem box12587_8_gram0_checked : box12587_8_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_8_start = true :=
  Tree.checkToFrom_split_eq box12587_8_gram0_run box12587_8_gram0_left_eq box12587_8_gram0_right_eq box12587_8_gram1_checked box12587_8_gram10_checked

def box12587_8 : CoherenceTree 12 := .box box12587_8_gram0

theorem box12587_8_checked : box12587_8.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12587_8_gram0)
    box12587_8_start_eq box12587_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
