module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12313_1_start : Option (Grid 12) := box12313_1_startRows.map Grid.ofRows
private theorem box12313_1_start_eq : (some (angleStart row12313Pattern row12313Cuts (204157319045446, 204526754952379))) = box12313_1_start := by decide +kernel

private def box12313_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_start.bind (run row12313Orientation.signs 6 0x321021303210213032104031))).map Grid.toRows)
private def box12313_1_gram0_run0 : Option (Grid 12) := box12313_1_gram0_run0Rows.map Grid.ofRows
private theorem box12313_1_gram0_run0_eq : (box12313_1_start.bind (run row12313Orientation.signs 6 0x321021303210213032104031)) = box12313_1_gram0_run0 := by decide +kernel

private theorem box12313_1_gram0_run : box12313_1_start.bind (run row12313Orientation.signs 6 0x321021303210213032104031) = box12313_1_gram0_run0 :=
  box12313_1_gram0_run0_eq

private def box12313_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram0_run0 0 0 6 11 (-109603744591010) false).map Grid.toRows)
private def box12313_1_gram0_left : Option (Grid 12) := box12313_1_gram0_leftRows.map Grid.ofRows
private theorem box12313_1_gram0_left_eq : splitChild? row12313Orientation.signs box12313_1_gram0_run0 0 0 6 11 (-109603744591010) false = box12313_1_gram0_left := by decide +kernel

private def box12313_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram0_run0 0 0 6 11 (-109603744591010) true).map Grid.toRows)
private def box12313_1_gram0_right : Option (Grid 12) := box12313_1_gram0_rightRows.map Grid.ofRows
private theorem box12313_1_gram0_right_eq : splitChild? row12313Orientation.signs box12313_1_gram0_run0 0 0 6 11 (-109603744591010) true = box12313_1_gram0_right := by decide +kernel

private def box12313_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976))).map Grid.toRows)
private def box12313_1_gram1_run0 : Option (Grid 12) := box12313_1_gram1_run0Rows.map Grid.ofRows
private theorem box12313_1_gram1_run0_eq : (box12313_1_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976)) = box12313_1_gram1_run0 := by decide +kernel

private theorem box12313_1_gram1_run : box12313_1_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976) = box12313_1_gram1_run0 :=
  box12313_1_gram1_run0_eq

private def box12313_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram1_run0 0 0 9 11 (-82113814793139) false).map Grid.toRows)
private def box12313_1_gram1_left : Option (Grid 12) := box12313_1_gram1_leftRows.map Grid.ofRows
private theorem box12313_1_gram1_left_eq : splitChild? row12313Orientation.signs box12313_1_gram1_run0 0 0 9 11 (-82113814793139) false = box12313_1_gram1_left := by decide +kernel

private def box12313_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram1_run0 0 0 9 11 (-82113814793139) true).map Grid.toRows)
private def box12313_1_gram1_right : Option (Grid 12) := box12313_1_gram1_rightRows.map Grid.ofRows
private theorem box12313_1_gram1_right_eq : splitChild? row12313Orientation.signs box12313_1_gram1_run0 0 0 9 11 (-82113814793139) true = box12313_1_gram1_right := by decide +kernel

private def box12313_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram1_left.bind (run row12313Orientation.signs 32 0x431040b990b840b743757054b073b082b342b0425042403153204310321053b8217470549062b0525042403174b982b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6))).map Grid.toRows)
private def box12313_1_gram2_run0 : Option (Grid 12) := box12313_1_gram2_run0Rows.map Grid.ofRows
private theorem box12313_1_gram2_run0_eq : (box12313_1_gram1_left.bind (run row12313Orientation.signs 32 0x431040b990b840b743757054b073b082b342b0425042403153204310321053b8217470549062b0525042403174b982b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6)) = box12313_1_gram2_run0 := by decide +kernel

private def box12313_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram2_run0.bind (run row12313Orientation.signs 8 0x431040b990b840b743757054b073b082))).map Grid.toRows)
private def box12313_1_gram2_run32 : Option (Grid 12) := box12313_1_gram2_run32Rows.map Grid.ofRows
private theorem box12313_1_gram2_run32_eq : (box12313_1_gram2_run0.bind (run row12313Orientation.signs 8 0x431040b990b840b743757054b073b082)) = box12313_1_gram2_run32 := by decide +kernel

private theorem box12313_1_gram2_run : box12313_1_gram1_left.bind (run row12313Orientation.signs 40 0x431040b990b840b743757054b073b082b342b0425042403153204310321053b8217470549062b0525042403174b982b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6) = box12313_1_gram2_run32 :=
  run_from_eq row12313Orientation.signs 32 8 0x431040b990b840b743757054b073b082b342b0425042403153204310321053b8217470549062b0525042403174b982b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6 box12313_1_gram2_run0_eq (box12313_1_gram2_run32_eq)

def box12313_1_gram2 : Tree 12 := .close 40 0x431040b990b840b743757054b073b082b342b0425042403153204310321053b8217470549062b0525042403174b982b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6
private theorem box12313_1_gram2_checked : box12313_1_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram2_run (by decide +kernel)

private def box12313_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram1_right.bind (run row12313Orientation.signs 5 0x65b853b885b974b964b9))).map Grid.toRows)
private def box12313_1_gram3_run0 : Option (Grid 12) := box12313_1_gram3_run0Rows.map Grid.ofRows
private theorem box12313_1_gram3_run0_eq : (box12313_1_gram1_right.bind (run row12313Orientation.signs 5 0x65b853b885b974b964b9)) = box12313_1_gram3_run0 := by decide +kernel

private theorem box12313_1_gram3_run : box12313_1_gram1_right.bind (run row12313Orientation.signs 5 0x65b853b885b974b964b9) = box12313_1_gram3_run0 :=
  box12313_1_gram3_run0_eq

private def box12313_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram3_run0 0 0 6 11 (-148466944761561) false).map Grid.toRows)
private def box12313_1_gram3_left : Option (Grid 12) := box12313_1_gram3_leftRows.map Grid.ofRows
private theorem box12313_1_gram3_left_eq : splitChild? row12313Orientation.signs box12313_1_gram3_run0 0 0 6 11 (-148466944761561) false = box12313_1_gram3_left := by decide +kernel

private def box12313_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram3_run0 0 0 6 11 (-148466944761561) true).map Grid.toRows)
private def box12313_1_gram3_right : Option (Grid 12) := box12313_1_gram3_rightRows.map Grid.ofRows
private theorem box12313_1_gram3_right_eq : splitChild? row12313Orientation.signs box12313_1_gram3_run0 0 0 6 11 (-148466944761561) true = box12313_1_gram3_right := by decide +kernel

private def box12313_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265))).map Grid.toRows)
private def box12313_1_gram4_run0 : Option (Grid 12) := box12313_1_gram4_run0Rows.map Grid.ofRows
private theorem box12313_1_gram4_run0_eq : (box12313_1_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265)) = box12313_1_gram4_run0 := by decide +kernel

private theorem box12313_1_gram4_run : box12313_1_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265) = box12313_1_gram4_run0 :=
  box12313_1_gram4_run0_eq

def box12313_1_gram4 : Tree 12 := .close 5 0x958292b682b682959265
private theorem box12313_1_gram4_checked : box12313_1_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram4_run (by decide +kernel)

private def box12313_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram3_right.bind (run row12313Orientation.signs 4 0x437574a6a7b682b6))).map Grid.toRows)
private def box12313_1_gram5_run0 : Option (Grid 12) := box12313_1_gram5_run0Rows.map Grid.ofRows
private theorem box12313_1_gram5_run0_eq : (box12313_1_gram3_right.bind (run row12313Orientation.signs 4 0x437574a6a7b682b6)) = box12313_1_gram5_run0 := by decide +kernel

private theorem box12313_1_gram5_run : box12313_1_gram3_right.bind (run row12313Orientation.signs 4 0x437574a6a7b682b6) = box12313_1_gram5_run0 :=
  box12313_1_gram5_run0_eq

private def box12313_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram5_run0 0 0 9 11 (-48397274511390) false).map Grid.toRows)
private def box12313_1_gram5_left : Option (Grid 12) := box12313_1_gram5_leftRows.map Grid.ofRows
private theorem box12313_1_gram5_left_eq : splitChild? row12313Orientation.signs box12313_1_gram5_run0 0 0 9 11 (-48397274511390) false = box12313_1_gram5_left := by decide +kernel

private def box12313_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram5_run0 0 0 9 11 (-48397274511390) true).map Grid.toRows)
private def box12313_1_gram5_right : Option (Grid 12) := box12313_1_gram5_rightRows.map Grid.ofRows
private theorem box12313_1_gram5_right_eq : splitChild? row12313Orientation.signs box12313_1_gram5_run0 0 0 9 11 (-48397274511390) true = box12313_1_gram5_right := by decide +kernel

private def box12313_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram5_left.bind (run row12313Orientation.signs 22 0x40314310437540655064608250424031431053b874a64296829543754031431085b965b974b964b992b64031))).map Grid.toRows)
private def box12313_1_gram6_run0 : Option (Grid 12) := box12313_1_gram6_run0Rows.map Grid.ofRows
private theorem box12313_1_gram6_run0_eq : (box12313_1_gram5_left.bind (run row12313Orientation.signs 22 0x40314310437540655064608250424031431053b874a64296829543754031431085b965b974b964b992b64031)) = box12313_1_gram6_run0 := by decide +kernel

private theorem box12313_1_gram6_run : box12313_1_gram5_left.bind (run row12313Orientation.signs 22 0x40314310437540655064608250424031431053b874a64296829543754031431085b965b974b964b992b64031) = box12313_1_gram6_run0 :=
  box12313_1_gram6_run0_eq

def box12313_1_gram6 : Tree 12 := .close 22 0x40314310437540655064608250424031431053b874a64296829543754031431085b965b974b964b992b64031
private theorem box12313_1_gram6_checked : box12313_1_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram6_run (by decide +kernel)

private def box12313_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram5_right.bind (run row12313Orientation.signs 1 0xb895))).map Grid.toRows)
private def box12313_1_gram7_run0 : Option (Grid 12) := box12313_1_gram7_run0Rows.map Grid.ofRows
private theorem box12313_1_gram7_run0_eq : (box12313_1_gram5_right.bind (run row12313Orientation.signs 1 0xb895)) = box12313_1_gram7_run0 := by decide +kernel

private theorem box12313_1_gram7_run : box12313_1_gram5_right.bind (run row12313Orientation.signs 1 0xb895) = box12313_1_gram7_run0 :=
  box12313_1_gram7_run0_eq

def box12313_1_gram7 : Tree 12 := .close 1 0xb895
private theorem box12313_1_gram7_checked : box12313_1_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram7_run (by decide +kernel)

def box12313_1_gram5 : Tree 12 := .split 4 0x437574a6a7b682b6 9 11 (-48397274511390) box12313_1_gram6 box12313_1_gram7
private theorem box12313_1_gram5_checked : box12313_1_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram5_run box12313_1_gram5_left_eq box12313_1_gram5_right_eq box12313_1_gram6_checked box12313_1_gram7_checked

def box12313_1_gram3 : Tree 12 := .split 5 0x65b853b885b974b964b9 6 11 (-148466944761561) box12313_1_gram4 box12313_1_gram5
private theorem box12313_1_gram3_checked : box12313_1_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram3_run box12313_1_gram3_left_eq box12313_1_gram3_right_eq box12313_1_gram4_checked box12313_1_gram5_checked

def box12313_1_gram1 : Tree 12 := .split 4 0x64ba85b6b386b976 9 11 (-82113814793139) box12313_1_gram2 box12313_1_gram3
private theorem box12313_1_gram1_checked : box12313_1_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram1_run box12313_1_gram1_left_eq box12313_1_gram1_right_eq box12313_1_gram2_checked box12313_1_gram3_checked

private theorem box12313_1_gram8_run : box12313_1_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_1_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_1_gram0_right

private def box12313_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram0_right 0 0 9 11 (-109603744591010) false).map Grid.toRows)
private def box12313_1_gram8_left : Option (Grid 12) := box12313_1_gram8_leftRows.map Grid.ofRows
private theorem box12313_1_gram8_left_eq : splitChild? row12313Orientation.signs box12313_1_gram0_right 0 0 9 11 (-109603744591010) false = box12313_1_gram8_left := by decide +kernel

private def box12313_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram0_right 0 0 9 11 (-109603744591010) true).map Grid.toRows)
private def box12313_1_gram8_right : Option (Grid 12) := box12313_1_gram8_rightRows.map Grid.ofRows
private theorem box12313_1_gram8_right_eq : splitChild? row12313Orientation.signs box12313_1_gram0_right 0 0 9 11 (-109603744591010) true = box12313_1_gram8_right := by decide +kernel

private def box12313_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5))).map Grid.toRows)
private def box12313_1_gram9_run0 : Option (Grid 12) := box12313_1_gram9_run0Rows.map Grid.ofRows
private theorem box12313_1_gram9_run0_eq : (box12313_1_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5)) = box12313_1_gram9_run0 := by decide +kernel

private theorem box12313_1_gram9_run : box12313_1_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5) = box12313_1_gram9_run0 :=
  box12313_1_gram9_run0_eq

private def box12313_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram9_run0 0 0 6 11 (-62142239410325) false).map Grid.toRows)
private def box12313_1_gram9_left : Option (Grid 12) := box12313_1_gram9_leftRows.map Grid.ofRows
private theorem box12313_1_gram9_left_eq : splitChild? row12313Orientation.signs box12313_1_gram9_run0 0 0 6 11 (-62142239410325) false = box12313_1_gram9_left := by decide +kernel

private def box12313_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram9_run0 0 0 6 11 (-62142239410325) true).map Grid.toRows)
private def box12313_1_gram9_right : Option (Grid 12) := box12313_1_gram9_rightRows.map Grid.ofRows
private theorem box12313_1_gram9_right_eq : splitChild? row12313Orientation.signs box12313_1_gram9_run0 0 0 6 11 (-62142239410325) true = box12313_1_gram9_right := by decide +kernel

private def box12313_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram9_left.bind (run row12313Orientation.signs 12 0x74a6429682b564b993b882b6b295b962b295a7b692b6b986))).map Grid.toRows)
private def box12313_1_gram10_run0 : Option (Grid 12) := box12313_1_gram10_run0Rows.map Grid.ofRows
private theorem box12313_1_gram10_run0_eq : (box12313_1_gram9_left.bind (run row12313Orientation.signs 12 0x74a6429682b564b993b882b6b295b962b295a7b692b6b986)) = box12313_1_gram10_run0 := by decide +kernel

private theorem box12313_1_gram10_run : box12313_1_gram9_left.bind (run row12313Orientation.signs 12 0x74a6429682b564b993b882b6b295b962b295a7b692b6b986) = box12313_1_gram10_run0 :=
  box12313_1_gram10_run0_eq

private def box12313_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram10_run0 0 0 9 11 (-140227849440164) false).map Grid.toRows)
private def box12313_1_gram10_left : Option (Grid 12) := box12313_1_gram10_leftRows.map Grid.ofRows
private theorem box12313_1_gram10_left_eq : splitChild? row12313Orientation.signs box12313_1_gram10_run0 0 0 9 11 (-140227849440164) false = box12313_1_gram10_left := by decide +kernel

private def box12313_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram10_run0 0 0 9 11 (-140227849440164) true).map Grid.toRows)
private def box12313_1_gram10_right : Option (Grid 12) := box12313_1_gram10_rightRows.map Grid.ofRows
private theorem box12313_1_gram10_right_eq : splitChild? row12313Orientation.signs box12313_1_gram10_run0 0 0 9 11 (-140227849440164) true = box12313_1_gram10_right := by decide +kernel

private def box12313_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5))).map Grid.toRows)
private def box12313_1_gram11_run0 : Option (Grid 12) := box12313_1_gram11_run0Rows.map Grid.ofRows
private theorem box12313_1_gram11_run0_eq : (box12313_1_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5)) = box12313_1_gram11_run0 := by decide +kernel

private theorem box12313_1_gram11_run : box12313_1_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5) = box12313_1_gram11_run0 :=
  box12313_1_gram11_run0_eq

def box12313_1_gram11 : Tree 12 := .close 2 0xb29692b5
private theorem box12313_1_gram11_checked : box12313_1_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram11_run (by decide +kernel)

private def box12313_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram10_right.bind (run row12313Orientation.signs 12 0x719491b2b1a2a182b152a14251427421213074b982b932b9))).map Grid.toRows)
private def box12313_1_gram12_run0 : Option (Grid 12) := box12313_1_gram12_run0Rows.map Grid.ofRows
private theorem box12313_1_gram12_run0_eq : (box12313_1_gram10_right.bind (run row12313Orientation.signs 12 0x719491b2b1a2a182b152a14251427421213074b982b932b9)) = box12313_1_gram12_run0 := by decide +kernel

private theorem box12313_1_gram12_run : box12313_1_gram10_right.bind (run row12313Orientation.signs 12 0x719491b2b1a2a182b152a14251427421213074b982b932b9) = box12313_1_gram12_run0 :=
  box12313_1_gram12_run0_eq

def box12313_1_gram12 : Tree 12 := .close 12 0x719491b2b1a2a182b152a14251427421213074b982b932b9
private theorem box12313_1_gram12_checked : box12313_1_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram12_run (by decide +kernel)

def box12313_1_gram10 : Tree 12 := .split 12 0x74a6429682b564b993b882b6b295b962b295a7b692b6b986 9 11 (-140227849440164) box12313_1_gram11 box12313_1_gram12
private theorem box12313_1_gram10_checked : box12313_1_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram10_run box12313_1_gram10_left_eq box12313_1_gram10_right_eq box12313_1_gram11_checked box12313_1_gram12_checked

private def box12313_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6))).map Grid.toRows)
private def box12313_1_gram13_run0 : Option (Grid 12) := box12313_1_gram13_run0Rows.map Grid.ofRows
private theorem box12313_1_gram13_run0_eq : (box12313_1_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6)) = box12313_1_gram13_run0 := by decide +kernel

private theorem box12313_1_gram13_run : box12313_1_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6) = box12313_1_gram13_run0 :=
  box12313_1_gram13_run0_eq

def box12313_1_gram13 : Tree 12 := .close 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6
private theorem box12313_1_gram13_checked : box12313_1_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram13_run (by decide +kernel)

def box12313_1_gram9 : Tree 12 := .split 3 0xb398b39792b5 6 11 (-62142239410325) box12313_1_gram10 box12313_1_gram13
private theorem box12313_1_gram9_checked : box12313_1_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram9_run box12313_1_gram9_left_eq box12313_1_gram9_right_eq box12313_1_gram10_checked box12313_1_gram13_checked

private theorem box12313_1_gram14_run : box12313_1_gram8_right.bind (run row12313Orientation.signs 0 0x0) = box12313_1_gram8_right :=
  run_from_zero row12313Orientation.signs 0 box12313_1_gram8_right

private def box12313_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram8_right 0 0 6 11 (-62142239410325) false).map Grid.toRows)
private def box12313_1_gram14_left : Option (Grid 12) := box12313_1_gram14_leftRows.map Grid.ofRows
private theorem box12313_1_gram14_left_eq : splitChild? row12313Orientation.signs box12313_1_gram8_right 0 0 6 11 (-62142239410325) false = box12313_1_gram14_left := by decide +kernel

private def box12313_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram8_right 0 0 6 11 (-62142239410325) true).map Grid.toRows)
private def box12313_1_gram14_right : Option (Grid 12) := box12313_1_gram14_rightRows.map Grid.ofRows
private theorem box12313_1_gram14_right_eq : splitChild? row12313Orientation.signs box12313_1_gram8_right 0 0 6 11 (-62142239410325) true = box12313_1_gram14_right := by decide +kernel

private def box12313_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_1_gram15_run0 : Option (Grid 12) := box12313_1_gram15_run0Rows.map Grid.ofRows
private theorem box12313_1_gram15_run0_eq : (box12313_1_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_1_gram15_run0 := by decide +kernel

private theorem box12313_1_gram15_run : box12313_1_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_1_gram15_run0 :=
  box12313_1_gram15_run0_eq

private def box12313_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram15_run0 0 0 9 11 (-62142239410325) false).map Grid.toRows)
private def box12313_1_gram15_left : Option (Grid 12) := box12313_1_gram15_leftRows.map Grid.ofRows
private theorem box12313_1_gram15_left_eq : splitChild? row12313Orientation.signs box12313_1_gram15_run0 0 0 9 11 (-62142239410325) false = box12313_1_gram15_left := by decide +kernel

private def box12313_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram15_run0 0 0 9 11 (-62142239410325) true).map Grid.toRows)
private def box12313_1_gram15_right : Option (Grid 12) := box12313_1_gram15_rightRows.map Grid.ofRows
private theorem box12313_1_gram15_right_eq : splitChild? row12313Orientation.signs box12313_1_gram15_run0 0 0 9 11 (-62142239410325) true = box12313_1_gram15_right := by decide +kernel

private theorem box12313_1_gram16_run : box12313_1_gram15_left.bind (run row12313Orientation.signs 0 0x0) = box12313_1_gram15_left :=
  run_from_zero row12313Orientation.signs 0 box12313_1_gram15_left

private def box12313_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram15_left 0 0 6 11 (-85872992000668) false).map Grid.toRows)
private def box12313_1_gram16_left : Option (Grid 12) := box12313_1_gram16_leftRows.map Grid.ofRows
private theorem box12313_1_gram16_left_eq : splitChild? row12313Orientation.signs box12313_1_gram15_left 0 0 6 11 (-85872992000668) false = box12313_1_gram16_left := by decide +kernel

private def box12313_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram15_left 0 0 6 11 (-85872992000668) true).map Grid.toRows)
private def box12313_1_gram16_right : Option (Grid 12) := box12313_1_gram16_rightRows.map Grid.ofRows
private theorem box12313_1_gram16_right_eq : splitChild? row12313Orientation.signs box12313_1_gram15_left 0 0 6 11 (-85872992000668) true = box12313_1_gram16_right := by decide +kernel

private def box12313_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram16_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386))).map Grid.toRows)
private def box12313_1_gram17_run0 : Option (Grid 12) := box12313_1_gram17_run0Rows.map Grid.ofRows
private theorem box12313_1_gram17_run0_eq : (box12313_1_gram16_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386)) = box12313_1_gram17_run0 := by decide +kernel

private theorem box12313_1_gram17_run : box12313_1_gram16_left.bind (run row12313Orientation.signs 4 0xa7b692b682b6b386) = box12313_1_gram17_run0 :=
  box12313_1_gram17_run0_eq

private def box12313_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram17_run0 0 0 9 11 (-85872992000668) false).map Grid.toRows)
private def box12313_1_gram17_left : Option (Grid 12) := box12313_1_gram17_leftRows.map Grid.ofRows
private theorem box12313_1_gram17_left_eq : splitChild? row12313Orientation.signs box12313_1_gram17_run0 0 0 9 11 (-85872992000668) false = box12313_1_gram17_left := by decide +kernel

private def box12313_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram17_run0 0 0 9 11 (-85872992000668) true).map Grid.toRows)
private def box12313_1_gram17_right : Option (Grid 12) := box12313_1_gram17_rightRows.map Grid.ofRows
private theorem box12313_1_gram17_right_eq : splitChild? row12313Orientation.signs box12313_1_gram17_run0 0 0 9 11 (-85872992000668) true = box12313_1_gram17_right := by decide +kernel

private def box12313_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram17_left.bind (run row12313Orientation.signs 13 0x2130a27632b872b674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_1_gram18_run0 : Option (Grid 12) := box12313_1_gram18_run0Rows.map Grid.ofRows
private theorem box12313_1_gram18_run0_eq : (box12313_1_gram17_left.bind (run row12313Orientation.signs 13 0x2130a27632b872b674a64296b2958295729585b974b964b992b6)) = box12313_1_gram18_run0 := by decide +kernel

private theorem box12313_1_gram18_run : box12313_1_gram17_left.bind (run row12313Orientation.signs 13 0x2130a27632b872b674a64296b2958295729585b974b964b992b6) = box12313_1_gram18_run0 :=
  box12313_1_gram18_run0_eq

private def box12313_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram18_run0 0 0 6 11 (-97738368295839) false).map Grid.toRows)
private def box12313_1_gram18_left : Option (Grid 12) := box12313_1_gram18_leftRows.map Grid.ofRows
private theorem box12313_1_gram18_left_eq : splitChild? row12313Orientation.signs box12313_1_gram18_run0 0 0 6 11 (-97738368295839) false = box12313_1_gram18_left := by decide +kernel

private def box12313_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram18_run0 0 0 6 11 (-97738368295839) true).map Grid.toRows)
private def box12313_1_gram18_right : Option (Grid 12) := box12313_1_gram18_rightRows.map Grid.ofRows
private theorem box12313_1_gram18_right_eq : splitChild? row12313Orientation.signs box12313_1_gram18_run0 0 0 6 11 (-97738368295839) true = box12313_1_gram18_right := by decide +kernel

private def box12313_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram18_left.bind (run row12313Orientation.signs 18 0x917591a45174a9b271a251a2a172a1425142213032b8a9b6a7b692b682b672b6b3863210))).map Grid.toRows)
private def box12313_1_gram19_run0 : Option (Grid 12) := box12313_1_gram19_run0Rows.map Grid.ofRows
private theorem box12313_1_gram19_run0_eq : (box12313_1_gram18_left.bind (run row12313Orientation.signs 18 0x917591a45174a9b271a251a2a172a1425142213032b8a9b6a7b692b682b672b6b3863210)) = box12313_1_gram19_run0 := by decide +kernel

private theorem box12313_1_gram19_run : box12313_1_gram18_left.bind (run row12313Orientation.signs 18 0x917591a45174a9b271a251a2a172a1425142213032b8a9b6a7b692b682b672b6b3863210) = box12313_1_gram19_run0 :=
  box12313_1_gram19_run0_eq

def box12313_1_gram19 : Tree 12 := .close 18 0x917591a45174a9b271a251a2a172a1425142213032b8a9b6a7b692b682b672b6b3863210
private theorem box12313_1_gram19_checked : box12313_1_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram19_run (by decide +kernel)

private def box12313_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram18_right.bind (run row12313Orientation.signs 12 0x71959175517491a251a2a1425142213032a8a3b7a9b6a7b6))).map Grid.toRows)
private def box12313_1_gram20_run0 : Option (Grid 12) := box12313_1_gram20_run0Rows.map Grid.ofRows
private theorem box12313_1_gram20_run0_eq : (box12313_1_gram18_right.bind (run row12313Orientation.signs 12 0x71959175517491a251a2a1425142213032a8a3b7a9b6a7b6)) = box12313_1_gram20_run0 := by decide +kernel

private theorem box12313_1_gram20_run : box12313_1_gram18_right.bind (run row12313Orientation.signs 12 0x71959175517491a251a2a1425142213032a8a3b7a9b6a7b6) = box12313_1_gram20_run0 :=
  box12313_1_gram20_run0_eq

def box12313_1_gram20 : Tree 12 := .close 12 0x71959175517491a251a2a1425142213032a8a3b7a9b6a7b6
private theorem box12313_1_gram20_checked : box12313_1_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram20_run (by decide +kernel)

def box12313_1_gram18 : Tree 12 := .split 13 0x2130a27632b872b674a64296b2958295729585b974b964b992b6 6 11 (-97738368295839) box12313_1_gram19 box12313_1_gram20
private theorem box12313_1_gram18_checked : box12313_1_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram18_run box12313_1_gram18_left_eq box12313_1_gram18_right_eq box12313_1_gram19_checked box12313_1_gram20_checked

private def box12313_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram17_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9))).map Grid.toRows)
private def box12313_1_gram21_run0 : Option (Grid 12) := box12313_1_gram21_run0Rows.map Grid.ofRows
private theorem box12313_1_gram21_run0_eq : (box12313_1_gram17_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9)) = box12313_1_gram21_run0 := by decide +kernel

private theorem box12313_1_gram21_run : box12313_1_gram17_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9) = box12313_1_gram21_run0 :=
  box12313_1_gram21_run0_eq

private def box12313_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram21_run0 0 0 9 11 (-74007615705497) false).map Grid.toRows)
private def box12313_1_gram21_left : Option (Grid 12) := box12313_1_gram21_leftRows.map Grid.ofRows
private theorem box12313_1_gram21_left_eq : splitChild? row12313Orientation.signs box12313_1_gram21_run0 0 0 9 11 (-74007615705497) false = box12313_1_gram21_left := by decide +kernel

private def box12313_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram21_run0 0 0 9 11 (-74007615705497) true).map Grid.toRows)
private def box12313_1_gram21_right : Option (Grid 12) := box12313_1_gram21_rightRows.map Grid.ofRows
private theorem box12313_1_gram21_right_eq : splitChild? row12313Orientation.signs box12313_1_gram21_run0 0 0 9 11 (-74007615705497) true = box12313_1_gram21_right := by decide +kernel

private def box12313_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram21_left.bind (run row12313Orientation.signs 24 0x40a6a086a0764065506460826052a0425042403143104296829543754031431086b985b975b965b964b997b692b64031))).map Grid.toRows)
private def box12313_1_gram22_run0 : Option (Grid 12) := box12313_1_gram22_run0Rows.map Grid.ofRows
private theorem box12313_1_gram22_run0_eq : (box12313_1_gram21_left.bind (run row12313Orientation.signs 24 0x40a6a086a0764065506460826052a0425042403143104296829543754031431086b985b975b965b964b997b692b64031)) = box12313_1_gram22_run0 := by decide +kernel

private theorem box12313_1_gram22_run : box12313_1_gram21_left.bind (run row12313Orientation.signs 24 0x40a6a086a0764065506460826052a0425042403143104296829543754031431086b985b975b965b964b997b692b64031) = box12313_1_gram22_run0 :=
  box12313_1_gram22_run0_eq

def box12313_1_gram22 : Tree 12 := .close 24 0x40a6a086a0764065506460826052a0425042403143104296829543754031431086b985b975b965b964b997b692b64031
private theorem box12313_1_gram22_checked : box12313_1_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram22_run (by decide +kernel)

private def box12313_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram21_right.bind (run row12313Orientation.signs 20 0xa09440a29052a0425042403142a04310a9b64296a0865086a07660824031431086b965b9a9b74031))).map Grid.toRows)
private def box12313_1_gram23_run0 : Option (Grid 12) := box12313_1_gram23_run0Rows.map Grid.ofRows
private theorem box12313_1_gram23_run0_eq : (box12313_1_gram21_right.bind (run row12313Orientation.signs 20 0xa09440a29052a0425042403142a04310a9b64296a0865086a07660824031431086b965b9a9b74031)) = box12313_1_gram23_run0 := by decide +kernel

private theorem box12313_1_gram23_run : box12313_1_gram21_right.bind (run row12313Orientation.signs 20 0xa09440a29052a0425042403142a04310a9b64296a0865086a07660824031431086b965b9a9b74031) = box12313_1_gram23_run0 :=
  box12313_1_gram23_run0_eq

def box12313_1_gram23 : Tree 12 := .close 20 0xa09440a29052a0425042403142a04310a9b64296a0865086a07660824031431086b965b9a9b74031
private theorem box12313_1_gram23_checked : box12313_1_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram23_run (by decide +kernel)

def box12313_1_gram21 : Tree 12 := .split 6 0x437553b874a6829585b964b9 9 11 (-74007615705497) box12313_1_gram22 box12313_1_gram23
private theorem box12313_1_gram21_checked : box12313_1_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram21_run box12313_1_gram21_left_eq box12313_1_gram21_right_eq box12313_1_gram22_checked box12313_1_gram23_checked

def box12313_1_gram17 : Tree 12 := .split 4 0xa7b692b682b6b386 9 11 (-85872992000668) box12313_1_gram18 box12313_1_gram21
private theorem box12313_1_gram17_checked : box12313_1_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram17_run box12313_1_gram17_left_eq box12313_1_gram17_right_eq box12313_1_gram18_checked box12313_1_gram21_checked

private def box12313_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6))).map Grid.toRows)
private def box12313_1_gram24_run0 : Option (Grid 12) := box12313_1_gram24_run0Rows.map Grid.ofRows
private theorem box12313_1_gram24_run0_eq : (box12313_1_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6)) = box12313_1_gram24_run0 := by decide +kernel

private theorem box12313_1_gram24_run : box12313_1_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6) = box12313_1_gram24_run0 :=
  box12313_1_gram24_run0_eq

private def box12313_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram24_run0 0 0 9 11 (-85872992000668) false).map Grid.toRows)
private def box12313_1_gram24_left : Option (Grid 12) := box12313_1_gram24_leftRows.map Grid.ofRows
private theorem box12313_1_gram24_left_eq : splitChild? row12313Orientation.signs box12313_1_gram24_run0 0 0 9 11 (-85872992000668) false = box12313_1_gram24_left := by decide +kernel

private def box12313_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram24_run0 0 0 9 11 (-85872992000668) true).map Grid.toRows)
private def box12313_1_gram24_right : Option (Grid 12) := box12313_1_gram24_rightRows.map Grid.ofRows
private theorem box12313_1_gram24_right_eq : splitChild? row12313Orientation.signs box12313_1_gram24_run0 0 0 9 11 (-85872992000668) true = box12313_1_gram24_right := by decide +kernel

private def box12313_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram24_left.bind (run row12313Orientation.signs 32 0x30616031613063206310321061a46082a14242a02130a120612082a360a2a082a0413210a18221303210213032a84296a086829586b985b964b9a3b7b39797b692b6))).map Grid.toRows)
private def box12313_1_gram25_run0 : Option (Grid 12) := box12313_1_gram25_run0Rows.map Grid.ofRows
private theorem box12313_1_gram25_run0_eq : (box12313_1_gram24_left.bind (run row12313Orientation.signs 32 0x30616031613063206310321061a46082a14242a02130a120612082a360a2a082a0413210a18221303210213032a84296a086829586b985b964b9a3b7b39797b692b6)) = box12313_1_gram25_run0 := by decide +kernel

private def box12313_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram25_run0.bind (run row12313Orientation.signs 1 0x3061))).map Grid.toRows)
private def box12313_1_gram25_run32 : Option (Grid 12) := box12313_1_gram25_run32Rows.map Grid.ofRows
private theorem box12313_1_gram25_run32_eq : (box12313_1_gram25_run0.bind (run row12313Orientation.signs 1 0x3061)) = box12313_1_gram25_run32 := by decide +kernel

private theorem box12313_1_gram25_run : box12313_1_gram24_left.bind (run row12313Orientation.signs 33 0x30616031613063206310321061a46082a14242a02130a120612082a360a2a082a0413210a18221303210213032a84296a086829586b985b964b9a3b7b39797b692b6) = box12313_1_gram25_run32 :=
  run_from_eq row12313Orientation.signs 32 1 0x30616031613063206310321061a46082a14242a02130a120612082a360a2a082a0413210a18221303210213032a84296a086829586b985b964b9a3b7b39797b692b6 box12313_1_gram25_run0_eq (box12313_1_gram25_run32_eq)

def box12313_1_gram25 : Tree 12 := .close 33 0x30616031613063206310321061a46082a14242a02130a120612082a360a2a082a0413210a18221303210213032a84296a086829586b985b964b9a3b7b39797b692b6
private theorem box12313_1_gram25_checked : box12313_1_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram25_run (by decide +kernel)

private def box12313_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram24_right.bind (run row12313Orientation.signs 12 0x42a5a59665b965b8a9b674a6829586b985b964b9a9b797b6))).map Grid.toRows)
private def box12313_1_gram26_run0 : Option (Grid 12) := box12313_1_gram26_run0Rows.map Grid.ofRows
private theorem box12313_1_gram26_run0_eq : (box12313_1_gram24_right.bind (run row12313Orientation.signs 12 0x42a5a59665b965b8a9b674a6829586b985b964b9a9b797b6)) = box12313_1_gram26_run0 := by decide +kernel

private theorem box12313_1_gram26_run : box12313_1_gram24_right.bind (run row12313Orientation.signs 12 0x42a5a59665b965b8a9b674a6829586b985b964b9a9b797b6) = box12313_1_gram26_run0 :=
  box12313_1_gram26_run0_eq

private def box12313_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram26_run0 0 0 6 11 (-74007615705497) false).map Grid.toRows)
private def box12313_1_gram26_left : Option (Grid 12) := box12313_1_gram26_leftRows.map Grid.ofRows
private theorem box12313_1_gram26_left_eq : splitChild? row12313Orientation.signs box12313_1_gram26_run0 0 0 6 11 (-74007615705497) false = box12313_1_gram26_left := by decide +kernel

private def box12313_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram26_run0 0 0 6 11 (-74007615705497) true).map Grid.toRows)
private def box12313_1_gram26_right : Option (Grid 12) := box12313_1_gram26_rightRows.map Grid.ofRows
private theorem box12313_1_gram26_right_eq : splitChild? row12313Orientation.signs box12313_1_gram26_run0 0 0 6 11 (-74007615705497) true = box12313_1_gram26_right := by decide +kernel

private def box12313_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram26_left.bind (run row12313Orientation.signs 32 0x321021b932a8b1977195a3759175b1945194917474535362514232412130321074a953a832a8a8b697a6a5964296b29582954375926591a45362213086b965b964b974a964a953b832a8a3b763b7a9b6a8b6a7b697b692b6b386))).map Grid.toRows)
private def box12313_1_gram27_run0 : Option (Grid 12) := box12313_1_gram27_run0Rows.map Grid.ofRows
private theorem box12313_1_gram27_run0_eq : (box12313_1_gram26_left.bind (run row12313Orientation.signs 32 0x321021b932a8b1977195a3759175b1945194917474535362514232412130321074a953a832a8a8b697a6a5964296b29582954375926591a45362213086b965b964b974a964a953b832a8a3b763b7a9b6a8b6a7b697b692b6b386)) = box12313_1_gram27_run0 := by decide +kernel

private def box12313_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram27_run0.bind (run row12313Orientation.signs 13 0x321021b932a8b1977195a3759175b19451949174745353625142))).map Grid.toRows)
private def box12313_1_gram27_run32 : Option (Grid 12) := box12313_1_gram27_run32Rows.map Grid.ofRows
private theorem box12313_1_gram27_run32_eq : (box12313_1_gram27_run0.bind (run row12313Orientation.signs 13 0x321021b932a8b1977195a3759175b19451949174745353625142)) = box12313_1_gram27_run32 := by decide +kernel

private theorem box12313_1_gram27_run : box12313_1_gram26_left.bind (run row12313Orientation.signs 45 0x321021b932a8b1977195a3759175b1945194917474535362514232412130321074a953a832a8a8b697a6a5964296b29582954375926591a45362213086b965b964b974a964a953b832a8a3b763b7a9b6a8b6a7b697b692b6b386) = box12313_1_gram27_run32 :=
  run_from_eq row12313Orientation.signs 32 13 0x321021b932a8b1977195a3759175b1945194917474535362514232412130321074a953a832a8a8b697a6a5964296b29582954375926591a45362213086b965b964b974a964a953b832a8a3b763b7a9b6a8b6a7b697b692b6b386 box12313_1_gram27_run0_eq (box12313_1_gram27_run32_eq)

def box12313_1_gram27 : Tree 12 := .close 45 0x321021b932a8b1977195a3759175b1945194917474535362514232412130321074a953a832a8a8b697a6a5964296b29582954375926591a45362213086b965b964b974a964a953b832a8a3b763b7a9b6a8b6a7b697b692b6b386
private theorem box12313_1_gram27_checked : box12313_1_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram27_run (by decide +kernel)

private def box12313_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram26_right.bind (run row12313Orientation.signs 21 0x91755194917451422130321074a932a897a6429674a58295926591a4213065b964a932a8a3b7a9b6a7b6))).map Grid.toRows)
private def box12313_1_gram28_run0 : Option (Grid 12) := box12313_1_gram28_run0Rows.map Grid.ofRows
private theorem box12313_1_gram28_run0_eq : (box12313_1_gram26_right.bind (run row12313Orientation.signs 21 0x91755194917451422130321074a932a897a6429674a58295926591a4213065b964a932a8a3b7a9b6a7b6)) = box12313_1_gram28_run0 := by decide +kernel

private theorem box12313_1_gram28_run : box12313_1_gram26_right.bind (run row12313Orientation.signs 21 0x91755194917451422130321074a932a897a6429674a58295926591a4213065b964a932a8a3b7a9b6a7b6) = box12313_1_gram28_run0 :=
  box12313_1_gram28_run0_eq

def box12313_1_gram28 : Tree 12 := .close 21 0x91755194917451422130321074a932a897a6429674a58295926591a4213065b964a932a8a3b7a9b6a7b6
private theorem box12313_1_gram28_checked : box12313_1_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram28_run (by decide +kernel)

def box12313_1_gram26 : Tree 12 := .split 12 0x42a5a59665b965b8a9b674a6829586b985b964b9a9b797b6 6 11 (-74007615705497) box12313_1_gram27 box12313_1_gram28
private theorem box12313_1_gram26_checked : box12313_1_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram26_run box12313_1_gram26_left_eq box12313_1_gram26_right_eq box12313_1_gram27_checked box12313_1_gram28_checked

def box12313_1_gram24 : Tree 12 := .split 3 0xa7b692b682b6 9 11 (-85872992000668) box12313_1_gram25 box12313_1_gram26
private theorem box12313_1_gram24_checked : box12313_1_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram24_run box12313_1_gram24_left_eq box12313_1_gram24_right_eq box12313_1_gram25_checked box12313_1_gram26_checked

def box12313_1_gram16 : Tree 12 := .split 0 0x0 6 11 (-85872992000668) box12313_1_gram17 box12313_1_gram24
private theorem box12313_1_gram16_checked : box12313_1_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram16_run box12313_1_gram16_left_eq box12313_1_gram16_right_eq box12313_1_gram17_checked box12313_1_gram24_checked

private def box12313_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram15_right.bind (run row12313Orientation.signs 32 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a0865086a0768295b98543759265608287b986b985b965b964b953b8b38774a68295b985926587b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_1_gram29_run0 : Option (Grid 12) := box12313_1_gram29_run0Rows.map Grid.ofRows
private theorem box12313_1_gram29_run0_eq : (box12313_1_gram15_right.bind (run row12313Orientation.signs 32 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a0865086a0768295b98543759265608287b986b985b965b964b953b8b38774a68295b985926587b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7)) = box12313_1_gram29_run0 := by decide +kernel

private def box12313_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram29_run0.bind (run row12313Orientation.signs 32 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a086))).map Grid.toRows)
private def box12313_1_gram29_run32 : Option (Grid 12) := box12313_1_gram29_run32Rows.map Grid.ofRows
private theorem box12313_1_gram29_run32_eq : (box12313_1_gram29_run0.bind (run row12313Orientation.signs 32 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a086)) = box12313_1_gram29_run32 := by decide +kernel

private def box12313_1_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram29_run32.bind (run row12313Orientation.signs 8 0x61a46152a142514242a064802130a120))).map Grid.toRows)
private def box12313_1_gram29_run64 : Option (Grid 12) := box12313_1_gram29_run64Rows.map Grid.ofRows
private theorem box12313_1_gram29_run64_eq : (box12313_1_gram29_run32.bind (run row12313Orientation.signs 8 0x61a46152a142514242a064802130a120)) = box12313_1_gram29_run64 := by decide +kernel

private theorem box12313_1_gram29_run : box12313_1_gram15_right.bind (run row12313Orientation.signs 72 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a0865086a0768295b98543759265608287b986b985b965b964b953b8b38774a68295b985926587b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7) = box12313_1_gram29_run64 :=
  run_from_eq row12313Orientation.signs 32 40 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a0865086a0768295b98543759265608287b986b985b965b964b953b8b38774a68295b985926587b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7 box12313_1_gram29_run0_eq (run_from_eq row12313Orientation.signs 32 8 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a086 box12313_1_gram29_run32_eq (box12313_1_gram29_run64_eq))

def box12313_1_gram29 : Tree 12 := .close 72 0x61a46152a142514242a064802130a12032104296a286a0868295926551744031648032602130431086b965b984b9519774a6b985437591a4608240313260a120512086b985b964b953b8b38774a6a0865086a0768295b98543759265608287b986b985b965b964b953b8b38774a68295b985926587b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7
private theorem box12313_1_gram29_checked : box12313_1_gram29.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram29_run (by decide +kernel)

def box12313_1_gram15 : Tree 12 := .split 2 0xa7b6b386 9 11 (-62142239410325) box12313_1_gram16 box12313_1_gram29
private theorem box12313_1_gram15_checked : box12313_1_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box12313_1_gram15_run box12313_1_gram15_left_eq box12313_1_gram15_right_eq box12313_1_gram16_checked box12313_1_gram29_checked

private def box12313_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram14_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_1_gram30_run0 : Option (Grid 12) := box12313_1_gram30_run0Rows.map Grid.ofRows
private theorem box12313_1_gram30_run0_eq : (box12313_1_gram14_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_1_gram30_run0 := by decide +kernel

private theorem box12313_1_gram30_run : box12313_1_gram14_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_1_gram30_run0 :=
  box12313_1_gram30_run0_eq

private def box12313_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram30_run0 0 0 9 11 (-62142239410325) false).map Grid.toRows)
private def box12313_1_gram30_left : Option (Grid 12) := box12313_1_gram30_leftRows.map Grid.ofRows
private theorem box12313_1_gram30_left_eq : splitChild? row12313Orientation.signs box12313_1_gram30_run0 0 0 9 11 (-62142239410325) false = box12313_1_gram30_left := by decide +kernel

private def box12313_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_1_gram30_run0 0 0 9 11 (-62142239410325) true).map Grid.toRows)
private def box12313_1_gram30_right : Option (Grid 12) := box12313_1_gram30_rightRows.map Grid.ofRows
private theorem box12313_1_gram30_right_eq : splitChild? row12313Orientation.signs box12313_1_gram30_run0 0 0 9 11 (-62142239410325) true = box12313_1_gram30_right := by decide +kernel

private def box12313_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram30_left.bind (run row12313Orientation.signs 32 0x321032a8219792b672b6b286b2958295729591a482a3a13292712130321072b697a691a4a132213032a8a3b7b6a7b387a9b6a7b687b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6))).map Grid.toRows)
private def box12313_1_gram31_run0 : Option (Grid 12) := box12313_1_gram31_run0Rows.map Grid.ofRows
private theorem box12313_1_gram31_run0_eq : (box12313_1_gram30_left.bind (run row12313Orientation.signs 32 0x321032a8219792b672b6b286b2958295729591a482a3a13292712130321072b697a691a4a132213032a8a3b7b6a7b387a9b6a7b687b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6)) = box12313_1_gram31_run0 := by decide +kernel

private def box12313_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram31_run0.bind (run row12313Orientation.signs 6 0x321032a8219792b672b6b286))).map Grid.toRows)
private def box12313_1_gram31_run32 : Option (Grid 12) := box12313_1_gram31_run32Rows.map Grid.ofRows
private theorem box12313_1_gram31_run32_eq : (box12313_1_gram31_run0.bind (run row12313Orientation.signs 6 0x321032a8219792b672b6b286)) = box12313_1_gram31_run32 := by decide +kernel

private theorem box12313_1_gram31_run : box12313_1_gram30_left.bind (run row12313Orientation.signs 38 0x321032a8219792b672b6b286b2958295729591a482a3a13292712130321072b697a691a4a132213032a8a3b7b6a7b387a9b6a7b687b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6) = box12313_1_gram31_run32 :=
  run_from_eq row12313Orientation.signs 32 6 0x321032a8219792b672b6b286b2958295729591a482a3a13292712130321072b697a691a4a132213032a8a3b7b6a7b387a9b6a7b687b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6 box12313_1_gram31_run0_eq (box12313_1_gram31_run32_eq)

def box12313_1_gram31 : Tree 12 := .close 38 0x321032a8219792b672b6b286b2958295729591a482a3a13292712130321072b697a691a4a132213032a8a3b7b6a7b387a9b6a7b687b6b386829585b9a9b763b7b6a7b387a7b697b687b692b6
private theorem box12313_1_gram31_checked : box12313_1_gram31.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box12313_1_gram31_run (by decide +kernel)

private def box12313_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_1_gram30_right.bind (run row12313Orientation.signs 22 0x219772b697a6926591a4a182213065b965b832a8a3b7a9b6b3868295b98585b9a9b763b7b38787b692b5b2a5))).map Grid.toRows)
private def box12313_1_gram32_run0 : Option (Grid 12) := box12313_1_gram32_run0Rows.map Grid.ofRows
private theorem box12313_1_gram32_run0_eq : (box12313_1_gram30_right.bind (run row12313Orientation.signs 22 0x219772b697a6926591a4a182213065b965b832a8a3b7a9b6b3868295b98585b9a9b763b7b38787b692b5b2a5)) = box12313_1_gram32_run0 := by decide +kernel

private theorem box12313_1_gram32_run : box12313_1_gram30_right.bind (run row12313Orientation.signs 22 0x219772b697a6926591a4a182213065b965b832a8a3b7a9b6b3868295b98585b9a9b763b7b38787b692b5b2a5) = box12313_1_gram32_run0 :=
  box12313_1_gram32_run0_eq

def box12313_1_gram32 : Tree 12 := .close 22 0x219772b697a6926591a4a182213065b965b832a8a3b7a9b6b3868295b98585b9a9b763b7b38787b692b5b2a5
private theorem box12313_1_gram32_checked : box12313_1_gram32.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box12313_1_gram32_run (by decide +kernel)

def box12313_1_gram30 : Tree 12 := .split 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-62142239410325) box12313_1_gram31 box12313_1_gram32
private theorem box12313_1_gram30_checked : box12313_1_gram30.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram30_run box12313_1_gram30_left_eq box12313_1_gram30_right_eq box12313_1_gram31_checked box12313_1_gram32_checked

def box12313_1_gram14 : Tree 12 := .split 0 0x0 6 11 (-62142239410325) box12313_1_gram15 box12313_1_gram30
private theorem box12313_1_gram14_checked : box12313_1_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram14_run box12313_1_gram14_left_eq box12313_1_gram14_right_eq box12313_1_gram15_checked box12313_1_gram30_checked

def box12313_1_gram8 : Tree 12 := .split 0 0x0 9 11 (-109603744591010) box12313_1_gram9 box12313_1_gram14
private theorem box12313_1_gram8_checked : box12313_1_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_1_gram8_run box12313_1_gram8_left_eq box12313_1_gram8_right_eq box12313_1_gram9_checked box12313_1_gram14_checked

def box12313_1_gram0 : Tree 12 := .split 6 0x321021303210213032104031 6 11 (-109603744591010) box12313_1_gram1 box12313_1_gram8
private theorem box12313_1_gram0_checked : box12313_1_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_1_start = true :=
  Tree.checkToFrom_split_eq box12313_1_gram0_run box12313_1_gram0_left_eq box12313_1_gram0_right_eq box12313_1_gram1_checked box12313_1_gram8_checked

def box12313_1 : CoherenceTree 12 := .box box12313_1_gram0

theorem box12313_1_checked : box12313_1.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12313_1_gram0)
    box12313_1_start_eq box12313_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
