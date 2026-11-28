module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12864_4_start : Option (Grid 12) := box12864_4_startRows.map Grid.ofRows
private theorem box12864_4_start_eq : (some (angleStart row12864Pattern row12864Cuts (205265626766245, 205635062673177))) = box12864_4_start := by decide +kernel

private def box12864_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_start.bind (run row12864Orientation.signs 16 0x21303210ba7572a12130321075ba40312130321085b743b7829563b4b1732130))).map Grid.toRows)
private def box12864_4_gram0_run0 : Option (Grid 12) := box12864_4_gram0_run0Rows.map Grid.ofRows
private theorem box12864_4_gram0_run0_eq : (box12864_4_start.bind (run row12864Orientation.signs 16 0x21303210ba7572a12130321075ba40312130321085b743b7829563b4b1732130)) = box12864_4_gram0_run0 := by decide +kernel

private theorem box12864_4_gram0_run : box12864_4_start.bind (run row12864Orientation.signs 16 0x21303210ba7572a12130321075ba40312130321085b743b7829563b4b1732130) = box12864_4_gram0_run0 :=
  box12864_4_gram0_run0_eq

private def box12864_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram0_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box12864_4_gram0_left : Option (Grid 12) := box12864_4_gram0_leftRows.map Grid.ofRows
private theorem box12864_4_gram0_left_eq : splitChild? row12864Orientation.signs box12864_4_gram0_run0 0 0 4 6 (-111770001300544) false = box12864_4_gram0_left := by decide +kernel

private def box12864_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram0_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box12864_4_gram0_right : Option (Grid 12) := box12864_4_gram0_rightRows.map Grid.ofRows
private theorem box12864_4_gram0_right_eq : splitChild? row12864Orientation.signs box12864_4_gram0_run0 0 0 4 6 (-111770001300544) true = box12864_4_gram0_right := by decide +kernel

private def box12864_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4))).map Grid.toRows)
private def box12864_4_gram1_run0 : Option (Grid 12) := box12864_4_gram1_run0Rows.map Grid.ofRows
private theorem box12864_4_gram1_run0_eq : (box12864_4_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4)) = box12864_4_gram1_run0 := by decide +kernel

private theorem box12864_4_gram1_run : box12864_4_gram0_left.bind (run row12864Orientation.signs 5 0x403143b774b663b465a4) = box12864_4_gram1_run0 :=
  box12864_4_gram1_run0_eq

private def box12864_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram1_run0 0 0 5 6 (77036139078540) false).map Grid.toRows)
private def box12864_4_gram1_left : Option (Grid 12) := box12864_4_gram1_leftRows.map Grid.ofRows
private theorem box12864_4_gram1_left_eq : splitChild? row12864Orientation.signs box12864_4_gram1_run0 0 0 5 6 (77036139078540) false = box12864_4_gram1_left := by decide +kernel

private def box12864_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram1_run0 0 0 5 6 (77036139078540) true).map Grid.toRows)
private def box12864_4_gram1_right : Option (Grid 12) := box12864_4_gram1_rightRows.map Grid.ofRows
private theorem box12864_4_gram1_right_eq : splitChild? row12864Orientation.signs box12864_4_gram1_run0 0 0 5 6 (77036139078540) true = box12864_4_gram1_right := by decide +kernel

private theorem box12864_4_gram2_run : box12864_4_gram1_left.bind (run row12864Orientation.signs 0 0x0) = box12864_4_gram1_left :=
  run_from_zero row12864Orientation.signs 0 box12864_4_gram1_left

private def box12864_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram1_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box12864_4_gram2_left : Option (Grid 12) := box12864_4_gram2_leftRows.map Grid.ofRows
private theorem box12864_4_gram2_left_eq : splitChild? row12864Orientation.signs box12864_4_gram1_left 0 0 4 6 (-158702531986861) false = box12864_4_gram2_left := by decide +kernel

private def box12864_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram1_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box12864_4_gram2_right : Option (Grid 12) := box12864_4_gram2_rightRows.map Grid.ofRows
private theorem box12864_4_gram2_right_eq : splitChild? row12864Orientation.signs box12864_4_gram1_left 0 0 4 6 (-158702531986861) true = box12864_4_gram2_right := by decide +kernel

private def box12864_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram2_left.bind (run row12864Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12864_4_gram3_run0 : Option (Grid 12) := box12864_4_gram3_run0Rows.map Grid.ofRows
private theorem box12864_4_gram3_run0_eq : (box12864_4_gram2_left.bind (run row12864Orientation.signs 1 0xb264)) = box12864_4_gram3_run0 := by decide +kernel

private theorem box12864_4_gram3_run : box12864_4_gram2_left.bind (run row12864Orientation.signs 1 0xb264) = box12864_4_gram3_run0 :=
  box12864_4_gram3_run0_eq

def box12864_4_gram3 : Tree 12 := .close 1 0xb264
private theorem box12864_4_gram3_checked : box12864_4_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram3_run (by decide +kernel)

private def box12864_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram2_right.bind (run row12864Orientation.signs 3 0x619491a2a964))).map Grid.toRows)
private def box12864_4_gram4_run0 : Option (Grid 12) := box12864_4_gram4_run0Rows.map Grid.ofRows
private theorem box12864_4_gram4_run0_eq : (box12864_4_gram2_right.bind (run row12864Orientation.signs 3 0x619491a2a964)) = box12864_4_gram4_run0 := by decide +kernel

private theorem box12864_4_gram4_run : box12864_4_gram2_right.bind (run row12864Orientation.signs 3 0x619491a2a964) = box12864_4_gram4_run0 :=
  box12864_4_gram4_run0_eq

private def box12864_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram4_run0 0 0 5 6 (50915450213828) false).map Grid.toRows)
private def box12864_4_gram4_left : Option (Grid 12) := box12864_4_gram4_leftRows.map Grid.ofRows
private theorem box12864_4_gram4_left_eq : splitChild? row12864Orientation.signs box12864_4_gram4_run0 0 0 5 6 (50915450213828) false = box12864_4_gram4_left := by decide +kernel

private def box12864_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram4_run0 0 0 5 6 (50915450213828) true).map Grid.toRows)
private def box12864_4_gram4_right : Option (Grid 12) := box12864_4_gram4_rightRows.map Grid.ofRows
private theorem box12864_4_gram4_right_eq : splitChild? row12864Orientation.signs box12864_4_gram4_run0 0 0 5 6 (50915450213828) true = box12864_4_gram4_right := by decide +kernel

private def box12864_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram4_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_4_gram5_run0 : Option (Grid 12) := box12864_4_gram5_run0Rows.map Grid.ofRows
private theorem box12864_4_gram5_run0_eq : (box12864_4_gram4_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_4_gram5_run0 := by decide +kernel

private theorem box12864_4_gram5_run : box12864_4_gram4_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_4_gram5_run0 :=
  box12864_4_gram5_run0_eq

def box12864_4_gram5 : Tree 12 := .close 1 0xb652
private theorem box12864_4_gram5_checked : box12864_4_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram5_run (by decide +kernel)

private def box12864_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram4_right.bind (run row12864Orientation.signs 22 0x72a6a29595a4a694a9647261a921a6212130321021a961b4a964b1a291a2a6712130321021a9b265a964a654))).map Grid.toRows)
private def box12864_4_gram6_run0 : Option (Grid 12) := box12864_4_gram6_run0Rows.map Grid.ofRows
private theorem box12864_4_gram6_run0_eq : (box12864_4_gram4_right.bind (run row12864Orientation.signs 22 0x72a6a29595a4a694a9647261a921a6212130321021a961b4a964b1a291a2a6712130321021a9b265a964a654)) = box12864_4_gram6_run0 := by decide +kernel

private theorem box12864_4_gram6_run : box12864_4_gram4_right.bind (run row12864Orientation.signs 22 0x72a6a29595a4a694a9647261a921a6212130321021a961b4a964b1a291a2a6712130321021a9b265a964a654) = box12864_4_gram6_run0 :=
  box12864_4_gram6_run0_eq

def box12864_4_gram6 : Tree 12 := .close 22 0x72a6a29595a4a694a9647261a921a6212130321021a961b4a964b1a291a2a6712130321021a9b265a964a654
private theorem box12864_4_gram6_checked : box12864_4_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram6_run (by decide +kernel)

def box12864_4_gram4 : Tree 12 := .split 3 0x619491a2a964 5 6 (50915450213828) box12864_4_gram5 box12864_4_gram6
private theorem box12864_4_gram4_checked : box12864_4_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram4_run box12864_4_gram4_left_eq box12864_4_gram4_right_eq box12864_4_gram5_checked box12864_4_gram6_checked

def box12864_4_gram2 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box12864_4_gram3 box12864_4_gram4
private theorem box12864_4_gram2_checked : box12864_4_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram2_run box12864_4_gram2_left_eq box12864_4_gram2_right_eq box12864_4_gram3_checked box12864_4_gram4_checked

private def box12864_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram1_right.bind (run row12864Orientation.signs 20 0x312021a93265a96453646354645365435362321021a9a964a65464535362324043b7746542655364))).map Grid.toRows)
private def box12864_4_gram7_run0 : Option (Grid 12) := box12864_4_gram7_run0Rows.map Grid.ofRows
private theorem box12864_4_gram7_run0_eq : (box12864_4_gram1_right.bind (run row12864Orientation.signs 20 0x312021a93265a96453646354645365435362321021a9a964a65464535362324043b7746542655364)) = box12864_4_gram7_run0 := by decide +kernel

private theorem box12864_4_gram7_run : box12864_4_gram1_right.bind (run row12864Orientation.signs 20 0x312021a93265a96453646354645365435362321021a9a964a65464535362324043b7746542655364) = box12864_4_gram7_run0 :=
  box12864_4_gram7_run0_eq

def box12864_4_gram7 : Tree 12 := .close 20 0x312021a93265a96453646354645365435362321021a9a964a65464535362324043b7746542655364
private theorem box12864_4_gram7_checked : box12864_4_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram7_run (by decide +kernel)

def box12864_4_gram1 : Tree 12 := .split 5 0x403143b774b663b465a4 5 6 (77036139078540) box12864_4_gram2 box12864_4_gram7
private theorem box12864_4_gram1_checked : box12864_4_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram1_run box12864_4_gram1_left_eq box12864_4_gram1_right_eq box12864_4_gram2_checked box12864_4_gram7_checked

private theorem box12864_4_gram8_run : box12864_4_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_4_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_4_gram0_right

private def box12864_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram0_right 0 0 5 6 (103692110081250) false).map Grid.toRows)
private def box12864_4_gram8_left : Option (Grid 12) := box12864_4_gram8_leftRows.map Grid.ofRows
private theorem box12864_4_gram8_left_eq : splitChild? row12864Orientation.signs box12864_4_gram0_right 0 0 5 6 (103692110081250) false = box12864_4_gram8_left := by decide +kernel

private def box12864_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram0_right 0 0 5 6 (103692110081250) true).map Grid.toRows)
private def box12864_4_gram8_right : Option (Grid 12) := box12864_4_gram8_rightRows.map Grid.ofRows
private theorem box12864_4_gram8_right_eq : splitChild? row12864Orientation.signs box12864_4_gram0_right 0 0 5 6 (103692110081250) true = box12864_4_gram8_right := by decide +kernel

private theorem box12864_4_gram9_run : box12864_4_gram8_left.bind (run row12864Orientation.signs 0 0x0) = box12864_4_gram8_left :=
  run_from_zero row12864Orientation.signs 0 box12864_4_gram8_left

private def box12864_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram8_left 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box12864_4_gram9_left : Option (Grid 12) := box12864_4_gram9_leftRows.map Grid.ofRows
private theorem box12864_4_gram9_left_eq : splitChild? row12864Orientation.signs box12864_4_gram8_left 0 0 4 6 (-64837470614227) false = box12864_4_gram9_left := by decide +kernel

private def box12864_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram8_left 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box12864_4_gram9_right : Option (Grid 12) := box12864_4_gram9_rightRows.map Grid.ofRows
private theorem box12864_4_gram9_right_eq : splitChild? row12864Orientation.signs box12864_4_gram8_left 0 0 4 6 (-64837470614227) true = box12864_4_gram9_right := by decide +kernel

private theorem box12864_4_gram10_run : box12864_4_gram9_left.bind (run row12864Orientation.signs 0 0x0) = box12864_4_gram9_left :=
  run_from_zero row12864Orientation.signs 0 box12864_4_gram9_left

private def box12864_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram9_left 0 0 5 6 (60798525004580) false).map Grid.toRows)
private def box12864_4_gram10_left : Option (Grid 12) := box12864_4_gram10_leftRows.map Grid.ofRows
private theorem box12864_4_gram10_left_eq : splitChild? row12864Orientation.signs box12864_4_gram9_left 0 0 5 6 (60798525004580) false = box12864_4_gram10_left := by decide +kernel

private def box12864_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram9_left 0 0 5 6 (60798525004580) true).map Grid.toRows)
private def box12864_4_gram10_right : Option (Grid 12) := box12864_4_gram10_rightRows.map Grid.ofRows
private theorem box12864_4_gram10_right_eq : splitChild? row12864Orientation.signs box12864_4_gram9_left 0 0 5 6 (60798525004580) true = box12864_4_gram10_right := by decide +kernel

private def box12864_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram10_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_4_gram11_run0 : Option (Grid 12) := box12864_4_gram11_run0Rows.map Grid.ofRows
private theorem box12864_4_gram11_run0_eq : (box12864_4_gram10_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_4_gram11_run0 := by decide +kernel

private theorem box12864_4_gram11_run : box12864_4_gram10_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_4_gram11_run0 :=
  box12864_4_gram11_run0_eq

def box12864_4_gram11 : Tree 12 := .close 2 0xb652b265
private theorem box12864_4_gram11_checked : box12864_4_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram11_run (by decide +kernel)

private def box12864_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram10_right.bind (run row12864Orientation.signs 4 0x619491a2a964a654))).map Grid.toRows)
private def box12864_4_gram12_run0 : Option (Grid 12) := box12864_4_gram12_run0Rows.map Grid.ofRows
private theorem box12864_4_gram12_run0_eq : (box12864_4_gram10_right.bind (run row12864Orientation.signs 4 0x619491a2a964a654)) = box12864_4_gram12_run0 := by decide +kernel

private theorem box12864_4_gram12_run : box12864_4_gram10_right.bind (run row12864Orientation.signs 4 0x619491a2a964a654) = box12864_4_gram12_run0 :=
  box12864_4_gram12_run0_eq

private def box12864_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram12_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box12864_4_gram12_left : Option (Grid 12) := box12864_4_gram12_leftRows.map Grid.ofRows
private theorem box12864_4_gram12_left_eq : splitChild? row12864Orientation.signs box12864_4_gram12_run0 0 0 4 6 (-88303735957386) false = box12864_4_gram12_left := by decide +kernel

private def box12864_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram12_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box12864_4_gram12_right : Option (Grid 12) := box12864_4_gram12_rightRows.map Grid.ofRows
private theorem box12864_4_gram12_right_eq : splitChild? row12864Orientation.signs box12864_4_gram12_run0 0 0 4 6 (-88303735957386) true = box12864_4_gram12_right := by decide +kernel

private def box12864_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram12_left.bind (run row12864Orientation.signs 21 0xa95292a1a2717261a9212130321021a96194a96491a261a26152a6712130321021a96194a9645164a654))).map Grid.toRows)
private def box12864_4_gram13_run0 : Option (Grid 12) := box12864_4_gram13_run0Rows.map Grid.ofRows
private theorem box12864_4_gram13_run0_eq : (box12864_4_gram12_left.bind (run row12864Orientation.signs 21 0xa95292a1a2717261a9212130321021a96194a96491a261a26152a6712130321021a96194a9645164a654)) = box12864_4_gram13_run0 := by decide +kernel

private theorem box12864_4_gram13_run : box12864_4_gram12_left.bind (run row12864Orientation.signs 21 0xa95292a1a2717261a9212130321021a96194a96491a261a26152a6712130321021a96194a9645164a654) = box12864_4_gram13_run0 :=
  box12864_4_gram13_run0_eq

def box12864_4_gram13 : Tree 12 := .close 21 0xa95292a1a2717261a9212130321021a96194a96491a261a26152a6712130321021a96194a9645164a654
private theorem box12864_4_gram13_checked : box12864_4_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram13_run (by decide +kernel)

private def box12864_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram12_right.bind (run row12864Orientation.signs 22 0xa95292a1a2717261a9212130321021a6a164916461a2615272a12130321021a9a964a671619491a2a964a654))).map Grid.toRows)
private def box12864_4_gram14_run0 : Option (Grid 12) := box12864_4_gram14_run0Rows.map Grid.ofRows
private theorem box12864_4_gram14_run0_eq : (box12864_4_gram12_right.bind (run row12864Orientation.signs 22 0xa95292a1a2717261a9212130321021a6a164916461a2615272a12130321021a9a964a671619491a2a964a654)) = box12864_4_gram14_run0 := by decide +kernel

private theorem box12864_4_gram14_run : box12864_4_gram12_right.bind (run row12864Orientation.signs 22 0xa95292a1a2717261a9212130321021a6a164916461a2615272a12130321021a9a964a671619491a2a964a654) = box12864_4_gram14_run0 :=
  box12864_4_gram14_run0_eq

def box12864_4_gram14 : Tree 12 := .close 22 0xa95292a1a2717261a9212130321021a6a164916461a2615272a12130321021a9a964a671619491a2a964a654
private theorem box12864_4_gram14_checked : box12864_4_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram14_run (by decide +kernel)

def box12864_4_gram12 : Tree 12 := .split 4 0x619491a2a964a654 4 6 (-88303735957386) box12864_4_gram13 box12864_4_gram14
private theorem box12864_4_gram12_checked : box12864_4_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram12_run box12864_4_gram12_left_eq box12864_4_gram12_right_eq box12864_4_gram13_checked box12864_4_gram14_checked

def box12864_4_gram10 : Tree 12 := .split 0 0x0 5 6 (60798525004580) box12864_4_gram11 box12864_4_gram12
private theorem box12864_4_gram10_checked : box12864_4_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram10_run box12864_4_gram10_left_eq box12864_4_gram10_right_eq box12864_4_gram11_checked box12864_4_gram12_checked

private theorem box12864_4_gram15_run : box12864_4_gram9_right.bind (run row12864Orientation.signs 0 0x0) = box12864_4_gram9_right :=
  run_from_zero row12864Orientation.signs 0 box12864_4_gram9_right

private def box12864_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram9_right 0 0 5 6 (60798525004580) false).map Grid.toRows)
private def box12864_4_gram15_left : Option (Grid 12) := box12864_4_gram15_leftRows.map Grid.ofRows
private theorem box12864_4_gram15_left_eq : splitChild? row12864Orientation.signs box12864_4_gram9_right 0 0 5 6 (60798525004580) false = box12864_4_gram15_left := by decide +kernel

private def box12864_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram9_right 0 0 5 6 (60798525004580) true).map Grid.toRows)
private def box12864_4_gram15_right : Option (Grid 12) := box12864_4_gram15_rightRows.map Grid.ofRows
private theorem box12864_4_gram15_right_eq : splitChild? row12864Orientation.signs box12864_4_gram9_right 0 0 5 6 (60798525004580) true = box12864_4_gram15_right := by decide +kernel

private def box12864_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_4_gram16_run0 : Option (Grid 12) := box12864_4_gram16_run0Rows.map Grid.ofRows
private theorem box12864_4_gram16_run0_eq : (box12864_4_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_4_gram16_run0 := by decide +kernel

private theorem box12864_4_gram16_run : box12864_4_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_4_gram16_run0 :=
  box12864_4_gram16_run0_eq

def box12864_4_gram16 : Tree 12 := .close 2 0xb652b265
private theorem box12864_4_gram16_checked : box12864_4_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram16_run (by decide +kernel)

private def box12864_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram15_right.bind (run row12864Orientation.signs 11 0x32414031213043203241403143204031432042b6b265))).map Grid.toRows)
private def box12864_4_gram17_run0 : Option (Grid 12) := box12864_4_gram17_run0Rows.map Grid.ofRows
private theorem box12864_4_gram17_run0_eq : (box12864_4_gram15_right.bind (run row12864Orientation.signs 11 0x32414031213043203241403143204031432042b6b265)) = box12864_4_gram17_run0 := by decide +kernel

private theorem box12864_4_gram17_run : box12864_4_gram15_right.bind (run row12864Orientation.signs 11 0x32414031213043203241403143204031432042b6b265) = box12864_4_gram17_run0 :=
  box12864_4_gram17_run0_eq

private def box12864_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram17_run0 0 0 4 6 (-41371205271069) false).map Grid.toRows)
private def box12864_4_gram17_left : Option (Grid 12) := box12864_4_gram17_leftRows.map Grid.ofRows
private theorem box12864_4_gram17_left_eq : splitChild? row12864Orientation.signs box12864_4_gram17_run0 0 0 4 6 (-41371205271069) false = box12864_4_gram17_left := by decide +kernel

private def box12864_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram17_run0 0 0 4 6 (-41371205271069) true).map Grid.toRows)
private def box12864_4_gram17_right : Option (Grid 12) := box12864_4_gram17_rightRows.map Grid.ofRows
private theorem box12864_4_gram17_right_eq : splitChild? row12864Orientation.signs box12864_4_gram17_run0 0 0 4 6 (-41371205271069) true = box12864_4_gram17_right := by decide +kernel

private def box12864_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram17_left.bind (run row12864Orientation.signs 32 0x7152713275a172a172612130321021a6a26565a451a4a164516461a2a6712130321021a66194a16491a2a67161a761b46194a964b1a291a2a67121306120619432412130324121304265a65491a2))).map Grid.toRows)
private def box12864_4_gram18_run0 : Option (Grid 12) := box12864_4_gram18_run0Rows.map Grid.ofRows
private theorem box12864_4_gram18_run0_eq : (box12864_4_gram17_left.bind (run row12864Orientation.signs 32 0x7152713275a172a172612130321021a6a26565a451a4a164516461a2a6712130321021a66194a16491a2a67161a761b46194a964b1a291a2a67121306120619432412130324121304265a65491a2)) = box12864_4_gram18_run0 := by decide +kernel

private def box12864_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram18_run0.bind (run row12864Orientation.signs 7 0x7152713275a172a1726121303210))).map Grid.toRows)
private def box12864_4_gram18_run32 : Option (Grid 12) := box12864_4_gram18_run32Rows.map Grid.ofRows
private theorem box12864_4_gram18_run32_eq : (box12864_4_gram18_run0.bind (run row12864Orientation.signs 7 0x7152713275a172a1726121303210)) = box12864_4_gram18_run32 := by decide +kernel

private theorem box12864_4_gram18_run : box12864_4_gram17_left.bind (run row12864Orientation.signs 39 0x7152713275a172a172612130321021a6a26565a451a4a164516461a2a6712130321021a66194a16491a2a67161a761b46194a964b1a291a2a67121306120619432412130324121304265a65491a2) = box12864_4_gram18_run32 :=
  run_from_eq row12864Orientation.signs 32 7 0x7152713275a172a172612130321021a6a26565a451a4a164516461a2a6712130321021a66194a16491a2a67161a761b46194a964b1a291a2a67121306120619432412130324121304265a65491a2 box12864_4_gram18_run0_eq (box12864_4_gram18_run32_eq)

def box12864_4_gram18 : Tree 12 := .close 39 0x7152713275a172a172612130321021a6a26565a451a4a164516461a2a6712130321021a66194a16491a2a67161a761b46194a964b1a291a2a67121306120619432412130324121304265a65491a2
private theorem box12864_4_gram18_checked : box12864_4_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram18_run (by decide +kernel)

private def box12864_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram17_right.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a32121402130432063a732414031a32140212130432061a76152324140312140213043204265324140312130432042b695a46194b964a9645364a6543241403121304320))).map Grid.toRows)
private def box12864_4_gram19_run0 : Option (Grid 12) := box12864_4_gram19_run0Rows.map Grid.ofRows
private theorem box12864_4_gram19_run0_eq : (box12864_4_gram17_right.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a32121402130432063a732414031a32140212130432061a76152324140312140213043204265324140312130432042b695a46194b964a9645364a6543241403121304320)) = box12864_4_gram19_run0 := by decide +kernel

private def box12864_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram19_run0.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a3212140))).map Grid.toRows)
private def box12864_4_gram19_run32 : Option (Grid 12) := box12864_4_gram19_run32Rows.map Grid.ofRows
private theorem box12864_4_gram19_run32_eq : (box12864_4_gram19_run0.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a3212140)) = box12864_4_gram19_run32 := by decide +kernel

private def box12864_4_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram19_run32.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b06250629751905170516041))).map Grid.toRows)
private def box12864_4_gram19_run64 : Option (Grid 12) := box12864_4_gram19_run64Rows.map Grid.ofRows
private theorem box12864_4_gram19_run64_eq : (box12864_4_gram19_run32.bind (run row12864Orientation.signs 32 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b06250629751905170516041)) = box12864_4_gram19_run64 := by decide +kernel

private def box12864_4_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram19_run64.bind (run row12864Orientation.signs 2 0x87538571))).map Grid.toRows)
private def box12864_4_gram19_run96 : Option (Grid 12) := box12864_4_gram19_run96Rows.map Grid.ofRows
private theorem box12864_4_gram19_run96_eq : (box12864_4_gram19_run64.bind (run row12864Orientation.signs 2 0x87538571)) = box12864_4_gram19_run96 := by decide +kernel

private theorem box12864_4_gram19_run : box12864_4_gram17_right.bind (run row12864Orientation.signs 98 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a32121402130432063a732414031a32140212130432061a76152324140312140213043204265324140312130432042b695a46194b964a9645364a6543241403121304320) = box12864_4_gram19_run96 :=
  run_from_eq row12864Orientation.signs 32 66 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a32121402130432063a732414031a32140212130432061a76152324140312140213043204265324140312130432042b695a46194b964a9645364a6543241403121304320 box12864_4_gram19_run0_eq (run_from_eq row12864Orientation.signs 32 34 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a3212140 box12864_4_gram19_run32_eq (run_from_eq row12864Orientation.signs 32 2 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b06250629751905170516041 box12864_4_gram19_run64_eq (box12864_4_gram19_run96_eq)))

def box12864_4_gram19 : Tree 12 := .close 98 0x87538571875185b08590857090b8b098516487b381a2b3925062b980b95061505310321090b8b09882b68695b97590759065a894a8736043b062506297519051705160414031402184b021408230213043209765b0436043b0625062913275a1324190416041403140212130432063a7b3649364516451636043536232414031a32121402130432063a732414031a32140212130432061a76152324140312140213043204265324140312130432042b695a46194b964a9645364a6543241403121304320
private theorem box12864_4_gram19_checked : box12864_4_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram19_run (by decide +kernel)

def box12864_4_gram17 : Tree 12 := .split 11 0x32414031213043203241403143204031432042b6b265 4 6 (-41371205271069) box12864_4_gram18 box12864_4_gram19
private theorem box12864_4_gram17_checked : box12864_4_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram17_run box12864_4_gram17_left_eq box12864_4_gram17_right_eq box12864_4_gram18_checked box12864_4_gram19_checked

def box12864_4_gram15 : Tree 12 := .split 0 0x0 5 6 (60798525004580) box12864_4_gram16 box12864_4_gram17
private theorem box12864_4_gram15_checked : box12864_4_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram15_run box12864_4_gram15_left_eq box12864_4_gram15_right_eq box12864_4_gram16_checked box12864_4_gram17_checked

def box12864_4_gram9 : Tree 12 := .split 0 0x0 4 6 (-64837470614227) box12864_4_gram10 box12864_4_gram15
private theorem box12864_4_gram9_checked : box12864_4_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram9_run box12864_4_gram9_left_eq box12864_4_gram9_right_eq box12864_4_gram10_checked box12864_4_gram15_checked

private def box12864_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram8_right.bind (run row12864Orientation.signs 2 0x86956052))).map Grid.toRows)
private def box12864_4_gram20_run0 : Option (Grid 12) := box12864_4_gram20_run0Rows.map Grid.ofRows
private theorem box12864_4_gram20_run0_eq : (box12864_4_gram8_right.bind (run row12864Orientation.signs 2 0x86956052)) = box12864_4_gram20_run0 := by decide +kernel

private theorem box12864_4_gram20_run : box12864_4_gram8_right.bind (run row12864Orientation.signs 2 0x86956052) = box12864_4_gram20_run0 :=
  box12864_4_gram20_run0_eq

private def box12864_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram20_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box12864_4_gram20_left : Option (Grid 12) := box12864_4_gram20_leftRows.map Grid.ofRows
private theorem box12864_4_gram20_left_eq : splitChild? row12864Orientation.signs box12864_4_gram20_run0 0 0 4 6 (-64837470614227) false = box12864_4_gram20_left := by decide +kernel

private def box12864_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram20_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box12864_4_gram20_right : Option (Grid 12) := box12864_4_gram20_rightRows.map Grid.ofRows
private theorem box12864_4_gram20_right_eq : splitChild? row12864Orientation.signs box12864_4_gram20_run0 0 0 4 6 (-64837470614227) true = box12864_4_gram20_right := by decide +kernel

private def box12864_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram20_left.bind (run row12864Orientation.signs 32 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361a6212130321085b621a6436575a4635461a253626152a6712130321051b774a575a461946354b1a291a253622130321021a97465b26563b465a4a9645364a654))).map Grid.toRows)
private def box12864_4_gram21_run0 : Option (Grid 12) := box12864_4_gram21_run0Rows.map Grid.ofRows
private theorem box12864_4_gram21_run0_eq : (box12864_4_gram20_left.bind (run row12864Orientation.signs 32 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361a6212130321085b621a6436575a4635461a253626152a6712130321051b774a575a461946354b1a291a253622130321021a97465b26563b465a4a9645364a654)) = box12864_4_gram21_run0 := by decide +kernel

private def box12864_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram21_run0.bind (run row12864Orientation.signs 22 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361))).map Grid.toRows)
private def box12864_4_gram21_run32 : Option (Grid 12) := box12864_4_gram21_run32Rows.map Grid.ofRows
private theorem box12864_4_gram21_run32_eq : (box12864_4_gram21_run0.bind (run row12864Orientation.signs 22 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361)) = box12864_4_gram21_run32 := by decide +kernel

private theorem box12864_4_gram21_run : box12864_4_gram20_left.bind (run row12864Orientation.signs 54 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361a6212130321085b621a6436575a4635461a253626152a6712130321051b774a575a461946354b1a291a253622130321021a97465b26563b465a4a9645364a654) = box12864_4_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 22 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361a6212130321085b621a6436575a4635461a253626152a6712130321051b774a575a461946354b1a291a253622130321021a97465b26563b465a4a9645364a654 box12864_4_gram21_run0_eq (box12864_4_gram21_run32_eq)

def box12864_4_gram21 : Tree 12 := .close 54 0x329892b682b686b5b9a586959365b26595a4ba64a9649364a654635485738273875364536543536272a14361a6212130321085b621a6436575a4635461a253626152a6712130321051b774a575a461946354b1a291a253622130321021a97465b26563b465a4a9645364a654
private theorem box12864_4_gram21_checked : box12864_4_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram21_run (by decide +kernel)

private def box12864_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram20_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_4_gram22_run0 : Option (Grid 12) := box12864_4_gram22_run0Rows.map Grid.ofRows
private theorem box12864_4_gram22_run0_eq : (box12864_4_gram20_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_4_gram22_run0 := by decide +kernel

private theorem box12864_4_gram22_run : box12864_4_gram20_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_4_gram22_run0 :=
  box12864_4_gram22_run0_eq

private def box12864_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram22_run0 0 0 5 6 (139278035364633) false).map Grid.toRows)
private def box12864_4_gram22_left : Option (Grid 12) := box12864_4_gram22_leftRows.map Grid.ofRows
private theorem box12864_4_gram22_left_eq : splitChild? row12864Orientation.signs box12864_4_gram22_run0 0 0 5 6 (139278035364633) false = box12864_4_gram22_left := by decide +kernel

private def box12864_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram22_run0 0 0 5 6 (139278035364633) true).map Grid.toRows)
private def box12864_4_gram22_right : Option (Grid 12) := box12864_4_gram22_rightRows.map Grid.ofRows
private theorem box12864_4_gram22_right_eq : splitChild? row12864Orientation.signs box12864_4_gram22_run0 0 0 5 6 (139278035364633) true = box12864_4_gram22_right := by decide +kernel

private def box12864_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram22_left.bind (run row12864Orientation.signs 3 0xb1a285b6b265))).map Grid.toRows)
private def box12864_4_gram23_run0 : Option (Grid 12) := box12864_4_gram23_run0Rows.map Grid.ofRows
private theorem box12864_4_gram23_run0_eq : (box12864_4_gram22_left.bind (run row12864Orientation.signs 3 0xb1a285b6b265)) = box12864_4_gram23_run0 := by decide +kernel

private theorem box12864_4_gram23_run : box12864_4_gram22_left.bind (run row12864Orientation.signs 3 0xb1a285b6b265) = box12864_4_gram23_run0 :=
  box12864_4_gram23_run0_eq

private def box12864_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram23_run0 0 0 4 6 (-41371205271069) false).map Grid.toRows)
private def box12864_4_gram23_left : Option (Grid 12) := box12864_4_gram23_leftRows.map Grid.ofRows
private theorem box12864_4_gram23_left_eq : splitChild? row12864Orientation.signs box12864_4_gram23_run0 0 0 4 6 (-41371205271069) false = box12864_4_gram23_left := by decide +kernel

private def box12864_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram23_run0 0 0 4 6 (-41371205271069) true).map Grid.toRows)
private def box12864_4_gram23_right : Option (Grid 12) := box12864_4_gram23_rightRows.map Grid.ofRows
private theorem box12864_4_gram23_right_eq : splitChild? row12864Orientation.signs box12864_4_gram23_run0 0 0 4 6 (-41371205271069) true = box12864_4_gram23_right := by decide +kernel

private def box12864_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram23_left.bind (run row12864Orientation.signs 9 0x51b75164a671619491a261b4a964b364a654))).map Grid.toRows)
private def box12864_4_gram24_run0 : Option (Grid 12) := box12864_4_gram24_run0Rows.map Grid.ofRows
private theorem box12864_4_gram24_run0_eq : (box12864_4_gram23_left.bind (run row12864Orientation.signs 9 0x51b75164a671619491a261b4a964b364a654)) = box12864_4_gram24_run0 := by decide +kernel

private theorem box12864_4_gram24_run : box12864_4_gram23_left.bind (run row12864Orientation.signs 9 0x51b75164a671619491a261b4a964b364a654) = box12864_4_gram24_run0 :=
  box12864_4_gram24_run0_eq

private def box12864_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram24_run0 0 0 5 6 (121485072722941) false).map Grid.toRows)
private def box12864_4_gram24_left : Option (Grid 12) := box12864_4_gram24_leftRows.map Grid.ofRows
private theorem box12864_4_gram24_left_eq : splitChild? row12864Orientation.signs box12864_4_gram24_run0 0 0 5 6 (121485072722941) false = box12864_4_gram24_left := by decide +kernel

private def box12864_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_4_gram24_run0 0 0 5 6 (121485072722941) true).map Grid.toRows)
private def box12864_4_gram24_right : Option (Grid 12) := box12864_4_gram24_rightRows.map Grid.ofRows
private theorem box12864_4_gram24_right_eq : splitChild? row12864Orientation.signs box12864_4_gram24_run0 0 0 5 6 (121485072722941) true = box12864_4_gram24_right := by decide +kernel

private def box12864_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram24_left.bind (run row12864Orientation.signs 20 0x312021b6b18381a2a8926152b34251428230213043203210a8b721a6426561b4b1a282b642b6b265))).map Grid.toRows)
private def box12864_4_gram25_run0 : Option (Grid 12) := box12864_4_gram25_run0Rows.map Grid.ofRows
private theorem box12864_4_gram25_run0_eq : (box12864_4_gram24_left.bind (run row12864Orientation.signs 20 0x312021b6b18381a2a8926152b34251428230213043203210a8b721a6426561b4b1a282b642b6b265)) = box12864_4_gram25_run0 := by decide +kernel

private theorem box12864_4_gram25_run : box12864_4_gram24_left.bind (run row12864Orientation.signs 20 0x312021b6b18381a2a8926152b34251428230213043203210a8b721a6426561b4b1a282b642b6b265) = box12864_4_gram25_run0 :=
  box12864_4_gram25_run0_eq

def box12864_4_gram25 : Tree 12 := .close 20 0x312021b6b18381a2a8926152b34251428230213043203210a8b721a6426561b4b1a282b642b6b265
private theorem box12864_4_gram25_checked : box12864_4_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_4_gram25_run (by decide +kernel)

private def box12864_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152))).map Grid.toRows)
private def box12864_4_gram26_run0 : Option (Grid 12) := box12864_4_gram26_run0Rows.map Grid.ofRows
private theorem box12864_4_gram26_run0_eq : (box12864_4_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152)) = box12864_4_gram26_run0 := by decide +kernel

private theorem box12864_4_gram26_run : box12864_4_gram24_right.bind (run row12864Orientation.signs 11 0x8231823021308120321082b621a68695b265a6546152) = box12864_4_gram26_run0 :=
  box12864_4_gram26_run0_eq

def box12864_4_gram26 : Tree 12 := .close 11 0x8231823021308120321082b621a68695b265a6546152
private theorem box12864_4_gram26_checked : box12864_4_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram26_run (by decide +kernel)

def box12864_4_gram24 : Tree 12 := .split 9 0x51b75164a671619491a261b4a964b364a654 5 6 (121485072722941) box12864_4_gram25 box12864_4_gram26
private theorem box12864_4_gram24_checked : box12864_4_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram24_run box12864_4_gram24_left_eq box12864_4_gram24_right_eq box12864_4_gram25_checked box12864_4_gram26_checked

private def box12864_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram23_right.bind (run row12864Orientation.signs 32 0x8075506275a185b075805120b064875360437562b0625062403140212140213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_4_gram27_run0 : Option (Grid 12) := box12864_4_gram27_run0Rows.map Grid.ofRows
private theorem box12864_4_gram27_run0_eq : (box12864_4_gram23_right.bind (run row12864Orientation.signs 32 0x8075506275a185b075805120b064875360437562b0625062403140212140213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_4_gram27_run0 := by decide +kernel

private def box12864_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram27_run0.bind (run row12864Orientation.signs 10 0x8075506275a185b075805120b064875360437562))).map Grid.toRows)
private def box12864_4_gram27_run32 : Option (Grid 12) := box12864_4_gram27_run32Rows.map Grid.ofRows
private theorem box12864_4_gram27_run32_eq : (box12864_4_gram27_run0.bind (run row12864Orientation.signs 10 0x8075506275a185b075805120b064875360437562)) = box12864_4_gram27_run32 := by decide +kernel

private theorem box12864_4_gram27_run : box12864_4_gram23_right.bind (run row12864Orientation.signs 42 0x8075506275a185b075805120b064875360437562b0625062403140212140213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_4_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 10 0x8075506275a185b075805120b064875360437562b0625062403140212140213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_4_gram27_run0_eq (box12864_4_gram27_run32_eq)

def box12864_4_gram27 : Tree 12 := .close 42 0x8075506275a185b075805120b064875360437562b0625062403140212140213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_4_gram27_checked : box12864_4_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram27_run (by decide +kernel)

def box12864_4_gram23 : Tree 12 := .split 3 0xb1a285b6b265 4 6 (-41371205271069) box12864_4_gram24 box12864_4_gram27
private theorem box12864_4_gram23_checked : box12864_4_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12864_4_gram23_run box12864_4_gram23_left_eq box12864_4_gram23_right_eq box12864_4_gram24_checked box12864_4_gram27_checked

private def box12864_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_4_gram22_right.bind (run row12864Orientation.signs 17 0x645343b25362635253203210b3876387218782b642b6879672b586959765b2655364))).map Grid.toRows)
private def box12864_4_gram28_run0 : Option (Grid 12) := box12864_4_gram28_run0Rows.map Grid.ofRows
private theorem box12864_4_gram28_run0_eq : (box12864_4_gram22_right.bind (run row12864Orientation.signs 17 0x645343b25362635253203210b3876387218782b642b6879672b586959765b2655364)) = box12864_4_gram28_run0 := by decide +kernel

private theorem box12864_4_gram28_run : box12864_4_gram22_right.bind (run row12864Orientation.signs 17 0x645343b25362635253203210b3876387218782b642b6879672b586959765b2655364) = box12864_4_gram28_run0 :=
  box12864_4_gram28_run0_eq

def box12864_4_gram28 : Tree 12 := .close 17 0x645343b25362635253203210b3876387218782b642b6879672b586959765b2655364
private theorem box12864_4_gram28_checked : box12864_4_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12864_4_gram28_run (by decide +kernel)

def box12864_4_gram22 : Tree 12 := .split 1 0x65a4 5 6 (139278035364633) box12864_4_gram23 box12864_4_gram28
private theorem box12864_4_gram22_checked : box12864_4_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram22_run box12864_4_gram22_left_eq box12864_4_gram22_right_eq box12864_4_gram23_checked box12864_4_gram28_checked

def box12864_4_gram20 : Tree 12 := .split 2 0x86956052 4 6 (-64837470614227) box12864_4_gram21 box12864_4_gram22
private theorem box12864_4_gram20_checked : box12864_4_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram20_run box12864_4_gram20_left_eq box12864_4_gram20_right_eq box12864_4_gram21_checked box12864_4_gram22_checked

def box12864_4_gram8 : Tree 12 := .split 0 0x0 5 6 (103692110081250) box12864_4_gram9 box12864_4_gram20
private theorem box12864_4_gram8_checked : box12864_4_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_4_gram8_run box12864_4_gram8_left_eq box12864_4_gram8_right_eq box12864_4_gram9_checked box12864_4_gram20_checked

def box12864_4_gram0 : Tree 12 := .split 16 0x21303210ba7572a12130321075ba40312130321085b743b7829563b4b1732130 4 6 (-111770001300544) box12864_4_gram1 box12864_4_gram8
private theorem box12864_4_gram0_checked : box12864_4_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_4_start = true :=
  Tree.checkToFrom_split_eq box12864_4_gram0_run box12864_4_gram0_left_eq box12864_4_gram0_right_eq box12864_4_gram1_checked box12864_4_gram8_checked

def box12864_4 : CoherenceTree 12 := .box box12864_4_gram0

theorem box12864_4_checked : box12864_4.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12864_4_gram0)
    box12864_4_start_eq box12864_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
