module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12864_8_start : Option (Grid 12) := box12864_8_startRows.map Grid.ofRows
private theorem box12864_8_start_eq : (some (angleStart row12864Pattern row12864Cuts (206743370393976, 207112806300908))) = box12864_8_start := by decide +kernel

private def box12864_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_start.bind (run row12864Orientation.signs 15 0x32108295ba7591a272a140312130321075ba85b743b763b4b17321303210))).map Grid.toRows)
private def box12864_8_gram0_run0 : Option (Grid 12) := box12864_8_gram0_run0Rows.map Grid.ofRows
private theorem box12864_8_gram0_run0_eq : (box12864_8_start.bind (run row12864Orientation.signs 15 0x32108295ba7591a272a140312130321075ba85b743b763b4b17321303210)) = box12864_8_gram0_run0 := by decide +kernel

private theorem box12864_8_gram0_run : box12864_8_start.bind (run row12864Orientation.signs 15 0x32108295ba7591a272a140312130321075ba85b743b763b4b17321303210) = box12864_8_gram0_run0 :=
  box12864_8_gram0_run0_eq

private def box12864_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram0_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box12864_8_gram0_left : Option (Grid 12) := box12864_8_gram0_leftRows.map Grid.ofRows
private theorem box12864_8_gram0_left_eq : splitChild? row12864Orientation.signs box12864_8_gram0_run0 0 0 4 6 (-114671920349500) false = box12864_8_gram0_left := by decide +kernel

private def box12864_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram0_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box12864_8_gram0_right : Option (Grid 12) := box12864_8_gram0_rightRows.map Grid.ofRows
private theorem box12864_8_gram0_right_eq : splitChild? row12864Orientation.signs box12864_8_gram0_run0 0 0 4 6 (-114671920349500) true = box12864_8_gram0_right := by decide +kernel

private def box12864_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram0_left.bind (run row12864Orientation.signs 6 0x403143b774b686b463b465a4))).map Grid.toRows)
private def box12864_8_gram1_run0 : Option (Grid 12) := box12864_8_gram1_run0Rows.map Grid.ofRows
private theorem box12864_8_gram1_run0_eq : (box12864_8_gram0_left.bind (run row12864Orientation.signs 6 0x403143b774b686b463b465a4)) = box12864_8_gram1_run0 := by decide +kernel

private theorem box12864_8_gram1_run : box12864_8_gram0_left.bind (run row12864Orientation.signs 6 0x403143b774b686b463b465a4) = box12864_8_gram1_run0 :=
  box12864_8_gram1_run0_eq

private def box12864_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram1_run0 0 0 5 6 (76382060203525) false).map Grid.toRows)
private def box12864_8_gram1_left : Option (Grid 12) := box12864_8_gram1_leftRows.map Grid.ofRows
private theorem box12864_8_gram1_left_eq : splitChild? row12864Orientation.signs box12864_8_gram1_run0 0 0 5 6 (76382060203525) false = box12864_8_gram1_left := by decide +kernel

private def box12864_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram1_run0 0 0 5 6 (76382060203525) true).map Grid.toRows)
private def box12864_8_gram1_right : Option (Grid 12) := box12864_8_gram1_rightRows.map Grid.ofRows
private theorem box12864_8_gram1_right_eq : splitChild? row12864Orientation.signs box12864_8_gram1_run0 0 0 5 6 (76382060203525) true = box12864_8_gram1_right := by decide +kernel

private def box12864_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram1_left.bind (run row12864Orientation.signs 7 0x65b282b6b26565b2b26565b2b265))).map Grid.toRows)
private def box12864_8_gram2_run0 : Option (Grid 12) := box12864_8_gram2_run0Rows.map Grid.ofRows
private theorem box12864_8_gram2_run0_eq : (box12864_8_gram1_left.bind (run row12864Orientation.signs 7 0x65b282b6b26565b2b26565b2b265)) = box12864_8_gram2_run0 := by decide +kernel

private theorem box12864_8_gram2_run : box12864_8_gram1_left.bind (run row12864Orientation.signs 7 0x65b282b6b26565b2b26565b2b265) = box12864_8_gram2_run0 :=
  box12864_8_gram2_run0_eq

private def box12864_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram2_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12864_8_gram2_left : Option (Grid 12) := box12864_8_gram2_leftRows.map Grid.ofRows
private theorem box12864_8_gram2_left_eq : splitChild? row12864Orientation.signs box12864_8_gram2_run0 0 0 4 6 (-160892363325204) false = box12864_8_gram2_left := by decide +kernel

private def box12864_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram2_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12864_8_gram2_right : Option (Grid 12) := box12864_8_gram2_rightRows.map Grid.ofRows
private theorem box12864_8_gram2_right_eq : splitChild? row12864Orientation.signs box12864_8_gram2_run0 0 0 4 6 (-160892363325204) true = box12864_8_gram2_right := by decide +kernel

private def box12864_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram2_left.bind (run row12864Orientation.signs 1 0x6054))).map Grid.toRows)
private def box12864_8_gram3_run0 : Option (Grid 12) := box12864_8_gram3_run0Rows.map Grid.ofRows
private theorem box12864_8_gram3_run0_eq : (box12864_8_gram2_left.bind (run row12864Orientation.signs 1 0x6054)) = box12864_8_gram3_run0 := by decide +kernel

private theorem box12864_8_gram3_run : box12864_8_gram2_left.bind (run row12864Orientation.signs 1 0x6054) = box12864_8_gram3_run0 :=
  box12864_8_gram3_run0_eq

def box12864_8_gram3 : Tree 12 := .close 1 0x6054
private theorem box12864_8_gram3_checked : box12864_8_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram3_run (by decide +kernel)

private def box12864_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram2_right.bind (run row12864Orientation.signs 31 0x71b2b782873272b1823172312130321081b621b661b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654b1a2))).map Grid.toRows)
private def box12864_8_gram4_run0 : Option (Grid 12) := box12864_8_gram4_run0Rows.map Grid.ofRows
private theorem box12864_8_gram4_run0_eq : (box12864_8_gram2_right.bind (run row12864Orientation.signs 31 0x71b2b782873272b1823172312130321081b621b661b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654b1a2)) = box12864_8_gram4_run0 := by decide +kernel

private theorem box12864_8_gram4_run : box12864_8_gram2_right.bind (run row12864Orientation.signs 31 0x71b2b782873272b1823172312130321081b621b661b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654b1a2) = box12864_8_gram4_run0 :=
  box12864_8_gram4_run0_eq

def box12864_8_gram4 : Tree 12 := .close 31 0x71b2b782873272b1823172312130321081b621b661b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654b1a2
private theorem box12864_8_gram4_checked : box12864_8_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram4_run (by decide +kernel)

def box12864_8_gram2 : Tree 12 := .split 7 0x65b282b6b26565b2b26565b2b265 4 6 (-160892363325204) box12864_8_gram3 box12864_8_gram4
private theorem box12864_8_gram2_checked : box12864_8_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram2_run box12864_8_gram2_left_eq box12864_8_gram2_right_eq box12864_8_gram3_checked box12864_8_gram4_checked

private def box12864_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram1_right.bind (run row12864Orientation.signs 14 0x312021a93265a9645364645365435362324043b7746542655364a654))).map Grid.toRows)
private def box12864_8_gram5_run0 : Option (Grid 12) := box12864_8_gram5_run0Rows.map Grid.ofRows
private theorem box12864_8_gram5_run0_eq : (box12864_8_gram1_right.bind (run row12864Orientation.signs 14 0x312021a93265a9645364645365435362324043b7746542655364a654)) = box12864_8_gram5_run0 := by decide +kernel

private theorem box12864_8_gram5_run : box12864_8_gram1_right.bind (run row12864Orientation.signs 14 0x312021a93265a9645364645365435362324043b7746542655364a654) = box12864_8_gram5_run0 :=
  box12864_8_gram5_run0_eq

def box12864_8_gram5 : Tree 12 := .close 14 0x312021a93265a9645364645365435362324043b7746542655364a654
private theorem box12864_8_gram5_checked : box12864_8_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram5_run (by decide +kernel)

def box12864_8_gram1 : Tree 12 := .split 6 0x403143b774b686b463b465a4 5 6 (76382060203525) box12864_8_gram2 box12864_8_gram5
private theorem box12864_8_gram1_checked : box12864_8_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram1_run box12864_8_gram1_left_eq box12864_8_gram1_right_eq box12864_8_gram2_checked box12864_8_gram5_checked

private theorem box12864_8_gram6_run : box12864_8_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_8_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_8_gram0_right

private def box12864_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram0_right 0 0 5 6 (103052426413897) false).map Grid.toRows)
private def box12864_8_gram6_left : Option (Grid 12) := box12864_8_gram6_leftRows.map Grid.ofRows
private theorem box12864_8_gram6_left_eq : splitChild? row12864Orientation.signs box12864_8_gram0_right 0 0 5 6 (103052426413897) false = box12864_8_gram6_left := by decide +kernel

private def box12864_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram0_right 0 0 5 6 (103052426413897) true).map Grid.toRows)
private def box12864_8_gram6_right : Option (Grid 12) := box12864_8_gram6_rightRows.map Grid.ofRows
private theorem box12864_8_gram6_right_eq : splitChild? row12864Orientation.signs box12864_8_gram0_right 0 0 5 6 (103052426413897) true = box12864_8_gram6_right := by decide +kernel

private theorem box12864_8_gram7_run : box12864_8_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_8_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_8_gram6_left

private def box12864_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram6_left 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box12864_8_gram7_left : Option (Grid 12) := box12864_8_gram7_leftRows.map Grid.ofRows
private theorem box12864_8_gram7_left_eq : splitChild? row12864Orientation.signs box12864_8_gram6_left 0 0 4 6 (-68451477373796) false = box12864_8_gram7_left := by decide +kernel

private def box12864_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram6_left 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box12864_8_gram7_right : Option (Grid 12) := box12864_8_gram7_rightRows.map Grid.ofRows
private theorem box12864_8_gram7_right_eq : splitChild? row12864Orientation.signs box12864_8_gram6_left 0 0 4 6 (-68451477373796) true = box12864_8_gram7_right := by decide +kernel

private def box12864_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram7_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_8_gram8_run0 : Option (Grid 12) := box12864_8_gram8_run0Rows.map Grid.ofRows
private theorem box12864_8_gram8_run0_eq : (box12864_8_gram7_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_8_gram8_run0 := by decide +kernel

private theorem box12864_8_gram8_run : box12864_8_gram7_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_8_gram8_run0 :=
  box12864_8_gram8_run0_eq

private def box12864_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram8_run0 0 0 5 6 (62641730405994) false).map Grid.toRows)
private def box12864_8_gram8_left : Option (Grid 12) := box12864_8_gram8_leftRows.map Grid.ofRows
private theorem box12864_8_gram8_left_eq : splitChild? row12864Orientation.signs box12864_8_gram8_run0 0 0 5 6 (62641730405994) false = box12864_8_gram8_left := by decide +kernel

private def box12864_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram8_run0 0 0 5 6 (62641730405994) true).map Grid.toRows)
private def box12864_8_gram8_right : Option (Grid 12) := box12864_8_gram8_rightRows.map Grid.ofRows
private theorem box12864_8_gram8_right_eq : splitChild? row12864Orientation.signs box12864_8_gram8_run0 0 0 5 6 (62641730405994) true = box12864_8_gram8_right := by decide +kernel

private def box12864_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_8_gram9_run0 : Option (Grid 12) := box12864_8_gram9_run0Rows.map Grid.ofRows
private theorem box12864_8_gram9_run0_eq : (box12864_8_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_8_gram9_run0 := by decide +kernel

private theorem box12864_8_gram9_run : box12864_8_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_8_gram9_run0 :=
  box12864_8_gram9_run0_eq

def box12864_8_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_8_gram9_checked : box12864_8_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram9_run (by decide +kernel)

private def box12864_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram8_right.bind (run row12864Orientation.signs 16 0x91a2a6716194a96491a2a6716194a96491a2a67161b46194a964b1a2b265a654))).map Grid.toRows)
private def box12864_8_gram10_run0 : Option (Grid 12) := box12864_8_gram10_run0Rows.map Grid.ofRows
private theorem box12864_8_gram10_run0_eq : (box12864_8_gram8_right.bind (run row12864Orientation.signs 16 0x91a2a6716194a96491a2a6716194a96491a2a67161b46194a964b1a2b265a654)) = box12864_8_gram10_run0 := by decide +kernel

private theorem box12864_8_gram10_run : box12864_8_gram8_right.bind (run row12864Orientation.signs 16 0x91a2a6716194a96491a2a6716194a96491a2a67161b46194a964b1a2b265a654) = box12864_8_gram10_run0 :=
  box12864_8_gram10_run0_eq

private def box12864_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram10_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box12864_8_gram10_left : Option (Grid 12) := box12864_8_gram10_leftRows.map Grid.ofRows
private theorem box12864_8_gram10_left_eq : splitChild? row12864Orientation.signs box12864_8_gram10_run0 0 0 4 6 (-91561698861648) false = box12864_8_gram10_left := by decide +kernel

private def box12864_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram10_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box12864_8_gram10_right : Option (Grid 12) := box12864_8_gram10_rightRows.map Grid.ofRows
private theorem box12864_8_gram10_right_eq : splitChild? row12864Orientation.signs box12864_8_gram10_run0 0 0 4 6 (-91561698861648) true = box12864_8_gram10_right := by decide +kernel

private def box12864_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram10_left.bind (run row12864Orientation.signs 20 0x51626152653251322130321021b6b164516461a253626152a6712130321021a963b46194a9645364))).map Grid.toRows)
private def box12864_8_gram11_run0 : Option (Grid 12) := box12864_8_gram11_run0Rows.map Grid.ofRows
private theorem box12864_8_gram11_run0_eq : (box12864_8_gram10_left.bind (run row12864Orientation.signs 20 0x51626152653251322130321021b6b164516461a253626152a6712130321021a963b46194a9645364)) = box12864_8_gram11_run0 := by decide +kernel

private theorem box12864_8_gram11_run : box12864_8_gram10_left.bind (run row12864Orientation.signs 20 0x51626152653251322130321021b6b164516461a253626152a6712130321021a963b46194a9645364) = box12864_8_gram11_run0 :=
  box12864_8_gram11_run0_eq

def box12864_8_gram11 : Tree 12 := .close 20 0x51626152653251322130321021b6b164516461a253626152a6712130321021a963b46194a9645364
private theorem box12864_8_gram11_checked : box12864_8_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram11_run (by decide +kernel)

private def box12864_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram10_right.bind (run row12864Orientation.signs 17 0x51b7b1a221303210ba75213032102130321075ba21a9a964b1645164a6716194a654))).map Grid.toRows)
private def box12864_8_gram12_run0 : Option (Grid 12) := box12864_8_gram12_run0Rows.map Grid.ofRows
private theorem box12864_8_gram12_run0_eq : (box12864_8_gram10_right.bind (run row12864Orientation.signs 17 0x51b7b1a221303210ba75213032102130321075ba21a9a964b1645164a6716194a654)) = box12864_8_gram12_run0 := by decide +kernel

private theorem box12864_8_gram12_run : box12864_8_gram10_right.bind (run row12864Orientation.signs 17 0x51b7b1a221303210ba75213032102130321075ba21a9a964b1645164a6716194a654) = box12864_8_gram12_run0 :=
  box12864_8_gram12_run0_eq

private def box12864_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram12_run0 0 0 5 6 (82847078409945) false).map Grid.toRows)
private def box12864_8_gram12_left : Option (Grid 12) := box12864_8_gram12_leftRows.map Grid.ofRows
private theorem box12864_8_gram12_left_eq : splitChild? row12864Orientation.signs box12864_8_gram12_run0 0 0 5 6 (82847078409945) false = box12864_8_gram12_left := by decide +kernel

private def box12864_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram12_run0 0 0 5 6 (82847078409945) true).map Grid.toRows)
private def box12864_8_gram12_right : Option (Grid 12) := box12864_8_gram12_rightRows.map Grid.ofRows
private theorem box12864_8_gram12_right_eq : splitChild? row12864Orientation.signs box12864_8_gram12_run0 0 0 5 6 (82847078409945) true = box12864_8_gram12_right := by decide +kernel

private def box12864_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram12_left.bind (run row12864Orientation.signs 18 0x419664a561a591645162a6712130321061a721b6a16451642130321021a961a7a964a654))).map Grid.toRows)
private def box12864_8_gram13_run0 : Option (Grid 12) := box12864_8_gram13_run0Rows.map Grid.ofRows
private theorem box12864_8_gram13_run0_eq : (box12864_8_gram12_left.bind (run row12864Orientation.signs 18 0x419664a561a591645162a6712130321061a721b6a16451642130321021a961a7a964a654)) = box12864_8_gram13_run0 := by decide +kernel

private theorem box12864_8_gram13_run : box12864_8_gram12_left.bind (run row12864Orientation.signs 18 0x419664a561a591645162a6712130321061a721b6a16451642130321021a961a7a964a654) = box12864_8_gram13_run0 :=
  box12864_8_gram13_run0_eq

def box12864_8_gram13 : Tree 12 := .close 18 0x419664a561a591645162a6712130321061a721b6a16451642130321021a961a7a964a654
private theorem box12864_8_gram13_checked : box12864_8_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram13_run (by decide +kernel)

private def box12864_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram12_right.bind (run row12864Orientation.signs 18 0x5162615251322130321021b65362615251322130321021b6b2655164635461a253626152))).map Grid.toRows)
private def box12864_8_gram14_run0 : Option (Grid 12) := box12864_8_gram14_run0Rows.map Grid.ofRows
private theorem box12864_8_gram14_run0_eq : (box12864_8_gram12_right.bind (run row12864Orientation.signs 18 0x5162615251322130321021b65362615251322130321021b6b2655164635461a253626152)) = box12864_8_gram14_run0 := by decide +kernel

private theorem box12864_8_gram14_run : box12864_8_gram12_right.bind (run row12864Orientation.signs 18 0x5162615251322130321021b65362615251322130321021b6b2655164635461a253626152) = box12864_8_gram14_run0 :=
  box12864_8_gram14_run0_eq

def box12864_8_gram14 : Tree 12 := .close 18 0x5162615251322130321021b65362615251322130321021b6b2655164635461a253626152
private theorem box12864_8_gram14_checked : box12864_8_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram14_run (by decide +kernel)

def box12864_8_gram12 : Tree 12 := .split 17 0x51b7b1a221303210ba75213032102130321075ba21a9a964b1645164a6716194a654 5 6 (82847078409945) box12864_8_gram13 box12864_8_gram14
private theorem box12864_8_gram12_checked : box12864_8_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram12_run box12864_8_gram12_left_eq box12864_8_gram12_right_eq box12864_8_gram13_checked box12864_8_gram14_checked

def box12864_8_gram10 : Tree 12 := .split 16 0x91a2a6716194a96491a2a6716194a96491a2a67161b46194a964b1a2b265a654 4 6 (-91561698861648) box12864_8_gram11 box12864_8_gram12
private theorem box12864_8_gram10_checked : box12864_8_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram10_run box12864_8_gram10_left_eq box12864_8_gram10_right_eq box12864_8_gram11_checked box12864_8_gram12_checked

def box12864_8_gram8 : Tree 12 := .split 1 0x63b4 5 6 (62641730405994) box12864_8_gram9 box12864_8_gram10
private theorem box12864_8_gram8_checked : box12864_8_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram8_run box12864_8_gram8_left_eq box12864_8_gram8_right_eq box12864_8_gram9_checked box12864_8_gram10_checked

private theorem box12864_8_gram15_run : box12864_8_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_8_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_8_gram7_right

private def box12864_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram7_right 0 0 5 6 (62641730405994) false).map Grid.toRows)
private def box12864_8_gram15_left : Option (Grid 12) := box12864_8_gram15_leftRows.map Grid.ofRows
private theorem box12864_8_gram15_left_eq : splitChild? row12864Orientation.signs box12864_8_gram7_right 0 0 5 6 (62641730405994) false = box12864_8_gram15_left := by decide +kernel

private def box12864_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram7_right 0 0 5 6 (62641730405994) true).map Grid.toRows)
private def box12864_8_gram15_right : Option (Grid 12) := box12864_8_gram15_rightRows.map Grid.ofRows
private theorem box12864_8_gram15_right_eq : splitChild? row12864Orientation.signs box12864_8_gram7_right 0 0 5 6 (62641730405994) true = box12864_8_gram15_right := by decide +kernel

private def box12864_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_8_gram16_run0 : Option (Grid 12) := box12864_8_gram16_run0Rows.map Grid.ofRows
private theorem box12864_8_gram16_run0_eq : (box12864_8_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_8_gram16_run0 := by decide +kernel

private theorem box12864_8_gram16_run : box12864_8_gram15_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_8_gram16_run0 :=
  box12864_8_gram16_run0_eq

def box12864_8_gram16 : Tree 12 := .close 2 0xb652b265
private theorem box12864_8_gram16_checked : box12864_8_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram16_run (by decide +kernel)

private def box12864_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram15_right.bind (run row12864Orientation.signs 2 0x42b6b265))).map Grid.toRows)
private def box12864_8_gram17_run0 : Option (Grid 12) := box12864_8_gram17_run0Rows.map Grid.ofRows
private theorem box12864_8_gram17_run0_eq : (box12864_8_gram15_right.bind (run row12864Orientation.signs 2 0x42b6b265)) = box12864_8_gram17_run0 := by decide +kernel

private theorem box12864_8_gram17_run : box12864_8_gram15_right.bind (run row12864Orientation.signs 2 0x42b6b265) = box12864_8_gram17_run0 :=
  box12864_8_gram17_run0_eq

private def box12864_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram17_run0 0 0 4 6 (-45341255885944) false).map Grid.toRows)
private def box12864_8_gram17_left : Option (Grid 12) := box12864_8_gram17_leftRows.map Grid.ofRows
private theorem box12864_8_gram17_left_eq : splitChild? row12864Orientation.signs box12864_8_gram17_run0 0 0 4 6 (-45341255885944) false = box12864_8_gram17_left := by decide +kernel

private def box12864_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram17_run0 0 0 4 6 (-45341255885944) true).map Grid.toRows)
private def box12864_8_gram17_right : Option (Grid 12) := box12864_8_gram17_rightRows.map Grid.ofRows
private theorem box12864_8_gram17_right_eq : splitChild? row12864Orientation.signs box12864_8_gram17_run0 0 0 4 6 (-45341255885944) true = box12864_8_gram17_right := by decide +kernel

private def box12864_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram17_left.bind (run row12864Orientation.signs 32 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a76194a96491a2a671403121306194a96491a2a6713241213043206194a96491a2a671324140312130432061b46194a964b364a654b1a291a23241403121304320))).map Grid.toRows)
private def box12864_8_gram18_run0 : Option (Grid 12) := box12864_8_gram18_run0Rows.map Grid.ofRows
private theorem box12864_8_gram18_run0_eq : (box12864_8_gram17_left.bind (run row12864Orientation.signs 32 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a76194a96491a2a671403121306194a96491a2a6713241213043206194a96491a2a671324140312130432061b46194a964b364a654b1a291a23241403121304320)) = box12864_8_gram18_run0 := by decide +kernel

private def box12864_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram18_run0.bind (run row12864Orientation.signs 32 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a7))).map Grid.toRows)
private def box12864_8_gram18_run32 : Option (Grid 12) := box12864_8_gram18_run32Rows.map Grid.ofRows
private theorem box12864_8_gram18_run32_eq : (box12864_8_gram18_run0.bind (run row12864Orientation.signs 32 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a7)) = box12864_8_gram18_run32 := by decide +kernel

private def box12864_8_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram18_run32.bind (run row12864Orientation.signs 27 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164))).map Grid.toRows)
private def box12864_8_gram18_run64 : Option (Grid 12) := box12864_8_gram18_run64Rows.map Grid.ofRows
private theorem box12864_8_gram18_run64_eq : (box12864_8_gram18_run32.bind (run row12864Orientation.signs 27 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164)) = box12864_8_gram18_run64 := by decide +kernel

private theorem box12864_8_gram18_run : box12864_8_gram17_left.bind (run row12864Orientation.signs 91 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a76194a96491a2a671403121306194a96491a2a6713241213043206194a96491a2a671324140312130432061b46194a964b364a654b1a291a23241403121304320) = box12864_8_gram18_run64 :=
  run_from_eq row12864Orientation.signs 32 59 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a76194a96491a2a671403121306194a96491a2a6713241213043206194a96491a2a671324140312130432061b46194a964b364a654b1a291a23241403121304320 box12864_8_gram18_run0_eq (run_from_eq row12864Orientation.signs 32 27 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a7 box12864_8_gram18_run32_eq (box12864_8_gram18_run64_eq))

private def box12864_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram18_run64 0 0 5 6 (84763504813660) false).map Grid.toRows)
private def box12864_8_gram18_left : Option (Grid 12) := box12864_8_gram18_leftRows.map Grid.ofRows
private theorem box12864_8_gram18_left_eq : splitChild? row12864Orientation.signs box12864_8_gram18_run64 0 0 5 6 (84763504813660) false = box12864_8_gram18_left := by decide +kernel

private def box12864_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram18_run64 0 0 5 6 (84763504813660) true).map Grid.toRows)
private def box12864_8_gram18_right : Option (Grid 12) := box12864_8_gram18_rightRows.map Grid.ofRows
private theorem box12864_8_gram18_right_eq : splitChild? row12864Orientation.signs box12864_8_gram18_run64 0 0 5 6 (84763504813660) true = box12864_8_gram18_right := by decide +kernel

private def box12864_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram18_left.bind (run row12864Orientation.signs 32 0xb0989075b965976595a465a4a9645092b06275a1a6719041604160314031402121304320321063a761a72165a1649164516491a24031a32121304320321061a792b6b96542652165b9a495a465a4a9645164a654a671))).map Grid.toRows)
private def box12864_8_gram19_run0 : Option (Grid 12) := box12864_8_gram19_run0Rows.map Grid.ofRows
private theorem box12864_8_gram19_run0_eq : (box12864_8_gram18_left.bind (run row12864Orientation.signs 32 0xb0989075b965976595a465a4a9645092b06275a1a6719041604160314031402121304320321063a761a72165a1649164516491a24031a32121304320321061a792b6b96542652165b9a495a465a4a9645164a654a671)) = box12864_8_gram19_run0 := by decide +kernel

private def box12864_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram19_run0.bind (run row12864Orientation.signs 11 0xb0989075b965976595a465a4a9645092b06275a1a671))).map Grid.toRows)
private def box12864_8_gram19_run32 : Option (Grid 12) := box12864_8_gram19_run32Rows.map Grid.ofRows
private theorem box12864_8_gram19_run32_eq : (box12864_8_gram19_run0.bind (run row12864Orientation.signs 11 0xb0989075b965976595a465a4a9645092b06275a1a671)) = box12864_8_gram19_run32 := by decide +kernel

private theorem box12864_8_gram19_run : box12864_8_gram18_left.bind (run row12864Orientation.signs 43 0xb0989075b965976595a465a4a9645092b06275a1a6719041604160314031402121304320321063a761a72165a1649164516491a24031a32121304320321061a792b6b96542652165b9a495a465a4a9645164a654a671) = box12864_8_gram19_run32 :=
  run_from_eq row12864Orientation.signs 32 11 0xb0989075b965976595a465a4a9645092b06275a1a6719041604160314031402121304320321063a761a72165a1649164516491a24031a32121304320321061a792b6b96542652165b9a495a465a4a9645164a654a671 box12864_8_gram19_run0_eq (box12864_8_gram19_run32_eq)

def box12864_8_gram19 : Tree 12 := .close 43 0xb0989075b965976595a465a4a9645092b06275a1a6719041604160314031402121304320321063a761a72165a1649164516491a24031a32121304320321061a792b6b96542652165b9a495a465a4a9645164a654a671
private theorem box12864_8_gram19_checked : box12864_8_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram19_run (by decide +kernel)

private def box12864_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram18_right.bind (run row12864Orientation.signs 32 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b34275a1a67121304320321063a72165b964a964a16451646152a6714031a32121304320321085b68695b465b265426521655364a1645164a6714031213043203210))).map Grid.toRows)
private def box12864_8_gram20_run0 : Option (Grid 12) := box12864_8_gram20_run0Rows.map Grid.ofRows
private theorem box12864_8_gram20_run0_eq : (box12864_8_gram18_right.bind (run row12864Orientation.signs 32 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b34275a1a67121304320321063a72165b964a964a16451646152a6714031a32121304320321085b68695b465b265426521655364a1645164a6714031213043203210)) = box12864_8_gram20_run0 := by decide +kernel

private def box12864_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram20_run0.bind (run row12864Orientation.signs 30 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b342))).map Grid.toRows)
private def box12864_8_gram20_run32 : Option (Grid 12) := box12864_8_gram20_run32Rows.map Grid.ofRows
private theorem box12864_8_gram20_run32_eq : (box12864_8_gram20_run0.bind (run row12864Orientation.signs 30 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b342)) = box12864_8_gram20_run32 := by decide +kernel

private theorem box12864_8_gram20_run : box12864_8_gram18_right.bind (run row12864Orientation.signs 62 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b34275a1a67121304320321063a72165b964a964a16451646152a6714031a32121304320321085b68695b465b265426521655364a1645164a6714031213043203210) = box12864_8_gram20_run32 :=
  run_from_eq row12864Orientation.signs 32 30 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b34275a1a67121304320321063a72165b964a964a16451646152a6714031a32121304320321085b68695b465b265426521655364a1645164a6714031213043203210 box12864_8_gram20_run0_eq (box12864_8_gram20_run32_eq)

def box12864_8_gram20 : Tree 12 := .close 62 0xb862865285328571b261823121303210b19885b682b681b621b686b58695b965b165b9a495a4a9649164b18385738173875391a2536251626152b34275a1a67121304320321063a72165b964a964a16451646152a6714031a32121304320321085b68695b465b265426521655364a1645164a6714031213043203210
private theorem box12864_8_gram20_checked : box12864_8_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram20_run (by decide +kernel)

def box12864_8_gram18 : Tree 12 := .split 91 0x61a742b621a6ba75b26565a4a16475a1a671403121304320321061a721a6a1645164a67161a7a164a67140312130432061a751a4a164a67161a76194a16491a2a6714031432061a76194a964a16491a2a671324161a76194a964a16491a2a67140312130432061a76194a964a16491a2a671324161a76194a96491a2a671403121306194a96491a2a6713241213043206194a96491a2a671324140312130432061b46194a964b364a654b1a291a23241403121304320 5 6 (84763504813660) box12864_8_gram19 box12864_8_gram20
private theorem box12864_8_gram18_checked : box12864_8_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram18_run box12864_8_gram18_left_eq box12864_8_gram18_right_eq box12864_8_gram19_checked box12864_8_gram20_checked

private def box12864_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram17_right.bind (run row12864Orientation.signs 32 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a7604332414031a3212130432063a761a761b4b1a232414031a321402121402130432032414031213043204265324140312130432042b66194b3645364a65440314320))).map Grid.toRows)
private def box12864_8_gram21_run0 : Option (Grid 12) := box12864_8_gram21_run0Rows.map Grid.ofRows
private theorem box12864_8_gram21_run0_eq : (box12864_8_gram17_right.bind (run row12864Orientation.signs 32 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a7604332414031a3212130432063a761a761b4b1a232414031a321402121402130432032414031213043204265324140312130432042b66194b3645364a65440314320)) = box12864_8_gram21_run0 := by decide +kernel

private def box12864_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram21_run0.bind (run row12864Orientation.signs 32 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a76043))).map Grid.toRows)
private def box12864_8_gram21_run32 : Option (Grid 12) := box12864_8_gram21_run32Rows.map Grid.ofRows
private theorem box12864_8_gram21_run32_eq : (box12864_8_gram21_run0.bind (run row12864Orientation.signs 32 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a76043)) = box12864_8_gram21_run32 := by decide +kernel

private def box12864_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram21_run32.bind (run row12864Orientation.signs 12 0x63a7604332414031a321402121402130432063a7a3214021))).map Grid.toRows)
private def box12864_8_gram21_run64 : Option (Grid 12) := box12864_8_gram21_run64Rows.map Grid.ofRows
private theorem box12864_8_gram21_run64_eq : (box12864_8_gram21_run32.bind (run row12864Orientation.signs 12 0x63a7604332414031a321402121402130432063a7a3214021)) = box12864_8_gram21_run64 := by decide +kernel

private theorem box12864_8_gram21_run : box12864_8_gram17_right.bind (run row12864Orientation.signs 76 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a7604332414031a3212130432063a761a761b4b1a232414031a321402121402130432032414031213043204265324140312130432042b66194b3645364a65440314320) = box12864_8_gram21_run64 :=
  run_from_eq row12864Orientation.signs 32 44 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a7604332414031a3212130432063a761a761b4b1a232414031a321402121402130432032414031213043204265324140312130432042b66194b3645364a65440314320 box12864_8_gram21_run0_eq (run_from_eq row12864Orientation.signs 32 12 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a76043 box12864_8_gram21_run32_eq (box12864_8_gram21_run64_eq))

private def box12864_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram21_run64 0 0 5 6 (82847078409945) false).map Grid.toRows)
private def box12864_8_gram21_left : Option (Grid 12) := box12864_8_gram21_leftRows.map Grid.ofRows
private theorem box12864_8_gram21_left_eq : splitChild? row12864Orientation.signs box12864_8_gram21_run64 0 0 5 6 (82847078409945) false = box12864_8_gram21_left := by decide +kernel

private def box12864_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram21_run64 0 0 5 6 (82847078409945) true).map Grid.toRows)
private def box12864_8_gram21_right : Option (Grid 12) := box12864_8_gram21_rightRows.map Grid.ofRows
private theorem box12864_8_gram21_right_eq : splitChild? row12864Orientation.signs box12864_8_gram21_run64 0 0 5 6 (82847078409945) true = box12864_8_gram21_right := by decide +kernel

private def box12864_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram21_left.bind (run row12864Orientation.signs 27 0x641060a770655064a054a0736043506275a1a67170516041403140212140432063a761a7619591759765426595a4a394a9645164a654))).map Grid.toRows)
private def box12864_8_gram22_run0 : Option (Grid 12) := box12864_8_gram22_run0Rows.map Grid.ofRows
private theorem box12864_8_gram22_run0_eq : (box12864_8_gram21_left.bind (run row12864Orientation.signs 27 0x641060a770655064a054a0736043506275a1a67170516041403140212140432063a761a7619591759765426595a4a394a9645164a654)) = box12864_8_gram22_run0 := by decide +kernel

private theorem box12864_8_gram22_run : box12864_8_gram21_left.bind (run row12864Orientation.signs 27 0x641060a770655064a054a0736043506275a1a67170516041403140212140432063a761a7619591759765426595a4a394a9645164a654) = box12864_8_gram22_run0 :=
  box12864_8_gram22_run0_eq

def box12864_8_gram22 : Tree 12 := .close 27 0x641060a770655064a054a0736043506275a1a67170516041403140212140432063a761a7619591759765426595a4a394a9645164a654
private theorem box12864_8_gram22_checked : box12864_8_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram22_run (by decide +kernel)

private def box12864_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram21_right.bind (run row12864Orientation.signs 30 0x50b85087708580757583857387535362b062324185b08570432085b68695b265426587b38573b043536250627051324140314021b340214021304320))).map Grid.toRows)
private def box12864_8_gram23_run0 : Option (Grid 12) := box12864_8_gram23_run0Rows.map Grid.ofRows
private theorem box12864_8_gram23_run0_eq : (box12864_8_gram21_right.bind (run row12864Orientation.signs 30 0x50b85087708580757583857387535362b062324185b08570432085b68695b265426587b38573b043536250627051324140314021b340214021304320)) = box12864_8_gram23_run0 := by decide +kernel

private theorem box12864_8_gram23_run : box12864_8_gram21_right.bind (run row12864Orientation.signs 30 0x50b85087708580757583857387535362b062324185b08570432085b68695b265426587b38573b043536250627051324140314021b340214021304320) = box12864_8_gram23_run0 :=
  box12864_8_gram23_run0_eq

def box12864_8_gram23 : Tree 12 := .close 30 0x50b85087708580757583857387535362b062324185b08570432085b68695b265426587b38573b043536250627051324140314021b340214021304320
private theorem box12864_8_gram23_checked : box12864_8_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram23_run (by decide +kernel)

def box12864_8_gram21 : Tree 12 := .split 76 0x63a7604332414031a321402121402130432063a7a32140212140324140314021214021304320324140312130432075a13241403121304320516487b3b0623241403121304320512060435062324140312130432063a7604332414031a3212130432063a761a761b4b1a232414031a321402121402130432032414031213043204265324140312130432042b66194b3645364a65440314320 5 6 (82847078409945) box12864_8_gram22 box12864_8_gram23
private theorem box12864_8_gram21_checked : box12864_8_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram21_run box12864_8_gram21_left_eq box12864_8_gram21_right_eq box12864_8_gram22_checked box12864_8_gram23_checked

def box12864_8_gram17 : Tree 12 := .split 2 0x42b6b265 4 6 (-45341255885944) box12864_8_gram18 box12864_8_gram21
private theorem box12864_8_gram17_checked : box12864_8_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram17_run box12864_8_gram17_left_eq box12864_8_gram17_right_eq box12864_8_gram18_checked box12864_8_gram21_checked

def box12864_8_gram15 : Tree 12 := .split 0 0x0 5 6 (62641730405994) box12864_8_gram16 box12864_8_gram17
private theorem box12864_8_gram15_checked : box12864_8_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram15_run box12864_8_gram15_left_eq box12864_8_gram15_right_eq box12864_8_gram16_checked box12864_8_gram17_checked

def box12864_8_gram7 : Tree 12 := .split 0 0x0 4 6 (-68451477373796) box12864_8_gram8 box12864_8_gram15
private theorem box12864_8_gram7_checked : box12864_8_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram7_run box12864_8_gram7_left_eq box12864_8_gram7_right_eq box12864_8_gram8_checked box12864_8_gram15_checked

private def box12864_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram6_right.bind (run row12864Orientation.signs 2 0x86956052))).map Grid.toRows)
private def box12864_8_gram24_run0 : Option (Grid 12) := box12864_8_gram24_run0Rows.map Grid.ofRows
private theorem box12864_8_gram24_run0_eq : (box12864_8_gram6_right.bind (run row12864Orientation.signs 2 0x86956052)) = box12864_8_gram24_run0 := by decide +kernel

private theorem box12864_8_gram24_run : box12864_8_gram6_right.bind (run row12864Orientation.signs 2 0x86956052) = box12864_8_gram24_run0 :=
  box12864_8_gram24_run0_eq

private def box12864_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram24_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box12864_8_gram24_left : Option (Grid 12) := box12864_8_gram24_leftRows.map Grid.ofRows
private theorem box12864_8_gram24_left_eq : splitChild? row12864Orientation.signs box12864_8_gram24_run0 0 0 4 6 (-68451477373796) false = box12864_8_gram24_left := by decide +kernel

private def box12864_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram24_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box12864_8_gram24_right : Option (Grid 12) := box12864_8_gram24_rightRows.map Grid.ofRows
private theorem box12864_8_gram24_right_eq : splitChild? row12864Orientation.signs box12864_8_gram24_run0 0 0 4 6 (-68451477373796) true = box12864_8_gram24_right := by decide +kernel

private def box12864_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram24_left.bind (run row12864Orientation.signs 22 0x74a5ba75b47575a474a575a474a575a474a575a474a575a474a575a474a575a47465b26563b465a4a964a654))).map Grid.toRows)
private def box12864_8_gram25_run0 : Option (Grid 12) := box12864_8_gram25_run0Rows.map Grid.ofRows
private theorem box12864_8_gram25_run0_eq : (box12864_8_gram24_left.bind (run row12864Orientation.signs 22 0x74a5ba75b47575a474a575a474a575a474a575a474a575a474a575a474a575a47465b26563b465a4a964a654)) = box12864_8_gram25_run0 := by decide +kernel

private theorem box12864_8_gram25_run : box12864_8_gram24_left.bind (run row12864Orientation.signs 22 0x74a5ba75b47575a474a575a474a575a474a575a474a575a474a575a474a575a47465b26563b465a4a964a654) = box12864_8_gram25_run0 :=
  box12864_8_gram25_run0_eq

private def box12864_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram25_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box12864_8_gram25_left : Option (Grid 12) := box12864_8_gram25_leftRows.map Grid.ofRows
private theorem box12864_8_gram25_left_eq : splitChild? row12864Orientation.signs box12864_8_gram25_run0 0 0 4 6 (-91561698861648) false = box12864_8_gram25_left := by decide +kernel

private def box12864_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram25_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box12864_8_gram25_right : Option (Grid 12) := box12864_8_gram25_rightRows.map Grid.ofRows
private theorem box12864_8_gram25_right_eq : splitChild? row12864Orientation.signs box12864_8_gram25_run0 0 0 4 6 (-91561698861648) true = box12864_8_gram25_right := by decide +kernel

private def box12864_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram25_left.bind (run row12864Orientation.signs 1 0x7465))).map Grid.toRows)
private def box12864_8_gram26_run0 : Option (Grid 12) := box12864_8_gram26_run0Rows.map Grid.ofRows
private theorem box12864_8_gram26_run0_eq : (box12864_8_gram25_left.bind (run row12864Orientation.signs 1 0x7465)) = box12864_8_gram26_run0 := by decide +kernel

private theorem box12864_8_gram26_run : box12864_8_gram25_left.bind (run row12864Orientation.signs 1 0x7465) = box12864_8_gram26_run0 :=
  box12864_8_gram26_run0_eq

def box12864_8_gram26 : Tree 12 := .close 1 0x7465
private theorem box12864_8_gram26_checked : box12864_8_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram26_run (by decide +kernel)

private def box12864_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram25_right.bind (run row12864Orientation.signs 14 0x536263526532321021a663b461b465a461945364a654b1a291a25362))).map Grid.toRows)
private def box12864_8_gram27_run0 : Option (Grid 12) := box12864_8_gram27_run0Rows.map Grid.ofRows
private theorem box12864_8_gram27_run0_eq : (box12864_8_gram25_right.bind (run row12864Orientation.signs 14 0x536263526532321021a663b461b465a461945364a654b1a291a25362)) = box12864_8_gram27_run0 := by decide +kernel

private theorem box12864_8_gram27_run : box12864_8_gram25_right.bind (run row12864Orientation.signs 14 0x536263526532321021a663b461b465a461945364a654b1a291a25362) = box12864_8_gram27_run0 :=
  box12864_8_gram27_run0_eq

def box12864_8_gram27 : Tree 12 := .close 14 0x536263526532321021a663b461b465a461945364a654b1a291a25362
private theorem box12864_8_gram27_checked : box12864_8_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram27_run (by decide +kernel)

def box12864_8_gram25 : Tree 12 := .split 22 0x74a5ba75b47575a474a575a474a575a474a575a474a575a474a575a474a575a47465b26563b465a4a964a654 4 6 (-91561698861648) box12864_8_gram26 box12864_8_gram27
private theorem box12864_8_gram25_checked : box12864_8_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram25_run box12864_8_gram25_left_eq box12864_8_gram25_right_eq box12864_8_gram26_checked box12864_8_gram27_checked

private def box12864_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram24_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_8_gram28_run0 : Option (Grid 12) := box12864_8_gram28_run0Rows.map Grid.ofRows
private theorem box12864_8_gram28_run0_eq : (box12864_8_gram24_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_8_gram28_run0 := by decide +kernel

private theorem box12864_8_gram28_run : box12864_8_gram24_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_8_gram28_run0 :=
  box12864_8_gram28_run0_eq

private def box12864_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram28_run0 0 0 5 6 (136183217367556) false).map Grid.toRows)
private def box12864_8_gram28_left : Option (Grid 12) := box12864_8_gram28_leftRows.map Grid.ofRows
private theorem box12864_8_gram28_left_eq : splitChild? row12864Orientation.signs box12864_8_gram28_run0 0 0 5 6 (136183217367556) false = box12864_8_gram28_left := by decide +kernel

private def box12864_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram28_run0 0 0 5 6 (136183217367556) true).map Grid.toRows)
private def box12864_8_gram28_right : Option (Grid 12) := box12864_8_gram28_rightRows.map Grid.ofRows
private theorem box12864_8_gram28_right_eq : splitChild? row12864Orientation.signs box12864_8_gram28_run0 0 0 5 6 (136183217367556) true = box12864_8_gram28_right := by decide +kernel

private def box12864_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram28_left.bind (run row12864Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box12864_8_gram29_run0 : Option (Grid 12) := box12864_8_gram29_run0Rows.map Grid.ofRows
private theorem box12864_8_gram29_run0_eq : (box12864_8_gram28_left.bind (run row12864Orientation.signs 2 0x85b6b265)) = box12864_8_gram29_run0 := by decide +kernel

private theorem box12864_8_gram29_run : box12864_8_gram28_left.bind (run row12864Orientation.signs 2 0x85b6b265) = box12864_8_gram29_run0 :=
  box12864_8_gram29_run0_eq

private def box12864_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram29_run0 0 0 4 6 (-45341255885944) false).map Grid.toRows)
private def box12864_8_gram29_left : Option (Grid 12) := box12864_8_gram29_leftRows.map Grid.ofRows
private theorem box12864_8_gram29_left_eq : splitChild? row12864Orientation.signs box12864_8_gram29_run0 0 0 4 6 (-45341255885944) false = box12864_8_gram29_left := by decide +kernel

private def box12864_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram29_run0 0 0 4 6 (-45341255885944) true).map Grid.toRows)
private def box12864_8_gram29_right : Option (Grid 12) := box12864_8_gram29_rightRows.map Grid.ofRows
private theorem box12864_8_gram29_right_eq : splitChild? row12864Orientation.signs box12864_8_gram29_run0 0 0 4 6 (-45341255885944) true = box12864_8_gram29_right := by decide +kernel

private def box12864_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram29_left.bind (run row12864Orientation.signs 10 0xba7561b4b1a275ba619491a2a964b3645364a654))).map Grid.toRows)
private def box12864_8_gram30_run0 : Option (Grid 12) := box12864_8_gram30_run0Rows.map Grid.ofRows
private theorem box12864_8_gram30_run0_eq : (box12864_8_gram29_left.bind (run row12864Orientation.signs 10 0xba7561b4b1a275ba619491a2a964b3645364a654)) = box12864_8_gram30_run0 := by decide +kernel

private theorem box12864_8_gram30_run : box12864_8_gram29_left.bind (run row12864Orientation.signs 10 0xba7561b4b1a275ba619491a2a964b3645364a654) = box12864_8_gram30_run0 :=
  box12864_8_gram30_run0_eq

private def box12864_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram30_run0 0 0 5 6 (119617821890726) false).map Grid.toRows)
private def box12864_8_gram30_left : Option (Grid 12) := box12864_8_gram30_leftRows.map Grid.ofRows
private theorem box12864_8_gram30_left_eq : splitChild? row12864Orientation.signs box12864_8_gram30_run0 0 0 5 6 (119617821890726) false = box12864_8_gram30_left := by decide +kernel

private def box12864_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_8_gram30_run0 0 0 5 6 (119617821890726) true).map Grid.toRows)
private def box12864_8_gram30_right : Option (Grid 12) := box12864_8_gram30_rightRows.map Grid.ofRows
private theorem box12864_8_gram30_right_eq : splitChild? row12864Orientation.signs box12864_8_gram30_run0 0 0 5 6 (119617821890726) true = box12864_8_gram30_right := by decide +kernel

private def box12864_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram30_left.bind (run row12864Orientation.signs 32 0x312021b632b5b1838173875353626152b34275a17561324121304320321051b785b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320426563b432414031432085b642b6b465b2655164a654))).map Grid.toRows)
private def box12864_8_gram31_run0 : Option (Grid 12) := box12864_8_gram31_run0Rows.map Grid.ofRows
private theorem box12864_8_gram31_run0_eq : (box12864_8_gram30_left.bind (run row12864Orientation.signs 32 0x312021b632b5b1838173875353626152b34275a17561324121304320321051b785b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320426563b432414031432085b642b6b465b2655164a654)) = box12864_8_gram31_run0 := by decide +kernel

private def box12864_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram31_run0.bind (run row12864Orientation.signs 15 0x312021b632b5b1838173875353626152b34275a175613241213043203210))).map Grid.toRows)
private def box12864_8_gram31_run32 : Option (Grid 12) := box12864_8_gram31_run32Rows.map Grid.ofRows
private theorem box12864_8_gram31_run32_eq : (box12864_8_gram31_run0.bind (run row12864Orientation.signs 15 0x312021b632b5b1838173875353626152b34275a175613241213043203210)) = box12864_8_gram31_run32 := by decide +kernel

private theorem box12864_8_gram31_run : box12864_8_gram30_left.bind (run row12864Orientation.signs 47 0x312021b632b5b1838173875353626152b34275a17561324121304320321051b785b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320426563b432414031432085b642b6b465b2655164a654) = box12864_8_gram31_run32 :=
  run_from_eq row12864Orientation.signs 32 15 0x312021b632b5b1838173875353626152b34275a17561324121304320321051b785b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320426563b432414031432085b642b6b465b2655164a654 box12864_8_gram31_run0_eq (box12864_8_gram31_run32_eq)

def box12864_8_gram31 : Tree 12 := .close 47 0x312021b632b5b1838173875353626152b34275a17561324121304320321051b785b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320426563b432414031432085b642b6b465b2655164a654
private theorem box12864_8_gram31_checked : box12864_8_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12864_8_gram31_run (by decide +kernel)

private def box12864_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram30_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654))).map Grid.toRows)
private def box12864_8_gram32_run0 : Option (Grid 12) := box12864_8_gram32_run0Rows.map Grid.ofRows
private theorem box12864_8_gram32_run0_eq : (box12864_8_gram30_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654)) = box12864_8_gram32_run0 := by decide +kernel

private theorem box12864_8_gram32_run : box12864_8_gram30_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654) = box12864_8_gram32_run0 :=
  box12864_8_gram32_run0_eq

def box12864_8_gram32 : Tree 12 := .close 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654
private theorem box12864_8_gram32_checked : box12864_8_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram32_run (by decide +kernel)

def box12864_8_gram30 : Tree 12 := .split 10 0xba7561b4b1a275ba619491a2a964b3645364a654 5 6 (119617821890726) box12864_8_gram31 box12864_8_gram32
private theorem box12864_8_gram30_checked : box12864_8_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram30_run box12864_8_gram30_left_eq box12864_8_gram30_right_eq box12864_8_gram31_checked box12864_8_gram32_checked

private def box12864_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram29_right.bind (run row12864Orientation.signs 32 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a13241403140217580215021304320512063957083875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_8_gram33_run0 : Option (Grid 12) := box12864_8_gram33_run0Rows.map Grid.ofRows
private theorem box12864_8_gram33_run0_eq : (box12864_8_gram29_right.bind (run row12864Orientation.signs 32 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a13241403140217580215021304320512063957083875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_8_gram33_run0 := by decide +kernel

private def box12864_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram33_run0.bind (run row12864Orientation.signs 32 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a132414031402175802150213043205120639570838753))).map Grid.toRows)
private def box12864_8_gram33_run32 : Option (Grid 12) := box12864_8_gram33_run32Rows.map Grid.ofRows
private theorem box12864_8_gram33_run32_eq : (box12864_8_gram33_run0.bind (run row12864Orientation.signs 32 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a132414031402175802150213043205120639570838753)) = box12864_8_gram33_run32 := by decide +kernel

private def box12864_8_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram33_run32.bind (run row12864Orientation.signs 4 0x8075857353625062))).map Grid.toRows)
private def box12864_8_gram33_run64 : Option (Grid 12) := box12864_8_gram33_run64Rows.map Grid.ofRows
private theorem box12864_8_gram33_run64_eq : (box12864_8_gram33_run32.bind (run row12864Orientation.signs 4 0x8075857353625062)) = box12864_8_gram33_run64 := by decide +kernel

private theorem box12864_8_gram33_run : box12864_8_gram29_right.bind (run row12864Orientation.signs 68 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a13241403140217580215021304320512063957083875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_8_gram33_run64 :=
  run_from_eq row12864Orientation.signs 32 36 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a13241403140217580215021304320512063957083875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_8_gram33_run0_eq (run_from_eq row12864Orientation.signs 32 4 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a132414031402175802150213043205120639570838753 box12864_8_gram33_run32_eq (box12864_8_gram33_run64_eq))

def box12864_8_gram33 : Tree 12 := .close 68 0x8075857353625062605275a185b07580875051203210508785b686b5869570858075b0648573875360435362b062506275a13241403140217580215021304320512063957083875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_8_gram33_checked : box12864_8_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram33_run (by decide +kernel)

def box12864_8_gram29 : Tree 12 := .split 2 0x85b6b265 4 6 (-45341255885944) box12864_8_gram30 box12864_8_gram33
private theorem box12864_8_gram29_checked : box12864_8_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box12864_8_gram29_run box12864_8_gram29_left_eq box12864_8_gram29_right_eq box12864_8_gram30_checked box12864_8_gram33_checked

private def box12864_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_8_gram28_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265))).map Grid.toRows)
private def box12864_8_gram34_run0 : Option (Grid 12) := box12864_8_gram34_run0Rows.map Grid.ofRows
private theorem box12864_8_gram34_run0_eq : (box12864_8_gram28_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265)) = box12864_8_gram34_run0 := by decide +kernel

private theorem box12864_8_gram34_run : box12864_8_gram28_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265) = box12864_8_gram34_run0 :=
  box12864_8_gram34_run0_eq

def box12864_8_gram34 : Tree 12 := .close 12 0x823121308120321082b7218782b6879672b586959765b265
private theorem box12864_8_gram34_checked : box12864_8_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box12864_8_gram34_run (by decide +kernel)

def box12864_8_gram28 : Tree 12 := .split 1 0x65a4 5 6 (136183217367556) box12864_8_gram29 box12864_8_gram34
private theorem box12864_8_gram28_checked : box12864_8_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram28_run box12864_8_gram28_left_eq box12864_8_gram28_right_eq box12864_8_gram29_checked box12864_8_gram34_checked

def box12864_8_gram24 : Tree 12 := .split 2 0x86956052 4 6 (-68451477373796) box12864_8_gram25 box12864_8_gram28
private theorem box12864_8_gram24_checked : box12864_8_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram24_run box12864_8_gram24_left_eq box12864_8_gram24_right_eq box12864_8_gram25_checked box12864_8_gram28_checked

def box12864_8_gram6 : Tree 12 := .split 0 0x0 5 6 (103052426413897) box12864_8_gram7 box12864_8_gram24
private theorem box12864_8_gram6_checked : box12864_8_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_8_gram6_run box12864_8_gram6_left_eq box12864_8_gram6_right_eq box12864_8_gram7_checked box12864_8_gram24_checked

def box12864_8_gram0 : Tree 12 := .split 15 0x32108295ba7591a272a140312130321075ba85b743b763b4b17321303210 4 6 (-114671920349500) box12864_8_gram1 box12864_8_gram6
private theorem box12864_8_gram0_checked : box12864_8_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_8_start = true :=
  Tree.checkToFrom_split_eq box12864_8_gram0_run box12864_8_gram0_left_eq box12864_8_gram0_right_eq box12864_8_gram1_checked box12864_8_gram6_checked

def box12864_8 : CoherenceTree 12 := .box box12864_8_gram0

theorem box12864_8_checked : box12864_8.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12864_8_gram0)
    box12864_8_start_eq box12864_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
