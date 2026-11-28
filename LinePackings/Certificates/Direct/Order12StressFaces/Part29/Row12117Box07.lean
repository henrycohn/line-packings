module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12117_7_start : Option (Grid 12) := box12117_7_startRows.map Grid.ofRows
private theorem box12117_7_start_eq : (some (angleStart row12117Pattern row12117Cuts (206373934487043, 206743370393976))) = box12117_7_start := by decide +kernel

private def box12117_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7b38774a67496a96487b3b0835120))).map Grid.toRows)
private def box12117_7_gram0_run0 : Option (Grid 12) := box12117_7_gram0_run0Rows.map Grid.ofRows
private theorem box12117_7_gram0_run0_eq : (box12117_7_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7b38774a67496a96487b3b0835120)) = box12117_7_gram0_run0 := by decide +kernel

private theorem box12117_7_gram0_run : box12117_7_start.bind (run row12117Orientation.signs 16 0x2130321081732130321087b32130321063b7b38774a67496a96487b3b0835120) = box12117_7_gram0_run0 :=
  box12117_7_gram0_run0_eq

private def box12117_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram0_run0 0 0 5 9 (-113944985933378) false).map Grid.toRows)
private def box12117_7_gram0_left : Option (Grid 12) := box12117_7_gram0_leftRows.map Grid.ofRows
private theorem box12117_7_gram0_left_eq : splitChild? row12117Orientation.signs box12117_7_gram0_run0 0 0 5 9 (-113944985933378) false = box12117_7_gram0_left := by decide +kernel

private def box12117_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram0_run0 0 0 5 9 (-113944985933378) true).map Grid.toRows)
private def box12117_7_gram0_right : Option (Grid 12) := box12117_7_gram0_rightRows.map Grid.ofRows
private theorem box12117_7_gram0_right_eq : splitChild? row12117Orientation.signs box12117_7_gram0_run0 0 0 5 9 (-113944985933378) true = box12117_7_gram0_right := by decide +kernel

private def box12117_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_7_gram1_run0 : Option (Grid 12) := box12117_7_gram1_run0Rows.map Grid.ofRows
private theorem box12117_7_gram1_run0_eq : (box12117_7_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_7_gram1_run0 := by decide +kernel

private theorem box12117_7_gram1_run : box12117_7_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_7_gram1_run0 :=
  box12117_7_gram1_run0_eq

private def box12117_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram1_run0 0 0 5 11 (-81297977665036) false).map Grid.toRows)
private def box12117_7_gram1_left : Option (Grid 12) := box12117_7_gram1_leftRows.map Grid.ofRows
private theorem box12117_7_gram1_left_eq : splitChild? row12117Orientation.signs box12117_7_gram1_run0 0 0 5 11 (-81297977665036) false = box12117_7_gram1_left := by decide +kernel

private def box12117_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram1_run0 0 0 5 11 (-81297977665036) true).map Grid.toRows)
private def box12117_7_gram1_right : Option (Grid 12) := box12117_7_gram1_rightRows.map Grid.ofRows
private theorem box12117_7_gram1_right_eq : splitChild? row12117Orientation.signs box12117_7_gram1_run0 0 0 5 11 (-81297977665036) true = box12117_7_gram1_right := by decide +kernel

private def box12117_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495))).map Grid.toRows)
private def box12117_7_gram2_run0 : Option (Grid 12) := box12117_7_gram2_run0Rows.map Grid.ofRows
private theorem box12117_7_gram2_run0_eq : (box12117_7_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495)) = box12117_7_gram2_run0 := by decide +kernel

private theorem box12117_7_gram2_run : box12117_7_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495) = box12117_7_gram2_run0 :=
  box12117_7_gram2_run0_eq

def box12117_7_gram2 : Tree 12 := .close 8 0x312021977296917474b972b992b5b495
private theorem box12117_7_gram2_checked : box12117_7_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram2_run (by decide +kernel)

private theorem box12117_7_gram3_run : box12117_7_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram1_right

private def box12117_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram1_right 0 0 5 9 (-160344178163677) false).map Grid.toRows)
private def box12117_7_gram3_left : Option (Grid 12) := box12117_7_gram3_leftRows.map Grid.ofRows
private theorem box12117_7_gram3_left_eq : splitChild? row12117Orientation.signs box12117_7_gram1_right 0 0 5 9 (-160344178163677) false = box12117_7_gram3_left := by decide +kernel

private def box12117_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram1_right 0 0 5 9 (-160344178163677) true).map Grid.toRows)
private def box12117_7_gram3_right : Option (Grid 12) := box12117_7_gram3_rightRows.map Grid.ofRows
private theorem box12117_7_gram3_right_eq : splitChild? row12117Orientation.signs box12117_7_gram1_right 0 0 5 9 (-160344178163677) true = box12117_7_gram3_right := by decide +kernel

private def box12117_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_7_gram4_run0 : Option (Grid 12) := box12117_7_gram4_run0Rows.map Grid.ofRows
private theorem box12117_7_gram4_run0_eq : (box12117_7_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_7_gram4_run0 := by decide +kernel

private theorem box12117_7_gram4_run : box12117_7_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_7_gram4_run0 :=
  box12117_7_gram4_run0_eq

def box12117_7_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_7_gram4_checked : box12117_7_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram4_run (by decide +kernel)

private theorem box12117_7_gram5_run : box12117_7_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram3_right

private def box12117_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram3_right 0 0 5 11 (-51222289568908) false).map Grid.toRows)
private def box12117_7_gram5_left : Option (Grid 12) := box12117_7_gram5_leftRows.map Grid.ofRows
private theorem box12117_7_gram5_left_eq : splitChild? row12117Orientation.signs box12117_7_gram3_right 0 0 5 11 (-51222289568908) false = box12117_7_gram5_left := by decide +kernel

private def box12117_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram3_right 0 0 5 11 (-51222289568908) true).map Grid.toRows)
private def box12117_7_gram5_right : Option (Grid 12) := box12117_7_gram5_rightRows.map Grid.ofRows
private theorem box12117_7_gram5_right_eq : splitChild? row12117Orientation.signs box12117_7_gram3_right 0 0 5 11 (-51222289568908) true = box12117_7_gram5_right := by decide +kernel

private def box12117_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram5_left.bind (run row12117Orientation.signs 28 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_7_gram6_run0 : Option (Grid 12) := box12117_7_gram6_run0Rows.map Grid.ofRows
private theorem box12117_7_gram6_run0_eq : (box12117_7_gram5_left.bind (run row12117Orientation.signs 28 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495)) = box12117_7_gram6_run0 := by decide +kernel

private theorem box12117_7_gram6_run : box12117_7_gram5_left.bind (run row12117Orientation.signs 28 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495) = box12117_7_gram6_run0 :=
  box12117_7_gram6_run0_eq

def box12117_7_gram6 : Tree 12 := .close 28 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a197619791a4a197759454baa7b975b974b964b9a796a9b5b495
private theorem box12117_7_gram6_checked : box12117_7_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram6_run (by decide +kernel)

private def box12117_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram5_right.bind (run row12117Orientation.signs 25 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a4619481b2a1976197b1a491a4a19791a4a197a7b9a9b582b5))).map Grid.toRows)
private def box12117_7_gram7_run0 : Option (Grid 12) := box12117_7_gram7_run0Rows.map Grid.ofRows
private theorem box12117_7_gram7_run0_eq : (box12117_7_gram5_right.bind (run row12117Orientation.signs 25 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a4619481b2a1976197b1a491a4a19791a4a197a7b9a9b582b5)) = box12117_7_gram7_run0 := by decide +kernel

private theorem box12117_7_gram7_run : box12117_7_gram5_right.bind (run row12117Orientation.signs 25 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a4619481b2a1976197b1a491a4a19791a4a197a7b9a9b582b5) = box12117_7_gram7_run0 :=
  box12117_7_gram7_run0_eq

def box12117_7_gram7 : Tree 12 := .close 25 0xb1a4a15451b22130321021b85198b197a197b1769176b1a461a4619481b2a1976197b1a491a4a19791a4a197a7b9a9b582b5
private theorem box12117_7_gram7_checked : box12117_7_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram7_run (by decide +kernel)

def box12117_7_gram5 : Tree 12 := .split 0 0x0 5 11 (-51222289568908) box12117_7_gram6 box12117_7_gram7
private theorem box12117_7_gram5_checked : box12117_7_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram5_run box12117_7_gram5_left_eq box12117_7_gram5_right_eq box12117_7_gram6_checked box12117_7_gram7_checked

def box12117_7_gram3 : Tree 12 := .split 0 0x0 5 9 (-160344178163677) box12117_7_gram4 box12117_7_gram5
private theorem box12117_7_gram3_checked : box12117_7_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram3_run box12117_7_gram3_left_eq box12117_7_gram3_right_eq box12117_7_gram4_checked box12117_7_gram5_checked

def box12117_7_gram1 : Tree 12 := .split 1 0xb495 5 11 (-81297977665036) box12117_7_gram2 box12117_7_gram3
private theorem box12117_7_gram1_checked : box12117_7_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram1_run box12117_7_gram1_left_eq box12117_7_gram1_right_eq box12117_7_gram2_checked box12117_7_gram3_checked

private theorem box12117_7_gram8_run : box12117_7_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram0_right

private def box12117_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram0_right 0 0 5 11 (-113944985933378) false).map Grid.toRows)
private def box12117_7_gram8_left : Option (Grid 12) := box12117_7_gram8_leftRows.map Grid.ofRows
private theorem box12117_7_gram8_left_eq : splitChild? row12117Orientation.signs box12117_7_gram0_right 0 0 5 11 (-113944985933378) false = box12117_7_gram8_left := by decide +kernel

private def box12117_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram0_right 0 0 5 11 (-113944985933378) true).map Grid.toRows)
private def box12117_7_gram8_right : Option (Grid 12) := box12117_7_gram8_rightRows.map Grid.ofRows
private theorem box12117_7_gram8_right_eq : splitChild? row12117Orientation.signs box12117_7_gram0_right 0 0 5 11 (-113944985933378) true = box12117_7_gram8_right := by decide +kernel

private def box12117_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram8_left.bind (run row12117Orientation.signs 4 0xa7b887b995b8b8a5))).map Grid.toRows)
private def box12117_7_gram9_run0 : Option (Grid 12) := box12117_7_gram9_run0Rows.map Grid.ofRows
private theorem box12117_7_gram9_run0_eq : (box12117_7_gram8_left.bind (run row12117Orientation.signs 4 0xa7b887b995b8b8a5)) = box12117_7_gram9_run0 := by decide +kernel

private theorem box12117_7_gram9_run : box12117_7_gram8_left.bind (run row12117Orientation.signs 4 0xa7b887b995b8b8a5) = box12117_7_gram9_run0 :=
  box12117_7_gram9_run0_eq

private def box12117_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram9_run0 0 0 5 9 (-63898826404904) false).map Grid.toRows)
private def box12117_7_gram9_left : Option (Grid 12) := box12117_7_gram9_leftRows.map Grid.ofRows
private theorem box12117_7_gram9_left_eq : splitChild? row12117Orientation.signs box12117_7_gram9_run0 0 0 5 9 (-63898826404904) false = box12117_7_gram9_left := by decide +kernel

private def box12117_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram9_run0 0 0 5 9 (-63898826404904) true).map Grid.toRows)
private def box12117_7_gram9_right : Option (Grid 12) := box12117_7_gram9_rightRows.map Grid.ofRows
private theorem box12117_7_gram9_right_eq : splitChild? row12117Orientation.signs box12117_7_gram9_run0 0 0 5 9 (-63898826404904) true = box12117_7_gram9_right := by decide +kernel

private def box12117_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram9_left.bind (run row12117Orientation.signs 32 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b5b5a8a8b582b5b596729665b964b972b992b5b495))).map Grid.toRows)
private def box12117_7_gram10_run0 : Option (Grid 12) := box12117_7_gram10_run0Rows.map Grid.ofRows
private theorem box12117_7_gram10_run0_eq : (box12117_7_gram9_left.bind (run row12117Orientation.signs 32 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b5b5a8a8b582b5b596729665b964b972b992b5b495)) = box12117_7_gram10_run0 := by decide +kernel

private def box12117_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram10_run0.bind (run row12117Orientation.signs 32 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b5))).map Grid.toRows)
private def box12117_7_gram10_run32 : Option (Grid 12) := box12117_7_gram10_run32Rows.map Grid.ofRows
private theorem box12117_7_gram10_run32_eq : (box12117_7_gram10_run0.bind (run row12117Orientation.signs 32 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b5)) = box12117_7_gram10_run32 := by decide +kernel

private def box12117_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram10_run32.bind (run row12117Orientation.signs 21 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5))).map Grid.toRows)
private def box12117_7_gram10_run64 : Option (Grid 12) := box12117_7_gram10_run64Rows.map Grid.ofRows
private theorem box12117_7_gram10_run64_eq : (box12117_7_gram10_run32.bind (run row12117Orientation.signs 21 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5)) = box12117_7_gram10_run64 := by decide +kernel

private theorem box12117_7_gram10_run : box12117_7_gram9_left.bind (run row12117Orientation.signs 85 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b5b5a8a8b582b5b596729665b964b972b992b5b495) = box12117_7_gram10_run64 :=
  run_from_eq row12117Orientation.signs 32 53 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b5b5a8a8b582b5b596729665b964b972b992b5b495 box12117_7_gram10_run0_eq (run_from_eq row12117Orientation.signs 32 21 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b5 box12117_7_gram10_run32_eq (box12117_7_gram10_run64_eq))

private def box12117_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram10_run64 0 0 5 9 (-85274938870966) false).map Grid.toRows)
private def box12117_7_gram10_left : Option (Grid 12) := box12117_7_gram10_leftRows.map Grid.ofRows
private theorem box12117_7_gram10_left_eq : splitChild? row12117Orientation.signs box12117_7_gram10_run64 0 0 5 9 (-85274938870966) false = box12117_7_gram10_left := by decide +kernel

private def box12117_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram10_run64 0 0 5 9 (-85274938870966) true).map Grid.toRows)
private def box12117_7_gram10_right : Option (Grid 12) := box12117_7_gram10_rightRows.map Grid.ofRows
private theorem box12117_7_gram10_right_eq : splitChild? row12117Orientation.signs box12117_7_gram10_run64 0 0 5 9 (-85274938870966) true = box12117_7_gram10_right := by decide +kernel

private def box12117_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram10_left.bind (run row12117Orientation.signs 1 0x4310))).map Grid.toRows)
private def box12117_7_gram11_run0 : Option (Grid 12) := box12117_7_gram11_run0Rows.map Grid.ofRows
private theorem box12117_7_gram11_run0_eq : (box12117_7_gram10_left.bind (run row12117Orientation.signs 1 0x4310)) = box12117_7_gram11_run0 := by decide +kernel

private theorem box12117_7_gram11_run : box12117_7_gram10_left.bind (run row12117Orientation.signs 1 0x4310) = box12117_7_gram11_run0 :=
  box12117_7_gram11_run0_eq

def box12117_7_gram11 : Tree 12 := .close 1 0x4310
private theorem box12117_7_gram11_checked : box12117_7_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram11_run (by decide +kernel)

private def box12117_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram10_right.bind (run row12117Orientation.signs 1 0x4310))).map Grid.toRows)
private def box12117_7_gram12_run0 : Option (Grid 12) := box12117_7_gram12_run0Rows.map Grid.ofRows
private theorem box12117_7_gram12_run0_eq : (box12117_7_gram10_right.bind (run row12117Orientation.signs 1 0x4310)) = box12117_7_gram12_run0 := by decide +kernel

private theorem box12117_7_gram12_run : box12117_7_gram10_right.bind (run row12117Orientation.signs 1 0x4310) = box12117_7_gram12_run0 :=
  box12117_7_gram12_run0_eq

def box12117_7_gram12 : Tree 12 := .close 1 0x4310
private theorem box12117_7_gram12_checked : box12117_7_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram12_run (by decide +kernel)

def box12117_7_gram10 : Tree 12 := .split 85 0x40b990b843a69076a3b5b4a5b085a3645064b05460545062605240315340431054bab5a843a6a8b5b4a5506460544031431054baa3b8b5a863b743a6a8b5b4a5b3724031431054baa3b853b832b850b8b5a863b743a6a8b582b5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b582b5b37232b8b5a8a8b5b5a8a8b582b5b596729665b964b972b992b5b495 5 9 (-85274938870966) box12117_7_gram11 box12117_7_gram12
private theorem box12117_7_gram10_checked : box12117_7_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram10_run box12117_7_gram10_left_eq box12117_7_gram10_right_eq box12117_7_gram11_checked box12117_7_gram12_checked

private theorem box12117_7_gram13_run : box12117_7_gram9_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram9_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram9_right

private def box12117_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram9_right 0 0 5 11 (-140058481478161) false).map Grid.toRows)
private def box12117_7_gram13_left : Option (Grid 12) := box12117_7_gram13_leftRows.map Grid.ofRows
private theorem box12117_7_gram13_left_eq : splitChild? row12117Orientation.signs box12117_7_gram9_right 0 0 5 11 (-140058481478161) false = box12117_7_gram13_left := by decide +kernel

private def box12117_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram9_right 0 0 5 11 (-140058481478161) true).map Grid.toRows)
private def box12117_7_gram13_right : Option (Grid 12) := box12117_7_gram13_rightRows.map Grid.ofRows
private theorem box12117_7_gram13_right_eq : splitChild? row12117Orientation.signs box12117_7_gram9_right 0 0 5 11 (-140058481478161) true = box12117_7_gram13_right := by decide +kernel

private def box12117_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_7_gram14_run0 : Option (Grid 12) := box12117_7_gram14_run0Rows.map Grid.ofRows
private theorem box12117_7_gram14_run0_eq : (box12117_7_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_7_gram14_run0 := by decide +kernel

private theorem box12117_7_gram14_run : box12117_7_gram13_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_7_gram14_run0 :=
  box12117_7_gram14_run0_eq

def box12117_7_gram14 : Tree 12 := .close 1 0xb8a5
private theorem box12117_7_gram14_checked : box12117_7_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram14_run (by decide +kernel)

private def box12117_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5))).map Grid.toRows)
private def box12117_7_gram15_run0 : Option (Grid 12) := box12117_7_gram15_run0Rows.map Grid.ofRows
private theorem box12117_7_gram15_run0_eq : (box12117_7_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5)) = box12117_7_gram15_run0 := by decide +kernel

private theorem box12117_7_gram15_run : box12117_7_gram13_right.bind (run row12117Orientation.signs 3 0xa9b850b8a8b5) = box12117_7_gram15_run0 :=
  box12117_7_gram15_run0_eq

private def box12117_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram15_run0 0 0 5 9 (-42522713938842) false).map Grid.toRows)
private def box12117_7_gram15_left : Option (Grid 12) := box12117_7_gram15_leftRows.map Grid.ofRows
private theorem box12117_7_gram15_left_eq : splitChild? row12117Orientation.signs box12117_7_gram15_run0 0 0 5 9 (-42522713938842) false = box12117_7_gram15_left := by decide +kernel

private def box12117_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram15_run0 0 0 5 9 (-42522713938842) true).map Grid.toRows)
private def box12117_7_gram15_right : Option (Grid 12) := box12117_7_gram15_rightRows.map Grid.ofRows
private theorem box12117_7_gram15_right_eq : splitChild? row12117Orientation.signs box12117_7_gram15_run0 0 0 5 9 (-42522713938842) true = box12117_7_gram15_right := by decide +kernel

private def box12117_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram15_left.bind (run row12117Orientation.signs 32 0x409590859064506460545062403143104065605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495))).map Grid.toRows)
private def box12117_7_gram16_run0 : Option (Grid 12) := box12117_7_gram16_run0Rows.map Grid.ofRows
private theorem box12117_7_gram16_run0_eq : (box12117_7_gram15_left.bind (run row12117Orientation.signs 32 0x409590859064506460545062403143104065605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495)) = box12117_7_gram16_run0 := by decide +kernel

private def box12117_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram16_run0.bind (run row12117Orientation.signs 7 0x4095908590645064605450624031))).map Grid.toRows)
private def box12117_7_gram16_run32 : Option (Grid 12) := box12117_7_gram16_run32Rows.map Grid.ofRows
private theorem box12117_7_gram16_run32_eq : (box12117_7_gram16_run0.bind (run row12117Orientation.signs 7 0x4095908590645064605450624031)) = box12117_7_gram16_run32 := by decide +kernel

private theorem box12117_7_gram16_run : box12117_7_gram15_left.bind (run row12117Orientation.signs 39 0x409590859064506460545062403143104065605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495) = box12117_7_gram16_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x409590859064506460545062403143104065605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495 box12117_7_gram16_run0_eq (box12117_7_gram16_run32_eq)

def box12117_7_gram16 : Tree 12 := .close 39 0x409590859064506460545062403143104065605450626054506260545062605450624031431060545062403143106054506240314310605440314310403143717495649554ba75b965b97596b495
private theorem box12117_7_gram16_checked : box12117_7_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram16_run (by decide +kernel)

private def box12117_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram15_right.bind (run row12117Orientation.signs 13 0x5198519791a4a197a187879591a4a7b975b9a7967596a9b5a985))).map Grid.toRows)
private def box12117_7_gram17_run0 : Option (Grid 12) := box12117_7_gram17_run0Rows.map Grid.ofRows
private theorem box12117_7_gram17_run0_eq : (box12117_7_gram15_right.bind (run row12117Orientation.signs 13 0x5198519791a4a197a187879591a4a7b975b9a7967596a9b5a985)) = box12117_7_gram17_run0 := by decide +kernel

private theorem box12117_7_gram17_run : box12117_7_gram15_right.bind (run row12117Orientation.signs 13 0x5198519791a4a197a187879591a4a7b975b9a7967596a9b5a985) = box12117_7_gram17_run0 :=
  box12117_7_gram17_run0_eq

def box12117_7_gram17 : Tree 12 := .close 13 0x5198519791a4a197a187879591a4a7b975b9a7967596a9b5a985
private theorem box12117_7_gram17_checked : box12117_7_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram17_run (by decide +kernel)

def box12117_7_gram15 : Tree 12 := .split 3 0xa9b850b8a8b5 5 9 (-42522713938842) box12117_7_gram16 box12117_7_gram17
private theorem box12117_7_gram15_checked : box12117_7_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram15_run box12117_7_gram15_left_eq box12117_7_gram15_right_eq box12117_7_gram16_checked box12117_7_gram17_checked

def box12117_7_gram13 : Tree 12 := .split 0 0x0 5 11 (-140058481478161) box12117_7_gram14 box12117_7_gram15
private theorem box12117_7_gram13_checked : box12117_7_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram13_run box12117_7_gram13_left_eq box12117_7_gram13_right_eq box12117_7_gram14_checked box12117_7_gram15_checked

def box12117_7_gram9 : Tree 12 := .split 4 0xa7b887b995b8b8a5 5 9 (-63898826404904) box12117_7_gram10 box12117_7_gram13
private theorem box12117_7_gram9_checked : box12117_7_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram9_run box12117_7_gram9_left_eq box12117_7_gram9_right_eq box12117_7_gram10_checked box12117_7_gram13_checked

private theorem box12117_7_gram18_run : box12117_7_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram8_right

private def box12117_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram8_right 0 0 5 9 (-67545793703079) false).map Grid.toRows)
private def box12117_7_gram18_left : Option (Grid 12) := box12117_7_gram18_leftRows.map Grid.ofRows
private theorem box12117_7_gram18_left_eq : splitChild? row12117Orientation.signs box12117_7_gram8_right 0 0 5 9 (-67545793703079) false = box12117_7_gram18_left := by decide +kernel

private def box12117_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram8_right 0 0 5 9 (-67545793703079) true).map Grid.toRows)
private def box12117_7_gram18_right : Option (Grid 12) := box12117_7_gram18_rightRows.map Grid.ofRows
private theorem box12117_7_gram18_right_eq : splitChild? row12117Orientation.signs box12117_7_gram8_right 0 0 5 9 (-67545793703079) true = box12117_7_gram18_right := by decide +kernel

private theorem box12117_7_gram19_run : box12117_7_gram18_left.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram18_left :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram18_left

private def box12117_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram18_left 0 0 5 11 (-67545793703079) false).map Grid.toRows)
private def box12117_7_gram19_left : Option (Grid 12) := box12117_7_gram19_leftRows.map Grid.ofRows
private theorem box12117_7_gram19_left_eq : splitChild? row12117Orientation.signs box12117_7_gram18_left 0 0 5 11 (-67545793703079) false = box12117_7_gram19_left := by decide +kernel

private def box12117_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram18_left 0 0 5 11 (-67545793703079) true).map Grid.toRows)
private def box12117_7_gram19_right : Option (Grid 12) := box12117_7_gram19_rightRows.map Grid.ofRows
private theorem box12117_7_gram19_right_eq : splitChild? row12117Orientation.signs box12117_7_gram18_left 0 0 5 11 (-67545793703079) true = box12117_7_gram19_right := by decide +kernel

private theorem box12117_7_gram20_run : box12117_7_gram19_left.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram19_left :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram19_left

private def box12117_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram19_left 0 0 5 9 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram20_left : Option (Grid 12) := box12117_7_gram20_leftRows.map Grid.ofRows
private theorem box12117_7_gram20_left_eq : splitChild? row12117Orientation.signs box12117_7_gram19_left 0 0 5 9 (-90745389818229) false = box12117_7_gram20_left := by decide +kernel

private def box12117_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram19_left 0 0 5 9 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram20_right : Option (Grid 12) := box12117_7_gram20_rightRows.map Grid.ofRows
private theorem box12117_7_gram20_right_eq : splitChild? row12117Orientation.signs box12117_7_gram19_left 0 0 5 9 (-90745389818229) true = box12117_7_gram20_right := by decide +kernel

private def box12117_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram20_left.bind (run row12117Orientation.signs 3 0x54ba74b9b495))).map Grid.toRows)
private def box12117_7_gram21_run0 : Option (Grid 12) := box12117_7_gram21_run0Rows.map Grid.ofRows
private theorem box12117_7_gram21_run0_eq : (box12117_7_gram20_left.bind (run row12117Orientation.signs 3 0x54ba74b9b495)) = box12117_7_gram21_run0 := by decide +kernel

private theorem box12117_7_gram21_run : box12117_7_gram20_left.bind (run row12117Orientation.signs 3 0x54ba74b9b495) = box12117_7_gram21_run0 :=
  box12117_7_gram21_run0_eq

private def box12117_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram21_run0 0 0 5 11 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram21_left : Option (Grid 12) := box12117_7_gram21_leftRows.map Grid.ofRows
private theorem box12117_7_gram21_left_eq : splitChild? row12117Orientation.signs box12117_7_gram21_run0 0 0 5 11 (-90745389818229) false = box12117_7_gram21_left := by decide +kernel

private def box12117_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram21_run0 0 0 5 11 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram21_right : Option (Grid 12) := box12117_7_gram21_rightRows.map Grid.ofRows
private theorem box12117_7_gram21_right_eq : splitChild? row12117Orientation.signs box12117_7_gram21_run0 0 0 5 11 (-90745389818229) true = box12117_7_gram21_right := by decide +kernel

private def box12117_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram21_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321091a421744297a197729642b5725454baa7b975b974b942b6a796a9b592b5b495))).map Grid.toRows)
private def box12117_7_gram22_run0 : Option (Grid 12) := box12117_7_gram22_run0Rows.map Grid.ofRows
private theorem box12117_7_gram22_run0_eq : (box12117_7_gram21_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321091a421744297a197729642b5725454baa7b975b974b942b6a796a9b592b5b495)) = box12117_7_gram22_run0 := by decide +kernel

private theorem box12117_7_gram22_run : box12117_7_gram21_left.bind (run row12117Orientation.signs 22 0x21b7b194917491722130321091a421744297a197729642b5725454baa7b975b974b942b6a796a9b592b5b495) = box12117_7_gram22_run0 :=
  box12117_7_gram22_run0_eq

def box12117_7_gram22 : Tree 12 := .close 22 0x21b7b194917491722130321091a421744297a197729642b5725454baa7b975b974b942b6a796a9b592b5b495
private theorem box12117_7_gram22_checked : box12117_7_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram22_run (by decide +kernel)

private theorem box12117_7_gram23_run : box12117_7_gram21_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram21_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram21_right

private def box12117_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram21_right 0 0 5 11 (-79145591760654) false).map Grid.toRows)
private def box12117_7_gram23_left : Option (Grid 12) := box12117_7_gram23_leftRows.map Grid.ofRows
private theorem box12117_7_gram23_left_eq : splitChild? row12117Orientation.signs box12117_7_gram21_right 0 0 5 11 (-79145591760654) false = box12117_7_gram23_left := by decide +kernel

private def box12117_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram21_right 0 0 5 11 (-79145591760654) true).map Grid.toRows)
private def box12117_7_gram23_right : Option (Grid 12) := box12117_7_gram23_rightRows.map Grid.ofRows
private theorem box12117_7_gram23_right_eq : splitChild? row12117Orientation.signs box12117_7_gram21_right 0 0 5 11 (-79145591760654) true = box12117_7_gram23_right := by decide +kernel

private def box12117_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram23_left.bind (run row12117Orientation.signs 26 0x603163212130321021b7b1a461a461949174a197619791a4a7b9a197729672b591a4a964a7b975b964b9a197a796a9b592b5b495))).map Grid.toRows)
private def box12117_7_gram24_run0 : Option (Grid 12) := box12117_7_gram24_run0Rows.map Grid.ofRows
private theorem box12117_7_gram24_run0_eq : (box12117_7_gram23_left.bind (run row12117Orientation.signs 26 0x603163212130321021b7b1a461a461949174a197619791a4a7b9a197729672b591a4a964a7b975b964b9a197a796a9b592b5b495)) = box12117_7_gram24_run0 := by decide +kernel

private theorem box12117_7_gram24_run : box12117_7_gram23_left.bind (run row12117Orientation.signs 26 0x603163212130321021b7b1a461a461949174a197619791a4a7b9a197729672b591a4a964a7b975b964b9a197a796a9b592b5b495) = box12117_7_gram24_run0 :=
  box12117_7_gram24_run0_eq

def box12117_7_gram24 : Tree 12 := .close 26 0x603163212130321021b7b1a461a461949174a197619791a4a7b9a197729672b591a4a964a7b975b964b9a197a796a9b592b5b495
private theorem box12117_7_gram24_checked : box12117_7_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram24_run (by decide +kernel)

private def box12117_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram23_right.bind (run row12117Orientation.signs 29 0x603163212130321021a561a461949174517451b8a19761975197a7b5b1a491a451a475b9a1977596a2b5a7b965b9a2b8a796a9b5a8b582b5b895))).map Grid.toRows)
private def box12117_7_gram25_run0 : Option (Grid 12) := box12117_7_gram25_run0Rows.map Grid.ofRows
private theorem box12117_7_gram25_run0_eq : (box12117_7_gram23_right.bind (run row12117Orientation.signs 29 0x603163212130321021a561a461949174517451b8a19761975197a7b5b1a491a451a475b9a1977596a2b5a7b965b9a2b8a796a9b5a8b582b5b895)) = box12117_7_gram25_run0 := by decide +kernel

private theorem box12117_7_gram25_run : box12117_7_gram23_right.bind (run row12117Orientation.signs 29 0x603163212130321021a561a461949174517451b8a19761975197a7b5b1a491a451a475b9a1977596a2b5a7b965b9a2b8a796a9b5a8b582b5b895) = box12117_7_gram25_run0 :=
  box12117_7_gram25_run0_eq

def box12117_7_gram25 : Tree 12 := .close 29 0x603163212130321021a561a461949174517451b8a19761975197a7b5b1a491a451a475b9a1977596a2b5a7b965b9a2b8a796a9b5a8b582b5b895
private theorem box12117_7_gram25_checked : box12117_7_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram25_run (by decide +kernel)

def box12117_7_gram23 : Tree 12 := .split 0 0x0 5 11 (-79145591760654) box12117_7_gram24 box12117_7_gram25
private theorem box12117_7_gram23_checked : box12117_7_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram23_run box12117_7_gram23_left_eq box12117_7_gram23_right_eq box12117_7_gram24_checked box12117_7_gram25_checked

def box12117_7_gram21 : Tree 12 := .split 3 0x54ba74b9b495 5 11 (-90745389818229) box12117_7_gram22 box12117_7_gram23
private theorem box12117_7_gram21_checked : box12117_7_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram21_run box12117_7_gram21_left_eq box12117_7_gram21_right_eq box12117_7_gram22_checked box12117_7_gram23_checked

private def box12117_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram20_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_7_gram26_run0 : Option (Grid 12) := box12117_7_gram26_run0Rows.map Grid.ofRows
private theorem box12117_7_gram26_run0_eq : (box12117_7_gram20_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_7_gram26_run0 := by decide +kernel

private theorem box12117_7_gram26_run : box12117_7_gram20_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_7_gram26_run0 :=
  box12117_7_gram26_run0_eq

private def box12117_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram26_run0 0 0 5 11 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram26_left : Option (Grid 12) := box12117_7_gram26_leftRows.map Grid.ofRows
private theorem box12117_7_gram26_left_eq : splitChild? row12117Orientation.signs box12117_7_gram26_run0 0 0 5 11 (-90745389818229) false = box12117_7_gram26_left := by decide +kernel

private def box12117_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram26_run0 0 0 5 11 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram26_right : Option (Grid 12) := box12117_7_gram26_rightRows.map Grid.ofRows
private theorem box12117_7_gram26_right_eq : splitChild? row12117Orientation.signs box12117_7_gram26_run0 0 0 5 11 (-90745389818229) true = box12117_7_gram26_right := by decide +kernel

private def box12117_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram26_left.bind (run row12117Orientation.signs 1 0x92b5))).map Grid.toRows)
private def box12117_7_gram27_run0 : Option (Grid 12) := box12117_7_gram27_run0Rows.map Grid.ofRows
private theorem box12117_7_gram27_run0_eq : (box12117_7_gram26_left.bind (run row12117Orientation.signs 1 0x92b5)) = box12117_7_gram27_run0 := by decide +kernel

private theorem box12117_7_gram27_run : box12117_7_gram26_left.bind (run row12117Orientation.signs 1 0x92b5) = box12117_7_gram27_run0 :=
  box12117_7_gram27_run0_eq

private def box12117_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram27_run0 0 0 5 9 (-79145591760654) false).map Grid.toRows)
private def box12117_7_gram27_left : Option (Grid 12) := box12117_7_gram27_leftRows.map Grid.ofRows
private theorem box12117_7_gram27_left_eq : splitChild? row12117Orientation.signs box12117_7_gram27_run0 0 0 5 9 (-79145591760654) false = box12117_7_gram27_left := by decide +kernel

private def box12117_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram27_run0 0 0 5 9 (-79145591760654) true).map Grid.toRows)
private def box12117_7_gram27_right : Option (Grid 12) := box12117_7_gram27_rightRows.map Grid.ofRows
private theorem box12117_7_gram27_right_eq : splitChild? row12117Orientation.signs box12117_7_gram27_run0 0 0 5 9 (-79145591760654) true = box12117_7_gram27_right := by decide +kernel

private def box12117_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram27_left.bind (run row12117Orientation.signs 8 0x7285a96475b964b9759692b5b4958295))).map Grid.toRows)
private def box12117_7_gram28_run0 : Option (Grid 12) := box12117_7_gram28_run0Rows.map Grid.ofRows
private theorem box12117_7_gram28_run0_eq : (box12117_7_gram27_left.bind (run row12117Orientation.signs 8 0x7285a96475b964b9759692b5b4958295)) = box12117_7_gram28_run0 := by decide +kernel

private theorem box12117_7_gram28_run : box12117_7_gram27_left.bind (run row12117Orientation.signs 8 0x7285a96475b964b9759692b5b4958295) = box12117_7_gram28_run0 :=
  box12117_7_gram28_run0_eq

private def box12117_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram28_run0 0 0 5 11 (-102345187875804) false).map Grid.toRows)
private def box12117_7_gram28_left : Option (Grid 12) := box12117_7_gram28_leftRows.map Grid.ofRows
private theorem box12117_7_gram28_left_eq : splitChild? row12117Orientation.signs box12117_7_gram28_run0 0 0 5 11 (-102345187875804) false = box12117_7_gram28_left := by decide +kernel

private def box12117_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram28_run0 0 0 5 11 (-102345187875804) true).map Grid.toRows)
private def box12117_7_gram28_right : Option (Grid 12) := box12117_7_gram28_rightRows.map Grid.ofRows
private theorem box12117_7_gram28_right_eq : splitChild? row12117Orientation.signs box12117_7_gram28_run0 0 0 5 11 (-102345187875804) true = box12117_7_gram28_right := by decide +kernel

private def box12117_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram28_left.bind (run row12117Orientation.signs 31 0x74626452654272b14271724121303210b1a821b7a19742a6a7b5a2b542b5b1a491a454ba75b974b9a2b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_7_gram29_run0 : Option (Grid 12) := box12117_7_gram29_run0Rows.map Grid.ofRows
private theorem box12117_7_gram29_run0_eq : (box12117_7_gram28_left.bind (run row12117Orientation.signs 31 0x74626452654272b14271724121303210b1a821b7a19742a6a7b5a2b542b5b1a491a454ba75b974b9a2b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495)) = box12117_7_gram29_run0 := by decide +kernel

private theorem box12117_7_gram29_run : box12117_7_gram28_left.bind (run row12117Orientation.signs 31 0x74626452654272b14271724121303210b1a821b7a19742a6a7b5a2b542b5b1a491a454ba75b974b9a2b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495) = box12117_7_gram29_run0 :=
  box12117_7_gram29_run0_eq

def box12117_7_gram29 : Tree 12 := .close 31 0x74626452654272b14271724121303210b1a821b7a19742a6a7b5a2b542b5b1a491a454ba75b974b9a2b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495
private theorem box12117_7_gram29_checked : box12117_7_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram29_run (by decide +kernel)

private def box12117_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram28_right.bind (run row12117Orientation.signs 21 0x64524271425151985197219742a67296a2b5926591a451a454ba65b974b9a2b8a197a796a9b5a8b5b895))).map Grid.toRows)
private def box12117_7_gram30_run0 : Option (Grid 12) := box12117_7_gram30_run0Rows.map Grid.ofRows
private theorem box12117_7_gram30_run0_eq : (box12117_7_gram28_right.bind (run row12117Orientation.signs 21 0x64524271425151985197219742a67296a2b5926591a451a454ba65b974b9a2b8a197a796a9b5a8b5b895)) = box12117_7_gram30_run0 := by decide +kernel

private theorem box12117_7_gram30_run : box12117_7_gram28_right.bind (run row12117Orientation.signs 21 0x64524271425151985197219742a67296a2b5926591a451a454ba65b974b9a2b8a197a796a9b5a8b5b895) = box12117_7_gram30_run0 :=
  box12117_7_gram30_run0_eq

def box12117_7_gram30 : Tree 12 := .close 21 0x64524271425151985197219742a67296a2b5926591a451a454ba65b974b9a2b8a197a796a9b5a8b5b895
private theorem box12117_7_gram30_checked : box12117_7_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram30_run (by decide +kernel)

def box12117_7_gram28 : Tree 12 := .split 8 0x7285a96475b964b9759692b5b4958295 5 11 (-102345187875804) box12117_7_gram29 box12117_7_gram30
private theorem box12117_7_gram28_checked : box12117_7_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram28_run box12117_7_gram28_left_eq box12117_7_gram28_right_eq box12117_7_gram29_checked box12117_7_gram30_checked

private def box12117_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram27_right.bind (run row12117Orientation.signs 8 0x54ba64b9b49554bab49554ba75b9b495))).map Grid.toRows)
private def box12117_7_gram31_run0 : Option (Grid 12) := box12117_7_gram31_run0Rows.map Grid.ofRows
private theorem box12117_7_gram31_run0_eq : (box12117_7_gram27_right.bind (run row12117Orientation.signs 8 0x54ba64b9b49554bab49554ba75b9b495)) = box12117_7_gram31_run0 := by decide +kernel

private theorem box12117_7_gram31_run : box12117_7_gram27_right.bind (run row12117Orientation.signs 8 0x54ba64b9b49554bab49554ba75b9b495) = box12117_7_gram31_run0 :=
  box12117_7_gram31_run0_eq

private def box12117_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram31_run0 0 0 5 11 (-102345187875804) false).map Grid.toRows)
private def box12117_7_gram31_left : Option (Grid 12) := box12117_7_gram31_leftRows.map Grid.ofRows
private theorem box12117_7_gram31_left_eq : splitChild? row12117Orientation.signs box12117_7_gram31_run0 0 0 5 11 (-102345187875804) false = box12117_7_gram31_left := by decide +kernel

private def box12117_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram31_run0 0 0 5 11 (-102345187875804) true).map Grid.toRows)
private def box12117_7_gram31_right : Option (Grid 12) := box12117_7_gram31_rightRows.map Grid.ofRows
private theorem box12117_7_gram31_right_eq : splitChild? row12117Orientation.signs box12117_7_gram31_run0 0 0 5 11 (-102345187875804) true = box12117_7_gram31_right := by decide +kernel

private def box12117_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram31_left.bind (run row12117Orientation.signs 32 0x974272b1b271927142717451425121304210321074b9b1a8519821b7a19751977296b4959265b1a491a4725454baa7b975b965b974b9a197a9b5a8b5a7b592b5b4954295a964))).map Grid.toRows)
private def box12117_7_gram32_run0 : Option (Grid 12) := box12117_7_gram32_run0Rows.map Grid.ofRows
private theorem box12117_7_gram32_run0_eq : (box12117_7_gram31_left.bind (run row12117Orientation.signs 32 0x974272b1b271927142717451425121304210321074b9b1a8519821b7a19751977296b4959265b1a491a4725454baa7b975b965b974b9a197a9b5a8b5a7b592b5b4954295a964)) = box12117_7_gram32_run0 := by decide +kernel

private def box12117_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram32_run0.bind (run row12117Orientation.signs 3 0x974272b1b271))).map Grid.toRows)
private def box12117_7_gram32_run32 : Option (Grid 12) := box12117_7_gram32_run32Rows.map Grid.ofRows
private theorem box12117_7_gram32_run32_eq : (box12117_7_gram32_run0.bind (run row12117Orientation.signs 3 0x974272b1b271)) = box12117_7_gram32_run32 := by decide +kernel

private theorem box12117_7_gram32_run : box12117_7_gram31_left.bind (run row12117Orientation.signs 35 0x974272b1b271927142717451425121304210321074b9b1a8519821b7a19751977296b4959265b1a491a4725454baa7b975b965b974b9a197a9b5a8b5a7b592b5b4954295a964) = box12117_7_gram32_run32 :=
  run_from_eq row12117Orientation.signs 32 3 0x974272b1b271927142717451425121304210321074b9b1a8519821b7a19751977296b4959265b1a491a4725454baa7b975b965b974b9a197a9b5a8b5a7b592b5b4954295a964 box12117_7_gram32_run0_eq (box12117_7_gram32_run32_eq)

def box12117_7_gram32 : Tree 12 := .close 35 0x974272b1b271927142717451425121304210321074b9b1a8519821b7a19751977296b4959265b1a491a4725454baa7b975b965b974b9a197a9b5a8b5a7b592b5b4954295a964
private theorem box12117_7_gram32_checked : box12117_7_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram32_run (by decide +kernel)

private def box12117_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram31_right.bind (run row12117Orientation.signs 7 0x5198519791a475b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_7_gram33_run0 : Option (Grid 12) := box12117_7_gram33_run0Rows.map Grid.ofRows
private theorem box12117_7_gram33_run0_eq : (box12117_7_gram31_right.bind (run row12117Orientation.signs 7 0x5198519791a475b9a197a9b5a7b5)) = box12117_7_gram33_run0 := by decide +kernel

private theorem box12117_7_gram33_run : box12117_7_gram31_right.bind (run row12117Orientation.signs 7 0x5198519791a475b9a197a9b5a7b5) = box12117_7_gram33_run0 :=
  box12117_7_gram33_run0_eq

def box12117_7_gram33 : Tree 12 := .close 7 0x5198519791a475b9a197a9b5a7b5
private theorem box12117_7_gram33_checked : box12117_7_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram33_run (by decide +kernel)

def box12117_7_gram31 : Tree 12 := .split 8 0x54ba64b9b49554bab49554ba75b9b495 5 11 (-102345187875804) box12117_7_gram32 box12117_7_gram33
private theorem box12117_7_gram31_checked : box12117_7_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram31_run box12117_7_gram31_left_eq box12117_7_gram31_right_eq box12117_7_gram32_checked box12117_7_gram33_checked

def box12117_7_gram27 : Tree 12 := .split 1 0x92b5 5 9 (-79145591760654) box12117_7_gram28 box12117_7_gram31
private theorem box12117_7_gram27_checked : box12117_7_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram27_run box12117_7_gram27_left_eq box12117_7_gram27_right_eq box12117_7_gram28_checked box12117_7_gram31_checked

private theorem box12117_7_gram34_run : box12117_7_gram26_right.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram26_right :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram26_right

private def box12117_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram26_right 0 0 5 9 (-79145591760654) false).map Grid.toRows)
private def box12117_7_gram34_left : Option (Grid 12) := box12117_7_gram34_leftRows.map Grid.ofRows
private theorem box12117_7_gram34_left_eq : splitChild? row12117Orientation.signs box12117_7_gram26_right 0 0 5 9 (-79145591760654) false = box12117_7_gram34_left := by decide +kernel

private def box12117_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram26_right 0 0 5 9 (-79145591760654) true).map Grid.toRows)
private def box12117_7_gram34_right : Option (Grid 12) := box12117_7_gram34_rightRows.map Grid.ofRows
private theorem box12117_7_gram34_right_eq : splitChild? row12117Orientation.signs box12117_7_gram26_right 0 0 5 9 (-79145591760654) true = box12117_7_gram34_right := by decide +kernel

private def box12117_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram34_left.bind (run row12117Orientation.signs 14 0x61a461946152a197519791a4a197a7b5517375b965b9a7b853b8a9b5))).map Grid.toRows)
private def box12117_7_gram35_run0 : Option (Grid 12) := box12117_7_gram35_run0Rows.map Grid.ofRows
private theorem box12117_7_gram35_run0_eq : (box12117_7_gram34_left.bind (run row12117Orientation.signs 14 0x61a461946152a197519791a4a197a7b5517375b965b9a7b853b8a9b5)) = box12117_7_gram35_run0 := by decide +kernel

private theorem box12117_7_gram35_run : box12117_7_gram34_left.bind (run row12117Orientation.signs 14 0x61a461946152a197519791a4a197a7b5517375b965b9a7b853b8a9b5) = box12117_7_gram35_run0 :=
  box12117_7_gram35_run0_eq

def box12117_7_gram35 : Tree 12 := .close 14 0x61a461946152a197519791a4a197a7b5517375b965b9a7b853b8a9b5
private theorem box12117_7_gram35_checked : box12117_7_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram35_run (by decide +kernel)

private def box12117_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram34_right.bind (run row12117Orientation.signs 16 0xa197a9b591a4a194a197a187a976a7b587959175517375b9a7b853b8a9b5a8b5))).map Grid.toRows)
private def box12117_7_gram36_run0 : Option (Grid 12) := box12117_7_gram36_run0Rows.map Grid.ofRows
private theorem box12117_7_gram36_run0_eq : (box12117_7_gram34_right.bind (run row12117Orientation.signs 16 0xa197a9b591a4a194a197a187a976a7b587959175517375b9a7b853b8a9b5a8b5)) = box12117_7_gram36_run0 := by decide +kernel

private theorem box12117_7_gram36_run : box12117_7_gram34_right.bind (run row12117Orientation.signs 16 0xa197a9b591a4a194a197a187a976a7b587959175517375b9a7b853b8a9b5a8b5) = box12117_7_gram36_run0 :=
  box12117_7_gram36_run0_eq

def box12117_7_gram36 : Tree 12 := .close 16 0xa197a9b591a4a194a197a187a976a7b587959175517375b9a7b853b8a9b5a8b5
private theorem box12117_7_gram36_checked : box12117_7_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram36_run (by decide +kernel)

def box12117_7_gram34 : Tree 12 := .split 0 0x0 5 9 (-79145591760654) box12117_7_gram35 box12117_7_gram36
private theorem box12117_7_gram34_checked : box12117_7_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram34_run box12117_7_gram34_left_eq box12117_7_gram34_right_eq box12117_7_gram35_checked box12117_7_gram36_checked

def box12117_7_gram26 : Tree 12 := .split 1 0x7596 5 11 (-90745389818229) box12117_7_gram27 box12117_7_gram34
private theorem box12117_7_gram26_checked : box12117_7_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram26_run box12117_7_gram26_left_eq box12117_7_gram26_right_eq box12117_7_gram27_checked box12117_7_gram34_checked

def box12117_7_gram20 : Tree 12 := .split 0 0x0 5 9 (-90745389818229) box12117_7_gram21 box12117_7_gram26
private theorem box12117_7_gram20_checked : box12117_7_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram20_run box12117_7_gram20_left_eq box12117_7_gram20_right_eq box12117_7_gram21_checked box12117_7_gram26_checked

private def box12117_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram19_right.bind (run row12117Orientation.signs 2 0x65b982b5))).map Grid.toRows)
private def box12117_7_gram37_run0 : Option (Grid 12) := box12117_7_gram37_run0Rows.map Grid.ofRows
private theorem box12117_7_gram37_run0_eq : (box12117_7_gram19_right.bind (run row12117Orientation.signs 2 0x65b982b5)) = box12117_7_gram37_run0 := by decide +kernel

private theorem box12117_7_gram37_run : box12117_7_gram19_right.bind (run row12117Orientation.signs 2 0x65b982b5) = box12117_7_gram37_run0 :=
  box12117_7_gram37_run0_eq

private def box12117_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram37_run0 0 0 5 9 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram37_left : Option (Grid 12) := box12117_7_gram37_leftRows.map Grid.ofRows
private theorem box12117_7_gram37_left_eq : splitChild? row12117Orientation.signs box12117_7_gram37_run0 0 0 5 9 (-90745389818229) false = box12117_7_gram37_left := by decide +kernel

private def box12117_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram37_run0 0 0 5 9 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram37_right : Option (Grid 12) := box12117_7_gram37_rightRows.map Grid.ofRows
private theorem box12117_7_gram37_right_eq : splitChild? row12117Orientation.signs box12117_7_gram37_run0 0 0 5 9 (-90745389818229) true = box12117_7_gram37_right := by decide +kernel

private def box12117_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_7_gram38_run0 : Option (Grid 12) := box12117_7_gram38_run0Rows.map Grid.ofRows
private theorem box12117_7_gram38_run0_eq : (box12117_7_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_7_gram38_run0 := by decide +kernel

private theorem box12117_7_gram38_run : box12117_7_gram37_left.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_7_gram38_run0 :=
  box12117_7_gram38_run0_eq

private def box12117_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram38_run0 0 0 5 11 (-44346197587930) false).map Grid.toRows)
private def box12117_7_gram38_left : Option (Grid 12) := box12117_7_gram38_leftRows.map Grid.ofRows
private theorem box12117_7_gram38_left_eq : splitChild? row12117Orientation.signs box12117_7_gram38_run0 0 0 5 11 (-44346197587930) false = box12117_7_gram38_left := by decide +kernel

private def box12117_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram38_run0 0 0 5 11 (-44346197587930) true).map Grid.toRows)
private def box12117_7_gram38_right : Option (Grid 12) := box12117_7_gram38_rightRows.map Grid.ofRows
private theorem box12117_7_gram38_right_eq : splitChild? row12117Orientation.signs box12117_7_gram38_run0 0 0 5 11 (-44346197587930) true = box12117_7_gram38_right := by decide +kernel

private def box12117_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram38_left.bind (run row12117Orientation.signs 16 0x61a4619461525198a197519791a4a197a7b591a475b965b9a197a796a9b5a7b5))).map Grid.toRows)
private def box12117_7_gram39_run0 : Option (Grid 12) := box12117_7_gram39_run0Rows.map Grid.ofRows
private theorem box12117_7_gram39_run0_eq : (box12117_7_gram38_left.bind (run row12117Orientation.signs 16 0x61a4619461525198a197519791a4a197a7b591a475b965b9a197a796a9b5a7b5)) = box12117_7_gram39_run0 := by decide +kernel

private theorem box12117_7_gram39_run : box12117_7_gram38_left.bind (run row12117Orientation.signs 16 0x61a4619461525198a197519791a4a197a7b591a475b965b9a197a796a9b5a7b5) = box12117_7_gram39_run0 :=
  box12117_7_gram39_run0_eq

def box12117_7_gram39 : Tree 12 := .close 16 0x61a4619461525198a197519791a4a197a7b591a475b965b9a197a796a9b5a7b5
private theorem box12117_7_gram39_checked : box12117_7_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram39_run (by decide +kernel)

private def box12117_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram38_right.bind (run row12117Orientation.signs 19 0xb19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5))).map Grid.toRows)
private def box12117_7_gram40_run0 : Option (Grid 12) := box12117_7_gram40_run0Rows.map Grid.ofRows
private theorem box12117_7_gram40_run0_eq : (box12117_7_gram38_right.bind (run row12117Orientation.signs 19 0xb19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5)) = box12117_7_gram40_run0 := by decide +kernel

private theorem box12117_7_gram40_run : box12117_7_gram38_right.bind (run row12117Orientation.signs 19 0xb19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5) = box12117_7_gram40_run0 :=
  box12117_7_gram40_run0_eq

def box12117_7_gram40 : Tree 12 := .close 19 0xb19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5
private theorem box12117_7_gram40_checked : box12117_7_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram40_run (by decide +kernel)

def box12117_7_gram38 : Tree 12 := .split 2 0x75b97596 5 11 (-44346197587930) box12117_7_gram39 box12117_7_gram40
private theorem box12117_7_gram38_checked : box12117_7_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram38_run box12117_7_gram38_left_eq box12117_7_gram38_right_eq box12117_7_gram39_checked box12117_7_gram40_checked

private def box12117_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram37_right.bind (run row12117Orientation.signs 32 0xb1a5a16451b2b152615261322130321051972197927672959175b1a4a164517353b275926132213051203210619721979276729521303210219792767295a194b197927672959175517375b975969285))).map Grid.toRows)
private def box12117_7_gram41_run0 : Option (Grid 12) := box12117_7_gram41_run0Rows.map Grid.ofRows
private theorem box12117_7_gram41_run0_eq : (box12117_7_gram37_right.bind (run row12117Orientation.signs 32 0xb1a5a16451b2b152615261322130321051972197927672959175b1a4a164517353b275926132213051203210619721979276729521303210219792767295a194b197927672959175517375b975969285)) = box12117_7_gram41_run0 := by decide +kernel

private def box12117_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram41_run0.bind (run row12117Orientation.signs 8 0xb1a5a16451b2b1526152613221303210))).map Grid.toRows)
private def box12117_7_gram41_run32 : Option (Grid 12) := box12117_7_gram41_run32Rows.map Grid.ofRows
private theorem box12117_7_gram41_run32_eq : (box12117_7_gram41_run0.bind (run row12117Orientation.signs 8 0xb1a5a16451b2b1526152613221303210)) = box12117_7_gram41_run32 := by decide +kernel

private theorem box12117_7_gram41_run : box12117_7_gram37_right.bind (run row12117Orientation.signs 40 0xb1a5a16451b2b152615261322130321051972197927672959175b1a4a164517353b275926132213051203210619721979276729521303210219792767295a194b197927672959175517375b975969285) = box12117_7_gram41_run32 :=
  run_from_eq row12117Orientation.signs 32 8 0xb1a5a16451b2b152615261322130321051972197927672959175b1a4a164517353b275926132213051203210619721979276729521303210219792767295a194b197927672959175517375b975969285 box12117_7_gram41_run0_eq (box12117_7_gram41_run32_eq)

def box12117_7_gram41 : Tree 12 := .close 40 0xb1a5a16451b2b152615261322130321051972197927672959175b1a4a164517353b275926132213051203210619721979276729521303210219792767295a194b197927672959175517375b975969285
private theorem box12117_7_gram41_checked : box12117_7_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram41_run (by decide +kernel)

def box12117_7_gram37 : Tree 12 := .split 2 0x65b982b5 5 9 (-90745389818229) box12117_7_gram38 box12117_7_gram41
private theorem box12117_7_gram37_checked : box12117_7_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram37_run box12117_7_gram37_left_eq box12117_7_gram37_right_eq box12117_7_gram38_checked box12117_7_gram41_checked

def box12117_7_gram19 : Tree 12 := .split 0 0x0 5 11 (-67545793703079) box12117_7_gram20 box12117_7_gram37
private theorem box12117_7_gram19_checked : box12117_7_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram19_run box12117_7_gram19_left_eq box12117_7_gram19_right_eq box12117_7_gram20_checked box12117_7_gram37_checked

private def box12117_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram18_right.bind (run row12117Orientation.signs 1 0x7598))).map Grid.toRows)
private def box12117_7_gram42_run0 : Option (Grid 12) := box12117_7_gram42_run0Rows.map Grid.ofRows
private theorem box12117_7_gram42_run0_eq : (box12117_7_gram18_right.bind (run row12117Orientation.signs 1 0x7598)) = box12117_7_gram42_run0 := by decide +kernel

private theorem box12117_7_gram42_run : box12117_7_gram18_right.bind (run row12117Orientation.signs 1 0x7598) = box12117_7_gram42_run0 :=
  box12117_7_gram42_run0_eq

private def box12117_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram42_run0 0 0 5 11 (-67545793703079) false).map Grid.toRows)
private def box12117_7_gram42_left : Option (Grid 12) := box12117_7_gram42_leftRows.map Grid.ofRows
private theorem box12117_7_gram42_left_eq : splitChild? row12117Orientation.signs box12117_7_gram42_run0 0 0 5 11 (-67545793703079) false = box12117_7_gram42_left := by decide +kernel

private def box12117_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram42_run0 0 0 5 11 (-67545793703079) true).map Grid.toRows)
private def box12117_7_gram42_right : Option (Grid 12) := box12117_7_gram42_rightRows.map Grid.ofRows
private theorem box12117_7_gram42_right_eq : splitChild? row12117Orientation.signs box12117_7_gram42_run0 0 0 5 11 (-67545793703079) true = box12117_7_gram42_right := by decide +kernel

private def box12117_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram42_left.bind (run row12117Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12117_7_gram43_run0 : Option (Grid 12) := box12117_7_gram43_run0Rows.map Grid.ofRows
private theorem box12117_7_gram43_run0_eq : (box12117_7_gram42_left.bind (run row12117Orientation.signs 1 0x53b8)) = box12117_7_gram43_run0 := by decide +kernel

private theorem box12117_7_gram43_run : box12117_7_gram42_left.bind (run row12117Orientation.signs 1 0x53b8) = box12117_7_gram43_run0 :=
  box12117_7_gram43_run0_eq

private def box12117_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram43_run0 0 0 5 9 (-44346197587930) false).map Grid.toRows)
private def box12117_7_gram43_left : Option (Grid 12) := box12117_7_gram43_leftRows.map Grid.ofRows
private theorem box12117_7_gram43_left_eq : splitChild? row12117Orientation.signs box12117_7_gram43_run0 0 0 5 9 (-44346197587930) false = box12117_7_gram43_left := by decide +kernel

private def box12117_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram43_run0 0 0 5 9 (-44346197587930) true).map Grid.toRows)
private def box12117_7_gram43_right : Option (Grid 12) := box12117_7_gram43_rightRows.map Grid.ofRows
private theorem box12117_7_gram43_right_eq : splitChild? row12117Orientation.signs box12117_7_gram43_run0 0 0 5 9 (-44346197587930) true = box12117_7_gram43_right := by decide +kernel

private def box12117_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram43_left.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_7_gram44_run0 : Option (Grid 12) := box12117_7_gram44_run0Rows.map Grid.ofRows
private theorem box12117_7_gram44_run0_eq : (box12117_7_gram43_left.bind (run row12117Orientation.signs 1 0x7596)) = box12117_7_gram44_run0 := by decide +kernel

private theorem box12117_7_gram44_run : box12117_7_gram43_left.bind (run row12117Orientation.signs 1 0x7596) = box12117_7_gram44_run0 :=
  box12117_7_gram44_run0_eq

private def box12117_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram44_run0 0 0 5 11 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram44_left : Option (Grid 12) := box12117_7_gram44_leftRows.map Grid.ofRows
private theorem box12117_7_gram44_left_eq : splitChild? row12117Orientation.signs box12117_7_gram44_run0 0 0 5 11 (-90745389818229) false = box12117_7_gram44_left := by decide +kernel

private def box12117_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram44_run0 0 0 5 11 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram44_right : Option (Grid 12) := box12117_7_gram44_rightRows.map Grid.ofRows
private theorem box12117_7_gram44_right_eq : splitChild? row12117Orientation.signs box12117_7_gram44_run0 0 0 5 11 (-90745389818229) true = box12117_7_gram44_right := by decide +kernel

private theorem box12117_7_gram45_run : box12117_7_gram44_left.bind (run row12117Orientation.signs 0 0x0) = box12117_7_gram44_left :=
  run_from_zero row12117Orientation.signs 0 box12117_7_gram44_left

private def box12117_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram44_left 0 0 5 9 (-55945995645505) false).map Grid.toRows)
private def box12117_7_gram45_left : Option (Grid 12) := box12117_7_gram45_leftRows.map Grid.ofRows
private theorem box12117_7_gram45_left_eq : splitChild? row12117Orientation.signs box12117_7_gram44_left 0 0 5 9 (-55945995645505) false = box12117_7_gram45_left := by decide +kernel

private def box12117_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram44_left 0 0 5 9 (-55945995645505) true).map Grid.toRows)
private def box12117_7_gram45_right : Option (Grid 12) := box12117_7_gram45_rightRows.map Grid.ofRows
private theorem box12117_7_gram45_right_eq : splitChild? row12117Orientation.signs box12117_7_gram44_left 0 0 5 9 (-55945995645505) true = box12117_7_gram45_right := by decide +kernel

private def box12117_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram45_left.bind (run row12117Orientation.signs 16 0x5198519791a4a197a9b591a4a96464b9a187a7b5b49554ba75b9a8b5b895b495))).map Grid.toRows)
private def box12117_7_gram46_run0 : Option (Grid 12) := box12117_7_gram46_run0Rows.map Grid.ofRows
private theorem box12117_7_gram46_run0_eq : (box12117_7_gram45_left.bind (run row12117Orientation.signs 16 0x5198519791a4a197a9b591a4a96464b9a187a7b5b49554ba75b9a8b5b895b495)) = box12117_7_gram46_run0 := by decide +kernel

private theorem box12117_7_gram46_run : box12117_7_gram45_left.bind (run row12117Orientation.signs 16 0x5198519791a4a197a9b591a4a96464b9a187a7b5b49554ba75b9a8b5b895b495) = box12117_7_gram46_run0 :=
  box12117_7_gram46_run0_eq

def box12117_7_gram46 : Tree 12 := .close 16 0x5198519791a4a197a9b591a4a96464b9a187a7b5b49554ba75b9a8b5b895b495
private theorem box12117_7_gram46_checked : box12117_7_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram46_run (by decide +kernel)

private def box12117_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895))).map Grid.toRows)
private def box12117_7_gram47_run0 : Option (Grid 12) := box12117_7_gram47_run0Rows.map Grid.ofRows
private theorem box12117_7_gram47_run0_eq : (box12117_7_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895)) = box12117_7_gram47_run0 := by decide +kernel

private theorem box12117_7_gram47_run : box12117_7_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895) = box12117_7_gram47_run0 :=
  box12117_7_gram47_run0_eq

def box12117_7_gram47 : Tree 12 := .close 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895
private theorem box12117_7_gram47_checked : box12117_7_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram47_run (by decide +kernel)

def box12117_7_gram45 : Tree 12 := .split 0 0x0 5 9 (-55945995645505) box12117_7_gram46 box12117_7_gram47
private theorem box12117_7_gram45_checked : box12117_7_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram45_run box12117_7_gram45_left_eq box12117_7_gram45_right_eq box12117_7_gram46_checked box12117_7_gram47_checked

private def box12117_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram44_right.bind (run row12117Orientation.signs 17 0x519881a751a7a197519791a451a4a194a187a976a7b587959175517375b9a9b5a8b5))).map Grid.toRows)
private def box12117_7_gram48_run0 : Option (Grid 12) := box12117_7_gram48_run0Rows.map Grid.ofRows
private theorem box12117_7_gram48_run0_eq : (box12117_7_gram44_right.bind (run row12117Orientation.signs 17 0x519881a751a7a197519791a451a4a194a187a976a7b587959175517375b9a9b5a8b5)) = box12117_7_gram48_run0 := by decide +kernel

private theorem box12117_7_gram48_run : box12117_7_gram44_right.bind (run row12117Orientation.signs 17 0x519881a751a7a197519791a451a4a194a187a976a7b587959175517375b9a9b5a8b5) = box12117_7_gram48_run0 :=
  box12117_7_gram48_run0_eq

def box12117_7_gram48 : Tree 12 := .close 17 0x519881a751a7a197519791a451a4a194a187a976a7b587959175517375b9a9b5a8b5
private theorem box12117_7_gram48_checked : box12117_7_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram48_run (by decide +kernel)

def box12117_7_gram44 : Tree 12 := .split 1 0x7596 5 11 (-90745389818229) box12117_7_gram45 box12117_7_gram48
private theorem box12117_7_gram44_checked : box12117_7_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram44_run box12117_7_gram44_left_eq box12117_7_gram44_right_eq box12117_7_gram45_checked box12117_7_gram48_checked

private def box12117_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596))).map Grid.toRows)
private def box12117_7_gram49_run0 : Option (Grid 12) := box12117_7_gram49_run0Rows.map Grid.ofRows
private theorem box12117_7_gram49_run0_eq : (box12117_7_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596)) = box12117_7_gram49_run0 := by decide +kernel

private theorem box12117_7_gram49_run : box12117_7_gram43_right.bind (run row12117Orientation.signs 9 0xa1949175518751838173879575b975987596) = box12117_7_gram49_run0 :=
  box12117_7_gram49_run0_eq

private def box12117_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram49_run0 0 0 5 11 (-90745389818229) false).map Grid.toRows)
private def box12117_7_gram49_left : Option (Grid 12) := box12117_7_gram49_leftRows.map Grid.ofRows
private theorem box12117_7_gram49_left_eq : splitChild? row12117Orientation.signs box12117_7_gram49_run0 0 0 5 11 (-90745389818229) false = box12117_7_gram49_left := by decide +kernel

private def box12117_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_7_gram49_run0 0 0 5 11 (-90745389818229) true).map Grid.toRows)
private def box12117_7_gram49_right : Option (Grid 12) := box12117_7_gram49_rightRows.map Grid.ofRows
private theorem box12117_7_gram49_right_eq : splitChild? row12117Orientation.signs box12117_7_gram49_run0 0 0 5 11 (-90745389818229) true = box12117_7_gram49_right := by decide +kernel

private def box12117_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram49_left.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5))).map Grid.toRows)
private def box12117_7_gram50_run0 : Option (Grid 12) := box12117_7_gram50_run0Rows.map Grid.ofRows
private theorem box12117_7_gram50_run0_eq : (box12117_7_gram49_left.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5)) = box12117_7_gram50_run0 := by decide +kernel

private theorem box12117_7_gram50_run : box12117_7_gram49_left.bind (run row12117Orientation.signs 7 0x97a1a791a971a941a187a8b5a7b5) = box12117_7_gram50_run0 :=
  box12117_7_gram50_run0_eq

def box12117_7_gram50 : Tree 12 := .close 7 0x97a1a791a971a941a187a8b5a7b5
private theorem box12117_7_gram50_checked : box12117_7_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box12117_7_gram50_run (by decide +kernel)

private def box12117_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram49_right.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5))).map Grid.toRows)
private def box12117_7_gram51_run0 : Option (Grid 12) := box12117_7_gram51_run0Rows.map Grid.ofRows
private theorem box12117_7_gram51_run0_eq : (box12117_7_gram49_right.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5)) = box12117_7_gram51_run0 := by decide +kernel

private theorem box12117_7_gram51_run : box12117_7_gram49_right.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5) = box12117_7_gram51_run0 :=
  box12117_7_gram51_run0_eq

def box12117_7_gram51 : Tree 12 := .close 6 0xa194a971a941a187a8b5a7b5
private theorem box12117_7_gram51_checked : box12117_7_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram51_run (by decide +kernel)

def box12117_7_gram49 : Tree 12 := .split 9 0xa1949175518751838173879575b975987596 5 11 (-90745389818229) box12117_7_gram50 box12117_7_gram51
private theorem box12117_7_gram49_checked : box12117_7_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram49_run box12117_7_gram49_left_eq box12117_7_gram49_right_eq box12117_7_gram50_checked box12117_7_gram51_checked

def box12117_7_gram43 : Tree 12 := .split 1 0x53b8 5 9 (-44346197587930) box12117_7_gram44 box12117_7_gram49
private theorem box12117_7_gram43_checked : box12117_7_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box12117_7_gram43_run box12117_7_gram43_left_eq box12117_7_gram43_right_eq box12117_7_gram44_checked box12117_7_gram49_checked

private def box12117_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram42_right.bind (run row12117Orientation.signs 32 0x74a1a7517451753175b954975197958787957195a164517353b2b592759261325120321075b9619721979587b3879276879572959175517375b97596928565b982b5))).map Grid.toRows)
private def box12117_7_gram52_run0 : Option (Grid 12) := box12117_7_gram52_run0Rows.map Grid.ofRows
private theorem box12117_7_gram52_run0_eq : (box12117_7_gram42_right.bind (run row12117Orientation.signs 32 0x74a1a7517451753175b954975197958787957195a164517353b2b592759261325120321075b9619721979587b3879276879572959175517375b97596928565b982b5)) = box12117_7_gram52_run0 := by decide +kernel

private def box12117_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_7_gram52_run0.bind (run row12117Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box12117_7_gram52_run32 : Option (Grid 12) := box12117_7_gram52_run32Rows.map Grid.ofRows
private theorem box12117_7_gram52_run32_eq : (box12117_7_gram52_run0.bind (run row12117Orientation.signs 1 0x74a1)) = box12117_7_gram52_run32 := by decide +kernel

private theorem box12117_7_gram52_run : box12117_7_gram42_right.bind (run row12117Orientation.signs 33 0x74a1a7517451753175b954975197958787957195a164517353b2b592759261325120321075b9619721979587b3879276879572959175517375b97596928565b982b5) = box12117_7_gram52_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x74a1a7517451753175b954975197958787957195a164517353b2b592759261325120321075b9619721979587b3879276879572959175517375b97596928565b982b5 box12117_7_gram52_run0_eq (box12117_7_gram52_run32_eq)

def box12117_7_gram52 : Tree 12 := .close 33 0x74a1a7517451753175b954975197958787957195a164517353b2b592759261325120321075b9619721979587b3879276879572959175517375b97596928565b982b5
private theorem box12117_7_gram52_checked : box12117_7_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_7_gram52_run (by decide +kernel)

def box12117_7_gram42 : Tree 12 := .split 1 0x7598 5 11 (-67545793703079) box12117_7_gram43 box12117_7_gram52
private theorem box12117_7_gram42_checked : box12117_7_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram42_run box12117_7_gram42_left_eq box12117_7_gram42_right_eq box12117_7_gram43_checked box12117_7_gram52_checked

def box12117_7_gram18 : Tree 12 := .split 0 0x0 5 9 (-67545793703079) box12117_7_gram19 box12117_7_gram42
private theorem box12117_7_gram18_checked : box12117_7_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram18_run box12117_7_gram18_left_eq box12117_7_gram18_right_eq box12117_7_gram19_checked box12117_7_gram42_checked

def box12117_7_gram8 : Tree 12 := .split 0 0x0 5 11 (-113944985933378) box12117_7_gram9 box12117_7_gram18
private theorem box12117_7_gram8_checked : box12117_7_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_7_gram8_run box12117_7_gram8_left_eq box12117_7_gram8_right_eq box12117_7_gram9_checked box12117_7_gram18_checked

def box12117_7_gram0 : Tree 12 := .split 16 0x2130321081732130321087b32130321063b7b38774a67496a96487b3b0835120 5 9 (-113944985933378) box12117_7_gram1 box12117_7_gram8
private theorem box12117_7_gram0_checked : box12117_7_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_7_start = true :=
  Tree.checkToFrom_split_eq box12117_7_gram0_run box12117_7_gram0_left_eq box12117_7_gram0_right_eq box12117_7_gram1_checked box12117_7_gram8_checked

def box12117_7 : CoherenceTree 12 := .box box12117_7_gram0

theorem box12117_7_checked : box12117_7.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12117_7_gram0)
    box12117_7_start_eq box12117_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
