module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12117_8_start : Option (Grid 12) := box12117_8_startRows.map Grid.ofRows
private theorem box12117_8_start_eq : (some (angleStart row12117Pattern row12117Cuts (206743370393976, 207112806300908))) = box12117_8_start := by decide +kernel

private def box12117_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_start.bind (run row12117Orientation.signs 17 0x2130321087b381732130321063b7a7b86197b38774a67496a96487b3b08321305120))).map Grid.toRows)
private def box12117_8_gram0_run0 : Option (Grid 12) := box12117_8_gram0_run0Rows.map Grid.ofRows
private theorem box12117_8_gram0_run0_eq : (box12117_8_start.bind (run row12117Orientation.signs 17 0x2130321087b381732130321063b7a7b86197b38774a67496a96487b3b08321305120)) = box12117_8_gram0_run0 := by decide +kernel

private theorem box12117_8_gram0_run : box12117_8_start.bind (run row12117Orientation.signs 17 0x2130321087b381732130321063b7a7b86197b38774a67496a96487b3b08321305120) = box12117_8_gram0_run0 :=
  box12117_8_gram0_run0_eq

private def box12117_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_run0 0 0 5 9 (-114671920349500) false).map Grid.toRows)
private def box12117_8_gram0_left : Option (Grid 12) := box12117_8_gram0_leftRows.map Grid.ofRows
private theorem box12117_8_gram0_left_eq : splitChild? row12117Orientation.signs box12117_8_gram0_run0 0 0 5 9 (-114671920349500) false = box12117_8_gram0_left := by decide +kernel

private def box12117_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_run0 0 0 5 9 (-114671920349500) true).map Grid.toRows)
private def box12117_8_gram0_right : Option (Grid 12) := box12117_8_gram0_rightRows.map Grid.ofRows
private theorem box12117_8_gram0_right_eq : splitChild? row12117Orientation.signs box12117_8_gram0_run0 0 0 5 9 (-114671920349500) true = box12117_8_gram0_right := by decide +kernel

private theorem box12117_8_gram1_run : box12117_8_gram0_left.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram0_left :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram0_left

private def box12117_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_left 0 0 5 11 (-81175443926951) false).map Grid.toRows)
private def box12117_8_gram1_left : Option (Grid 12) := box12117_8_gram1_leftRows.map Grid.ofRows
private theorem box12117_8_gram1_left_eq : splitChild? row12117Orientation.signs box12117_8_gram0_left 0 0 5 11 (-81175443926951) false = box12117_8_gram1_left := by decide +kernel

private def box12117_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_left 0 0 5 11 (-81175443926951) true).map Grid.toRows)
private def box12117_8_gram1_right : Option (Grid 12) := box12117_8_gram1_rightRows.map Grid.ofRows
private theorem box12117_8_gram1_right_eq : splitChild? row12117Orientation.signs box12117_8_gram0_left 0 0 5 11 (-81175443926951) true = box12117_8_gram1_right := by decide +kernel

private def box12117_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_8_gram2_run0 : Option (Grid 12) := box12117_8_gram2_run0Rows.map Grid.ofRows
private theorem box12117_8_gram2_run0_eq : (box12117_8_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_8_gram2_run0 := by decide +kernel

private theorem box12117_8_gram2_run : box12117_8_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_8_gram2_run0 :=
  box12117_8_gram2_run0_eq

def box12117_8_gram2 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_8_gram2_checked : box12117_8_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram2_run (by decide +kernel)

private theorem box12117_8_gram3_run : box12117_8_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram1_right

private def box12117_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram1_right 0 0 5 9 (-160892363325204) false).map Grid.toRows)
private def box12117_8_gram3_left : Option (Grid 12) := box12117_8_gram3_leftRows.map Grid.ofRows
private theorem box12117_8_gram3_left_eq : splitChild? row12117Orientation.signs box12117_8_gram1_right 0 0 5 9 (-160892363325204) false = box12117_8_gram3_left := by decide +kernel

private def box12117_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram1_right 0 0 5 9 (-160892363325204) true).map Grid.toRows)
private def box12117_8_gram3_right : Option (Grid 12) := box12117_8_gram3_rightRows.map Grid.ofRows
private theorem box12117_8_gram3_right_eq : splitChild? row12117Orientation.signs box12117_8_gram1_right 0 0 5 9 (-160892363325204) true = box12117_8_gram3_right := by decide +kernel

private def box12117_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_8_gram4_run0 : Option (Grid 12) := box12117_8_gram4_run0Rows.map Grid.ofRows
private theorem box12117_8_gram4_run0_eq : (box12117_8_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_8_gram4_run0 := by decide +kernel

private theorem box12117_8_gram4_run : box12117_8_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_8_gram4_run0 :=
  box12117_8_gram4_run0_eq

def box12117_8_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_8_gram4_checked : box12117_8_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram4_run (by decide +kernel)

private theorem box12117_8_gram5_run : box12117_8_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram3_right

private def box12117_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram3_right 0 0 5 11 (-51703239162522) false).map Grid.toRows)
private def box12117_8_gram5_left : Option (Grid 12) := box12117_8_gram5_leftRows.map Grid.ofRows
private theorem box12117_8_gram5_left_eq : splitChild? row12117Orientation.signs box12117_8_gram3_right 0 0 5 11 (-51703239162522) false = box12117_8_gram5_left := by decide +kernel

private def box12117_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram3_right 0 0 5 11 (-51703239162522) true).map Grid.toRows)
private def box12117_8_gram5_right : Option (Grid 12) := box12117_8_gram5_rightRows.map Grid.ofRows
private theorem box12117_8_gram5_right_eq : splitChild? row12117Orientation.signs box12117_8_gram3_right 0 0 5 11 (-51703239162522) true = box12117_8_gram5_right := by decide +kernel

private def box12117_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram5_left.bind (run row12117Orientation.signs 29 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a19791a4a7b9a1977594a96454baa7b975b974b964b9a796a9b5b495))).map Grid.toRows)
private def box12117_8_gram6_run0 : Option (Grid 12) := box12117_8_gram6_run0Rows.map Grid.ofRows
private theorem box12117_8_gram6_run0_eq : (box12117_8_gram5_left.bind (run row12117Orientation.signs 29 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a19791a4a7b9a1977594a96454baa7b975b974b964b9a796a9b5b495)) = box12117_8_gram6_run0 := by decide +kernel

private theorem box12117_8_gram6_run : box12117_8_gram5_left.bind (run row12117Orientation.signs 29 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a19791a4a7b9a1977594a96454baa7b975b974b964b9a796a9b5b495) = box12117_8_gram6_run0 :=
  box12117_8_gram6_run0_eq

def box12117_8_gram6 : Tree 12 := .close 29 0x621021b5b1a461a4517460315198b197a197b176b1a461a4619451949174a19791a4a7b9a1977594a96454baa7b975b974b964b9a796a9b5b495
private theorem box12117_8_gram6_checked : box12117_8_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram6_run (by decide +kernel)

private def box12117_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram5_right.bind (run row12117Orientation.signs 12 0x63106371603161a46194a19791a4a19791a4a197a7b9a9b5))).map Grid.toRows)
private def box12117_8_gram7_run0 : Option (Grid 12) := box12117_8_gram7_run0Rows.map Grid.ofRows
private theorem box12117_8_gram7_run0_eq : (box12117_8_gram5_right.bind (run row12117Orientation.signs 12 0x63106371603161a46194a19791a4a19791a4a197a7b9a9b5)) = box12117_8_gram7_run0 := by decide +kernel

private theorem box12117_8_gram7_run : box12117_8_gram5_right.bind (run row12117Orientation.signs 12 0x63106371603161a46194a19791a4a19791a4a197a7b9a9b5) = box12117_8_gram7_run0 :=
  box12117_8_gram7_run0_eq

def box12117_8_gram7 : Tree 12 := .close 12 0x63106371603161a46194a19791a4a19791a4a197a7b9a9b5
private theorem box12117_8_gram7_checked : box12117_8_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram7_run (by decide +kernel)

def box12117_8_gram5 : Tree 12 := .split 0 0x0 5 11 (-51703239162522) box12117_8_gram6 box12117_8_gram7
private theorem box12117_8_gram5_checked : box12117_8_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram5_run box12117_8_gram5_left_eq box12117_8_gram5_right_eq box12117_8_gram6_checked box12117_8_gram7_checked

def box12117_8_gram3 : Tree 12 := .split 0 0x0 5 9 (-160892363325204) box12117_8_gram4 box12117_8_gram5
private theorem box12117_8_gram3_checked : box12117_8_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram3_run box12117_8_gram3_left_eq box12117_8_gram3_right_eq box12117_8_gram4_checked box12117_8_gram5_checked

def box12117_8_gram1 : Tree 12 := .split 0 0x0 5 11 (-81175443926951) box12117_8_gram2 box12117_8_gram3
private theorem box12117_8_gram1_checked : box12117_8_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram1_run box12117_8_gram1_left_eq box12117_8_gram1_right_eq box12117_8_gram2_checked box12117_8_gram3_checked

private theorem box12117_8_gram8_run : box12117_8_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram0_right

private def box12117_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_right 0 0 5 11 (-114671920349500) false).map Grid.toRows)
private def box12117_8_gram8_left : Option (Grid 12) := box12117_8_gram8_leftRows.map Grid.ofRows
private theorem box12117_8_gram8_left_eq : splitChild? row12117Orientation.signs box12117_8_gram0_right 0 0 5 11 (-114671920349500) false = box12117_8_gram8_left := by decide +kernel

private def box12117_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram0_right 0 0 5 11 (-114671920349500) true).map Grid.toRows)
private def box12117_8_gram8_right : Option (Grid 12) := box12117_8_gram8_rightRows.map Grid.ofRows
private theorem box12117_8_gram8_right_eq : splitChild? row12117Orientation.signs box12117_8_gram0_right 0 0 5 11 (-114671920349500) true = box12117_8_gram8_right := by decide +kernel

private def box12117_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram8_left.bind (run row12117Orientation.signs 14 0x82b5b5a8a8b5b5a8a8b5b5a8a8b554ba95b853b8b5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_8_gram9_run0 : Option (Grid 12) := box12117_8_gram9_run0Rows.map Grid.ofRows
private theorem box12117_8_gram9_run0_eq : (box12117_8_gram8_left.bind (run row12117Orientation.signs 14 0x82b5b5a8a8b5b5a8a8b5b5a8a8b554ba95b853b8b5a8a8b5b8a5b495)) = box12117_8_gram9_run0 := by decide +kernel

private theorem box12117_8_gram9_run : box12117_8_gram8_left.bind (run row12117Orientation.signs 14 0x82b5b5a8a8b5b5a8a8b5b5a8a8b554ba95b853b8b5a8a8b5b8a5b495) = box12117_8_gram9_run0 :=
  box12117_8_gram9_run0_eq

private def box12117_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram9_run0 0 0 5 9 (-62745153574208) false).map Grid.toRows)
private def box12117_8_gram9_left : Option (Grid 12) := box12117_8_gram9_leftRows.map Grid.ofRows
private theorem box12117_8_gram9_left_eq : splitChild? row12117Orientation.signs box12117_8_gram9_run0 0 0 5 9 (-62745153574208) false = box12117_8_gram9_left := by decide +kernel

private def box12117_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram9_run0 0 0 5 9 (-62745153574208) true).map Grid.toRows)
private def box12117_8_gram9_right : Option (Grid 12) := box12117_8_gram9_rightRows.map Grid.ofRows
private theorem box12117_8_gram9_right_eq : splitChild? row12117Orientation.signs box12117_8_gram9_run0 0 0 5 9 (-62745153574208) true = box12117_8_gram9_right := by decide +kernel

private def box12117_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram9_left.bind (run row12117Orientation.signs 32 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8b5a863b743a6a8b5b4a5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b372b5967296728554ba75b965b964b992b5b4953285))).map Grid.toRows)
private def box12117_8_gram10_run0 : Option (Grid 12) := box12117_8_gram10_run0Rows.map Grid.ofRows
private theorem box12117_8_gram10_run0_eq : (box12117_8_gram9_left.bind (run row12117Orientation.signs 32 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8b5a863b743a6a8b5b4a5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b372b5967296728554ba75b965b964b992b5b4953285)) = box12117_8_gram10_run0 := by decide +kernel

private def box12117_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram10_run0.bind (run row12117Orientation.signs 24 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8))).map Grid.toRows)
private def box12117_8_gram10_run32 : Option (Grid 12) := box12117_8_gram10_run32Rows.map Grid.ofRows
private theorem box12117_8_gram10_run32_eq : (box12117_8_gram10_run0.bind (run row12117Orientation.signs 24 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8)) = box12117_8_gram10_run32 := by decide +kernel

private theorem box12117_8_gram10_run : box12117_8_gram9_left.bind (run row12117Orientation.signs 56 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8b5a863b743a6a8b5b4a5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b372b5967296728554ba75b965b964b992b5b4953285) = box12117_8_gram10_run32 :=
  run_from_eq row12117Orientation.signs 32 24 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8b5a863b743a6a8b5b4a5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b372b5967296728554ba75b965b964b992b5b4953285 box12117_8_gram10_run0_eq (box12117_8_gram10_run32_eq)

def box12117_8_gram10 : Tree 12 := .close 56 0x304140b990b843a6b085a36490645064b054605450624031431054bab5a843a6a8b5b4a560544031431054baa3b850b8b5a863b743a6a8b5b4a5b3724031a3b832b8b5a863b743a6a8b582b5b372a3b832b8b5a863b7a8b582b5b372b5967296728554ba75b965b964b992b5b4953285
private theorem box12117_8_gram10_checked : box12117_8_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram10_run (by decide +kernel)

private def box12117_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram9_right.bind (run row12117Orientation.signs 3 0x75b965b97596))).map Grid.toRows)
private def box12117_8_gram11_run0 : Option (Grid 12) := box12117_8_gram11_run0Rows.map Grid.ofRows
private theorem box12117_8_gram11_run0_eq : (box12117_8_gram9_right.bind (run row12117Orientation.signs 3 0x75b965b97596)) = box12117_8_gram11_run0 := by decide +kernel

private theorem box12117_8_gram11_run : box12117_8_gram9_right.bind (run row12117Orientation.signs 3 0x75b965b97596) = box12117_8_gram11_run0 :=
  box12117_8_gram11_run0_eq

private def box12117_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram11_run0 0 0 5 11 (-139446417957610) false).map Grid.toRows)
private def box12117_8_gram11_left : Option (Grid 12) := box12117_8_gram11_leftRows.map Grid.ofRows
private theorem box12117_8_gram11_left_eq : splitChild? row12117Orientation.signs box12117_8_gram11_run0 0 0 5 11 (-139446417957610) false = box12117_8_gram11_left := by decide +kernel

private def box12117_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram11_run0 0 0 5 11 (-139446417957610) true).map Grid.toRows)
private def box12117_8_gram11_right : Option (Grid 12) := box12117_8_gram11_rightRows.map Grid.ofRows
private theorem box12117_8_gram11_right_eq : splitChild? row12117Orientation.signs box12117_8_gram11_run0 0 0 5 11 (-139446417957610) true = box12117_8_gram11_right := by decide +kernel

private def box12117_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram11_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_8_gram12_run0 : Option (Grid 12) := box12117_8_gram12_run0Rows.map Grid.ofRows
private theorem box12117_8_gram12_run0_eq : (box12117_8_gram11_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_8_gram12_run0 := by decide +kernel

private theorem box12117_8_gram12_run : box12117_8_gram11_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_8_gram12_run0 :=
  box12117_8_gram12_run0_eq

def box12117_8_gram12 : Tree 12 := .close 1 0xb8a5
private theorem box12117_8_gram12_checked : box12117_8_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram12_run (by decide +kernel)

private def box12117_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram11_right.bind (run row12117Orientation.signs 12 0xb5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5))).map Grid.toRows)
private def box12117_8_gram13_run0 : Option (Grid 12) := box12117_8_gram13_run0Rows.map Grid.ofRows
private theorem box12117_8_gram13_run0_eq : (box12117_8_gram11_right.bind (run row12117Orientation.signs 12 0xb5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5)) = box12117_8_gram13_run0 := by decide +kernel

private theorem box12117_8_gram13_run : box12117_8_gram11_right.bind (run row12117Orientation.signs 12 0xb5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5) = box12117_8_gram13_run0 :=
  box12117_8_gram13_run0_eq

private def box12117_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram13_run0 0 0 5 9 (-42488093986150) false).map Grid.toRows)
private def box12117_8_gram13_left : Option (Grid 12) := box12117_8_gram13_leftRows.map Grid.ofRows
private theorem box12117_8_gram13_left_eq : splitChild? row12117Orientation.signs box12117_8_gram13_run0 0 0 5 9 (-42488093986150) false = box12117_8_gram13_left := by decide +kernel

private def box12117_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram13_run0 0 0 5 9 (-42488093986150) true).map Grid.toRows)
private def box12117_8_gram13_right : Option (Grid 12) := box12117_8_gram13_rightRows.map Grid.ofRows
private theorem box12117_8_gram13_right_eq : splitChild? row12117Orientation.signs box12117_8_gram13_run0 0 0 5 9 (-42488093986150) true = box12117_8_gram13_right := by decide +kernel

private def box12117_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram13_left.bind (run row12117Orientation.signs 32 0x4095908590645064605440314310406560545062605450b8b054506240314310b076708460545062605450624031431060544031431050b8403143717495649584ba54ba75b965b97596b4958495))).map Grid.toRows)
private def box12117_8_gram14_run0 : Option (Grid 12) := box12117_8_gram14_run0Rows.map Grid.ofRows
private theorem box12117_8_gram14_run0_eq : (box12117_8_gram13_left.bind (run row12117Orientation.signs 32 0x4095908590645064605440314310406560545062605450b8b054506240314310b076708460545062605450624031431060544031431050b8403143717495649584ba54ba75b965b97596b4958495)) = box12117_8_gram14_run0 := by decide +kernel

private def box12117_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram14_run0.bind (run row12117Orientation.signs 7 0x4095908590645064605440314310))).map Grid.toRows)
private def box12117_8_gram14_run32 : Option (Grid 12) := box12117_8_gram14_run32Rows.map Grid.ofRows
private theorem box12117_8_gram14_run32_eq : (box12117_8_gram14_run0.bind (run row12117Orientation.signs 7 0x4095908590645064605440314310)) = box12117_8_gram14_run32 := by decide +kernel

private theorem box12117_8_gram14_run : box12117_8_gram13_left.bind (run row12117Orientation.signs 39 0x4095908590645064605440314310406560545062605450b8b054506240314310b076708460545062605450624031431060544031431050b8403143717495649584ba54ba75b965b97596b4958495) = box12117_8_gram14_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x4095908590645064605440314310406560545062605450b8b054506240314310b076708460545062605450624031431060544031431050b8403143717495649584ba54ba75b965b97596b4958495 box12117_8_gram14_run0_eq (box12117_8_gram14_run32_eq)

def box12117_8_gram14 : Tree 12 := .close 39 0x4095908590645064605440314310406560545062605450b8b054506240314310b076708460545062605450624031431060544031431050b8403143717495649584ba54ba75b965b97596b4958495
private theorem box12117_8_gram14_checked : box12117_8_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram14_run (by decide +kernel)

private def box12117_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram13_right.bind (run row12117Orientation.signs 23 0x917591a451a4a1947541a19751977495917591a451835173a7b975b9a9b8b5a8a1878796a9b5a8b5a7b58695a985))).map Grid.toRows)
private def box12117_8_gram15_run0 : Option (Grid 12) := box12117_8_gram15_run0Rows.map Grid.ofRows
private theorem box12117_8_gram15_run0_eq : (box12117_8_gram13_right.bind (run row12117Orientation.signs 23 0x917591a451a4a1947541a19751977495917591a451835173a7b975b9a9b8b5a8a1878796a9b5a8b5a7b58695a985)) = box12117_8_gram15_run0 := by decide +kernel

private theorem box12117_8_gram15_run : box12117_8_gram13_right.bind (run row12117Orientation.signs 23 0x917591a451a4a1947541a19751977495917591a451835173a7b975b9a9b8b5a8a1878796a9b5a8b5a7b58695a985) = box12117_8_gram15_run0 :=
  box12117_8_gram15_run0_eq

def box12117_8_gram15 : Tree 12 := .close 23 0x917591a451a4a1947541a19751977495917591a451835173a7b975b9a9b8b5a8a1878796a9b5a8b5a7b58695a985
private theorem box12117_8_gram15_checked : box12117_8_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram15_run (by decide +kernel)

def box12117_8_gram13 : Tree 12 := .split 12 0xb5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5 5 9 (-42488093986150) box12117_8_gram14 box12117_8_gram15
private theorem box12117_8_gram13_checked : box12117_8_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram13_run box12117_8_gram13_left_eq box12117_8_gram13_right_eq box12117_8_gram14_checked box12117_8_gram15_checked

def box12117_8_gram11 : Tree 12 := .split 3 0x75b965b97596 5 11 (-139446417957610) box12117_8_gram12 box12117_8_gram13
private theorem box12117_8_gram11_checked : box12117_8_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram11_run box12117_8_gram11_left_eq box12117_8_gram11_right_eq box12117_8_gram12_checked box12117_8_gram13_checked

def box12117_8_gram9 : Tree 12 := .split 14 0x82b5b5a8a8b5b5a8a8b5b5a8a8b554ba95b853b8b5a8a8b5b8a5b495 5 9 (-62745153574208) box12117_8_gram10 box12117_8_gram11
private theorem box12117_8_gram9_checked : box12117_8_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram9_run box12117_8_gram9_left_eq box12117_8_gram9_right_eq box12117_8_gram10_checked box12117_8_gram11_checked

private theorem box12117_8_gram16_run : box12117_8_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram8_right

private def box12117_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram8_right 0 0 5 9 (-68451477373796) false).map Grid.toRows)
private def box12117_8_gram16_left : Option (Grid 12) := box12117_8_gram16_leftRows.map Grid.ofRows
private theorem box12117_8_gram16_left_eq : splitChild? row12117Orientation.signs box12117_8_gram8_right 0 0 5 9 (-68451477373796) false = box12117_8_gram16_left := by decide +kernel

private def box12117_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram8_right 0 0 5 9 (-68451477373796) true).map Grid.toRows)
private def box12117_8_gram16_right : Option (Grid 12) := box12117_8_gram16_rightRows.map Grid.ofRows
private theorem box12117_8_gram16_right_eq : splitChild? row12117Orientation.signs box12117_8_gram8_right 0 0 5 9 (-68451477373796) true = box12117_8_gram16_right := by decide +kernel

private theorem box12117_8_gram17_run : box12117_8_gram16_left.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram16_left :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram16_left

private def box12117_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram16_left 0 0 5 11 (-68451477373796) false).map Grid.toRows)
private def box12117_8_gram17_left : Option (Grid 12) := box12117_8_gram17_leftRows.map Grid.ofRows
private theorem box12117_8_gram17_left_eq : splitChild? row12117Orientation.signs box12117_8_gram16_left 0 0 5 11 (-68451477373796) false = box12117_8_gram17_left := by decide +kernel

private def box12117_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram16_left 0 0 5 11 (-68451477373796) true).map Grid.toRows)
private def box12117_8_gram17_right : Option (Grid 12) := box12117_8_gram17_rightRows.map Grid.ofRows
private theorem box12117_8_gram17_right_eq : splitChild? row12117Orientation.signs box12117_8_gram16_left 0 0 5 11 (-68451477373796) true = box12117_8_gram17_right := by decide +kernel

private def box12117_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram17_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_8_gram18_run0 : Option (Grid 12) := box12117_8_gram18_run0Rows.map Grid.ofRows
private theorem box12117_8_gram18_run0_eq : (box12117_8_gram17_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_8_gram18_run0 := by decide +kernel

private theorem box12117_8_gram18_run : box12117_8_gram17_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_8_gram18_run0 :=
  box12117_8_gram18_run0_eq

private def box12117_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram18_run0 0 0 5 9 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram18_left : Option (Grid 12) := box12117_8_gram18_leftRows.map Grid.ofRows
private theorem box12117_8_gram18_left_eq : splitChild? row12117Orientation.signs box12117_8_gram18_run0 0 0 5 9 (-91561698861648) false = box12117_8_gram18_left := by decide +kernel

private def box12117_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram18_run0 0 0 5 9 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram18_right : Option (Grid 12) := box12117_8_gram18_rightRows.map Grid.ofRows
private theorem box12117_8_gram18_right_eq : splitChild? row12117Orientation.signs box12117_8_gram18_run0 0 0 5 9 (-91561698861648) true = box12117_8_gram18_right := by decide +kernel

private def box12117_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram18_left.bind (run row12117Orientation.signs 2 0x74b9b495))).map Grid.toRows)
private def box12117_8_gram19_run0 : Option (Grid 12) := box12117_8_gram19_run0Rows.map Grid.ofRows
private theorem box12117_8_gram19_run0_eq : (box12117_8_gram18_left.bind (run row12117Orientation.signs 2 0x74b9b495)) = box12117_8_gram19_run0 := by decide +kernel

private theorem box12117_8_gram19_run : box12117_8_gram18_left.bind (run row12117Orientation.signs 2 0x74b9b495) = box12117_8_gram19_run0 :=
  box12117_8_gram19_run0_eq

private def box12117_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram19_run0 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram19_left : Option (Grid 12) := box12117_8_gram19_leftRows.map Grid.ofRows
private theorem box12117_8_gram19_left_eq : splitChild? row12117Orientation.signs box12117_8_gram19_run0 0 0 5 11 (-91561698861648) false = box12117_8_gram19_left := by decide +kernel

private def box12117_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram19_run0 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram19_right : Option (Grid 12) := box12117_8_gram19_rightRows.map Grid.ofRows
private theorem box12117_8_gram19_right_eq : splitChild? row12117Orientation.signs box12117_8_gram19_run0 0 0 5 11 (-91561698861648) true = box12117_8_gram19_right := by decide +kernel

private def box12117_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram19_left.bind (run row12117Orientation.signs 9 0x3120219772967285917475b974b992b5b495))).map Grid.toRows)
private def box12117_8_gram20_run0 : Option (Grid 12) := box12117_8_gram20_run0Rows.map Grid.ofRows
private theorem box12117_8_gram20_run0_eq : (box12117_8_gram19_left.bind (run row12117Orientation.signs 9 0x3120219772967285917475b974b992b5b495)) = box12117_8_gram20_run0 := by decide +kernel

private theorem box12117_8_gram20_run : box12117_8_gram19_left.bind (run row12117Orientation.signs 9 0x3120219772967285917475b974b992b5b495) = box12117_8_gram20_run0 :=
  box12117_8_gram20_run0_eq

def box12117_8_gram20 : Tree 12 := .close 9 0x3120219772967285917475b974b992b5b495
private theorem box12117_8_gram20_checked : box12117_8_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram20_run (by decide +kernel)

private theorem box12117_8_gram21_run : box12117_8_gram19_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram19_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram19_right

private def box12117_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram19_right 0 0 5 9 (-103116809605574) false).map Grid.toRows)
private def box12117_8_gram21_left : Option (Grid 12) := box12117_8_gram21_leftRows.map Grid.ofRows
private theorem box12117_8_gram21_left_eq : splitChild? row12117Orientation.signs box12117_8_gram19_right 0 0 5 9 (-103116809605574) false = box12117_8_gram21_left := by decide +kernel

private def box12117_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram19_right 0 0 5 9 (-103116809605574) true).map Grid.toRows)
private def box12117_8_gram21_right : Option (Grid 12) := box12117_8_gram21_rightRows.map Grid.ofRows
private theorem box12117_8_gram21_right_eq : splitChild? row12117Orientation.signs box12117_8_gram19_right 0 0 5 9 (-103116809605574) true = box12117_8_gram21_right := by decide +kernel

private def box12117_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram21_left.bind (run row12117Orientation.signs 25 0x10626132603163212130321021b7b1a461a461949174a19791a4a7b9a197729672b5a964a7b975b964b9a796a9b592b5b495))).map Grid.toRows)
private def box12117_8_gram22_run0 : Option (Grid 12) := box12117_8_gram22_run0Rows.map Grid.ofRows
private theorem box12117_8_gram22_run0_eq : (box12117_8_gram21_left.bind (run row12117Orientation.signs 25 0x10626132603163212130321021b7b1a461a461949174a19791a4a7b9a197729672b5a964a7b975b964b9a796a9b592b5b495)) = box12117_8_gram22_run0 := by decide +kernel

private theorem box12117_8_gram22_run : box12117_8_gram21_left.bind (run row12117Orientation.signs 25 0x10626132603163212130321021b7b1a461a461949174a19791a4a7b9a197729672b5a964a7b975b964b9a796a9b592b5b495) = box12117_8_gram22_run0 :=
  box12117_8_gram22_run0_eq

def box12117_8_gram22 : Tree 12 := .close 25 0x10626132603163212130321021b7b1a461a461949174a19791a4a7b9a197729672b5a964a7b975b964b9a796a9b592b5b495
private theorem box12117_8_gram22_checked : box12117_8_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram22_run (by decide +kernel)

private def box12117_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram21_right.bind (run row12117Orientation.signs 14 0x61525198519761a461949174a19791a4a197a7b575b965b97596a9b5))).map Grid.toRows)
private def box12117_8_gram23_run0 : Option (Grid 12) := box12117_8_gram23_run0Rows.map Grid.ofRows
private theorem box12117_8_gram23_run0_eq : (box12117_8_gram21_right.bind (run row12117Orientation.signs 14 0x61525198519761a461949174a19791a4a197a7b575b965b97596a9b5)) = box12117_8_gram23_run0 := by decide +kernel

private theorem box12117_8_gram23_run : box12117_8_gram21_right.bind (run row12117Orientation.signs 14 0x61525198519761a461949174a19791a4a197a7b575b965b97596a9b5) = box12117_8_gram23_run0 :=
  box12117_8_gram23_run0_eq

def box12117_8_gram23 : Tree 12 := .close 14 0x61525198519761a461949174a19791a4a197a7b575b965b97596a9b5
private theorem box12117_8_gram23_checked : box12117_8_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram23_run (by decide +kernel)

def box12117_8_gram21 : Tree 12 := .split 0 0x0 5 9 (-103116809605574) box12117_8_gram22 box12117_8_gram23
private theorem box12117_8_gram21_checked : box12117_8_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram21_run box12117_8_gram21_left_eq box12117_8_gram21_right_eq box12117_8_gram22_checked box12117_8_gram23_checked

def box12117_8_gram19 : Tree 12 := .split 2 0x74b9b495 5 11 (-91561698861648) box12117_8_gram20 box12117_8_gram21
private theorem box12117_8_gram19_checked : box12117_8_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram19_run box12117_8_gram19_left_eq box12117_8_gram19_right_eq box12117_8_gram20_checked box12117_8_gram21_checked

private def box12117_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram18_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_8_gram24_run0 : Option (Grid 12) := box12117_8_gram24_run0Rows.map Grid.ofRows
private theorem box12117_8_gram24_run0_eq : (box12117_8_gram18_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_8_gram24_run0 := by decide +kernel

private theorem box12117_8_gram24_run : box12117_8_gram18_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_8_gram24_run0 :=
  box12117_8_gram24_run0_eq

private def box12117_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram24_run0 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram24_left : Option (Grid 12) := box12117_8_gram24_leftRows.map Grid.ofRows
private theorem box12117_8_gram24_left_eq : splitChild? row12117Orientation.signs box12117_8_gram24_run0 0 0 5 11 (-91561698861648) false = box12117_8_gram24_left := by decide +kernel

private def box12117_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram24_run0 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram24_right : Option (Grid 12) := box12117_8_gram24_rightRows.map Grid.ofRows
private theorem box12117_8_gram24_right_eq : splitChild? row12117Orientation.signs box12117_8_gram24_run0 0 0 5 11 (-91561698861648) true = box12117_8_gram24_right := by decide +kernel

private def box12117_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram24_left.bind (run row12117Orientation.signs 1 0x92b5))).map Grid.toRows)
private def box12117_8_gram25_run0 : Option (Grid 12) := box12117_8_gram25_run0Rows.map Grid.ofRows
private theorem box12117_8_gram25_run0_eq : (box12117_8_gram24_left.bind (run row12117Orientation.signs 1 0x92b5)) = box12117_8_gram25_run0 := by decide +kernel

private theorem box12117_8_gram25_run : box12117_8_gram24_left.bind (run row12117Orientation.signs 1 0x92b5) = box12117_8_gram25_run0 :=
  box12117_8_gram25_run0_eq

private def box12117_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram25_run0 0 0 5 9 (-80006588117722) false).map Grid.toRows)
private def box12117_8_gram25_left : Option (Grid 12) := box12117_8_gram25_leftRows.map Grid.ofRows
private theorem box12117_8_gram25_left_eq : splitChild? row12117Orientation.signs box12117_8_gram25_run0 0 0 5 9 (-80006588117722) false = box12117_8_gram25_left := by decide +kernel

private def box12117_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram25_run0 0 0 5 9 (-80006588117722) true).map Grid.toRows)
private def box12117_8_gram25_right : Option (Grid 12) := box12117_8_gram25_rightRows.map Grid.ofRows
private theorem box12117_8_gram25_right_eq : splitChild? row12117Orientation.signs box12117_8_gram25_run0 0 0 5 9 (-80006588117722) true = box12117_8_gram25_right := by decide +kernel

private def box12117_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram25_left.bind (run row12117Orientation.signs 9 0x70838173725454ba75b974b97596b4958295))).map Grid.toRows)
private def box12117_8_gram26_run0 : Option (Grid 12) := box12117_8_gram26_run0Rows.map Grid.ofRows
private theorem box12117_8_gram26_run0_eq : (box12117_8_gram25_left.bind (run row12117Orientation.signs 9 0x70838173725454ba75b974b97596b4958295)) = box12117_8_gram26_run0 := by decide +kernel

private theorem box12117_8_gram26_run : box12117_8_gram25_left.bind (run row12117Orientation.signs 9 0x70838173725454ba75b974b97596b4958295) = box12117_8_gram26_run0 :=
  box12117_8_gram26_run0_eq

private def box12117_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram26_run0 0 0 5 11 (-103116809605574) false).map Grid.toRows)
private def box12117_8_gram26_left : Option (Grid 12) := box12117_8_gram26_leftRows.map Grid.ofRows
private theorem box12117_8_gram26_left_eq : splitChild? row12117Orientation.signs box12117_8_gram26_run0 0 0 5 11 (-103116809605574) false = box12117_8_gram26_left := by decide +kernel

private def box12117_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram26_run0 0 0 5 11 (-103116809605574) true).map Grid.toRows)
private def box12117_8_gram26_right : Option (Grid 12) := box12117_8_gram26_rightRows.map Grid.ofRows
private theorem box12117_8_gram26_right_eq : splitChild? row12117Orientation.signs box12117_8_gram26_run0 0 0 5 11 (-103116809605574) true = box12117_8_gram26_right := by decide +kernel

private def box12117_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram26_left.bind (run row12117Orientation.signs 32 0x615451b2b17251426132427121306120321063b751b721b75197b38742a6a2b542b58795b1a491a451a46072213054ba75b965b9a2b832b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_8_gram27_run0 : Option (Grid 12) := box12117_8_gram27_run0Rows.map Grid.ofRows
private theorem box12117_8_gram27_run0_eq : (box12117_8_gram26_left.bind (run row12117Orientation.signs 32 0x615451b2b17251426132427121306120321063b751b721b75197b38742a6a2b542b58795b1a491a451a46072213054ba75b965b9a2b832b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495)) = box12117_8_gram27_run0 := by decide +kernel

private def box12117_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram27_run0.bind (run row12117Orientation.signs 6 0x615451b2b172514261324271))).map Grid.toRows)
private def box12117_8_gram27_run32 : Option (Grid 12) := box12117_8_gram27_run32Rows.map Grid.ofRows
private theorem box12117_8_gram27_run32_eq : (box12117_8_gram27_run0.bind (run row12117Orientation.signs 6 0x615451b2b172514261324271)) = box12117_8_gram27_run32 := by decide +kernel

private theorem box12117_8_gram27_run : box12117_8_gram26_left.bind (run row12117Orientation.signs 38 0x615451b2b17251426132427121306120321063b751b721b75197b38742a6a2b542b58795b1a491a451a46072213054ba75b965b9a2b832b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495) = box12117_8_gram27_run32 :=
  run_from_eq row12117Orientation.signs 32 6 0x615451b2b17251426132427121306120321063b751b721b75197b38742a6a2b542b58795b1a491a451a46072213054ba75b965b9a2b832b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495 box12117_8_gram27_run0_eq (box12117_8_gram27_run32_eq)

def box12117_8_gram27 : Tree 12 := .close 38 0x615451b2b17251426132427121306120321063b751b721b75197b38742a6a2b542b58795b1a491a451a46072213054ba75b965b9a2b832b8a197a7967296a9b5a8b5a7b592b582b5b8a5b495
private theorem box12117_8_gram27_checked : box12117_8_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram27_run (by decide +kernel)

private def box12117_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram26_right.bind (run row12117Orientation.signs 18 0x312021a5517451b8a1975197a7b5a2b5b1a491a451a475b9a2b8a197a9b5a8b5a7b5b895))).map Grid.toRows)
private def box12117_8_gram28_run0 : Option (Grid 12) := box12117_8_gram28_run0Rows.map Grid.ofRows
private theorem box12117_8_gram28_run0_eq : (box12117_8_gram26_right.bind (run row12117Orientation.signs 18 0x312021a5517451b8a1975197a7b5a2b5b1a491a451a475b9a2b8a197a9b5a8b5a7b5b895)) = box12117_8_gram28_run0 := by decide +kernel

private theorem box12117_8_gram28_run : box12117_8_gram26_right.bind (run row12117Orientation.signs 18 0x312021a5517451b8a1975197a7b5a2b5b1a491a451a475b9a2b8a197a9b5a8b5a7b5b895) = box12117_8_gram28_run0 :=
  box12117_8_gram28_run0_eq

def box12117_8_gram28 : Tree 12 := .close 18 0x312021a5517451b8a1975197a7b5a2b5b1a491a451a475b9a2b8a197a9b5a8b5a7b5b895
private theorem box12117_8_gram28_checked : box12117_8_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram28_run (by decide +kernel)

def box12117_8_gram26 : Tree 12 := .split 9 0x70838173725454ba75b974b97596b4958295 5 11 (-103116809605574) box12117_8_gram27 box12117_8_gram28
private theorem box12117_8_gram26_checked : box12117_8_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram26_run box12117_8_gram26_left_eq box12117_8_gram26_right_eq box12117_8_gram27_checked box12117_8_gram28_checked

private def box12117_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram25_right.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_8_gram29_run0 : Option (Grid 12) := box12117_8_gram29_run0Rows.map Grid.ofRows
private theorem box12117_8_gram29_run0_eq : (box12117_8_gram25_right.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_8_gram29_run0 := by decide +kernel

private theorem box12117_8_gram29_run : box12117_8_gram25_right.bind (run row12117Orientation.signs 1 0x75b9) = box12117_8_gram29_run0 :=
  box12117_8_gram29_run0_eq

private def box12117_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram29_run0 0 0 5 11 (-103116809605574) false).map Grid.toRows)
private def box12117_8_gram29_left : Option (Grid 12) := box12117_8_gram29_leftRows.map Grid.ofRows
private theorem box12117_8_gram29_left_eq : splitChild? row12117Orientation.signs box12117_8_gram29_run0 0 0 5 11 (-103116809605574) false = box12117_8_gram29_left := by decide +kernel

private def box12117_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram29_run0 0 0 5 11 (-103116809605574) true).map Grid.toRows)
private def box12117_8_gram29_right : Option (Grid 12) := box12117_8_gram29_rightRows.map Grid.ofRows
private theorem box12117_8_gram29_right_eq : splitChild? row12117Orientation.signs box12117_8_gram29_run0 0 0 5 11 (-103116809605574) true = box12117_8_gram29_right := by decide +kernel

private def box12117_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram29_left.bind (run row12117Orientation.signs 30 0xa1646452615261325132427142512130321054ba74b964b953b821b7a1975197b495b1a491a451a454ba65b9a19742b67296a9b5a7b592b572b5b495))).map Grid.toRows)
private def box12117_8_gram30_run0 : Option (Grid 12) := box12117_8_gram30_run0Rows.map Grid.ofRows
private theorem box12117_8_gram30_run0_eq : (box12117_8_gram29_left.bind (run row12117Orientation.signs 30 0xa1646452615261325132427142512130321054ba74b964b953b821b7a1975197b495b1a491a451a454ba65b9a19742b67296a9b5a7b592b572b5b495)) = box12117_8_gram30_run0 := by decide +kernel

private theorem box12117_8_gram30_run : box12117_8_gram29_left.bind (run row12117Orientation.signs 30 0xa1646452615261325132427142512130321054ba74b964b953b821b7a1975197b495b1a491a451a454ba65b9a19742b67296a9b5a7b592b572b5b495) = box12117_8_gram30_run0 :=
  box12117_8_gram30_run0_eq

def box12117_8_gram30 : Tree 12 := .close 30 0xa1646452615261325132427142512130321054ba74b964b953b821b7a1975197b495b1a491a451a454ba65b9a19742b67296a9b5a7b592b572b5b495
private theorem box12117_8_gram30_checked : box12117_8_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram30_run (by decide +kernel)

private def box12117_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram29_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_8_gram31_run0 : Option (Grid 12) := box12117_8_gram31_run0Rows.map Grid.ofRows
private theorem box12117_8_gram31_run0_eq : (box12117_8_gram29_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a9b5a7b5)) = box12117_8_gram31_run0 := by decide +kernel

private theorem box12117_8_gram31_run : box12117_8_gram29_right.bind (run row12117Orientation.signs 9 0x312021977296926591a465b9a197a9b5a7b5) = box12117_8_gram31_run0 :=
  box12117_8_gram31_run0_eq

def box12117_8_gram31 : Tree 12 := .close 9 0x312021977296926591a465b9a197a9b5a7b5
private theorem box12117_8_gram31_checked : box12117_8_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram31_run (by decide +kernel)

def box12117_8_gram29 : Tree 12 := .split 1 0x75b9 5 11 (-103116809605574) box12117_8_gram30 box12117_8_gram31
private theorem box12117_8_gram29_checked : box12117_8_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram29_run box12117_8_gram29_left_eq box12117_8_gram29_right_eq box12117_8_gram30_checked box12117_8_gram31_checked

def box12117_8_gram25 : Tree 12 := .split 1 0x92b5 5 9 (-80006588117722) box12117_8_gram26 box12117_8_gram29
private theorem box12117_8_gram25_checked : box12117_8_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram25_run box12117_8_gram25_left_eq box12117_8_gram25_right_eq box12117_8_gram26_checked box12117_8_gram29_checked

private theorem box12117_8_gram32_run : box12117_8_gram24_right.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram24_right :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram24_right

private def box12117_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram24_right 0 0 5 9 (-80006588117722) false).map Grid.toRows)
private def box12117_8_gram32_left : Option (Grid 12) := box12117_8_gram32_leftRows.map Grid.ofRows
private theorem box12117_8_gram32_left_eq : splitChild? row12117Orientation.signs box12117_8_gram24_right 0 0 5 9 (-80006588117722) false = box12117_8_gram32_left := by decide +kernel

private def box12117_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram24_right 0 0 5 9 (-80006588117722) true).map Grid.toRows)
private def box12117_8_gram32_right : Option (Grid 12) := box12117_8_gram32_rightRows.map Grid.ofRows
private theorem box12117_8_gram32_right_eq : splitChild? row12117Orientation.signs box12117_8_gram24_right 0 0 5 9 (-80006588117722) true = box12117_8_gram32_right := by decide +kernel

private def box12117_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram32_left.bind (run row12117Orientation.signs 21 0x316561a45174615253b851b8a1975197b1a491a451a48173a197a7b554ba75b965b974b9a9b5b895b495))).map Grid.toRows)
private def box12117_8_gram33_run0 : Option (Grid 12) := box12117_8_gram33_run0Rows.map Grid.ofRows
private theorem box12117_8_gram33_run0_eq : (box12117_8_gram32_left.bind (run row12117Orientation.signs 21 0x316561a45174615253b851b8a1975197b1a491a451a48173a197a7b554ba75b965b974b9a9b5b895b495)) = box12117_8_gram33_run0 := by decide +kernel

private theorem box12117_8_gram33_run : box12117_8_gram32_left.bind (run row12117Orientation.signs 21 0x316561a45174615253b851b8a1975197b1a491a451a48173a197a7b554ba75b965b974b9a9b5b895b495) = box12117_8_gram33_run0 :=
  box12117_8_gram33_run0_eq

def box12117_8_gram33 : Tree 12 := .close 21 0x316561a45174615253b851b8a1975197b1a491a451a48173a197a7b554ba75b965b974b9a9b5b895b495
private theorem box12117_8_gram33_checked : box12117_8_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram33_run (by decide +kernel)

private def box12117_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram32_right.bind (run row12117Orientation.signs 19 0x51b881a7b1975197b1a491a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5b895))).map Grid.toRows)
private def box12117_8_gram34_run0 : Option (Grid 12) := box12117_8_gram34_run0Rows.map Grid.ofRows
private theorem box12117_8_gram34_run0_eq : (box12117_8_gram32_right.bind (run row12117Orientation.signs 19 0x51b881a7b1975197b1a491a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5b895)) = box12117_8_gram34_run0 := by decide +kernel

private theorem box12117_8_gram34_run : box12117_8_gram32_right.bind (run row12117Orientation.signs 19 0x51b881a7b1975197b1a491a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5b895) = box12117_8_gram34_run0 :=
  box12117_8_gram34_run0_eq

def box12117_8_gram34 : Tree 12 := .close 19 0x51b881a7b1975197b1a491a4a194a197a187a976a7b587959175517375b953b8a9b5a8b5b895
private theorem box12117_8_gram34_checked : box12117_8_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram34_run (by decide +kernel)

def box12117_8_gram32 : Tree 12 := .split 0 0x0 5 9 (-80006588117722) box12117_8_gram33 box12117_8_gram34
private theorem box12117_8_gram32_checked : box12117_8_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram32_run box12117_8_gram32_left_eq box12117_8_gram32_right_eq box12117_8_gram33_checked box12117_8_gram34_checked

def box12117_8_gram24 : Tree 12 := .split 1 0x7596 5 11 (-91561698861648) box12117_8_gram25 box12117_8_gram32
private theorem box12117_8_gram24_checked : box12117_8_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram24_run box12117_8_gram24_left_eq box12117_8_gram24_right_eq box12117_8_gram25_checked box12117_8_gram32_checked

def box12117_8_gram18 : Tree 12 := .split 1 0xb495 5 9 (-91561698861648) box12117_8_gram19 box12117_8_gram24
private theorem box12117_8_gram18_checked : box12117_8_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram18_run box12117_8_gram18_left_eq box12117_8_gram18_right_eq box12117_8_gram19_checked box12117_8_gram24_checked

private def box12117_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram17_right.bind (run row12117Orientation.signs 2 0x65b982b5))).map Grid.toRows)
private def box12117_8_gram35_run0 : Option (Grid 12) := box12117_8_gram35_run0Rows.map Grid.ofRows
private theorem box12117_8_gram35_run0_eq : (box12117_8_gram17_right.bind (run row12117Orientation.signs 2 0x65b982b5)) = box12117_8_gram35_run0 := by decide +kernel

private theorem box12117_8_gram35_run : box12117_8_gram17_right.bind (run row12117Orientation.signs 2 0x65b982b5) = box12117_8_gram35_run0 :=
  box12117_8_gram35_run0_eq

private def box12117_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram35_run0 0 0 5 9 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram35_left : Option (Grid 12) := box12117_8_gram35_leftRows.map Grid.ofRows
private theorem box12117_8_gram35_left_eq : splitChild? row12117Orientation.signs box12117_8_gram35_run0 0 0 5 9 (-91561698861648) false = box12117_8_gram35_left := by decide +kernel

private def box12117_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram35_run0 0 0 5 9 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram35_right : Option (Grid 12) := box12117_8_gram35_rightRows.map Grid.ofRows
private theorem box12117_8_gram35_right_eq : splitChild? row12117Orientation.signs box12117_8_gram35_run0 0 0 5 9 (-91561698861648) true = box12117_8_gram35_right := by decide +kernel

private def box12117_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram35_left.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_8_gram36_run0 : Option (Grid 12) := box12117_8_gram36_run0Rows.map Grid.ofRows
private theorem box12117_8_gram36_run0_eq : (box12117_8_gram35_left.bind (run row12117Orientation.signs 1 0x7596)) = box12117_8_gram36_run0 := by decide +kernel

private theorem box12117_8_gram36_run : box12117_8_gram35_left.bind (run row12117Orientation.signs 1 0x7596) = box12117_8_gram36_run0 :=
  box12117_8_gram36_run0_eq

private def box12117_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram36_run0 0 0 5 11 (-45341255885944) false).map Grid.toRows)
private def box12117_8_gram36_left : Option (Grid 12) := box12117_8_gram36_leftRows.map Grid.ofRows
private theorem box12117_8_gram36_left_eq : splitChild? row12117Orientation.signs box12117_8_gram36_run0 0 0 5 11 (-45341255885944) false = box12117_8_gram36_left := by decide +kernel

private def box12117_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram36_run0 0 0 5 11 (-45341255885944) true).map Grid.toRows)
private def box12117_8_gram36_right : Option (Grid 12) := box12117_8_gram36_rightRows.map Grid.ofRows
private theorem box12117_8_gram36_right_eq : splitChild? row12117Orientation.signs box12117_8_gram36_run0 0 0 5 11 (-45341255885944) true = box12117_8_gram36_right := by decide +kernel

private def box12117_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram36_left.bind (run row12117Orientation.signs 15 0x61a4619461525198a197519791a4a19791a451a4a197a7b575b965b9a9b5))).map Grid.toRows)
private def box12117_8_gram37_run0 : Option (Grid 12) := box12117_8_gram37_run0Rows.map Grid.ofRows
private theorem box12117_8_gram37_run0_eq : (box12117_8_gram36_left.bind (run row12117Orientation.signs 15 0x61a4619461525198a197519791a4a19791a451a4a197a7b575b965b9a9b5)) = box12117_8_gram37_run0 := by decide +kernel

private theorem box12117_8_gram37_run : box12117_8_gram36_left.bind (run row12117Orientation.signs 15 0x61a4619461525198a197519791a4a19791a451a4a197a7b575b965b9a9b5) = box12117_8_gram37_run0 :=
  box12117_8_gram37_run0_eq

def box12117_8_gram37 : Tree 12 := .close 15 0x61a4619461525198a197519791a4a19791a451a4a197a7b575b965b9a9b5
private theorem box12117_8_gram37_checked : box12117_8_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram37_run (by decide +kernel)

private def box12117_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram36_right.bind (run row12117Orientation.signs 20 0x91b7b19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5))).map Grid.toRows)
private def box12117_8_gram38_run0 : Option (Grid 12) := box12117_8_gram38_run0Rows.map Grid.ofRows
private theorem box12117_8_gram38_run0_eq : (box12117_8_gram36_right.bind (run row12117Orientation.signs 20 0x91b7b19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5)) = box12117_8_gram38_run0 := by decide +kernel

private theorem box12117_8_gram38_run : box12117_8_gram36_right.bind (run row12117Orientation.signs 20 0x91b7b19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5) = box12117_8_gram38_run0 :=
  box12117_8_gram38_run0_eq

def box12117_8_gram38 : Tree 12 := .close 20 0x91b7b19771b5b175b1a491a451a4a194b197a197917551a45173a7b975b9b4a953b8a197a796a9b5
private theorem box12117_8_gram38_checked : box12117_8_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram38_run (by decide +kernel)

def box12117_8_gram36 : Tree 12 := .split 1 0x7596 5 11 (-45341255885944) box12117_8_gram37 box12117_8_gram38
private theorem box12117_8_gram36_checked : box12117_8_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram36_run box12117_8_gram36_left_eq box12117_8_gram36_right_eq box12117_8_gram37_checked box12117_8_gram38_checked

private def box12117_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram35_right.bind (run row12117Orientation.signs 32 0xb1a4a164613221303210619721979276829572959175517353b2213051203210219792767295213032102197927672952130321021303210b19721979276729592767295a194927672959175517375b975969285))).map Grid.toRows)
private def box12117_8_gram39_run0 : Option (Grid 12) := box12117_8_gram39_run0Rows.map Grid.ofRows
private theorem box12117_8_gram39_run0_eq : (box12117_8_gram35_right.bind (run row12117Orientation.signs 32 0xb1a4a164613221303210619721979276829572959175517353b2213051203210219792767295213032102197927672952130321021303210b19721979276729592767295a194927672959175517375b975969285)) = box12117_8_gram39_run0 := by decide +kernel

private def box12117_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram39_run0.bind (run row12117Orientation.signs 10 0xb1a4a16461322130321061972197927682957295))).map Grid.toRows)
private def box12117_8_gram39_run32 : Option (Grid 12) := box12117_8_gram39_run32Rows.map Grid.ofRows
private theorem box12117_8_gram39_run32_eq : (box12117_8_gram39_run0.bind (run row12117Orientation.signs 10 0xb1a4a16461322130321061972197927682957295)) = box12117_8_gram39_run32 := by decide +kernel

private theorem box12117_8_gram39_run : box12117_8_gram35_right.bind (run row12117Orientation.signs 42 0xb1a4a164613221303210619721979276829572959175517353b2213051203210219792767295213032102197927672952130321021303210b19721979276729592767295a194927672959175517375b975969285) = box12117_8_gram39_run32 :=
  run_from_eq row12117Orientation.signs 32 10 0xb1a4a164613221303210619721979276829572959175517353b2213051203210219792767295213032102197927672952130321021303210b19721979276729592767295a194927672959175517375b975969285 box12117_8_gram39_run0_eq (box12117_8_gram39_run32_eq)

private def box12117_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram39_run32 0 0 5 11 (-45341255885944) false).map Grid.toRows)
private def box12117_8_gram39_left : Option (Grid 12) := box12117_8_gram39_leftRows.map Grid.ofRows
private theorem box12117_8_gram39_left_eq : splitChild? row12117Orientation.signs box12117_8_gram39_run32 0 0 5 11 (-45341255885944) false = box12117_8_gram39_left := by decide +kernel

private def box12117_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram39_run32 0 0 5 11 (-45341255885944) true).map Grid.toRows)
private def box12117_8_gram39_right : Option (Grid 12) := box12117_8_gram39_rightRows.map Grid.ofRows
private theorem box12117_8_gram39_right_eq : splitChild? row12117Orientation.signs box12117_8_gram39_run32 0 0 5 11 (-45341255885944) true = box12117_8_gram39_right := by decide +kernel

private def box12117_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram39_left.bind (run row12117Orientation.signs 11 0x917591a451b2b15275a1a9715197a7b59175b13275b9))).map Grid.toRows)
private def box12117_8_gram40_run0 : Option (Grid 12) := box12117_8_gram40_run0Rows.map Grid.ofRows
private theorem box12117_8_gram40_run0_eq : (box12117_8_gram39_left.bind (run row12117Orientation.signs 11 0x917591a451b2b15275a1a9715197a7b59175b13275b9)) = box12117_8_gram40_run0 := by decide +kernel

private theorem box12117_8_gram40_run : box12117_8_gram39_left.bind (run row12117Orientation.signs 11 0x917591a451b2b15275a1a9715197a7b59175b13275b9) = box12117_8_gram40_run0 :=
  box12117_8_gram40_run0_eq

def box12117_8_gram40 : Tree 12 := .close 11 0x917591a451b2b15275a1a9715197a7b59175b13275b9
private theorem box12117_8_gram40_checked : box12117_8_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram40_run (by decide +kernel)

private def box12117_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram39_right.bind (run row12117Orientation.signs 19 0xb251b5212130321051972197729692b5b1957195b1759175518353b281b251b2b13221303210))).map Grid.toRows)
private def box12117_8_gram41_run0 : Option (Grid 12) := box12117_8_gram41_run0Rows.map Grid.ofRows
private theorem box12117_8_gram41_run0_eq : (box12117_8_gram39_right.bind (run row12117Orientation.signs 19 0xb251b5212130321051972197729692b5b1957195b1759175518353b281b251b2b13221303210)) = box12117_8_gram41_run0 := by decide +kernel

private theorem box12117_8_gram41_run : box12117_8_gram39_right.bind (run row12117Orientation.signs 19 0xb251b5212130321051972197729692b5b1957195b1759175518353b281b251b2b13221303210) = box12117_8_gram41_run0 :=
  box12117_8_gram41_run0_eq

def box12117_8_gram41 : Tree 12 := .close 19 0xb251b5212130321051972197729692b5b1957195b1759175518353b281b251b2b13221303210
private theorem box12117_8_gram41_checked : box12117_8_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram41_run (by decide +kernel)

def box12117_8_gram39 : Tree 12 := .split 42 0xb1a4a164613221303210619721979276829572959175517353b2213051203210219792767295213032102197927672952130321021303210b19721979276729592767295a194927672959175517375b975969285 5 11 (-45341255885944) box12117_8_gram40 box12117_8_gram41
private theorem box12117_8_gram39_checked : box12117_8_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram39_run box12117_8_gram39_left_eq box12117_8_gram39_right_eq box12117_8_gram40_checked box12117_8_gram41_checked

def box12117_8_gram35 : Tree 12 := .split 2 0x65b982b5 5 9 (-91561698861648) box12117_8_gram36 box12117_8_gram39
private theorem box12117_8_gram35_checked : box12117_8_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram35_run box12117_8_gram35_left_eq box12117_8_gram35_right_eq box12117_8_gram36_checked box12117_8_gram39_checked

def box12117_8_gram17 : Tree 12 := .split 0 0x0 5 11 (-68451477373796) box12117_8_gram18 box12117_8_gram35
private theorem box12117_8_gram17_checked : box12117_8_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram17_run box12117_8_gram17_left_eq box12117_8_gram17_right_eq box12117_8_gram18_checked box12117_8_gram35_checked

private def box12117_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram16_right.bind (run row12117Orientation.signs 1 0x7598))).map Grid.toRows)
private def box12117_8_gram42_run0 : Option (Grid 12) := box12117_8_gram42_run0Rows.map Grid.ofRows
private theorem box12117_8_gram42_run0_eq : (box12117_8_gram16_right.bind (run row12117Orientation.signs 1 0x7598)) = box12117_8_gram42_run0 := by decide +kernel

private theorem box12117_8_gram42_run : box12117_8_gram16_right.bind (run row12117Orientation.signs 1 0x7598) = box12117_8_gram42_run0 :=
  box12117_8_gram42_run0_eq

private def box12117_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram42_run0 0 0 5 11 (-68451477373796) false).map Grid.toRows)
private def box12117_8_gram42_left : Option (Grid 12) := box12117_8_gram42_leftRows.map Grid.ofRows
private theorem box12117_8_gram42_left_eq : splitChild? row12117Orientation.signs box12117_8_gram42_run0 0 0 5 11 (-68451477373796) false = box12117_8_gram42_left := by decide +kernel

private def box12117_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram42_run0 0 0 5 11 (-68451477373796) true).map Grid.toRows)
private def box12117_8_gram42_right : Option (Grid 12) := box12117_8_gram42_rightRows.map Grid.ofRows
private theorem box12117_8_gram42_right_eq : splitChild? row12117Orientation.signs box12117_8_gram42_run0 0 0 5 11 (-68451477373796) true = box12117_8_gram42_right := by decide +kernel

private def box12117_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram42_left.bind (run row12117Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12117_8_gram43_run0 : Option (Grid 12) := box12117_8_gram43_run0Rows.map Grid.ofRows
private theorem box12117_8_gram43_run0_eq : (box12117_8_gram42_left.bind (run row12117Orientation.signs 1 0x53b8)) = box12117_8_gram43_run0 := by decide +kernel

private theorem box12117_8_gram43_run : box12117_8_gram42_left.bind (run row12117Orientation.signs 1 0x53b8) = box12117_8_gram43_run0 :=
  box12117_8_gram43_run0_eq

private def box12117_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram43_run0 0 0 5 9 (-45341255885944) false).map Grid.toRows)
private def box12117_8_gram43_left : Option (Grid 12) := box12117_8_gram43_leftRows.map Grid.ofRows
private theorem box12117_8_gram43_left_eq : splitChild? row12117Orientation.signs box12117_8_gram43_run0 0 0 5 9 (-45341255885944) false = box12117_8_gram43_left := by decide +kernel

private def box12117_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram43_run0 0 0 5 9 (-45341255885944) true).map Grid.toRows)
private def box12117_8_gram43_right : Option (Grid 12) := box12117_8_gram43_rightRows.map Grid.ofRows
private theorem box12117_8_gram43_right_eq : splitChild? row12117Orientation.signs box12117_8_gram43_run0 0 0 5 9 (-45341255885944) true = box12117_8_gram43_right := by decide +kernel

private def box12117_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram43_left.bind (run row12117Orientation.signs 3 0x54ba7596b495))).map Grid.toRows)
private def box12117_8_gram44_run0 : Option (Grid 12) := box12117_8_gram44_run0Rows.map Grid.ofRows
private theorem box12117_8_gram44_run0_eq : (box12117_8_gram43_left.bind (run row12117Orientation.signs 3 0x54ba7596b495)) = box12117_8_gram44_run0 := by decide +kernel

private theorem box12117_8_gram44_run : box12117_8_gram43_left.bind (run row12117Orientation.signs 3 0x54ba7596b495) = box12117_8_gram44_run0 :=
  box12117_8_gram44_run0_eq

private def box12117_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram44_run0 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram44_left : Option (Grid 12) := box12117_8_gram44_leftRows.map Grid.ofRows
private theorem box12117_8_gram44_left_eq : splitChild? row12117Orientation.signs box12117_8_gram44_run0 0 0 5 11 (-91561698861648) false = box12117_8_gram44_left := by decide +kernel

private def box12117_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram44_run0 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram44_right : Option (Grid 12) := box12117_8_gram44_rightRows.map Grid.ofRows
private theorem box12117_8_gram44_right_eq : splitChild? row12117Orientation.signs box12117_8_gram44_run0 0 0 5 11 (-91561698861648) true = box12117_8_gram44_right := by decide +kernel

private theorem box12117_8_gram45_run : box12117_8_gram44_left.bind (run row12117Orientation.signs 0 0x0) = box12117_8_gram44_left :=
  run_from_zero row12117Orientation.signs 0 box12117_8_gram44_left

private def box12117_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram44_left 0 0 5 9 (-56896366629870) false).map Grid.toRows)
private def box12117_8_gram45_left : Option (Grid 12) := box12117_8_gram45_leftRows.map Grid.ofRows
private theorem box12117_8_gram45_left_eq : splitChild? row12117Orientation.signs box12117_8_gram44_left 0 0 5 9 (-56896366629870) false = box12117_8_gram45_left := by decide +kernel

private def box12117_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram44_left 0 0 5 9 (-56896366629870) true).map Grid.toRows)
private def box12117_8_gram45_right : Option (Grid 12) := box12117_8_gram45_rightRows.map Grid.ofRows
private theorem box12117_8_gram45_right_eq : splitChild? row12117Orientation.signs box12117_8_gram44_left 0 0 5 9 (-56896366629870) true = box12117_8_gram45_right := by decide +kernel

private def box12117_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram45_left.bind (run row12117Orientation.signs 24 0x5041503140315198519791a48173a197a9b591a4a964437164b9a187a7b58795b495749554ba75b953b8a8b5b895b495))).map Grid.toRows)
private def box12117_8_gram46_run0 : Option (Grid 12) := box12117_8_gram46_run0Rows.map Grid.ofRows
private theorem box12117_8_gram46_run0_eq : (box12117_8_gram45_left.bind (run row12117Orientation.signs 24 0x5041503140315198519791a48173a197a9b591a4a964437164b9a187a7b58795b495749554ba75b953b8a8b5b895b495)) = box12117_8_gram46_run0 := by decide +kernel

private theorem box12117_8_gram46_run : box12117_8_gram45_left.bind (run row12117Orientation.signs 24 0x5041503140315198519791a48173a197a9b591a4a964437164b9a187a7b58795b495749554ba75b953b8a8b5b895b495) = box12117_8_gram46_run0 :=
  box12117_8_gram46_run0_eq

def box12117_8_gram46 : Tree 12 := .close 24 0x5041503140315198519791a48173a197a9b591a4a964437164b9a187a7b58795b495749554ba75b953b8a8b5b895b495
private theorem box12117_8_gram46_checked : box12117_8_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram46_run (by decide +kernel)

private def box12117_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895))).map Grid.toRows)
private def box12117_8_gram47_run0 : Option (Grid 12) := box12117_8_gram47_run0Rows.map Grid.ofRows
private theorem box12117_8_gram47_run0_eq : (box12117_8_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895)) = box12117_8_gram47_run0 := by decide +kernel

private theorem box12117_8_gram47_run : box12117_8_gram45_right.bind (run row12117Orientation.signs 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895) = box12117_8_gram47_run0 :=
  box12117_8_gram47_run0_eq

def box12117_8_gram47 : Tree 12 := .close 13 0xa194a197a187a9b5a7b58795a9859175517375b953b8a8b5b895
private theorem box12117_8_gram47_checked : box12117_8_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram47_run (by decide +kernel)

def box12117_8_gram45 : Tree 12 := .split 0 0x0 5 9 (-56896366629870) box12117_8_gram46 box12117_8_gram47
private theorem box12117_8_gram45_checked : box12117_8_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram45_run box12117_8_gram45_left_eq box12117_8_gram45_right_eq box12117_8_gram46_checked box12117_8_gram47_checked

private def box12117_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram44_right.bind (run row12117Orientation.signs 17 0x754151b881a751a75197b1a491a451a4a194a187a976a7b587959175517375b9a8b5))).map Grid.toRows)
private def box12117_8_gram48_run0 : Option (Grid 12) := box12117_8_gram48_run0Rows.map Grid.ofRows
private theorem box12117_8_gram48_run0_eq : (box12117_8_gram44_right.bind (run row12117Orientation.signs 17 0x754151b881a751a75197b1a491a451a4a194a187a976a7b587959175517375b9a8b5)) = box12117_8_gram48_run0 := by decide +kernel

private theorem box12117_8_gram48_run : box12117_8_gram44_right.bind (run row12117Orientation.signs 17 0x754151b881a751a75197b1a491a451a4a194a187a976a7b587959175517375b9a8b5) = box12117_8_gram48_run0 :=
  box12117_8_gram48_run0_eq

def box12117_8_gram48 : Tree 12 := .close 17 0x754151b881a751a75197b1a491a451a4a194a187a976a7b587959175517375b9a8b5
private theorem box12117_8_gram48_checked : box12117_8_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram48_run (by decide +kernel)

def box12117_8_gram44 : Tree 12 := .split 3 0x54ba7596b495 5 11 (-91561698861648) box12117_8_gram45 box12117_8_gram48
private theorem box12117_8_gram44_checked : box12117_8_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram44_run box12117_8_gram44_left_eq box12117_8_gram44_right_eq box12117_8_gram45_checked box12117_8_gram48_checked

private def box12117_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram43_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596))).map Grid.toRows)
private def box12117_8_gram49_run0 : Option (Grid 12) := box12117_8_gram49_run0Rows.map Grid.ofRows
private theorem box12117_8_gram49_run0_eq : (box12117_8_gram43_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596)) = box12117_8_gram49_run0 := by decide +kernel

private theorem box12117_8_gram49_run : box12117_8_gram43_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596) = box12117_8_gram49_run0 :=
  box12117_8_gram49_run0_eq

private def box12117_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram49_run0 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box12117_8_gram49_left : Option (Grid 12) := box12117_8_gram49_leftRows.map Grid.ofRows
private theorem box12117_8_gram49_left_eq : splitChild? row12117Orientation.signs box12117_8_gram49_run0 0 0 5 11 (-91561698861648) false = box12117_8_gram49_left := by decide +kernel

private def box12117_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_8_gram49_run0 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box12117_8_gram49_right : Option (Grid 12) := box12117_8_gram49_rightRows.map Grid.ofRows
private theorem box12117_8_gram49_right_eq : splitChild? row12117Orientation.signs box12117_8_gram49_run0 0 0 5 11 (-91561698861648) true = box12117_8_gram49_right := by decide +kernel

private def box12117_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram49_left.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5))).map Grid.toRows)
private def box12117_8_gram50_run0 : Option (Grid 12) := box12117_8_gram50_run0Rows.map Grid.ofRows
private theorem box12117_8_gram50_run0_eq : (box12117_8_gram49_left.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5)) = box12117_8_gram50_run0 := by decide +kernel

private theorem box12117_8_gram50_run : box12117_8_gram49_left.bind (run row12117Orientation.signs 6 0xa194a971a941a187a8b5a7b5) = box12117_8_gram50_run0 :=
  box12117_8_gram50_run0_eq

def box12117_8_gram50 : Tree 12 := .close 6 0xa194a971a941a187a8b5a7b5
private theorem box12117_8_gram50_checked : box12117_8_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box12117_8_gram50_run (by decide +kernel)

private def box12117_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram49_right.bind (run row12117Orientation.signs 9 0x51975187879591a475b981a7a187a8b5a7b5))).map Grid.toRows)
private def box12117_8_gram51_run0 : Option (Grid 12) := box12117_8_gram51_run0Rows.map Grid.ofRows
private theorem box12117_8_gram51_run0_eq : (box12117_8_gram49_right.bind (run row12117Orientation.signs 9 0x51975187879591a475b981a7a187a8b5a7b5)) = box12117_8_gram51_run0 := by decide +kernel

private theorem box12117_8_gram51_run : box12117_8_gram49_right.bind (run row12117Orientation.signs 9 0x51975187879591a475b981a7a187a8b5a7b5) = box12117_8_gram51_run0 :=
  box12117_8_gram51_run0_eq

def box12117_8_gram51 : Tree 12 := .close 9 0x51975187879591a475b981a7a187a8b5a7b5
private theorem box12117_8_gram51_checked : box12117_8_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram51_run (by decide +kernel)

def box12117_8_gram49 : Tree 12 := .split 8 0xa194917551878173879575b975987596 5 11 (-91561698861648) box12117_8_gram50 box12117_8_gram51
private theorem box12117_8_gram49_checked : box12117_8_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram49_run box12117_8_gram49_left_eq box12117_8_gram49_right_eq box12117_8_gram50_checked box12117_8_gram51_checked

def box12117_8_gram43 : Tree 12 := .split 1 0x53b8 5 9 (-45341255885944) box12117_8_gram44 box12117_8_gram49
private theorem box12117_8_gram43_checked : box12117_8_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box12117_8_gram43_run box12117_8_gram43_left_eq box12117_8_gram43_right_eq box12117_8_gram44_checked box12117_8_gram49_checked

private def box12117_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_8_gram42_right.bind (run row12117Orientation.signs 28 0x719551b27592b1327231213051203210219792b57295b1a4a16461322130321061972197927672959175b173517375b97596928565b982b5))).map Grid.toRows)
private def box12117_8_gram52_run0 : Option (Grid 12) := box12117_8_gram52_run0Rows.map Grid.ofRows
private theorem box12117_8_gram52_run0_eq : (box12117_8_gram42_right.bind (run row12117Orientation.signs 28 0x719551b27592b1327231213051203210219792b57295b1a4a16461322130321061972197927672959175b173517375b97596928565b982b5)) = box12117_8_gram52_run0 := by decide +kernel

private theorem box12117_8_gram52_run : box12117_8_gram42_right.bind (run row12117Orientation.signs 28 0x719551b27592b1327231213051203210219792b57295b1a4a16461322130321061972197927672959175b173517375b97596928565b982b5) = box12117_8_gram52_run0 :=
  box12117_8_gram52_run0_eq

def box12117_8_gram52 : Tree 12 := .close 28 0x719551b27592b1327231213051203210219792b57295b1a4a16461322130321061972197927672959175b173517375b97596928565b982b5
private theorem box12117_8_gram52_checked : box12117_8_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_8_gram52_run (by decide +kernel)

def box12117_8_gram42 : Tree 12 := .split 1 0x7598 5 11 (-68451477373796) box12117_8_gram43 box12117_8_gram52
private theorem box12117_8_gram42_checked : box12117_8_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram42_run box12117_8_gram42_left_eq box12117_8_gram42_right_eq box12117_8_gram43_checked box12117_8_gram52_checked

def box12117_8_gram16 : Tree 12 := .split 0 0x0 5 9 (-68451477373796) box12117_8_gram17 box12117_8_gram42
private theorem box12117_8_gram16_checked : box12117_8_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram16_run box12117_8_gram16_left_eq box12117_8_gram16_right_eq box12117_8_gram17_checked box12117_8_gram42_checked

def box12117_8_gram8 : Tree 12 := .split 0 0x0 5 11 (-114671920349500) box12117_8_gram9 box12117_8_gram16
private theorem box12117_8_gram8_checked : box12117_8_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_8_gram8_run box12117_8_gram8_left_eq box12117_8_gram8_right_eq box12117_8_gram9_checked box12117_8_gram16_checked

def box12117_8_gram0 : Tree 12 := .split 17 0x2130321087b381732130321063b7a7b86197b38774a67496a96487b3b08321305120 5 9 (-114671920349500) box12117_8_gram1 box12117_8_gram8
private theorem box12117_8_gram0_checked : box12117_8_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_8_start = true :=
  Tree.checkToFrom_split_eq box12117_8_gram0_run box12117_8_gram0_left_eq box12117_8_gram0_right_eq box12117_8_gram1_checked box12117_8_gram8_checked

def box12117_8 : CoherenceTree 12 := .box box12117_8_gram0

theorem box12117_8_checked : box12117_8.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12117_8_gram0)
    box12117_8_start_eq box12117_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
