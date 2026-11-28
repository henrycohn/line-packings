module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box8141_6_start : Option (Grid 12) := box8141_6_startRows.map Grid.ofRows
private theorem box8141_6_start_eq : (some (angleStart row8141Pattern row8141Cuts (206004498580110, 206373934487043))) = box8141_6_start := by decide +kernel

private def box8141_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_start.bind (run row8141Orientation.signs 13 0xb398839792a5a28585ba87b9a9b8b49872949674a17451424021))).map Grid.toRows)
private def box8141_6_gram0_run0 : Option (Grid 12) := box8141_6_gram0_run0Rows.map Grid.ofRows
private theorem box8141_6_gram0_run0_eq : (box8141_6_start.bind (run row8141Orientation.signs 13 0xb398839792a5a28585ba87b9a9b8b49872949674a17451424021)) = box8141_6_gram0_run0 := by decide +kernel

private theorem box8141_6_gram0_run : box8141_6_start.bind (run row8141Orientation.signs 13 0xb398839792a5a28585ba87b9a9b8b49872949674a17451424021) = box8141_6_gram0_run0 :=
  box8141_6_gram0_run0_eq

private def box8141_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram0_run0 0 0 1 9 (117530689587940) false).map Grid.toRows)
private def box8141_6_gram0_left : Option (Grid 12) := box8141_6_gram0_leftRows.map Grid.ofRows
private theorem box8141_6_gram0_left_eq : splitChild? row8141Orientation.signs box8141_6_gram0_run0 0 0 1 9 (117530689587940) false = box8141_6_gram0_left := by decide +kernel

private def box8141_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram0_run0 0 0 1 9 (117530689587940) true).map Grid.toRows)
private def box8141_6_gram0_right : Option (Grid 12) := box8141_6_gram0_rightRows.map Grid.ofRows
private theorem box8141_6_gram0_right_eq : splitChild? row8141Orientation.signs box8141_6_gram0_run0 0 0 1 9 (117530689587940) true = box8141_6_gram0_right := by decide +kernel

private def box8141_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram0_left.bind (run row8141Orientation.signs 15 0x76b996b776b996b776b996b776b996b776b996b776b996b776b996b776b9))).map Grid.toRows)
private def box8141_6_gram1_run0 : Option (Grid 12) := box8141_6_gram1_run0Rows.map Grid.ofRows
private theorem box8141_6_gram1_run0_eq : (box8141_6_gram0_left.bind (run row8141Orientation.signs 15 0x76b996b776b996b776b996b776b996b776b996b776b996b776b996b776b9)) = box8141_6_gram1_run0 := by decide +kernel

private theorem box8141_6_gram1_run : box8141_6_gram0_left.bind (run row8141Orientation.signs 15 0x76b996b776b996b776b996b776b996b776b996b776b996b776b996b776b9) = box8141_6_gram1_run0 :=
  box8141_6_gram1_run0_eq

private def box8141_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram1_run0 0 0 1 7 (79199230906519) false).map Grid.toRows)
private def box8141_6_gram1_left : Option (Grid 12) := box8141_6_gram1_leftRows.map Grid.ofRows
private theorem box8141_6_gram1_left_eq : splitChild? row8141Orientation.signs box8141_6_gram1_run0 0 0 1 7 (79199230906519) false = box8141_6_gram1_left := by decide +kernel

private def box8141_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram1_run0 0 0 1 7 (79199230906519) true).map Grid.toRows)
private def box8141_6_gram1_right : Option (Grid 12) := box8141_6_gram1_rightRows.map Grid.ofRows
private theorem box8141_6_gram1_right_eq : splitChild? row8141Orientation.signs box8141_6_gram1_run0 0 0 1 7 (79199230906519) true = box8141_6_gram1_right := by decide +kernel

private def box8141_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7))).map Grid.toRows)
private def box8141_6_gram2_run0 : Option (Grid 12) := box8141_6_gram2_run0Rows.map Grid.ofRows
private theorem box8141_6_gram2_run0_eq : (box8141_6_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7)) = box8141_6_gram2_run0 := by decide +kernel

private theorem box8141_6_gram2_run : box8141_6_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7) = box8141_6_gram2_run0 :=
  box8141_6_gram2_run0_eq

private def box8141_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram2_run0 0 0 1 9 (73109067138389) false).map Grid.toRows)
private def box8141_6_gram2_left : Option (Grid 12) := box8141_6_gram2_leftRows.map Grid.ofRows
private theorem box8141_6_gram2_left_eq : splitChild? row8141Orientation.signs box8141_6_gram2_run0 0 0 1 9 (73109067138389) false = box8141_6_gram2_left := by decide +kernel

private def box8141_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram2_run0 0 0 1 9 (73109067138389) true).map Grid.toRows)
private def box8141_6_gram2_right : Option (Grid 12) := box8141_6_gram2_rightRows.map Grid.ofRows
private theorem box8141_6_gram2_right_eq : splitChild? row8141Orientation.signs box8141_6_gram2_run0 0 0 1 9 (73109067138389) true = box8141_6_gram2_right := by decide +kernel

private def box8141_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram2_left.bind (run row8141Orientation.signs 3 0x96b776919671))).map Grid.toRows)
private def box8141_6_gram3_run0 : Option (Grid 12) := box8141_6_gram3_run0Rows.map Grid.ofRows
private theorem box8141_6_gram3_run0_eq : (box8141_6_gram2_left.bind (run row8141Orientation.signs 3 0x96b776919671)) = box8141_6_gram3_run0 := by decide +kernel

private theorem box8141_6_gram3_run : box8141_6_gram2_left.bind (run row8141Orientation.signs 3 0x96b776919671) = box8141_6_gram3_run0 :=
  box8141_6_gram3_run0_eq

def box8141_6_gram3 : Tree 12 := .close 3 0x96b776919671
private theorem box8141_6_gram3_checked : box8141_6_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram3_run (by decide +kernel)

private def box8141_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram2_right.bind (run row8141Orientation.signs 11 0x96b776b996b776b996b776b996b776b9b198b1949641))).map Grid.toRows)
private def box8141_6_gram4_run0 : Option (Grid 12) := box8141_6_gram4_run0Rows.map Grid.ofRows
private theorem box8141_6_gram4_run0_eq : (box8141_6_gram2_right.bind (run row8141Orientation.signs 11 0x96b776b996b776b996b776b996b776b9b198b1949641)) = box8141_6_gram4_run0 := by decide +kernel

private theorem box8141_6_gram4_run : box8141_6_gram2_right.bind (run row8141Orientation.signs 11 0x96b776b996b776b996b776b996b776b9b198b1949641) = box8141_6_gram4_run0 :=
  box8141_6_gram4_run0_eq

private def box8141_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram4_run0 0 0 1 7 (49631669496248) false).map Grid.toRows)
private def box8141_6_gram4_left : Option (Grid 12) := box8141_6_gram4_leftRows.map Grid.ofRows
private theorem box8141_6_gram4_left_eq : splitChild? row8141Orientation.signs box8141_6_gram4_run0 0 0 1 7 (49631669496248) false = box8141_6_gram4_left := by decide +kernel

private def box8141_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram4_run0 0 0 1 7 (49631669496248) true).map Grid.toRows)
private def box8141_6_gram4_right : Option (Grid 12) := box8141_6_gram4_rightRows.map Grid.ofRows
private theorem box8141_6_gram4_right_eq : splitChild? row8141Orientation.signs box8141_6_gram4_run0 0 0 1 7 (49631669496248) true = box8141_6_gram4_right := by decide +kernel

private def box8141_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram4_left.bind (run row8141Orientation.signs 9 0x9176619461747691967176b996b776919671))).map Grid.toRows)
private def box8141_6_gram5_run0 : Option (Grid 12) := box8141_6_gram5_run0Rows.map Grid.ofRows
private theorem box8141_6_gram5_run0_eq : (box8141_6_gram4_left.bind (run row8141Orientation.signs 9 0x9176619461747691967176b996b776919671)) = box8141_6_gram5_run0 := by decide +kernel

private theorem box8141_6_gram5_run : box8141_6_gram4_left.bind (run row8141Orientation.signs 9 0x9176619461747691967176b996b776919671) = box8141_6_gram5_run0 :=
  box8141_6_gram5_run0_eq

def box8141_6_gram5 : Tree 12 := .close 9 0x9176619461747691967176b996b776919671
private theorem box8141_6_gram5_checked : box8141_6_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram5_run (by decide +kernel)

private def box8141_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram4_right.bind (run row8141Orientation.signs 32 0x219551b2b2619231217091b7b19772b621b6b2a5a285b173b1628241b3212170b19872b681b5b2a5a28551903240213082b6b27676b1509190419031724051b8b1739073437140717031))).map Grid.toRows)
private def box8141_6_gram6_run0 : Option (Grid 12) := box8141_6_gram6_run0Rows.map Grid.ofRows
private theorem box8141_6_gram6_run0_eq : (box8141_6_gram4_right.bind (run row8141Orientation.signs 32 0x219551b2b2619231217091b7b19772b621b6b2a5a285b173b1628241b3212170b19872b681b5b2a5a28551903240213082b6b27676b1509190419031724051b8b1739073437140717031)) = box8141_6_gram6_run0 := by decide +kernel

private def box8141_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram6_run0.bind (run row8141Orientation.signs 5 0x219551b2b26192312170))).map Grid.toRows)
private def box8141_6_gram6_run32 : Option (Grid 12) := box8141_6_gram6_run32Rows.map Grid.ofRows
private theorem box8141_6_gram6_run32_eq : (box8141_6_gram6_run0.bind (run row8141Orientation.signs 5 0x219551b2b26192312170)) = box8141_6_gram6_run32 := by decide +kernel

private theorem box8141_6_gram6_run : box8141_6_gram4_right.bind (run row8141Orientation.signs 37 0x219551b2b2619231217091b7b19772b621b6b2a5a285b173b1628241b3212170b19872b681b5b2a5a28551903240213082b6b27676b1509190419031724051b8b1739073437140717031) = box8141_6_gram6_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x219551b2b2619231217091b7b19772b621b6b2a5a285b173b1628241b3212170b19872b681b5b2a5a28551903240213082b6b27676b1509190419031724051b8b1739073437140717031 box8141_6_gram6_run0_eq (box8141_6_gram6_run32_eq)

def box8141_6_gram6 : Tree 12 := .close 37 0x219551b2b2619231217091b7b19772b621b6b2a5a285b173b1628241b3212170b19872b681b5b2a5a28551903240213082b6b27676b1509190419031724051b8b1739073437140717031
private theorem box8141_6_gram6_checked : box8141_6_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram6_run (by decide +kernel)

def box8141_6_gram4 : Tree 12 := .split 11 0x96b776b996b776b996b776b996b776b9b198b1949641 1 7 (49631669496248) box8141_6_gram5 box8141_6_gram6
private theorem box8141_6_gram4_checked : box8141_6_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram4_run box8141_6_gram4_left_eq box8141_6_gram4_right_eq box8141_6_gram5_checked box8141_6_gram6_checked

def box8141_6_gram2 : Tree 12 := .split 6 0x96b7321076b996b776b996b7 1 9 (73109067138389) box8141_6_gram3 box8141_6_gram4
private theorem box8141_6_gram2_checked : box8141_6_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram2_run box8141_6_gram2_left_eq box8141_6_gram2_right_eq box8141_6_gram3_checked box8141_6_gram4_checked

private def box8141_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram1_right.bind (run row8141Orientation.signs 21 0x907343717130703171307031713070317130703171307031713070317130703171307031817471434371))).map Grid.toRows)
private def box8141_6_gram7_run0 : Option (Grid 12) := box8141_6_gram7_run0Rows.map Grid.ofRows
private theorem box8141_6_gram7_run0_eq : (box8141_6_gram1_right.bind (run row8141Orientation.signs 21 0x907343717130703171307031713070317130703171307031713070317130703171307031817471434371)) = box8141_6_gram7_run0 := by decide +kernel

private theorem box8141_6_gram7_run : box8141_6_gram1_right.bind (run row8141Orientation.signs 21 0x907343717130703171307031713070317130703171307031713070317130703171307031817471434371) = box8141_6_gram7_run0 :=
  box8141_6_gram7_run0_eq

private def box8141_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram7_run0 0 0 1 9 (73109067138389) false).map Grid.toRows)
private def box8141_6_gram7_left : Option (Grid 12) := box8141_6_gram7_leftRows.map Grid.ofRows
private theorem box8141_6_gram7_left_eq : splitChild? row8141Orientation.signs box8141_6_gram7_run0 0 0 1 9 (73109067138389) false = box8141_6_gram7_left := by decide +kernel

private def box8141_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram7_run0 0 0 1 9 (73109067138389) true).map Grid.toRows)
private def box8141_6_gram7_right : Option (Grid 12) := box8141_6_gram7_rightRows.map Grid.ofRows
private theorem box8141_6_gram7_right_eq : splitChild? row8141Orientation.signs box8141_6_gram7_run0 0 0 1 9 (73109067138389) true = box8141_6_gram7_right := by decide +kernel

private def box8141_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram7_left.bind (run row8141Orientation.signs 9 0x904190314031913043104091904190314031))).map Grid.toRows)
private def box8141_6_gram8_run0 : Option (Grid 12) := box8141_6_gram8_run0Rows.map Grid.ofRows
private theorem box8141_6_gram8_run0_eq : (box8141_6_gram7_left.bind (run row8141Orientation.signs 9 0x904190314031913043104091904190314031)) = box8141_6_gram8_run0 := by decide +kernel

private theorem box8141_6_gram8_run : box8141_6_gram7_left.bind (run row8141Orientation.signs 9 0x904190314031913043104091904190314031) = box8141_6_gram8_run0 :=
  box8141_6_gram8_run0_eq

def box8141_6_gram8 : Tree 12 := .close 9 0x904190314031913043104091904190314031
private theorem box8141_6_gram8_checked : box8141_6_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram8_run (by decide +kernel)

private def box8141_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram7_right.bind (run row8141Orientation.signs 6 0x321051b8b1732140b1944031))).map Grid.toRows)
private def box8141_6_gram9_run0 : Option (Grid 12) := box8141_6_gram9_run0Rows.map Grid.ofRows
private theorem box8141_6_gram9_run0_eq : (box8141_6_gram7_right.bind (run row8141Orientation.signs 6 0x321051b8b1732140b1944031)) = box8141_6_gram9_run0 := by decide +kernel

private theorem box8141_6_gram9_run : box8141_6_gram7_right.bind (run row8141Orientation.signs 6 0x321051b8b1732140b1944031) = box8141_6_gram9_run0 :=
  box8141_6_gram9_run0_eq

private def box8141_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram9_run0 0 0 1 9 (95319878363164) false).map Grid.toRows)
private def box8141_6_gram9_left : Option (Grid 12) := box8141_6_gram9_leftRows.map Grid.ofRows
private theorem box8141_6_gram9_left_eq : splitChild? row8141Orientation.signs box8141_6_gram9_run0 0 0 1 9 (95319878363164) false = box8141_6_gram9_left := by decide +kernel

private def box8141_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram9_run0 0 0 1 9 (95319878363164) true).map Grid.toRows)
private def box8141_6_gram9_right : Option (Grid 12) := box8141_6_gram9_rightRows.map Grid.ofRows
private theorem box8141_6_gram9_right_eq : splitChild? row8141Orientation.signs box8141_6_gram9_run0 0 0 1 9 (95319878363164) true = box8141_6_gram9_right := by decide +kernel

private def box8141_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram9_left.bind (run row8141Orientation.signs 10 0x91525190219092105198986496b1964190419031))).map Grid.toRows)
private def box8141_6_gram10_run0 : Option (Grid 12) := box8141_6_gram10_run0Rows.map Grid.ofRows
private theorem box8141_6_gram10_run0_eq : (box8141_6_gram9_left.bind (run row8141Orientation.signs 10 0x91525190219092105198986496b1964190419031)) = box8141_6_gram10_run0 := by decide +kernel

private theorem box8141_6_gram10_run : box8141_6_gram9_left.bind (run row8141Orientation.signs 10 0x91525190219092105198986496b1964190419031) = box8141_6_gram10_run0 :=
  box8141_6_gram10_run0_eq

def box8141_6_gram10 : Tree 12 := .close 10 0x91525190219092105198986496b1964190419031
private theorem box8141_6_gram10_checked : box8141_6_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram10_run (by decide +kernel)

private def box8141_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram9_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27672408041403180747243439140919031))).map Grid.toRows)
private def box8141_6_gram11_run0 : Option (Grid 12) := box8141_6_gram11_run0Rows.map Grid.ofRows
private theorem box8141_6_gram11_run0_eq : (box8141_6_gram9_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27672408041403180747243439140919031)) = box8141_6_gram11_run0 := by decide +kernel

private theorem box8141_6_gram11_run : box8141_6_gram9_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27672408041403180747243439140919031) = box8141_6_gram11_run0 :=
  box8141_6_gram11_run0_eq

private def box8141_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram11_run0 0 0 1 7 (100839318176142) false).map Grid.toRows)
private def box8141_6_gram11_left : Option (Grid 12) := box8141_6_gram11_leftRows.map Grid.ofRows
private theorem box8141_6_gram11_left_eq : splitChild? row8141Orientation.signs box8141_6_gram11_run0 0 0 1 7 (100839318176142) false = box8141_6_gram11_left := by decide +kernel

private def box8141_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram11_run0 0 0 1 7 (100839318176142) true).map Grid.toRows)
private def box8141_6_gram11_right : Option (Grid 12) := box8141_6_gram11_rightRows.map Grid.ofRows
private theorem box8141_6_gram11_right_eq : splitChild? row8141Orientation.signs box8141_6_gram11_run0 0 0 1 7 (100839318176142) true = box8141_6_gram11_right := by decide +kernel

private def box8141_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram11_left.bind (run row8141Orientation.signs 23 0x219551b292b1b26151902170b19890b772b6b2a5a285b1738241b37021707240b09772b6b085b062607140717031))).map Grid.toRows)
private def box8141_6_gram12_run0 : Option (Grid 12) := box8141_6_gram12_run0Rows.map Grid.ofRows
private theorem box8141_6_gram12_run0_eq : (box8141_6_gram11_left.bind (run row8141Orientation.signs 23 0x219551b292b1b26151902170b19890b772b6b2a5a285b1738241b37021707240b09772b6b085b062607140717031)) = box8141_6_gram12_run0 := by decide +kernel

private theorem box8141_6_gram12_run : box8141_6_gram11_left.bind (run row8141Orientation.signs 23 0x219551b292b1b26151902170b19890b772b6b2a5a285b1738241b37021707240b09772b6b085b062607140717031) = box8141_6_gram12_run0 :=
  box8141_6_gram12_run0_eq

def box8141_6_gram12 : Tree 12 := .close 23 0x219551b292b1b26151902170b19890b772b6b2a5a285b1738241b37021707240b09772b6b085b062607140717031
private theorem box8141_6_gram12_checked : box8141_6_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram12_run (by decide +kernel)

private def box8141_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram11_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_6_gram13_run0 : Option (Grid 12) := box8141_6_gram13_run0Rows.map Grid.ofRows
private theorem box8141_6_gram13_run0_eq : (box8141_6_gram11_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_6_gram13_run0 := by decide +kernel

private theorem box8141_6_gram13_run : box8141_6_gram11_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_6_gram13_run0 :=
  box8141_6_gram13_run0_eq

def box8141_6_gram13 : Tree 12 := .close 1 0x1073
private theorem box8141_6_gram13_checked : box8141_6_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram13_run (by decide +kernel)

def box8141_6_gram11 : Tree 12 := .split 12 0xb2a5a28582b6b27672408041403180747243439140919031 1 7 (100839318176142) box8141_6_gram12 box8141_6_gram13
private theorem box8141_6_gram11_checked : box8141_6_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram11_run box8141_6_gram11_left_eq box8141_6_gram11_right_eq box8141_6_gram12_checked box8141_6_gram13_checked

def box8141_6_gram9 : Tree 12 := .split 6 0x321051b8b1732140b1944031 1 9 (95319878363164) box8141_6_gram10 box8141_6_gram11
private theorem box8141_6_gram9_checked : box8141_6_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram9_run box8141_6_gram9_left_eq box8141_6_gram9_right_eq box8141_6_gram10_checked box8141_6_gram11_checked

def box8141_6_gram7 : Tree 12 := .split 21 0x907343717130703171307031713070317130703171307031713070317130703171307031817471434371 1 9 (73109067138389) box8141_6_gram8 box8141_6_gram9
private theorem box8141_6_gram7_checked : box8141_6_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram7_run box8141_6_gram7_left_eq box8141_6_gram7_right_eq box8141_6_gram8_checked box8141_6_gram9_checked

def box8141_6_gram1 : Tree 12 := .split 15 0x76b996b776b996b776b996b776b996b776b996b776b996b776b996b776b9 1 7 (79199230906519) box8141_6_gram2 box8141_6_gram7
private theorem box8141_6_gram1_checked : box8141_6_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram1_run box8141_6_gram1_left_eq box8141_6_gram1_right_eq box8141_6_gram2_checked box8141_6_gram7_checked

private def box8141_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram0_right.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box8141_6_gram14_run0 : Option (Grid 12) := box8141_6_gram14_run0Rows.map Grid.ofRows
private theorem box8141_6_gram14_run0_eq : (box8141_6_gram0_right.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_6_gram14_run0 := by decide +kernel

private theorem box8141_6_gram14_run : box8141_6_gram0_right.bind (run row8141Orientation.signs 1 0x76b9) = box8141_6_gram14_run0 :=
  box8141_6_gram14_run0_eq

private def box8141_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram14_run0 0 0 1 7 (76006938915360) false).map Grid.toRows)
private def box8141_6_gram14_left : Option (Grid 12) := box8141_6_gram14_leftRows.map Grid.ofRows
private theorem box8141_6_gram14_left_eq : splitChild? row8141Orientation.signs box8141_6_gram14_run0 0 0 1 7 (76006938915360) false = box8141_6_gram14_left := by decide +kernel

private def box8141_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram14_run0 0 0 1 7 (76006938915360) true).map Grid.toRows)
private def box8141_6_gram14_right : Option (Grid 12) := box8141_6_gram14_rightRows.map Grid.ofRows
private theorem box8141_6_gram14_right_eq : splitChild? row8141Orientation.signs box8141_6_gram14_run0 0 0 1 7 (76006938915360) true = box8141_6_gram14_right := by decide +kernel

private def box8141_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram14_left.bind (run row8141Orientation.signs 5 0x321076b996b776b996b7))).map Grid.toRows)
private def box8141_6_gram15_run0 : Option (Grid 12) := box8141_6_gram15_run0Rows.map Grid.ofRows
private theorem box8141_6_gram15_run0_eq : (box8141_6_gram14_left.bind (run row8141Orientation.signs 5 0x321076b996b776b996b7)) = box8141_6_gram15_run0 := by decide +kernel

private theorem box8141_6_gram15_run : box8141_6_gram14_left.bind (run row8141Orientation.signs 5 0x321076b996b776b996b7) = box8141_6_gram15_run0 :=
  box8141_6_gram15_run0_eq

private def box8141_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram15_run0 0 0 1 9 (161952312037491) false).map Grid.toRows)
private def box8141_6_gram15_left : Option (Grid 12) := box8141_6_gram15_leftRows.map Grid.ofRows
private theorem box8141_6_gram15_left_eq : splitChild? row8141Orientation.signs box8141_6_gram15_run0 0 0 1 9 (161952312037491) false = box8141_6_gram15_left := by decide +kernel

private def box8141_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram15_run0 0 0 1 9 (161952312037491) true).map Grid.toRows)
private def box8141_6_gram15_right : Option (Grid 12) := box8141_6_gram15_rightRows.map Grid.ofRows
private theorem box8141_6_gram15_right_eq : splitChild? row8141Orientation.signs box8141_6_gram15_run0 0 0 1 9 (161952312037491) true = box8141_6_gram15_right := by decide +kernel

private theorem box8141_6_gram16_run : box8141_6_gram15_left.bind (run row8141Orientation.signs 0 0x0) = box8141_6_gram15_left :=
  run_from_zero row8141Orientation.signs 0 box8141_6_gram15_left

private def box8141_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram15_left 0 0 1 7 (48035523500669) false).map Grid.toRows)
private def box8141_6_gram16_left : Option (Grid 12) := box8141_6_gram16_leftRows.map Grid.ofRows
private theorem box8141_6_gram16_left_eq : splitChild? row8141Orientation.signs box8141_6_gram15_left 0 0 1 7 (48035523500669) false = box8141_6_gram16_left := by decide +kernel

private def box8141_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram15_left 0 0 1 7 (48035523500669) true).map Grid.toRows)
private def box8141_6_gram16_right : Option (Grid 12) := box8141_6_gram16_rightRows.map Grid.ofRows
private theorem box8141_6_gram16_right_eq : splitChild? row8141Orientation.signs box8141_6_gram15_left 0 0 1 7 (48035523500669) true = box8141_6_gram16_right := by decide +kernel

private def box8141_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram16_left.bind (run row8141Orientation.signs 6 0x213072403240437140717031))).map Grid.toRows)
private def box8141_6_gram17_run0 : Option (Grid 12) := box8141_6_gram17_run0Rows.map Grid.ofRows
private theorem box8141_6_gram17_run0_eq : (box8141_6_gram16_left.bind (run row8141Orientation.signs 6 0x213072403240437140717031)) = box8141_6_gram17_run0 := by decide +kernel

private theorem box8141_6_gram17_run : box8141_6_gram16_left.bind (run row8141Orientation.signs 6 0x213072403240437140717031) = box8141_6_gram17_run0 :=
  box8141_6_gram17_run0_eq

private def box8141_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram17_run0 0 0 1 9 (139741500812715) false).map Grid.toRows)
private def box8141_6_gram17_left : Option (Grid 12) := box8141_6_gram17_leftRows.map Grid.ofRows
private theorem box8141_6_gram17_left_eq : splitChild? row8141Orientation.signs box8141_6_gram17_run0 0 0 1 9 (139741500812715) false = box8141_6_gram17_left := by decide +kernel

private def box8141_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram17_run0 0 0 1 9 (139741500812715) true).map Grid.toRows)
private def box8141_6_gram17_right : Option (Grid 12) := box8141_6_gram17_rightRows.map Grid.ofRows
private theorem box8141_6_gram17_right_eq : splitChild? row8141Orientation.signs box8141_6_gram17_run0 0 0 1 9 (139741500812715) true = box8141_6_gram17_right := by decide +kernel

private def box8141_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram17_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b7b27696b176b1b197b194))).map Grid.toRows)
private def box8141_6_gram18_run0 : Option (Grid 12) := box8141_6_gram18_run0Rows.map Grid.ofRows
private theorem box8141_6_gram18_run0_eq : (box8141_6_gram17_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b7b27696b176b1b197b194)) = box8141_6_gram18_run0 := by decide +kernel

private theorem box8141_6_gram18_run : box8141_6_gram17_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b7b27696b176b1b197b194) = box8141_6_gram18_run0 :=
  box8141_6_gram18_run0_eq

private def box8141_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram18_run0 0 0 1 7 (34049815793323) false).map Grid.toRows)
private def box8141_6_gram18_left : Option (Grid 12) := box8141_6_gram18_leftRows.map Grid.ofRows
private theorem box8141_6_gram18_left_eq : splitChild? row8141Orientation.signs box8141_6_gram18_run0 0 0 1 7 (34049815793323) false = box8141_6_gram18_left := by decide +kernel

private def box8141_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram18_run0 0 0 1 7 (34049815793323) true).map Grid.toRows)
private def box8141_6_gram18_right : Option (Grid 12) := box8141_6_gram18_rightRows.map Grid.ofRows
private theorem box8141_6_gram18_right_eq : splitChild? row8141Orientation.signs box8141_6_gram18_run0 0 0 1 7 (34049815793323) true = box8141_6_gram18_right := by decide +kernel

private def box8141_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram18_left.bind (run row8141Orientation.signs 6 0x97b6967176b996b776919671))).map Grid.toRows)
private def box8141_6_gram19_run0 : Option (Grid 12) := box8141_6_gram19_run0Rows.map Grid.ofRows
private theorem box8141_6_gram19_run0_eq : (box8141_6_gram18_left.bind (run row8141Orientation.signs 6 0x97b6967176b996b776919671)) = box8141_6_gram19_run0 := by decide +kernel

private theorem box8141_6_gram19_run : box8141_6_gram18_left.bind (run row8141Orientation.signs 6 0x97b6967176b996b776919671) = box8141_6_gram19_run0 :=
  box8141_6_gram19_run0_eq

def box8141_6_gram19 : Tree 12 := .close 6 0x97b6967176b996b776919671
private theorem box8141_6_gram19_checked : box8141_6_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram19_run (by decide +kernel)

private def box8141_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram18_right.bind (run row8141Orientation.signs 21 0x21b772b6b2a5ba522170a29772b6b276b2a592a5a28576b17240b19782b6b276b173749140717031b321))).map Grid.toRows)
private def box8141_6_gram20_run0 : Option (Grid 12) := box8141_6_gram20_run0Rows.map Grid.ofRows
private theorem box8141_6_gram20_run0_eq : (box8141_6_gram18_right.bind (run row8141Orientation.signs 21 0x21b772b6b2a5ba522170a29772b6b276b2a592a5a28576b17240b19782b6b276b173749140717031b321)) = box8141_6_gram20_run0 := by decide +kernel

private theorem box8141_6_gram20_run : box8141_6_gram18_right.bind (run row8141Orientation.signs 21 0x21b772b6b2a5ba522170a29772b6b276b2a592a5a28576b17240b19782b6b276b173749140717031b321) = box8141_6_gram20_run0 :=
  box8141_6_gram20_run0_eq

def box8141_6_gram20 : Tree 12 := .close 21 0x21b772b6b2a5ba522170a29772b6b276b2a592a5a28576b17240b19782b6b276b173749140717031b321
private theorem box8141_6_gram20_checked : box8141_6_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram20_run (by decide +kernel)

def box8141_6_gram18 : Tree 12 := .split 9 0x76b996b776b996b7b27696b176b1b197b194 1 7 (34049815793323) box8141_6_gram19 box8141_6_gram20
private theorem box8141_6_gram18_checked : box8141_6_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram18_run box8141_6_gram18_left_eq box8141_6_gram18_right_eq box8141_6_gram19_checked box8141_6_gram20_checked

private def box8141_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram17_right.bind (run row8141Orientation.signs 2 0xb1949041))).map Grid.toRows)
private def box8141_6_gram21_run0 : Option (Grid 12) := box8141_6_gram21_run0Rows.map Grid.ofRows
private theorem box8141_6_gram21_run0_eq : (box8141_6_gram17_right.bind (run row8141Orientation.signs 2 0xb1949041)) = box8141_6_gram21_run0 := by decide +kernel

private theorem box8141_6_gram21_run : box8141_6_gram17_right.bind (run row8141Orientation.signs 2 0xb1949041) = box8141_6_gram21_run0 :=
  box8141_6_gram21_run0_eq

private def box8141_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram21_run0 0 0 1 7 (34049815793323) false).map Grid.toRows)
private def box8141_6_gram21_left : Option (Grid 12) := box8141_6_gram21_leftRows.map Grid.ofRows
private theorem box8141_6_gram21_left_eq : splitChild? row8141Orientation.signs box8141_6_gram21_run0 0 0 1 7 (34049815793323) false = box8141_6_gram21_left := by decide +kernel

private def box8141_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram21_run0 0 0 1 7 (34049815793323) true).map Grid.toRows)
private def box8141_6_gram21_right : Option (Grid 12) := box8141_6_gram21_rightRows.map Grid.ofRows
private theorem box8141_6_gram21_right_eq : splitChild? row8141Orientation.signs box8141_6_gram21_run0 0 0 1 7 (34049815793323) true = box8141_6_gram21_right := by decide +kernel

private def box8141_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram21_left.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a67182b672b6b276b2a5a285617476b121306320b19782b6a1b5b194617476b1b471b1946174b496b276607196b776b172403240431051b8b197a173437140717031))).map Grid.toRows)
private def box8141_6_gram22_run0 : Option (Grid 12) := box8141_6_gram22_run0Rows.map Grid.ofRows
private theorem box8141_6_gram22_run0_eq : (box8141_6_gram21_left.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a67182b672b6b276b2a5a285617476b121306320b19782b6a1b5b194617476b1b471b1946174b496b276607196b776b172403240431051b8b197a173437140717031)) = box8141_6_gram22_run0 := by decide +kernel

private def box8141_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram22_run0.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a671))).map Grid.toRows)
private def box8141_6_gram22_run32 : Option (Grid 12) := box8141_6_gram22_run32Rows.map Grid.ofRows
private theorem box8141_6_gram22_run32_eq : (box8141_6_gram22_run0.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a671)) = box8141_6_gram22_run32 := by decide +kernel

private def box8141_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram22_run32.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671))).map Grid.toRows)
private def box8141_6_gram22_run64 : Option (Grid 12) := box8141_6_gram22_run64Rows.map Grid.ofRows
private theorem box8141_6_gram22_run64_eq : (box8141_6_gram22_run32.bind (run row8141Orientation.signs 32 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671)) = box8141_6_gram22_run64 := by decide +kernel

private def box8141_6_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram22_run64.bind (run row8141Orientation.signs 8 0x72b6b496a486b2a592a5a285a684a174))).map Grid.toRows)
private def box8141_6_gram22_run96 : Option (Grid 12) := box8141_6_gram22_run96Rows.map Grid.ofRows
private theorem box8141_6_gram22_run96_eq : (box8141_6_gram22_run64.bind (run row8141Orientation.signs 8 0x72b6b496a486b2a592a5a285a684a174)) = box8141_6_gram22_run96 := by decide +kernel

private theorem box8141_6_gram22_run : box8141_6_gram21_left.bind (run row8141Orientation.signs 104 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a67182b672b6b276b2a5a285617476b121306320b19782b6a1b5b194617476b1b471b1946174b496b276607196b776b172403240431051b8b197a173437140717031) = box8141_6_gram22_run96 :=
  run_from_eq row8141Orientation.signs 32 72 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a67182b672b6b276b2a5a285617476b121306320b19782b6a1b5b194617476b1b471b1946174b496b276607196b776b172403240431051b8b197a173437140717031 box8141_6_gram22_run0_eq (run_from_eq row8141Orientation.signs 32 40 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a671 box8141_6_gram22_run32_eq (run_from_eq row8141Orientation.signs 32 8 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671 box8141_6_gram22_run64_eq (box8141_6_gram22_run96_eq)))

private def box8141_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram22_run96 0 0 1 9 (150846906425103) false).map Grid.toRows)
private def box8141_6_gram22_left : Option (Grid 12) := box8141_6_gram22_leftRows.map Grid.ofRows
private theorem box8141_6_gram22_left_eq : splitChild? row8141Orientation.signs box8141_6_gram22_run96 0 0 1 9 (150846906425103) false = box8141_6_gram22_left := by decide +kernel

private def box8141_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram22_run96 0 0 1 9 (150846906425103) true).map Grid.toRows)
private def box8141_6_gram22_right : Option (Grid 12) := box8141_6_gram22_rightRows.map Grid.ofRows
private theorem box8141_6_gram22_right_eq : splitChild? row8141Orientation.signs box8141_6_gram22_run96 0 0 1 9 (150846906425103) true = box8141_6_gram22_right := by decide +kernel

private def box8141_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram22_left.bind (run row8141Orientation.signs 32 0x50925072706290529042703275b192714271607140719261726170212130321076b975b9b598509896b772b642b6b496b196b2a56194a27421749864806290427691749196719271607121303210))).map Grid.toRows)
private def box8141_6_gram23_run0 : Option (Grid 12) := box8141_6_gram23_run0Rows.map Grid.ofRows
private theorem box8141_6_gram23_run0_eq : (box8141_6_gram22_left.bind (run row8141Orientation.signs 32 0x50925072706290529042703275b192714271607140719261726170212130321076b975b9b598509896b772b642b6b496b196b2a56194a27421749864806290427691749196719271607121303210)) = box8141_6_gram23_run0 := by decide +kernel

private def box8141_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram23_run0.bind (run row8141Orientation.signs 7 0x50925072706290529042703275b1))).map Grid.toRows)
private def box8141_6_gram23_run32 : Option (Grid 12) := box8141_6_gram23_run32Rows.map Grid.ofRows
private theorem box8141_6_gram23_run32_eq : (box8141_6_gram23_run0.bind (run row8141Orientation.signs 7 0x50925072706290529042703275b1)) = box8141_6_gram23_run32 := by decide +kernel

private theorem box8141_6_gram23_run : box8141_6_gram22_left.bind (run row8141Orientation.signs 39 0x50925072706290529042703275b192714271607140719261726170212130321076b975b9b598509896b772b642b6b496b196b2a56194a27421749864806290427691749196719271607121303210) = box8141_6_gram23_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0x50925072706290529042703275b192714271607140719261726170212130321076b975b9b598509896b772b642b6b496b196b2a56194a27421749864806290427691749196719271607121303210 box8141_6_gram23_run0_eq (box8141_6_gram23_run32_eq)

def box8141_6_gram23 : Tree 12 := .close 39 0x50925072706290529042703275b192714271607140719261726170212130321076b975b9b598509896b772b642b6b496b196b2a56194a27421749864806290427691749196719271607121303210
private theorem box8141_6_gram23_checked : box8141_6_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram23_run (by decide +kernel)

private def box8141_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram22_right.bind (run row8141Orientation.signs 32 0x74212130321074a842a772b621b6a486b2a5a295a684617487649263637276b1ba71a671a2717261632121303210a1b896b7b19772b68196a486a1b5b2a5b194a6842174816476b1a6719371a271726121303210))).map Grid.toRows)
private def box8141_6_gram24_run0 : Option (Grid 12) := box8141_6_gram24_run0Rows.map Grid.ofRows
private theorem box8141_6_gram24_run0_eq : (box8141_6_gram22_right.bind (run row8141Orientation.signs 32 0x74212130321074a842a772b621b6a486b2a5a295a684617487649263637276b1ba71a671a2717261632121303210a1b896b7b19772b68196a486a1b5b2a5b194a6842174816476b1a6719371a271726121303210)) = box8141_6_gram24_run0 := by decide +kernel

private def box8141_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram24_run0.bind (run row8141Orientation.signs 10 0x74212130321074a842a772b621b6a486b2a5a295))).map Grid.toRows)
private def box8141_6_gram24_run32 : Option (Grid 12) := box8141_6_gram24_run32Rows.map Grid.ofRows
private theorem box8141_6_gram24_run32_eq : (box8141_6_gram24_run0.bind (run row8141Orientation.signs 10 0x74212130321074a842a772b621b6a486b2a5a295)) = box8141_6_gram24_run32 := by decide +kernel

private theorem box8141_6_gram24_run : box8141_6_gram22_right.bind (run row8141Orientation.signs 42 0x74212130321074a842a772b621b6a486b2a5a295a684617487649263637276b1ba71a671a2717261632121303210a1b896b7b19772b68196a486a1b5b2a5b194a6842174816476b1a6719371a271726121303210) = box8141_6_gram24_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0x74212130321074a842a772b621b6a486b2a5a295a684617487649263637276b1ba71a671a2717261632121303210a1b896b7b19772b68196a486a1b5b2a5b194a6842174816476b1a6719371a271726121303210 box8141_6_gram24_run0_eq (box8141_6_gram24_run32_eq)

def box8141_6_gram24 : Tree 12 := .close 42 0x74212130321074a842a772b621b6a486b2a5a295a684617487649263637276b1ba71a671a2717261632121303210a1b896b7b19772b68196a486a1b5b2a5b194a6842174816476b1a6719371a271726121303210
private theorem box8141_6_gram24_checked : box8141_6_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram24_run (by decide +kernel)

def box8141_6_gram22 : Tree 12 := .split 104 0x72b6b496a486b2a592a5a285a684a17421742130321072b6a48682b5b2a5a285a684a486b27682b5b2a5a285a6842174a67172612130321072b6a486b27682b5a1b5b2a5a285a6846174217476b1a671726121303210519896b782b672b6a486b276b2a5a285a68461742174816476b1a67172612130321051b882b672b6a486b276b2a5a28561742174816476b1a67182b672b6b276b2a5a285617476b121306320b19782b6a1b5b194617476b1b471b1946174b496b276607196b776b172403240431051b8b197a173437140717031 1 9 (150846906425103) box8141_6_gram23 box8141_6_gram24
private theorem box8141_6_gram22_checked : box8141_6_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram22_run box8141_6_gram22_left_eq box8141_6_gram22_right_eq box8141_6_gram23_checked box8141_6_gram24_checked

private def box8141_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram21_right.bind (run row8141Orientation.signs 20 0xb072b0626042427072b6b276b2a576b16071a29772b6b2a592a5a2857240b19782b6b27640717031))).map Grid.toRows)
private def box8141_6_gram25_run0 : Option (Grid 12) := box8141_6_gram25_run0Rows.map Grid.ofRows
private theorem box8141_6_gram25_run0_eq : (box8141_6_gram21_right.bind (run row8141Orientation.signs 20 0xb072b0626042427072b6b276b2a576b16071a29772b6b2a592a5a2857240b19782b6b27640717031)) = box8141_6_gram25_run0 := by decide +kernel

private theorem box8141_6_gram25_run : box8141_6_gram21_right.bind (run row8141Orientation.signs 20 0xb072b0626042427072b6b276b2a576b16071a29772b6b2a592a5a2857240b19782b6b27640717031) = box8141_6_gram25_run0 :=
  box8141_6_gram25_run0_eq

def box8141_6_gram25 : Tree 12 := .close 20 0xb072b0626042427072b6b276b2a576b16071a29772b6b2a592a5a2857240b19782b6b27640717031
private theorem box8141_6_gram25_checked : box8141_6_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram25_run (by decide +kernel)

def box8141_6_gram21 : Tree 12 := .split 2 0xb1949041 1 7 (34049815793323) box8141_6_gram22 box8141_6_gram25
private theorem box8141_6_gram21_checked : box8141_6_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram21_run box8141_6_gram21_left_eq box8141_6_gram21_right_eq box8141_6_gram22_checked box8141_6_gram25_checked

def box8141_6_gram17 : Tree 12 := .split 6 0x213072403240437140717031 1 9 (139741500812715) box8141_6_gram18 box8141_6_gram21
private theorem box8141_6_gram17_checked : box8141_6_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram17_run box8141_6_gram17_left_eq box8141_6_gram17_right_eq box8141_6_gram18_checked box8141_6_gram21_checked

private def box8141_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram16_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a295924176212170a29772b6b2a592a5a29772b6b2a592a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_6_gram26_run0 : Option (Grid 12) := box8141_6_gram26_run0Rows.map Grid.ofRows
private theorem box8141_6_gram26_run0_eq : (box8141_6_gram16_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a295924176212170a29772b6b2a592a5a29772b6b2a592a5a28582b6b276724040717031)) = box8141_6_gram26_run0 := by decide +kernel

private theorem box8141_6_gram26_run : box8141_6_gram16_right.bind (run row8141Orientation.signs 20 0x72b6b2a5a295924176212170a29772b6b2a592a5a29772b6b2a592a5a28582b6b276724040717031) = box8141_6_gram26_run0 :=
  box8141_6_gram26_run0_eq

def box8141_6_gram26 : Tree 12 := .close 20 0x72b6b2a5a295924176212170a29772b6b2a592a5a29772b6b2a592a5a28582b6b276724040717031
private theorem box8141_6_gram26_checked : box8141_6_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram26_run (by decide +kernel)

def box8141_6_gram16 : Tree 12 := .split 0 0x0 1 7 (48035523500669) box8141_6_gram17 box8141_6_gram26
private theorem box8141_6_gram16_checked : box8141_6_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram16_run box8141_6_gram16_left_eq box8141_6_gram16_right_eq box8141_6_gram17_checked box8141_6_gram26_checked

private def box8141_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram15_right.bind (run row8141Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8141_6_gram27_run0 : Option (Grid 12) := box8141_6_gram27_run0Rows.map Grid.ofRows
private theorem box8141_6_gram27_run0_eq : (box8141_6_gram15_right.bind (run row8141Orientation.signs 1 0x9041)) = box8141_6_gram27_run0 := by decide +kernel

private theorem box8141_6_gram27_run : box8141_6_gram15_right.bind (run row8141Orientation.signs 1 0x9041) = box8141_6_gram27_run0 :=
  box8141_6_gram27_run0_eq

private def box8141_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram27_run0 0 0 1 7 (46810524554965) false).map Grid.toRows)
private def box8141_6_gram27_left : Option (Grid 12) := box8141_6_gram27_leftRows.map Grid.ofRows
private theorem box8141_6_gram27_left_eq : splitChild? row8141Orientation.signs box8141_6_gram27_run0 0 0 1 7 (46810524554965) false = box8141_6_gram27_left := by decide +kernel

private def box8141_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram27_run0 0 0 1 7 (46810524554965) true).map Grid.toRows)
private def box8141_6_gram27_right : Option (Grid 12) := box8141_6_gram27_rightRows.map Grid.ofRows
private theorem box8141_6_gram27_right_eq : splitChild? row8141Orientation.signs box8141_6_gram27_run0 0 0 1 7 (46810524554965) true = box8141_6_gram27_right := by decide +kernel

private def box8141_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram27_left.bind (run row8141Orientation.signs 8 0x72b6b2a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_6_gram28_run0 : Option (Grid 12) := box8141_6_gram28_run0Rows.map Grid.ofRows
private theorem box8141_6_gram28_run0_eq : (box8141_6_gram27_left.bind (run row8141Orientation.signs 8 0x72b6b2a5a28582b6b276724040717031)) = box8141_6_gram28_run0 := by decide +kernel

private theorem box8141_6_gram28_run : box8141_6_gram27_left.bind (run row8141Orientation.signs 8 0x72b6b2a5a28582b6b276724040717031) = box8141_6_gram28_run0 :=
  box8141_6_gram28_run0_eq

private def box8141_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram28_run0 0 0 1 9 (184163123262267) false).map Grid.toRows)
private def box8141_6_gram28_left : Option (Grid 12) := box8141_6_gram28_leftRows.map Grid.ofRows
private theorem box8141_6_gram28_left_eq : splitChild? row8141Orientation.signs box8141_6_gram28_run0 0 0 1 9 (184163123262267) false = box8141_6_gram28_left := by decide +kernel

private def box8141_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram28_run0 0 0 1 9 (184163123262267) true).map Grid.toRows)
private def box8141_6_gram28_right : Option (Grid 12) := box8141_6_gram28_rightRows.map Grid.ofRows
private theorem box8141_6_gram28_right_eq : splitChild? row8141Orientation.signs box8141_6_gram28_run0 0 0 1 9 (184163123262267) true = box8141_6_gram28_right := by decide +kernel

private theorem box8141_6_gram29_run : box8141_6_gram28_left.bind (run row8141Orientation.signs 0 0x0) = box8141_6_gram28_left :=
  run_from_zero row8141Orientation.signs 0 box8141_6_gram28_left

private def box8141_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram28_left 0 0 1 7 (33437316320471) false).map Grid.toRows)
private def box8141_6_gram29_left : Option (Grid 12) := box8141_6_gram29_leftRows.map Grid.ofRows
private theorem box8141_6_gram29_left_eq : splitChild? row8141Orientation.signs box8141_6_gram28_left 0 0 1 7 (33437316320471) false = box8141_6_gram29_left := by decide +kernel

private def box8141_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram28_left 0 0 1 7 (33437316320471) true).map Grid.toRows)
private def box8141_6_gram29_right : Option (Grid 12) := box8141_6_gram29_rightRows.map Grid.ofRows
private theorem box8141_6_gram29_right_eq : splitChild? row8141Orientation.signs box8141_6_gram28_left 0 0 1 7 (33437316320471) true = box8141_6_gram29_right := by decide +kernel

private def box8141_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram29_left.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6b276b2a5a285b19461742174b49276b182b672b6b276b2a5a285b194b49276b1213082b6b276b2a5a295b194b4929240724032404310b1979074437140717031))).map Grid.toRows)
private def box8141_6_gram30_run0 : Option (Grid 12) := box8141_6_gram30_run0Rows.map Grid.ofRows
private theorem box8141_6_gram30_run0_eq : (box8141_6_gram29_left.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6b276b2a5a285b19461742174b49276b182b672b6b276b2a5a285b194b49276b1213082b6b276b2a5a295b194b4929240724032404310b1979074437140717031)) = box8141_6_gram30_run0 := by decide +kernel

private def box8141_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram30_run0.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6))).map Grid.toRows)
private def box8141_6_gram30_run32 : Option (Grid 12) := box8141_6_gram30_run32Rows.map Grid.ofRows
private theorem box8141_6_gram30_run32_eq : (box8141_6_gram30_run0.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6)) = box8141_6_gram30_run32 := by decide +kernel

private def box8141_6_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram30_run32.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6))).map Grid.toRows)
private def box8141_6_gram30_run64 : Option (Grid 12) := box8141_6_gram30_run64Rows.map Grid.ofRows
private theorem box8141_6_gram30_run64_eq : (box8141_6_gram30_run32.bind (run row8141Orientation.signs 32 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6)) = box8141_6_gram30_run64 := by decide +kernel

private def box8141_6_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram30_run64.bind (run row8141Orientation.signs 6 0x82b672b6b2a5a285b1946174))).map Grid.toRows)
private def box8141_6_gram30_run96 : Option (Grid 12) := box8141_6_gram30_run96Rows.map Grid.ofRows
private theorem box8141_6_gram30_run96_eq : (box8141_6_gram30_run64.bind (run row8141Orientation.signs 6 0x82b672b6b2a5a285b1946174)) = box8141_6_gram30_run96 := by decide +kernel

private theorem box8141_6_gram30_run : box8141_6_gram29_left.bind (run row8141Orientation.signs 102 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6b276b2a5a285b19461742174b49276b182b672b6b276b2a5a285b194b49276b1213082b6b276b2a5a295b194b4929240724032404310b1979074437140717031) = box8141_6_gram30_run96 :=
  run_from_eq row8141Orientation.signs 32 70 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6b276b2a5a285b19461742174b49276b182b672b6b276b2a5a285b194b49276b1213082b6b276b2a5a295b194b4929240724032404310b1979074437140717031 box8141_6_gram30_run0_eq (run_from_eq row8141Orientation.signs 32 38 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6 box8141_6_gram30_run32_eq (run_from_eq row8141Orientation.signs 32 6 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6 box8141_6_gram30_run64_eq (box8141_6_gram30_run96_eq)))

private def box8141_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram30_run96 0 0 1 9 (173057717649879) false).map Grid.toRows)
private def box8141_6_gram30_left : Option (Grid 12) := box8141_6_gram30_leftRows.map Grid.ofRows
private theorem box8141_6_gram30_left_eq : splitChild? row8141Orientation.signs box8141_6_gram30_run96 0 0 1 9 (173057717649879) false = box8141_6_gram30_left := by decide +kernel

private def box8141_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram30_run96 0 0 1 9 (173057717649879) true).map Grid.toRows)
private def box8141_6_gram30_right : Option (Grid 12) := box8141_6_gram30_rightRows.map Grid.ofRows
private theorem box8141_6_gram30_right_eq : splitChild? row8141Orientation.signs box8141_6_gram30_run96 0 0 1 9 (173057717649879) true = box8141_6_gram30_right := by decide +kernel

private def box8141_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram30_left.bind (run row8141Orientation.signs 32 0x219551b2b162b26192412130321021b6b2a5a285b162b2612130321082b5b19461742174b49276b1b2612130321051b872b6b2a5a285b19461742174b49276b121303210))).map Grid.toRows)
private def box8141_6_gram31_run0 : Option (Grid 12) := box8141_6_gram31_run0Rows.map Grid.ofRows
private theorem box8141_6_gram31_run0_eq : (box8141_6_gram30_left.bind (run row8141Orientation.signs 32 0x219551b2b162b26192412130321021b6b2a5a285b162b2612130321082b5b19461742174b49276b1b2612130321051b872b6b2a5a285b19461742174b49276b121303210)) = box8141_6_gram31_run0 := by decide +kernel

private def box8141_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram31_run0.bind (run row8141Orientation.signs 2 0x219551b2))).map Grid.toRows)
private def box8141_6_gram31_run32 : Option (Grid 12) := box8141_6_gram31_run32Rows.map Grid.ofRows
private theorem box8141_6_gram31_run32_eq : (box8141_6_gram31_run0.bind (run row8141Orientation.signs 2 0x219551b2)) = box8141_6_gram31_run32 := by decide +kernel

private theorem box8141_6_gram31_run : box8141_6_gram30_left.bind (run row8141Orientation.signs 34 0x219551b2b162b26192412130321021b6b2a5a285b162b2612130321082b5b19461742174b49276b1b2612130321051b872b6b2a5a285b19461742174b49276b121303210) = box8141_6_gram31_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0x219551b2b162b26192412130321021b6b2a5a285b162b2612130321082b5b19461742174b49276b1b2612130321051b872b6b2a5a285b19461742174b49276b121303210 box8141_6_gram31_run0_eq (box8141_6_gram31_run32_eq)

def box8141_6_gram31 : Tree 12 := .close 34 0x219551b2b162b26192412130321021b6b2a5a285b162b2612130321082b5b19461742174b49276b1b2612130321051b872b6b2a5a285b19461742174b49276b121303210
private theorem box8141_6_gram31_checked : box8141_6_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram31_run (by decide +kernel)

private def box8141_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram30_right.bind (run row8141Orientation.signs 23 0x219551b2b162b26192402130321051b8b197b2a5a295a285b19461742174b49276b1749192419041903121303210))).map Grid.toRows)
private def box8141_6_gram32_run0 : Option (Grid 12) := box8141_6_gram32_run0Rows.map Grid.ofRows
private theorem box8141_6_gram32_run0_eq : (box8141_6_gram30_right.bind (run row8141Orientation.signs 23 0x219551b2b162b26192402130321051b8b197b2a5a295a285b19461742174b49276b1749192419041903121303210)) = box8141_6_gram32_run0 := by decide +kernel

private theorem box8141_6_gram32_run : box8141_6_gram30_right.bind (run row8141Orientation.signs 23 0x219551b2b162b26192402130321051b8b197b2a5a295a285b19461742174b49276b1749192419041903121303210) = box8141_6_gram32_run0 :=
  box8141_6_gram32_run0_eq

def box8141_6_gram32 : Tree 12 := .close 23 0x219551b2b162b26192402130321051b8b197b2a5a295a285b19461742174b49276b1749192419041903121303210
private theorem box8141_6_gram32_checked : box8141_6_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram32_run (by decide +kernel)

def box8141_6_gram30 : Tree 12 := .split 102 0x82b672b6b2a5a285b19461742174b49276b1b2612130321082b672b6b2a5a285b194b2612130321082b661742174b49276b1b2612130321072b6b2a5a285b19461742174b49276b182b672b6b2a5a285b194b492b2612130321082b6b2a5a285b19461742174b49276b1b2612130321082b672b6b276b2a5a285b19461742174b49276b12130321082b672b6b276b2a5a285b19461742174b49276b182b672b6b276b2a5a285b194b49276b1213082b6b276b2a5a295b194b4929240724032404310b1979074437140717031 1 9 (173057717649879) box8141_6_gram31 box8141_6_gram32
private theorem box8141_6_gram30_checked : box8141_6_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram30_run box8141_6_gram30_left_eq box8141_6_gram30_right_eq box8141_6_gram31_checked box8141_6_gram32_checked

private def box8141_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram29_right.bind (run row8141Orientation.signs 14 0xa297a2b592a5a295b261217092407240b19721749074907140717031))).map Grid.toRows)
private def box8141_6_gram33_run0 : Option (Grid 12) := box8141_6_gram33_run0Rows.map Grid.ofRows
private theorem box8141_6_gram33_run0_eq : (box8141_6_gram29_right.bind (run row8141Orientation.signs 14 0xa297a2b592a5a295b261217092407240b19721749074907140717031)) = box8141_6_gram33_run0 := by decide +kernel

private theorem box8141_6_gram33_run : box8141_6_gram29_right.bind (run row8141Orientation.signs 14 0xa297a2b592a5a295b261217092407240b19721749074907140717031) = box8141_6_gram33_run0 :=
  box8141_6_gram33_run0_eq

def box8141_6_gram33 : Tree 12 := .close 14 0xa297a2b592a5a295b261217092407240b19721749074907140717031
private theorem box8141_6_gram33_checked : box8141_6_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram33_run (by decide +kernel)

def box8141_6_gram29 : Tree 12 := .split 0 0x0 1 7 (33437316320471) box8141_6_gram30 box8141_6_gram33
private theorem box8141_6_gram29_checked : box8141_6_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram29_run box8141_6_gram29_left_eq box8141_6_gram29_right_eq box8141_6_gram30_checked box8141_6_gram33_checked

private def box8141_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram28_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_6_gram34_run0 : Option (Grid 12) := box8141_6_gram34_run0Rows.map Grid.ofRows
private theorem box8141_6_gram34_run0_eq : (box8141_6_gram28_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_6_gram34_run0 := by decide +kernel

private theorem box8141_6_gram34_run : box8141_6_gram28_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_6_gram34_run0 :=
  box8141_6_gram34_run0_eq

def box8141_6_gram34 : Tree 12 := .close 1 0x9031
private theorem box8141_6_gram34_checked : box8141_6_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram34_run (by decide +kernel)

def box8141_6_gram28 : Tree 12 := .split 8 0x72b6b2a5a28582b6b276724040717031 1 9 (184163123262267) box8141_6_gram29 box8141_6_gram34
private theorem box8141_6_gram28_checked : box8141_6_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram28_run box8141_6_gram28_left_eq box8141_6_gram28_right_eq box8141_6_gram29_checked box8141_6_gram34_checked

private def box8141_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram27_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_6_gram35_run0 : Option (Grid 12) := box8141_6_gram35_run0Rows.map Grid.ofRows
private theorem box8141_6_gram35_run0_eq : (box8141_6_gram27_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_6_gram35_run0 := by decide +kernel

private theorem box8141_6_gram35_run : box8141_6_gram27_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_6_gram35_run0 :=
  box8141_6_gram35_run0_eq

def box8141_6_gram35 : Tree 12 := .close 1 0x9071
private theorem box8141_6_gram35_checked : box8141_6_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram35_run (by decide +kernel)

def box8141_6_gram27 : Tree 12 := .split 1 0x9041 1 7 (46810524554965) box8141_6_gram28 box8141_6_gram35
private theorem box8141_6_gram27_checked : box8141_6_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram27_run box8141_6_gram27_left_eq box8141_6_gram27_right_eq box8141_6_gram28_checked box8141_6_gram35_checked

def box8141_6_gram15 : Tree 12 := .split 5 0x321076b996b776b996b7 1 9 (161952312037491) box8141_6_gram16 box8141_6_gram27
private theorem box8141_6_gram15_checked : box8141_6_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box8141_6_gram15_run box8141_6_gram15_left_eq box8141_6_gram15_right_eq box8141_6_gram16_checked box8141_6_gram27_checked

private def box8141_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram14_right.bind (run row8141Orientation.signs 2 0x91748174))).map Grid.toRows)
private def box8141_6_gram36_run0 : Option (Grid 12) := box8141_6_gram36_run0Rows.map Grid.ofRows
private theorem box8141_6_gram36_run0_eq : (box8141_6_gram14_right.bind (run row8141Orientation.signs 2 0x91748174)) = box8141_6_gram36_run0 := by decide +kernel

private theorem box8141_6_gram36_run : box8141_6_gram14_right.bind (run row8141Orientation.signs 2 0x91748174) = box8141_6_gram36_run0 :=
  box8141_6_gram36_run0_eq

private def box8141_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram36_run0 0 0 1 7 (101599454895595) false).map Grid.toRows)
private def box8141_6_gram36_left : Option (Grid 12) := box8141_6_gram36_leftRows.map Grid.ofRows
private theorem box8141_6_gram36_left_eq : splitChild? row8141Orientation.signs box8141_6_gram36_run0 0 0 1 7 (101599454895595) false = box8141_6_gram36_left := by decide +kernel

private def box8141_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_6_gram36_run0 0 0 1 7 (101599454895595) true).map Grid.toRows)
private def box8141_6_gram36_right : Option (Grid 12) := box8141_6_gram36_rightRows.map Grid.ofRows
private theorem box8141_6_gram36_right_eq : splitChild? row8141Orientation.signs box8141_6_gram36_run0 0 0 1 7 (101599454895595) true = box8141_6_gram36_right := by decide +kernel

private def box8141_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram36_left.bind (run row8141Orientation.signs 27 0x52a882a7a2b5a295b2619241217072b6b2a5a285b1738241217072b6b2a5a28582b6b27672407243324021403210b194437140717031))).map Grid.toRows)
private def box8141_6_gram37_run0 : Option (Grid 12) := box8141_6_gram37_run0Rows.map Grid.ofRows
private theorem box8141_6_gram37_run0_eq : (box8141_6_gram36_left.bind (run row8141Orientation.signs 27 0x52a882a7a2b5a295b2619241217072b6b2a5a285b1738241217072b6b2a5a28582b6b27672407243324021403210b194437140717031)) = box8141_6_gram37_run0 := by decide +kernel

private theorem box8141_6_gram37_run : box8141_6_gram36_left.bind (run row8141Orientation.signs 27 0x52a882a7a2b5a295b2619241217072b6b2a5a285b1738241217072b6b2a5a28582b6b27672407243324021403210b194437140717031) = box8141_6_gram37_run0 :=
  box8141_6_gram37_run0_eq

def box8141_6_gram37 : Tree 12 := .close 27 0x52a882a7a2b5a295b2619241217072b6b2a5a285b1738241217072b6b2a5a28582b6b27672407243324021403210b194437140717031
private theorem box8141_6_gram37_checked : box8141_6_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box8141_6_gram37_run (by decide +kernel)

private def box8141_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_6_gram36_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_6_gram38_run0 : Option (Grid 12) := box8141_6_gram38_run0Rows.map Grid.ofRows
private theorem box8141_6_gram38_run0_eq : (box8141_6_gram36_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_6_gram38_run0 := by decide +kernel

private theorem box8141_6_gram38_run : box8141_6_gram36_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_6_gram38_run0 :=
  box8141_6_gram38_run0_eq

def box8141_6_gram38 : Tree 12 := .close 1 0x9071
private theorem box8141_6_gram38_checked : box8141_6_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box8141_6_gram38_run (by decide +kernel)

def box8141_6_gram36 : Tree 12 := .split 2 0x91748174 1 7 (101599454895595) box8141_6_gram37 box8141_6_gram38
private theorem box8141_6_gram36_checked : box8141_6_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram36_run box8141_6_gram36_left_eq box8141_6_gram36_right_eq box8141_6_gram37_checked box8141_6_gram38_checked

def box8141_6_gram14 : Tree 12 := .split 1 0x76b9 1 7 (76006938915360) box8141_6_gram15 box8141_6_gram36
private theorem box8141_6_gram14_checked : box8141_6_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_6_gram14_run box8141_6_gram14_left_eq box8141_6_gram14_right_eq box8141_6_gram15_checked box8141_6_gram36_checked

def box8141_6_gram0 : Tree 12 := .split 13 0xb398839792a5a28585ba87b9a9b8b49872949674a17451424021 1 9 (117530689587940) box8141_6_gram1 box8141_6_gram14
private theorem box8141_6_gram0_checked : box8141_6_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_6_start = true :=
  Tree.checkToFrom_split_eq box8141_6_gram0_run box8141_6_gram0_left_eq box8141_6_gram0_right_eq box8141_6_gram1_checked box8141_6_gram14_checked

def box8141_6 : CoherenceTree 12 := .box box8141_6_gram0

theorem box8141_6_checked : box8141_6.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box8141_6_gram0)
    box8141_6_start_eq box8141_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
