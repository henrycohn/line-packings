module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12313_11_start : Option (Grid 12) := box12313_11_startRows.map Grid.ofRows
private theorem box12313_11_start_eq : (some (angleStart row12313Pattern row12313Cuts (207851678114774, 208221114021707))) = box12313_11_start := by decide +kernel

private def box12313_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_start.bind (run row12313Orientation.signs 4 0x3210a38621303210))).map Grid.toRows)
private def box12313_11_gram0_run0 : Option (Grid 12) := box12313_11_gram0_run0Rows.map Grid.ofRows
private theorem box12313_11_gram0_run0_eq : (box12313_11_start.bind (run row12313Orientation.signs 4 0x3210a38621303210)) = box12313_11_gram0_run0 := by decide +kernel

private theorem box12313_11_gram0_run : box12313_11_start.bind (run row12313Orientation.signs 4 0x3210a38621303210) = box12313_11_gram0_run0 :=
  box12313_11_gram0_run0_eq

private def box12313_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram0_run0 0 0 6 11 (-115052523533645) false).map Grid.toRows)
private def box12313_11_gram0_left : Option (Grid 12) := box12313_11_gram0_leftRows.map Grid.ofRows
private theorem box12313_11_gram0_left_eq : splitChild? row12313Orientation.signs box12313_11_gram0_run0 0 0 6 11 (-115052523533645) false = box12313_11_gram0_left := by decide +kernel

private def box12313_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram0_run0 0 0 6 11 (-115052523533645) true).map Grid.toRows)
private def box12313_11_gram0_right : Option (Grid 12) := box12313_11_gram0_rightRows.map Grid.ofRows
private theorem box12313_11_gram0_right_eq : splitChild? row12313Orientation.signs box12313_11_gram0_run0 0 0 6 11 (-115052523533645) true = box12313_11_gram0_right := by decide +kernel

private def box12313_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram0_left.bind (run row12313Orientation.signs 15 0x2130a386a37632b863b7a7b6b286b682829564ba85b692b682b6b386b976))).map Grid.toRows)
private def box12313_11_gram1_run0 : Option (Grid 12) := box12313_11_gram1_run0Rows.map Grid.ofRows
private theorem box12313_11_gram1_run0_eq : (box12313_11_gram0_left.bind (run row12313Orientation.signs 15 0x2130a386a37632b863b7a7b6b286b682829564ba85b692b682b6b386b976)) = box12313_11_gram1_run0 := by decide +kernel

private theorem box12313_11_gram1_run : box12313_11_gram0_left.bind (run row12313Orientation.signs 15 0x2130a386a37632b863b7a7b6b286b682829564ba85b692b682b6b386b976) = box12313_11_gram1_run0 :=
  box12313_11_gram1_run0_eq

private def box12313_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram1_run0 0 0 9 11 (-82264878535737) false).map Grid.toRows)
private def box12313_11_gram1_left : Option (Grid 12) := box12313_11_gram1_leftRows.map Grid.ofRows
private theorem box12313_11_gram1_left_eq : splitChild? row12313Orientation.signs box12313_11_gram1_run0 0 0 9 11 (-82264878535737) false = box12313_11_gram1_left := by decide +kernel

private def box12313_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram1_run0 0 0 9 11 (-82264878535737) true).map Grid.toRows)
private def box12313_11_gram1_right : Option (Grid 12) := box12313_11_gram1_rightRows.map Grid.ofRows
private theorem box12313_11_gram1_right_eq : splitChild? row12313Orientation.signs box12313_11_gram1_run0 0 0 9 11 (-82264878535737) true = box12313_11_gram1_right := by decide +kernel

private def box12313_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram1_left.bind (run row12313Orientation.signs 23 0x432121304310321032a943b7a397a7b674b6b4a674a64296a964b692402164b942b993b892b6b496b29621303210))).map Grid.toRows)
private def box12313_11_gram2_run0 : Option (Grid 12) := box12313_11_gram2_run0Rows.map Grid.ofRows
private theorem box12313_11_gram2_run0_eq : (box12313_11_gram1_left.bind (run row12313Orientation.signs 23 0x432121304310321032a943b7a397a7b674b6b4a674a64296a964b692402164b942b993b892b6b496b29621303210)) = box12313_11_gram2_run0 := by decide +kernel

private theorem box12313_11_gram2_run : box12313_11_gram1_left.bind (run row12313Orientation.signs 23 0x432121304310321032a943b7a397a7b674b6b4a674a64296a964b692402164b942b993b892b6b496b29621303210) = box12313_11_gram2_run0 :=
  box12313_11_gram2_run0_eq

def box12313_11_gram2 : Tree 12 := .close 23 0x432121304310321032a943b7a397a7b674b6b4a674a64296a964b692402164b942b993b892b6b496b29621303210
private theorem box12313_11_gram2_checked : box12313_11_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram2_run (by decide +kernel)

private def box12313_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram1_right.bind (run row12313Orientation.signs 32 0x816381a26382a142863242513241613021305120321032b84296b286a28650868295436561a486b26082a1425142a132213085b964b965b853b832b84296b2868295b985928585b964b93210))).map Grid.toRows)
private def box12313_11_gram3_run0 : Option (Grid 12) := box12313_11_gram3_run0Rows.map Grid.ofRows
private theorem box12313_11_gram3_run0_eq : (box12313_11_gram1_right.bind (run row12313Orientation.signs 32 0x816381a26382a142863242513241613021305120321032b84296b286a28650868295436561a486b26082a1425142a132213085b964b965b853b832b84296b2868295b985928585b964b93210)) = box12313_11_gram3_run0 := by decide +kernel

private def box12313_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram3_run0.bind (run row12313Orientation.signs 6 0x816381a26382a14286324251))).map Grid.toRows)
private def box12313_11_gram3_run32 : Option (Grid 12) := box12313_11_gram3_run32Rows.map Grid.ofRows
private theorem box12313_11_gram3_run32_eq : (box12313_11_gram3_run0.bind (run row12313Orientation.signs 6 0x816381a26382a14286324251)) = box12313_11_gram3_run32 := by decide +kernel

private theorem box12313_11_gram3_run : box12313_11_gram1_right.bind (run row12313Orientation.signs 38 0x816381a26382a142863242513241613021305120321032b84296b286a28650868295436561a486b26082a1425142a132213085b964b965b853b832b84296b2868295b985928585b964b93210) = box12313_11_gram3_run32 :=
  run_from_eq row12313Orientation.signs 32 6 0x816381a26382a142863242513241613021305120321032b84296b286a28650868295436561a486b26082a1425142a132213085b964b965b853b832b84296b2868295b985928585b964b93210 box12313_11_gram3_run0_eq (box12313_11_gram3_run32_eq)

def box12313_11_gram3 : Tree 12 := .close 38 0x816381a26382a142863242513241613021305120321032b84296b286a28650868295436561a486b26082a1425142a132213085b964b965b853b832b84296b2868295b985928585b964b93210
private theorem box12313_11_gram3_checked : box12313_11_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram3_run (by decide +kernel)

def box12313_11_gram1 : Tree 12 := .split 15 0x2130a386a37632b863b7a7b6b286b682829564ba85b692b682b6b386b976 9 11 (-82264878535737) box12313_11_gram2 box12313_11_gram3
private theorem box12313_11_gram1_checked : box12313_11_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram1_run box12313_11_gram1_left_eq box12313_11_gram1_right_eq box12313_11_gram2_checked box12313_11_gram3_checked

private theorem box12313_11_gram4_run : box12313_11_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_11_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_11_gram0_right

private def box12313_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram0_right 0 0 9 11 (-113624103092562) false).map Grid.toRows)
private def box12313_11_gram4_left : Option (Grid 12) := box12313_11_gram4_leftRows.map Grid.ofRows
private theorem box12313_11_gram4_left_eq : splitChild? row12313Orientation.signs box12313_11_gram0_right 0 0 9 11 (-113624103092562) false = box12313_11_gram4_left := by decide +kernel

private def box12313_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram0_right 0 0 9 11 (-113624103092562) true).map Grid.toRows)
private def box12313_11_gram4_right : Option (Grid 12) := box12313_11_gram4_rightRows.map Grid.ofRows
private theorem box12313_11_gram4_right_eq : splitChild? row12313Orientation.signs box12313_11_gram0_right 0 0 9 11 (-113624103092562) true = box12313_11_gram4_right := by decide +kernel

private def box12313_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram4_left.bind (run row12313Orientation.signs 21 0x43b72130321074a6213064b932a993b8b974a3b7b49774a6a7b974b964b9b398a9b7b397b19792b692b5))).map Grid.toRows)
private def box12313_11_gram5_run0 : Option (Grid 12) := box12313_11_gram5_run0Rows.map Grid.ofRows
private theorem box12313_11_gram5_run0_eq : (box12313_11_gram4_left.bind (run row12313Orientation.signs 21 0x43b72130321074a6213064b932a993b8b974a3b7b49774a6a7b974b964b9b398a9b7b397b19792b692b5)) = box12313_11_gram5_run0 := by decide +kernel

private theorem box12313_11_gram5_run : box12313_11_gram4_left.bind (run row12313Orientation.signs 21 0x43b72130321074a6213064b932a993b8b974a3b7b49774a6a7b974b964b9b398a9b7b397b19792b692b5) = box12313_11_gram5_run0 :=
  box12313_11_gram5_run0_eq

private def box12313_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram5_run0 0 0 6 11 (-70274246969372) false).map Grid.toRows)
private def box12313_11_gram5_left : Option (Grid 12) := box12313_11_gram5_leftRows.map Grid.ofRows
private theorem box12313_11_gram5_left_eq : splitChild? row12313Orientation.signs box12313_11_gram5_run0 0 0 6 11 (-70274246969372) false = box12313_11_gram5_left := by decide +kernel

private def box12313_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram5_run0 0 0 6 11 (-70274246969372) true).map Grid.toRows)
private def box12313_11_gram5_right : Option (Grid 12) := box12313_11_gram5_rightRows.map Grid.ofRows
private theorem box12313_11_gram5_right_eq : splitChild? row12313Orientation.signs box12313_11_gram5_run0 0 0 6 11 (-70274246969372) true = box12313_11_gram5_right := by decide +kernel

private def box12313_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram5_left.bind (run row12313Orientation.signs 12 0x32412130321043b7b49774a64296213064b932a9a9b692b6))).map Grid.toRows)
private def box12313_11_gram6_run0 : Option (Grid 12) := box12313_11_gram6_run0Rows.map Grid.ofRows
private theorem box12313_11_gram6_run0_eq : (box12313_11_gram5_left.bind (run row12313Orientation.signs 12 0x32412130321043b7b49774a64296213064b932a9a9b692b6)) = box12313_11_gram6_run0 := by decide +kernel

private theorem box12313_11_gram6_run : box12313_11_gram5_left.bind (run row12313Orientation.signs 12 0x32412130321043b7b49774a64296213064b932a9a9b692b6) = box12313_11_gram6_run0 :=
  box12313_11_gram6_run0_eq

def box12313_11_gram6 : Tree 12 := .close 12 0x32412130321043b7b49774a64296213064b932a9a9b692b6
private theorem box12313_11_gram6_checked : box12313_11_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram6_run (by decide +kernel)

private def box12313_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram5_right.bind (run row12313Orientation.signs 30 0x321032a882b621b6b186b295b1a461a492a361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210))).map Grid.toRows)
private def box12313_11_gram7_run0 : Option (Grid 12) := box12313_11_gram7_run0Rows.map Grid.ofRows
private theorem box12313_11_gram7_run0_eq : (box12313_11_gram5_right.bind (run row12313Orientation.signs 30 0x321032a882b621b6b186b295b1a461a492a361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210)) = box12313_11_gram7_run0 := by decide +kernel

private theorem box12313_11_gram7_run : box12313_11_gram5_right.bind (run row12313Orientation.signs 30 0x321032a882b621b6b186b295b1a461a492a361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210) = box12313_11_gram7_run0 :=
  box12313_11_gram7_run0_eq

def box12313_11_gram7 : Tree 12 := .close 30 0x321032a882b621b6b186b295b1a461a492a361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210
private theorem box12313_11_gram7_checked : box12313_11_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram7_run (by decide +kernel)

def box12313_11_gram5 : Tree 12 := .split 21 0x43b72130321074a6213064b932a993b8b974a3b7b49774a6a7b974b964b9b398a9b7b397b19792b692b5 6 11 (-70274246969372) box12313_11_gram6 box12313_11_gram7
private theorem box12313_11_gram5_checked : box12313_11_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram5_run box12313_11_gram5_left_eq box12313_11_gram5_right_eq box12313_11_gram6_checked box12313_11_gram7_checked

private theorem box12313_11_gram8_run : box12313_11_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_11_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_11_gram4_right

private def box12313_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram4_right 0 0 6 11 (-70274246969372) false).map Grid.toRows)
private def box12313_11_gram8_left : Option (Grid 12) := box12313_11_gram8_leftRows.map Grid.ofRows
private theorem box12313_11_gram8_left_eq : splitChild? row12313Orientation.signs box12313_11_gram4_right 0 0 6 11 (-70274246969372) false = box12313_11_gram8_left := by decide +kernel

private def box12313_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram4_right 0 0 6 11 (-70274246969372) true).map Grid.toRows)
private def box12313_11_gram8_right : Option (Grid 12) := box12313_11_gram8_rightRows.map Grid.ofRows
private theorem box12313_11_gram8_right_eq : splitChild? row12313Orientation.signs box12313_11_gram4_right 0 0 6 11 (-70274246969372) true = box12313_11_gram8_right := by decide +kernel

private def box12313_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_11_gram9_run0 : Option (Grid 12) := box12313_11_gram9_run0Rows.map Grid.ofRows
private theorem box12313_11_gram9_run0_eq : (box12313_11_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_11_gram9_run0 := by decide +kernel

private theorem box12313_11_gram9_run : box12313_11_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_11_gram9_run0 :=
  box12313_11_gram9_run0_eq

private def box12313_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram9_run0 0 0 9 11 (-69560036748830) false).map Grid.toRows)
private def box12313_11_gram9_left : Option (Grid 12) := box12313_11_gram9_leftRows.map Grid.ofRows
private theorem box12313_11_gram9_left_eq : splitChild? row12313Orientation.signs box12313_11_gram9_run0 0 0 9 11 (-69560036748830) false = box12313_11_gram9_left := by decide +kernel

private def box12313_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram9_run0 0 0 9 11 (-69560036748830) true).map Grid.toRows)
private def box12313_11_gram9_right : Option (Grid 12) := box12313_11_gram9_rightRows.map Grid.ofRows
private theorem box12313_11_gram9_right_eq : splitChild? row12313Orientation.signs box12313_11_gram9_run0 0 0 9 11 (-69560036748830) true = box12313_11_gram9_right := by decide +kernel

private theorem box12313_11_gram10_run : box12313_11_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_11_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_11_gram9_left

private def box12313_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram9_left 0 0 6 11 (-92663385251509) false).map Grid.toRows)
private def box12313_11_gram10_left : Option (Grid 12) := box12313_11_gram10_leftRows.map Grid.ofRows
private theorem box12313_11_gram10_left_eq : splitChild? row12313Orientation.signs box12313_11_gram9_left 0 0 6 11 (-92663385251509) false = box12313_11_gram10_left := by decide +kernel

private def box12313_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram9_left 0 0 6 11 (-92663385251509) true).map Grid.toRows)
private def box12313_11_gram10_right : Option (Grid 12) := box12313_11_gram10_rightRows.map Grid.ofRows
private theorem box12313_11_gram10_right_eq : splitChild? row12313Orientation.signs box12313_11_gram9_left 0 0 6 11 (-92663385251509) true = box12313_11_gram10_right := by decide +kernel

private def box12313_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386))).map Grid.toRows)
private def box12313_11_gram11_run0 : Option (Grid 12) := box12313_11_gram11_run0Rows.map Grid.ofRows
private theorem box12313_11_gram11_run0_eq : (box12313_11_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386)) = box12313_11_gram11_run0 := by decide +kernel

private theorem box12313_11_gram11_run : box12313_11_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386) = box12313_11_gram11_run0 :=
  box12313_11_gram11_run0_eq

private def box12313_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram11_run0 0 0 9 11 (-91592069920696) false).map Grid.toRows)
private def box12313_11_gram11_left : Option (Grid 12) := box12313_11_gram11_leftRows.map Grid.ofRows
private theorem box12313_11_gram11_left_eq : splitChild? row12313Orientation.signs box12313_11_gram11_run0 0 0 9 11 (-91592069920696) false = box12313_11_gram11_left := by decide +kernel

private def box12313_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram11_run0 0 0 9 11 (-91592069920696) true).map Grid.toRows)
private def box12313_11_gram11_right : Option (Grid 12) := box12313_11_gram11_rightRows.map Grid.ofRows
private theorem box12313_11_gram11_right_eq : splitChild? row12313Orientation.signs box12313_11_gram11_run0 0 0 9 11 (-91592069920696) true = box12313_11_gram11_right := by decide +kernel

private def box12313_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6))).map Grid.toRows)
private def box12313_11_gram12_run0 : Option (Grid 12) := box12313_11_gram12_run0Rows.map Grid.ofRows
private theorem box12313_11_gram12_run0_eq : (box12313_11_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6)) = box12313_11_gram12_run0 := by decide +kernel

private theorem box12313_11_gram12_run : box12313_11_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6) = box12313_11_gram12_run0 :=
  box12313_11_gram12_run0_eq

def box12313_11_gram12 : Tree 12 := .close 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6
private theorem box12313_11_gram12_checked : box12313_11_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram12_run (by decide +kernel)

private def box12313_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram11_right.bind (run row12313Orientation.signs 10 0x21303210213053b832b84296829585b974b964b9))).map Grid.toRows)
private def box12313_11_gram13_run0 : Option (Grid 12) := box12313_11_gram13_run0Rows.map Grid.ofRows
private theorem box12313_11_gram13_run0_eq : (box12313_11_gram11_right.bind (run row12313Orientation.signs 10 0x21303210213053b832b84296829585b974b964b9)) = box12313_11_gram13_run0 := by decide +kernel

private theorem box12313_11_gram13_run : box12313_11_gram11_right.bind (run row12313Orientation.signs 10 0x21303210213053b832b84296829585b974b964b9) = box12313_11_gram13_run0 :=
  box12313_11_gram13_run0_eq

private def box12313_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram13_run0 0 0 6 11 (-103857954392577) false).map Grid.toRows)
private def box12313_11_gram13_left : Option (Grid 12) := box12313_11_gram13_leftRows.map Grid.ofRows
private theorem box12313_11_gram13_left_eq : splitChild? row12313Orientation.signs box12313_11_gram13_run0 0 0 6 11 (-103857954392577) false = box12313_11_gram13_left := by decide +kernel

private def box12313_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram13_run0 0 0 6 11 (-103857954392577) true).map Grid.toRows)
private def box12313_11_gram13_right : Option (Grid 12) := box12313_11_gram13_rightRows.map Grid.ofRows
private theorem box12313_11_gram13_right_eq : splitChild? row12313Orientation.signs box12313_11_gram13_run0 0 0 6 11 (-103857954392577) true = box12313_11_gram13_right := by decide +kernel

private def box12313_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210))).map Grid.toRows)
private def box12313_11_gram14_run0 : Option (Grid 12) := box12313_11_gram14_run0Rows.map Grid.ofRows
private theorem box12313_11_gram14_run0_eq : (box12313_11_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210)) = box12313_11_gram14_run0 := by decide +kernel

private def box12313_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2))).map Grid.toRows)
private def box12313_11_gram14_run32 : Option (Grid 12) := box12313_11_gram14_run32Rows.map Grid.ofRows
private theorem box12313_11_gram14_run32_eq : (box12313_11_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2)) = box12313_11_gram14_run32 := by decide +kernel

private theorem box12313_11_gram14_run : box12313_11_gram13_left.bind (run row12313Orientation.signs 35 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210) = box12313_11_gram14_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210 box12313_11_gram14_run0_eq (box12313_11_gram14_run32_eq)

def box12313_11_gram14 : Tree 12 := .close 35 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210
private theorem box12313_11_gram14_checked : box12313_11_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram14_run (by decide +kernel)

private def box12313_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram13_right.bind (run row12313Orientation.signs 7 0x40313210437574a6a7b692b672b6))).map Grid.toRows)
private def box12313_11_gram15_run0 : Option (Grid 12) := box12313_11_gram15_run0Rows.map Grid.ofRows
private theorem box12313_11_gram15_run0_eq : (box12313_11_gram13_right.bind (run row12313Orientation.signs 7 0x40313210437574a6a7b692b672b6)) = box12313_11_gram15_run0 := by decide +kernel

private theorem box12313_11_gram15_run : box12313_11_gram13_right.bind (run row12313Orientation.signs 7 0x40313210437574a6a7b692b672b6) = box12313_11_gram15_run0 :=
  box12313_11_gram15_run0_eq

private def box12313_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram15_run0 0 0 9 11 (-80576053334763) false).map Grid.toRows)
private def box12313_11_gram15_left : Option (Grid 12) := box12313_11_gram15_leftRows.map Grid.ofRows
private theorem box12313_11_gram15_left_eq : splitChild? row12313Orientation.signs box12313_11_gram15_run0 0 0 9 11 (-80576053334763) false = box12313_11_gram15_left := by decide +kernel

private def box12313_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram15_run0 0 0 9 11 (-80576053334763) true).map Grid.toRows)
private def box12313_11_gram15_right : Option (Grid 12) := box12313_11_gram15_rightRows.map Grid.ofRows
private theorem box12313_11_gram15_right_eq : splitChild? row12313Orientation.signs box12313_11_gram15_run0 0 0 9 11 (-80576053334763) true = box12313_11_gram15_right := by decide +kernel

private def box12313_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram15_left.bind (run row12313Orientation.signs 32 0x31a2a382a342a1424271324121304310321032b8a3b7b39772b64296a276b29582957295437540312130431085b975b974b964b993b832b897b692b6b29540314310))).map Grid.toRows)
private def box12313_11_gram16_run0 : Option (Grid 12) := box12313_11_gram16_run0Rows.map Grid.ofRows
private theorem box12313_11_gram16_run0_eq : (box12313_11_gram15_left.bind (run row12313Orientation.signs 32 0x31a2a382a342a1424271324121304310321032b8a3b7b39772b64296a276b29582957295437540312130431085b975b974b964b993b832b897b692b6b29540314310)) = box12313_11_gram16_run0 := by decide +kernel

private def box12313_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram16_run0.bind (run row12313Orientation.signs 1 0x31a2))).map Grid.toRows)
private def box12313_11_gram16_run32 : Option (Grid 12) := box12313_11_gram16_run32Rows.map Grid.ofRows
private theorem box12313_11_gram16_run32_eq : (box12313_11_gram16_run0.bind (run row12313Orientation.signs 1 0x31a2)) = box12313_11_gram16_run32 := by decide +kernel

private theorem box12313_11_gram16_run : box12313_11_gram15_left.bind (run row12313Orientation.signs 33 0x31a2a382a342a1424271324121304310321032b8a3b7b39772b64296a276b29582957295437540312130431085b975b974b964b993b832b897b692b6b29540314310) = box12313_11_gram16_run32 :=
  run_from_eq row12313Orientation.signs 32 1 0x31a2a382a342a1424271324121304310321032b8a3b7b39772b64296a276b29582957295437540312130431085b975b974b964b993b832b897b692b6b29540314310 box12313_11_gram16_run0_eq (box12313_11_gram16_run32_eq)

def box12313_11_gram16 : Tree 12 := .close 33 0x31a2a382a342a1424271324121304310321032b8a3b7b39772b64296a276b29582957295437540312130431085b975b974b964b993b832b897b692b6b29540314310
private theorem box12313_11_gram16_checked : box12313_11_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram16_run (by decide +kernel)

private def box12313_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram15_right.bind (run row12313Orientation.signs 23 0xa0949052a0425042403142a04310a0865086a07643756082a0424031431086b985b975b965b9a9b797b640314310))).map Grid.toRows)
private def box12313_11_gram17_run0 : Option (Grid 12) := box12313_11_gram17_run0Rows.map Grid.ofRows
private theorem box12313_11_gram17_run0_eq : (box12313_11_gram15_right.bind (run row12313Orientation.signs 23 0xa0949052a0425042403142a04310a0865086a07643756082a0424031431086b985b975b965b9a9b797b640314310)) = box12313_11_gram17_run0 := by decide +kernel

private theorem box12313_11_gram17_run : box12313_11_gram15_right.bind (run row12313Orientation.signs 23 0xa0949052a0425042403142a04310a0865086a07643756082a0424031431086b985b975b965b9a9b797b640314310) = box12313_11_gram17_run0 :=
  box12313_11_gram17_run0_eq

def box12313_11_gram17 : Tree 12 := .close 23 0xa0949052a0425042403142a04310a0865086a07643756082a0424031431086b985b975b965b9a9b797b640314310
private theorem box12313_11_gram17_checked : box12313_11_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram17_run (by decide +kernel)

def box12313_11_gram15 : Tree 12 := .split 7 0x40313210437574a6a7b692b672b6 9 11 (-80576053334763) box12313_11_gram16 box12313_11_gram17
private theorem box12313_11_gram15_checked : box12313_11_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram15_run box12313_11_gram15_left_eq box12313_11_gram15_right_eq box12313_11_gram16_checked box12313_11_gram17_checked

def box12313_11_gram13 : Tree 12 := .split 10 0x21303210213053b832b84296829585b974b964b9 6 11 (-103857954392577) box12313_11_gram14 box12313_11_gram15
private theorem box12313_11_gram13_checked : box12313_11_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram13_run box12313_11_gram13_left_eq box12313_11_gram13_right_eq box12313_11_gram14_checked box12313_11_gram15_checked

def box12313_11_gram11 : Tree 12 := .split 5 0xb295a7b692b682b6b386 9 11 (-91592069920696) box12313_11_gram12 box12313_11_gram13
private theorem box12313_11_gram11_checked : box12313_11_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram11_run box12313_11_gram11_left_eq box12313_11_gram11_right_eq box12313_11_gram12_checked box12313_11_gram13_checked

private def box12313_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6))).map Grid.toRows)
private def box12313_11_gram18_run0 : Option (Grid 12) := box12313_11_gram18_run0Rows.map Grid.ofRows
private theorem box12313_11_gram18_run0_eq : (box12313_11_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6)) = box12313_11_gram18_run0 := by decide +kernel

private theorem box12313_11_gram18_run : box12313_11_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6) = box12313_11_gram18_run0 :=
  box12313_11_gram18_run0_eq

private def box12313_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram18_run0 0 0 9 11 (-91592069920696) false).map Grid.toRows)
private def box12313_11_gram18_left : Option (Grid 12) := box12313_11_gram18_leftRows.map Grid.ofRows
private theorem box12313_11_gram18_left_eq : splitChild? row12313Orientation.signs box12313_11_gram18_run0 0 0 9 11 (-91592069920696) false = box12313_11_gram18_left := by decide +kernel

private def box12313_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram18_run0 0 0 9 11 (-91592069920696) true).map Grid.toRows)
private def box12313_11_gram18_right : Option (Grid 12) := box12313_11_gram18_rightRows.map Grid.ofRows
private theorem box12313_11_gram18_right_eq : splitChild? row12313Orientation.signs box12313_11_gram18_run0 0 0 9 11 (-91592069920696) true = box12313_11_gram18_right := by decide +kernel

private def box12313_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram18_left.bind (run row12313Orientation.signs 12 0x21303210213032a84296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_11_gram19_run0 : Option (Grid 12) := box12313_11_gram19_run0Rows.map Grid.ofRows
private theorem box12313_11_gram19_run0_eq : (box12313_11_gram18_left.bind (run row12313Orientation.signs 12 0x21303210213032a84296b295829585b964b9a3b7b39792b6)) = box12313_11_gram19_run0 := by decide +kernel

private theorem box12313_11_gram19_run : box12313_11_gram18_left.bind (run row12313Orientation.signs 12 0x21303210213032a84296b295829585b964b9a3b7b39792b6) = box12313_11_gram19_run0 :=
  box12313_11_gram19_run0_eq

private def box12313_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram19_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12313_11_gram19_left : Option (Grid 12) := box12313_11_gram19_leftRows.map Grid.ofRows
private theorem box12313_11_gram19_left_eq : splitChild? row12313Orientation.signs box12313_11_gram19_run0 0 0 6 11 (-81468816110441) false = box12313_11_gram19_left := by decide +kernel

private def box12313_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram19_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12313_11_gram19_right : Option (Grid 12) := box12313_11_gram19_rightRows.map Grid.ofRows
private theorem box12313_11_gram19_right_eq : splitChild? row12313Orientation.signs box12313_11_gram19_run0 0 0 6 11 (-81468816110441) true = box12313_11_gram19_right := by decide +kernel

private def box12313_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram19_left.bind (run row12313Orientation.signs 32 0x7142427172617451213061205120321032a85086a27661a4718381a260826072a1425142a132a3212130321032a887b6a2b672b642b687a6b4a674a64296b295a142213072ba65b964b932a8a3b7a7b6a2b692b682b63210))).map Grid.toRows)
private def box12313_11_gram20_run0 : Option (Grid 12) := box12313_11_gram20_run0Rows.map Grid.ofRows
private theorem box12313_11_gram20_run0_eq : (box12313_11_gram19_left.bind (run row12313Orientation.signs 32 0x7142427172617451213061205120321032a85086a27661a4718381a260826072a1425142a132a3212130321032a887b6a2b672b642b687a6b4a674a64296b295a142213072ba65b964b932a8a3b7a7b6a2b692b682b63210)) = box12313_11_gram20_run0 := by decide +kernel

private def box12313_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram20_run0.bind (run row12313Orientation.signs 12 0x7142427172617451213061205120321032a85086a27661a4))).map Grid.toRows)
private def box12313_11_gram20_run32 : Option (Grid 12) := box12313_11_gram20_run32Rows.map Grid.ofRows
private theorem box12313_11_gram20_run32_eq : (box12313_11_gram20_run0.bind (run row12313Orientation.signs 12 0x7142427172617451213061205120321032a85086a27661a4)) = box12313_11_gram20_run32 := by decide +kernel

private theorem box12313_11_gram20_run : box12313_11_gram19_left.bind (run row12313Orientation.signs 44 0x7142427172617451213061205120321032a85086a27661a4718381a260826072a1425142a132a3212130321032a887b6a2b672b642b687a6b4a674a64296b295a142213072ba65b964b932a8a3b7a7b6a2b692b682b63210) = box12313_11_gram20_run32 :=
  run_from_eq row12313Orientation.signs 32 12 0x7142427172617451213061205120321032a85086a27661a4718381a260826072a1425142a132a3212130321032a887b6a2b672b642b687a6b4a674a64296b295a142213072ba65b964b932a8a3b7a7b6a2b692b682b63210 box12313_11_gram20_run0_eq (box12313_11_gram20_run32_eq)

def box12313_11_gram20 : Tree 12 := .close 44 0x7142427172617451213061205120321032a85086a27661a4718381a260826072a1425142a132a3212130321032a887b6a2b672b642b687a6b4a674a64296b295a142213072ba65b964b932a8a3b7a7b6a2b692b682b63210
private theorem box12313_11_gram20_checked : box12313_11_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram20_run (by decide +kernel)

private def box12313_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram19_right.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4718381a2a142a132a3212130321087b672b687a6a142213072ba86b932a8a3b7a7b6a2b6))).map Grid.toRows)
private def box12313_11_gram21_run0 : Option (Grid 12) := box12313_11_gram21_run0Rows.map Grid.ofRows
private theorem box12313_11_gram21_run0_eq : (box12313_11_gram19_right.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4718381a2a142a132a3212130321087b672b687a6a142213072ba86b932a8a3b7a7b6a2b6)) = box12313_11_gram21_run0 := by decide +kernel

private theorem box12313_11_gram21_run : box12313_11_gram19_right.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4718381a2a142a132a3212130321087b672b687a6a142213072ba86b932a8a3b7a7b6a2b6) = box12313_11_gram21_run0 :=
  box12313_11_gram21_run0_eq

def box12313_11_gram21 : Tree 12 := .close 23 0x321032a8a276217661a4718381a2a142a132a3212130321087b672b687a6a142213072ba86b932a8a3b7a7b6a2b6
private theorem box12313_11_gram21_checked : box12313_11_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram21_run (by decide +kernel)

def box12313_11_gram19 : Tree 12 := .split 12 0x21303210213032a84296b295829585b964b9a3b7b39792b6 6 11 (-81468816110441) box12313_11_gram20 box12313_11_gram21
private theorem box12313_11_gram19_checked : box12313_11_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram19_run box12313_11_gram19_left_eq box12313_11_gram19_right_eq box12313_11_gram20_checked box12313_11_gram21_checked

private def box12313_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9))).map Grid.toRows)
private def box12313_11_gram22_run0 : Option (Grid 12) := box12313_11_gram22_run0Rows.map Grid.ofRows
private theorem box12313_11_gram22_run0_eq : (box12313_11_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9)) = box12313_11_gram22_run0 := by decide +kernel

private theorem box12313_11_gram22_run : box12313_11_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9) = box12313_11_gram22_run0 :=
  box12313_11_gram22_run0_eq

private def box12313_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram22_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12313_11_gram22_left : Option (Grid 12) := box12313_11_gram22_leftRows.map Grid.ofRows
private theorem box12313_11_gram22_left_eq : splitChild? row12313Orientation.signs box12313_11_gram22_run0 0 0 6 11 (-81468816110441) false = box12313_11_gram22_left := by decide +kernel

private def box12313_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_11_gram22_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12313_11_gram22_right : Option (Grid 12) := box12313_11_gram22_rightRows.map Grid.ofRows
private theorem box12313_11_gram22_right_eq : splitChild? row12313Orientation.signs box12313_11_gram22_run0 0 0 6 11 (-81468816110441) true = box12313_11_gram22_right := by decide +kernel

private def box12313_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram22_left.bind (run row12313Orientation.signs 32 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a197519791a45194a0825142a04121303210a19791a421303210a19797a691a432a8a197a9b6a8b64296213086b964b932a8a9b7a3b763b7a7b697b692b682b672b6b386))).map Grid.toRows)
private def box12313_11_gram23_run0 : Option (Grid 12) := box12313_11_gram23_run0Rows.map Grid.ofRows
private theorem box12313_11_gram23_run0_eq : (box12313_11_gram22_left.bind (run row12313Orientation.signs 32 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a197519791a45194a0825142a04121303210a19791a421303210a19797a691a432a8a197a9b6a8b64296213086b964b932a8a9b7a3b763b7a7b697b692b682b672b6b386)) = box12313_11_gram23_run0 := by decide +kernel

private def box12313_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram23_run0.bind (run row12313Orientation.signs 25 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a1975197))).map Grid.toRows)
private def box12313_11_gram23_run32 : Option (Grid 12) := box12313_11_gram23_run32Rows.map Grid.ofRows
private theorem box12313_11_gram23_run32_eq : (box12313_11_gram23_run0.bind (run row12313Orientation.signs 25 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a1975197)) = box12313_11_gram23_run32 := by decide +kernel

private theorem box12313_11_gram23_run : box12313_11_gram22_left.bind (run row12313Orientation.signs 57 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a197519791a45194a0825142a04121303210a19791a421303210a19797a691a432a8a197a9b6a8b64296213086b964b932a8a9b7a3b763b7a7b697b692b682b672b6b386) = box12313_11_gram23_run32 :=
  run_from_eq row12313Orientation.signs 32 25 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a197519791a45194a0825142a04121303210a19791a421303210a19797a691a432a8a197a9b6a8b64296213086b964b932a8a9b7a3b763b7a7b697b692b682b672b6b386 box12313_11_gram23_run0_eq (box12313_11_gram23_run32_eq)

def box12313_11_gram23 : Tree 12 := .close 57 0x321032a8a296219661a4a1949152514292616130213032a8a29691a461a46082a1429271725142512130321060a8a197519791a45194a0825142a04121303210a19791a421303210a19797a691a432a8a197a9b6a8b64296213086b964b932a8a9b7a3b763b7a7b697b692b682b672b6b386
private theorem box12313_11_gram23_checked : box12313_11_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box12313_11_gram23_run (by decide +kernel)

private def box12313_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram22_right.bind (run row12313Orientation.signs 32 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a451a2514221303210a19797a6a596429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b672b6))).map Grid.toRows)
private def box12313_11_gram24_run0 : Option (Grid 12) := box12313_11_gram24_run0Rows.map Grid.ofRows
private theorem box12313_11_gram24_run0_eq : (box12313_11_gram22_right.bind (run row12313Orientation.signs 32 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a451a2514221303210a19797a6a596429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b672b6)) = box12313_11_gram24_run0 := by decide +kernel

private def box12313_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram24_run0.bind (run row12313Orientation.signs 21 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a4))).map Grid.toRows)
private def box12313_11_gram24_run32 : Option (Grid 12) := box12313_11_gram24_run32Rows.map Grid.ofRows
private theorem box12313_11_gram24_run32_eq : (box12313_11_gram24_run0.bind (run row12313Orientation.signs 21 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a4)) = box12313_11_gram24_run32 := by decide +kernel

private theorem box12313_11_gram24_run : box12313_11_gram22_right.bind (run row12313Orientation.signs 53 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a451a2514221303210a19797a6a596429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b672b6) = box12313_11_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 21 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a451a2514221303210a19797a6a596429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b672b6 box12313_11_gram24_run0_eq (box12313_11_gram24_run32_eq)

def box12313_11_gram24 : Tree 12 := .close 53 0x615251422130321032a85197a29691a461a4a194519491a2a142927121303210a19742a57295917591a451a2514221303210a19797a6a596429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b672b6
private theorem box12313_11_gram24_checked : box12313_11_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram24_run (by decide +kernel)

def box12313_11_gram22 : Tree 12 := .split 4 0x87a6829586b985b9 6 11 (-81468816110441) box12313_11_gram23 box12313_11_gram24
private theorem box12313_11_gram22_checked : box12313_11_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram22_run box12313_11_gram22_left_eq box12313_11_gram22_right_eq box12313_11_gram23_checked box12313_11_gram24_checked

def box12313_11_gram18 : Tree 12 := .split 2 0xa7b692b6 9 11 (-91592069920696) box12313_11_gram19 box12313_11_gram22
private theorem box12313_11_gram18_checked : box12313_11_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram18_run box12313_11_gram18_left_eq box12313_11_gram18_right_eq box12313_11_gram19_checked box12313_11_gram22_checked

def box12313_11_gram10 : Tree 12 := .split 0 0x0 6 11 (-92663385251509) box12313_11_gram11 box12313_11_gram18
private theorem box12313_11_gram10_checked : box12313_11_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram10_run box12313_11_gram10_left_eq box12313_11_gram10_right_eq box12313_11_gram11_checked box12313_11_gram18_checked

private def box12313_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram9_right.bind (run row12313Orientation.signs 4 0xb98585b9b98585b9))).map Grid.toRows)
private def box12313_11_gram25_run0 : Option (Grid 12) := box12313_11_gram25_run0Rows.map Grid.ofRows
private theorem box12313_11_gram25_run0_eq : (box12313_11_gram9_right.bind (run row12313Orientation.signs 4 0xb98585b9b98585b9)) = box12313_11_gram25_run0 := by decide +kernel

private theorem box12313_11_gram25_run : box12313_11_gram9_right.bind (run row12313Orientation.signs 4 0xb98585b9b98585b9) = box12313_11_gram25_run0 :=
  box12313_11_gram25_run0_eq

def box12313_11_gram25 : Tree 12 := .close 4 0xb98585b9b98585b9
private theorem box12313_11_gram25_checked : box12313_11_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram25_run (by decide +kernel)

def box12313_11_gram9 : Tree 12 := .split 1 0xb386 9 11 (-69560036748830) box12313_11_gram10 box12313_11_gram25
private theorem box12313_11_gram9_checked : box12313_11_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_11_gram9_run box12313_11_gram9_left_eq box12313_11_gram9_right_eq box12313_11_gram10_checked box12313_11_gram25_checked

private def box12313_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_11_gram8_right.bind (run row12313Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_11_gram26_run0 : Option (Grid 12) := box12313_11_gram26_run0Rows.map Grid.ofRows
private theorem box12313_11_gram26_run0_eq : (box12313_11_gram8_right.bind (run row12313Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6)) = box12313_11_gram26_run0 := by decide +kernel

private theorem box12313_11_gram26_run : box12313_11_gram8_right.bind (run row12313Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6) = box12313_11_gram26_run0 :=
  box12313_11_gram26_run0_eq

def box12313_11_gram26 : Tree 12 := .close 5 0xa7b6b6a7a7b6b6a7a7b6
private theorem box12313_11_gram26_checked : box12313_11_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_11_gram26_run (by decide +kernel)

def box12313_11_gram8 : Tree 12 := .split 0 0x0 6 11 (-70274246969372) box12313_11_gram9 box12313_11_gram26
private theorem box12313_11_gram8_checked : box12313_11_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram8_run box12313_11_gram8_left_eq box12313_11_gram8_right_eq box12313_11_gram9_checked box12313_11_gram26_checked

def box12313_11_gram4 : Tree 12 := .split 0 0x0 9 11 (-113624103092562) box12313_11_gram5 box12313_11_gram8
private theorem box12313_11_gram4_checked : box12313_11_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_11_gram4_run box12313_11_gram4_left_eq box12313_11_gram4_right_eq box12313_11_gram5_checked box12313_11_gram8_checked

def box12313_11_gram0 : Tree 12 := .split 4 0x3210a38621303210 6 11 (-115052523533645) box12313_11_gram1 box12313_11_gram4
private theorem box12313_11_gram0_checked : box12313_11_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_11_start = true :=
  Tree.checkToFrom_split_eq box12313_11_gram0_run box12313_11_gram0_left_eq box12313_11_gram0_right_eq box12313_11_gram1_checked box12313_11_gram4_checked

def box12313_11 : CoherenceTree 12 := .box box12313_11_gram0

theorem box12313_11_checked : box12313_11.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12313_11_gram0)
    box12313_11_start_eq box12313_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
