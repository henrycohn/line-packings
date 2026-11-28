module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12313_8_start : Option (Grid 12) := box12313_8_startRows.map Grid.ofRows
private theorem box12313_8_start_eq : (some (angleStart row12313Pattern row12313Cuts (206743370393976, 207112806300908))) = box12313_8_start := by decide +kernel

private def box12313_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_start.bind (run row12313Orientation.signs 5 0x32102130321021305397))).map Grid.toRows)
private def box12313_8_gram0_run0 : Option (Grid 12) := box12313_8_gram0_run0Rows.map Grid.ofRows
private theorem box12313_8_gram0_run0_eq : (box12313_8_start.bind (run row12313Orientation.signs 5 0x32102130321021305397)) = box12313_8_gram0_run0 := by decide +kernel

private theorem box12313_8_gram0_run : box12313_8_start.bind (run row12313Orientation.signs 5 0x32102130321021305397) = box12313_8_gram0_run0 :=
  box12313_8_gram0_run0_eq

private def box12313_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram0_run0 0 0 6 11 (-114671920349500) false).map Grid.toRows)
private def box12313_8_gram0_left : Option (Grid 12) := box12313_8_gram0_leftRows.map Grid.ofRows
private theorem box12313_8_gram0_left_eq : splitChild? row12313Orientation.signs box12313_8_gram0_run0 0 0 6 11 (-114671920349500) false = box12313_8_gram0_left := by decide +kernel

private def box12313_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram0_run0 0 0 6 11 (-114671920349500) true).map Grid.toRows)
private def box12313_8_gram0_right : Option (Grid 12) := box12313_8_gram0_rightRows.map Grid.ofRows
private theorem box12313_8_gram0_right_eq : splitChild? row12313Orientation.signs box12313_8_gram0_run0 0 0 6 11 (-114671920349500) true = box12313_8_gram0_right := by decide +kernel

private def box12313_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram0_left.bind (run row12313Orientation.signs 22 0xa376b062a7b6b68260826032321032b88295213032b863b792b6b286b682829564ba53b885b692b682b6b386))).map Grid.toRows)
private def box12313_8_gram1_run0 : Option (Grid 12) := box12313_8_gram1_run0Rows.map Grid.ofRows
private theorem box12313_8_gram1_run0_eq : (box12313_8_gram0_left.bind (run row12313Orientation.signs 22 0xa376b062a7b6b68260826032321032b88295213032b863b792b6b286b682829564ba53b885b692b682b6b386)) = box12313_8_gram1_run0 := by decide +kernel

private theorem box12313_8_gram1_run : box12313_8_gram0_left.bind (run row12313Orientation.signs 22 0xa376b062a7b6b68260826032321032b88295213032b863b792b6b286b682829564ba53b885b692b682b6b386) = box12313_8_gram1_run0 :=
  box12313_8_gram1_run0_eq

private def box12313_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram1_run0 0 0 9 11 (-81307731283696) false).map Grid.toRows)
private def box12313_8_gram1_left : Option (Grid 12) := box12313_8_gram1_leftRows.map Grid.ofRows
private theorem box12313_8_gram1_left_eq : splitChild? row12313Orientation.signs box12313_8_gram1_run0 0 0 9 11 (-81307731283696) false = box12313_8_gram1_left := by decide +kernel

private def box12313_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram1_run0 0 0 9 11 (-81307731283696) true).map Grid.toRows)
private def box12313_8_gram1_right : Option (Grid 12) := box12313_8_gram1_rightRows.map Grid.ofRows
private theorem box12313_8_gram1_right_eq : splitChild? row12313Orientation.signs box12313_8_gram1_run0 0 0 9 11 (-81307731283696) true = box12313_8_gram1_right := by decide +kernel

private def box12313_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram1_left.bind (run row12313Orientation.signs 18 0xb08280626052b0425042b03232414031213032b8b4a64296b295b9654365659264b992b6))).map Grid.toRows)
private def box12313_8_gram2_run0 : Option (Grid 12) := box12313_8_gram2_run0Rows.map Grid.ofRows
private theorem box12313_8_gram2_run0_eq : (box12313_8_gram1_left.bind (run row12313Orientation.signs 18 0xb08280626052b0425042b03232414031213032b8b4a64296b295b9654365659264b992b6)) = box12313_8_gram2_run0 := by decide +kernel

private theorem box12313_8_gram2_run : box12313_8_gram1_left.bind (run row12313Orientation.signs 18 0xb08280626052b0425042b03232414031213032b8b4a64296b295b9654365659264b992b6) = box12313_8_gram2_run0 :=
  box12313_8_gram2_run0_eq

def box12313_8_gram2 : Tree 12 := .close 18 0xb08280626052b0425042b03232414031213032b8b4a64296b295b9654365659264b992b6
private theorem box12313_8_gram2_checked : box12313_8_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram2_run (by decide +kernel)

private def box12313_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram1_right.bind (run row12313Orientation.signs 28 0x61a4a142a1324251613021305120321032b84296a386b286508686b260825142213064b965b832b84296b2868295b985321085b964b92130))).map Grid.toRows)
private def box12313_8_gram3_run0 : Option (Grid 12) := box12313_8_gram3_run0Rows.map Grid.ofRows
private theorem box12313_8_gram3_run0_eq : (box12313_8_gram1_right.bind (run row12313Orientation.signs 28 0x61a4a142a1324251613021305120321032b84296a386b286508686b260825142213064b965b832b84296b2868295b985321085b964b92130)) = box12313_8_gram3_run0 := by decide +kernel

private theorem box12313_8_gram3_run : box12313_8_gram1_right.bind (run row12313Orientation.signs 28 0x61a4a142a1324251613021305120321032b84296a386b286508686b260825142213064b965b832b84296b2868295b985321085b964b92130) = box12313_8_gram3_run0 :=
  box12313_8_gram3_run0_eq

def box12313_8_gram3 : Tree 12 := .close 28 0x61a4a142a1324251613021305120321032b84296a386b286508686b260825142213064b965b832b84296b2868295b985321085b964b92130
private theorem box12313_8_gram3_checked : box12313_8_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram3_run (by decide +kernel)

def box12313_8_gram1 : Tree 12 := .split 22 0xa376b062a7b6b68260826032321032b88295213032b863b792b6b286b682829564ba53b885b692b682b6b386 9 11 (-81307731283696) box12313_8_gram2 box12313_8_gram3
private theorem box12313_8_gram1_checked : box12313_8_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram1_run box12313_8_gram1_left_eq box12313_8_gram1_right_eq box12313_8_gram2_checked box12313_8_gram3_checked

private def box12313_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_8_gram4_run0 : Option (Grid 12) := box12313_8_gram4_run0Rows.map Grid.ofRows
private theorem box12313_8_gram4_run0_eq : (box12313_8_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_8_gram4_run0 := by decide +kernel

private theorem box12313_8_gram4_run : box12313_8_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_8_gram4_run0 :=
  box12313_8_gram4_run0_eq

private def box12313_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram4_run0 0 0 9 11 (-113305408813951) false).map Grid.toRows)
private def box12313_8_gram4_left : Option (Grid 12) := box12313_8_gram4_leftRows.map Grid.ofRows
private theorem box12313_8_gram4_left_eq : splitChild? row12313Orientation.signs box12313_8_gram4_run0 0 0 9 11 (-113305408813951) false = box12313_8_gram4_left := by decide +kernel

private def box12313_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram4_run0 0 0 9 11 (-113305408813951) true).map Grid.toRows)
private def box12313_8_gram4_right : Option (Grid 12) := box12313_8_gram4_rightRows.map Grid.ofRows
private theorem box12313_8_gram4_right_eq : splitChild? row12313Orientation.signs box12313_8_gram4_run0 0 0 9 11 (-113305408813951) true = box12313_8_gram4_right := by decide +kernel

private def box12313_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram4_left.bind (run row12313Orientation.signs 14 0x74a6213064b932a993b8b974a3b774a674b964b9b398a9b7b39792b5))).map Grid.toRows)
private def box12313_8_gram5_run0 : Option (Grid 12) := box12313_8_gram5_run0Rows.map Grid.ofRows
private theorem box12313_8_gram5_run0_eq : (box12313_8_gram4_left.bind (run row12313Orientation.signs 14 0x74a6213064b932a993b8b974a3b774a674b964b9b398a9b7b39792b5)) = box12313_8_gram5_run0 := by decide +kernel

private theorem box12313_8_gram5_run : box12313_8_gram4_left.bind (run row12313Orientation.signs 14 0x74a6213064b932a993b8b974a3b774a674b964b9b398a9b7b39792b5) = box12313_8_gram5_run0 :=
  box12313_8_gram5_run0_eq

private def box12313_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram5_run0 0 0 6 11 (-68451477373796) false).map Grid.toRows)
private def box12313_8_gram5_left : Option (Grid 12) := box12313_8_gram5_leftRows.map Grid.ofRows
private theorem box12313_8_gram5_left_eq : splitChild? row12313Orientation.signs box12313_8_gram5_run0 0 0 6 11 (-68451477373796) false = box12313_8_gram5_left := by decide +kernel

private def box12313_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram5_run0 0 0 6 11 (-68451477373796) true).map Grid.toRows)
private def box12313_8_gram5_right : Option (Grid 12) := box12313_8_gram5_rightRows.map Grid.ofRows
private theorem box12313_8_gram5_right_eq : splitChild? row12313Orientation.signs box12313_8_gram5_run0 0 0 6 11 (-68451477373796) true = box12313_8_gram5_right := by decide +kernel

private def box12313_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram5_left.bind (run row12313Orientation.signs 23 0xa392a382a34232412130321043b7b49774a6429682b5b295213085b964b932a9a3b7a9b6a7b692b682b6b9743210))).map Grid.toRows)
private def box12313_8_gram6_run0 : Option (Grid 12) := box12313_8_gram6_run0Rows.map Grid.ofRows
private theorem box12313_8_gram6_run0_eq : (box12313_8_gram5_left.bind (run row12313Orientation.signs 23 0xa392a382a34232412130321043b7b49774a6429682b5b295213085b964b932a9a3b7a9b6a7b692b682b6b9743210)) = box12313_8_gram6_run0 := by decide +kernel

private theorem box12313_8_gram6_run : box12313_8_gram5_left.bind (run row12313Orientation.signs 23 0xa392a382a34232412130321043b7b49774a6429682b5b295213085b964b932a9a3b7a9b6a7b692b682b6b9743210) = box12313_8_gram6_run0 :=
  box12313_8_gram6_run0_eq

def box12313_8_gram6 : Tree 12 := .close 23 0xa392a382a34232412130321043b7b49774a6429682b5b295213085b964b932a9a3b7a9b6a7b692b682b6b9743210
private theorem box12313_8_gram6_checked : box12313_8_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram6_run (by decide +kernel)

private def box12313_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram5_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a3a9b7a3b7b6a7a7b63210))).map Grid.toRows)
private def box12313_8_gram7_run0 : Option (Grid 12) := box12313_8_gram7_run0Rows.map Grid.ofRows
private theorem box12313_8_gram7_run0_eq : (box12313_8_gram5_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a3a9b7a3b7b6a7a7b63210)) = box12313_8_gram7_run0 := by decide +kernel

private theorem box12313_8_gram7_run : box12313_8_gram5_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a3a9b7a3b7b6a7a7b63210) = box12313_8_gram7_run0 :=
  box12313_8_gram7_run0_eq

def box12313_8_gram7 : Tree 12 := .close 13 0x312032a8a3b7a7b682b682b5b29592a3a9b7a3b7b6a7a7b63210
private theorem box12313_8_gram7_checked : box12313_8_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram7_run (by decide +kernel)

def box12313_8_gram5 : Tree 12 := .split 14 0x74a6213064b932a993b8b974a3b774a674b964b9b398a9b7b39792b5 6 11 (-68451477373796) box12313_8_gram6 box12313_8_gram7
private theorem box12313_8_gram5_checked : box12313_8_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram5_run box12313_8_gram5_left_eq box12313_8_gram5_right_eq box12313_8_gram6_checked box12313_8_gram7_checked

private def box12313_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram4_right.bind (run row12313Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box12313_8_gram8_run0 : Option (Grid 12) := box12313_8_gram8_run0Rows.map Grid.ofRows
private theorem box12313_8_gram8_run0_eq : (box12313_8_gram4_right.bind (run row12313Orientation.signs 1 0x85b9)) = box12313_8_gram8_run0 := by decide +kernel

private theorem box12313_8_gram8_run : box12313_8_gram4_right.bind (run row12313Orientation.signs 1 0x85b9) = box12313_8_gram8_run0 :=
  box12313_8_gram8_run0_eq

private def box12313_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram8_run0 0 0 6 11 (-68451477373796) false).map Grid.toRows)
private def box12313_8_gram8_left : Option (Grid 12) := box12313_8_gram8_leftRows.map Grid.ofRows
private theorem box12313_8_gram8_left_eq : splitChild? row12313Orientation.signs box12313_8_gram8_run0 0 0 6 11 (-68451477373796) false = box12313_8_gram8_left := by decide +kernel

private def box12313_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram8_run0 0 0 6 11 (-68451477373796) true).map Grid.toRows)
private def box12313_8_gram8_right : Option (Grid 12) := box12313_8_gram8_rightRows.map Grid.ofRows
private theorem box12313_8_gram8_right_eq : splitChild? row12313Orientation.signs box12313_8_gram8_run0 0 0 6 11 (-68451477373796) true = box12313_8_gram8_right := by decide +kernel

private def box12313_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_8_gram9_run0 : Option (Grid 12) := box12313_8_gram9_run0Rows.map Grid.ofRows
private theorem box12313_8_gram9_run0_eq : (box12313_8_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_8_gram9_run0 := by decide +kernel

private theorem box12313_8_gram9_run : box12313_8_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_8_gram9_run0 :=
  box12313_8_gram9_run0_eq

private def box12313_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram9_run0 0 0 9 11 (-67768221606022) false).map Grid.toRows)
private def box12313_8_gram9_left : Option (Grid 12) := box12313_8_gram9_leftRows.map Grid.ofRows
private theorem box12313_8_gram9_left_eq : splitChild? row12313Orientation.signs box12313_8_gram9_run0 0 0 9 11 (-67768221606022) false = box12313_8_gram9_left := by decide +kernel

private def box12313_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram9_run0 0 0 9 11 (-67768221606022) true).map Grid.toRows)
private def box12313_8_gram9_right : Option (Grid 12) := box12313_8_gram9_rightRows.map Grid.ofRows
private theorem box12313_8_gram9_right_eq : splitChild? row12313Orientation.signs box12313_8_gram9_run0 0 0 9 11 (-67768221606022) true = box12313_8_gram9_right := by decide +kernel

private theorem box12313_8_gram10_run : box12313_8_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_8_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_8_gram9_left

private def box12313_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram9_left 0 0 6 11 (-91561698861648) false).map Grid.toRows)
private def box12313_8_gram10_left : Option (Grid 12) := box12313_8_gram10_leftRows.map Grid.ofRows
private theorem box12313_8_gram10_left_eq : splitChild? row12313Orientation.signs box12313_8_gram9_left 0 0 6 11 (-91561698861648) false = box12313_8_gram10_left := by decide +kernel

private def box12313_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram9_left 0 0 6 11 (-91561698861648) true).map Grid.toRows)
private def box12313_8_gram10_right : Option (Grid 12) := box12313_8_gram10_rightRows.map Grid.ofRows
private theorem box12313_8_gram10_right_eq : splitChild? row12313Orientation.signs box12313_8_gram9_left 0 0 6 11 (-91561698861648) true = box12313_8_gram10_right := by decide +kernel

private def box12313_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386))).map Grid.toRows)
private def box12313_8_gram11_run0 : Option (Grid 12) := box12313_8_gram11_run0Rows.map Grid.ofRows
private theorem box12313_8_gram11_run0_eq : (box12313_8_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386)) = box12313_8_gram11_run0 := by decide +kernel

private theorem box12313_8_gram11_run : box12313_8_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386) = box12313_8_gram11_run0 :=
  box12313_8_gram11_run0_eq

private def box12313_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram11_run0 0 0 9 11 (-90536815209987) false).map Grid.toRows)
private def box12313_8_gram11_left : Option (Grid 12) := box12313_8_gram11_leftRows.map Grid.ofRows
private theorem box12313_8_gram11_left_eq : splitChild? row12313Orientation.signs box12313_8_gram11_run0 0 0 9 11 (-90536815209987) false = box12313_8_gram11_left := by decide +kernel

private def box12313_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram11_run0 0 0 9 11 (-90536815209987) true).map Grid.toRows)
private def box12313_8_gram11_right : Option (Grid 12) := box12313_8_gram11_rightRows.map Grid.ofRows
private theorem box12313_8_gram11_right_eq : splitChild? row12313Orientation.signs box12313_8_gram11_run0 0 0 9 11 (-90536815209987) true = box12313_8_gram11_right := by decide +kernel

private def box12313_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_8_gram12_run0 : Option (Grid 12) := box12313_8_gram12_run0Rows.map Grid.ofRows
private theorem box12313_8_gram12_run0_eq : (box12313_8_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6)) = box12313_8_gram12_run0 := by decide +kernel

private theorem box12313_8_gram12_run : box12313_8_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6) = box12313_8_gram12_run0 :=
  box12313_8_gram12_run0_eq

def box12313_8_gram12 : Tree 12 := .close 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6
private theorem box12313_8_gram12_checked : box12313_8_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram12_run (by decide +kernel)

private def box12313_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9))).map Grid.toRows)
private def box12313_8_gram13_run0 : Option (Grid 12) := box12313_8_gram13_run0Rows.map Grid.ofRows
private theorem box12313_8_gram13_run0_eq : (box12313_8_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9)) = box12313_8_gram13_run0 := by decide +kernel

private theorem box12313_8_gram13_run : box12313_8_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9) = box12313_8_gram13_run0 :=
  box12313_8_gram13_run0_eq

private def box12313_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram13_run0 0 0 6 11 (-103116809605574) false).map Grid.toRows)
private def box12313_8_gram13_left : Option (Grid 12) := box12313_8_gram13_leftRows.map Grid.ofRows
private theorem box12313_8_gram13_left_eq : splitChild? row12313Orientation.signs box12313_8_gram13_run0 0 0 6 11 (-103116809605574) false = box12313_8_gram13_left := by decide +kernel

private def box12313_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram13_run0 0 0 6 11 (-103116809605574) true).map Grid.toRows)
private def box12313_8_gram13_right : Option (Grid 12) := box12313_8_gram13_rightRows.map Grid.ofRows
private theorem box12313_8_gram13_right_eq : splitChild? row12313Orientation.signs box12313_8_gram13_run0 0 0 6 11 (-103116809605574) true = box12313_8_gram13_right := by decide +kernel

private def box12313_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram13_left.bind (run row12313Orientation.signs 29 0x51747154718381a251a2a172a14251422130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386))).map Grid.toRows)
private def box12313_8_gram14_run0 : Option (Grid 12) := box12313_8_gram14_run0Rows.map Grid.ofRows
private theorem box12313_8_gram14_run0_eq : (box12313_8_gram13_left.bind (run row12313Orientation.signs 29 0x51747154718381a251a2a172a14251422130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386)) = box12313_8_gram14_run0 := by decide +kernel

private theorem box12313_8_gram14_run : box12313_8_gram13_left.bind (run row12313Orientation.signs 29 0x51747154718381a251a2a172a14251422130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386) = box12313_8_gram14_run0 :=
  box12313_8_gram14_run0_eq

def box12313_8_gram14 : Tree 12 := .close 29 0x51747154718381a251a2a172a14251422130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386
private theorem box12313_8_gram14_checked : box12313_8_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram14_run (by decide +kernel)

private def box12313_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram13_right.bind (run row12313Orientation.signs 32 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a85197519491748073b0a2a082a042a04140314310a19791a47054504240314310a197437591a44031431087b9a19787b687a674a642964031a9b7a9b6a7b697b6))).map Grid.toRows)
private def box12313_8_gram15_run0 : Option (Grid 12) := box12313_8_gram15_run0Rows.map Grid.ofRows
private theorem box12313_8_gram15_run0_eq : (box12313_8_gram13_right.bind (run row12313Orientation.signs 32 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a85197519491748073b0a2a082a042a04140314310a19791a47054504240314310a197437591a44031431087b9a19787b687a674a642964031a9b7a9b6a7b697b6)) = box12313_8_gram15_run0 := by decide +kernel

private def box12313_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram15_run0.bind (run row12313Orientation.signs 17 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a8))).map Grid.toRows)
private def box12313_8_gram15_run32 : Option (Grid 12) := box12313_8_gram15_run32Rows.map Grid.ofRows
private theorem box12313_8_gram15_run32_eq : (box12313_8_gram15_run0.bind (run row12313Orientation.signs 17 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a8)) = box12313_8_gram15_run32 := by decide +kernel

private theorem box12313_8_gram15_run : box12313_8_gram13_right.bind (run row12313Orientation.signs 49 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a85197519491748073b0a2a082a042a04140314310a19791a47054504240314310a197437591a44031431087b9a19787b687a674a642964031a9b7a9b6a7b697b6) = box12313_8_gram15_run32 :=
  run_from_eq row12313Orientation.signs 32 17 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a85197519491748073b0a2a082a042a04140314310a19791a47054504240314310a197437591a44031431087b9a19787b687a674a642964031a9b7a9b6a7b697b6 box12313_8_gram15_run0_eq (box12313_8_gram15_run32_eq)

def box12313_8_gram15 : Tree 12 := .close 49 0x40b6b0a6b0a46094b4a2a08260829052a042504290415041403182a042a0431060a85197519491748073b0a2a082a042a04140314310a19791a47054504240314310a197437591a44031431087b9a19787b687a674a642964031a9b7a9b6a7b697b6
private theorem box12313_8_gram15_checked : box12313_8_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram15_run (by decide +kernel)

def box12313_8_gram13 : Tree 12 := .split 6 0x437553b874a6829585b964b9 6 11 (-103116809605574) box12313_8_gram14 box12313_8_gram15
private theorem box12313_8_gram13_checked : box12313_8_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram13_run box12313_8_gram13_left_eq box12313_8_gram13_right_eq box12313_8_gram14_checked box12313_8_gram15_checked

def box12313_8_gram11 : Tree 12 := .split 5 0xb295a7b692b682b6b386 9 11 (-90536815209987) box12313_8_gram12 box12313_8_gram13
private theorem box12313_8_gram11_checked : box12313_8_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram11_run box12313_8_gram11_left_eq box12313_8_gram11_right_eq box12313_8_gram12_checked box12313_8_gram13_checked

private def box12313_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_8_gram16_run0 : Option (Grid 12) := box12313_8_gram16_run0Rows.map Grid.ofRows
private theorem box12313_8_gram16_run0_eq : (box12313_8_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_8_gram16_run0 := by decide +kernel

private theorem box12313_8_gram16_run : box12313_8_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_8_gram16_run0 :=
  box12313_8_gram16_run0_eq

private def box12313_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram16_run0 0 0 9 11 (-90536815209987) false).map Grid.toRows)
private def box12313_8_gram16_left : Option (Grid 12) := box12313_8_gram16_leftRows.map Grid.ofRows
private theorem box12313_8_gram16_left_eq : splitChild? row12313Orientation.signs box12313_8_gram16_run0 0 0 9 11 (-90536815209987) false = box12313_8_gram16_left := by decide +kernel

private def box12313_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram16_run0 0 0 9 11 (-90536815209987) true).map Grid.toRows)
private def box12313_8_gram16_right : Option (Grid 12) := box12313_8_gram16_rightRows.map Grid.ofRows
private theorem box12313_8_gram16_right_eq : splitChild? row12313Orientation.signs box12313_8_gram16_run0 0 0 9 11 (-90536815209987) true = box12313_8_gram16_right := by decide +kernel

private def box12313_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram16_left.bind (run row12313Orientation.signs 17 0x2130321021303210213032a8b49774a64296b295829585b964b9a3b763b7b39792b6))).map Grid.toRows)
private def box12313_8_gram17_run0 : Option (Grid 12) := box12313_8_gram17_run0Rows.map Grid.ofRows
private theorem box12313_8_gram17_run0_eq : (box12313_8_gram16_left.bind (run row12313Orientation.signs 17 0x2130321021303210213032a8b49774a64296b295829585b964b9a3b763b7b39792b6)) = box12313_8_gram17_run0 := by decide +kernel

private theorem box12313_8_gram17_run : box12313_8_gram16_left.bind (run row12313Orientation.signs 17 0x2130321021303210213032a8b49774a64296b295829585b964b9a3b763b7b39792b6) = box12313_8_gram17_run0 :=
  box12313_8_gram17_run0_eq

private def box12313_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram17_run0 0 0 6 11 (-80006588117722) false).map Grid.toRows)
private def box12313_8_gram17_left : Option (Grid 12) := box12313_8_gram17_leftRows.map Grid.ofRows
private theorem box12313_8_gram17_left_eq : splitChild? row12313Orientation.signs box12313_8_gram17_run0 0 0 6 11 (-80006588117722) false = box12313_8_gram17_left := by decide +kernel

private def box12313_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram17_run0 0 0 6 11 (-80006588117722) true).map Grid.toRows)
private def box12313_8_gram17_right : Option (Grid 12) := box12313_8_gram17_rightRows.map Grid.ofRows
private theorem box12313_8_gram17_right_eq : splitChild? row12313Orientation.signs box12313_8_gram17_run0 0 0 6 11 (-80006588117722) true = box12313_8_gram17_right := by decide +kernel

private def box12313_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram17_left.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4a142a132a3212130321032a8a2b672b64296b295a142213072ba32a8a3b7a7b6a2b692b6))).map Grid.toRows)
private def box12313_8_gram18_run0 : Option (Grid 12) := box12313_8_gram18_run0Rows.map Grid.ofRows
private theorem box12313_8_gram18_run0_eq : (box12313_8_gram17_left.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4a142a132a3212130321032a8a2b672b64296b295a142213072ba32a8a3b7a7b6a2b692b6)) = box12313_8_gram18_run0 := by decide +kernel

private theorem box12313_8_gram18_run : box12313_8_gram17_left.bind (run row12313Orientation.signs 23 0x321032a8a276217661a4a142a132a3212130321032a8a2b672b64296b295a142213072ba32a8a3b7a7b6a2b692b6) = box12313_8_gram18_run0 :=
  box12313_8_gram18_run0_eq

def box12313_8_gram18 : Tree 12 := .close 23 0x321032a8a276217661a4a142a132a3212130321032a8a2b672b64296b295a142213072ba32a8a3b7a7b6a2b692b6
private theorem box12313_8_gram18_checked : box12313_8_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram18_run (by decide +kernel)

private def box12313_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram17_right.bind (run row12313Orientation.signs 24 0x21a3a382a3727261823121306120321072b661a4718381a2a182a1426032213072ba32a8a3b7a7b687b6a2b642b63210))).map Grid.toRows)
private def box12313_8_gram19_run0 : Option (Grid 12) := box12313_8_gram19_run0Rows.map Grid.ofRows
private theorem box12313_8_gram19_run0_eq : (box12313_8_gram17_right.bind (run row12313Orientation.signs 24 0x21a3a382a3727261823121306120321072b661a4718381a2a182a1426032213072ba32a8a3b7a7b687b6a2b642b63210)) = box12313_8_gram19_run0 := by decide +kernel

private theorem box12313_8_gram19_run : box12313_8_gram17_right.bind (run row12313Orientation.signs 24 0x21a3a382a3727261823121306120321072b661a4718381a2a182a1426032213072ba32a8a3b7a7b687b6a2b642b63210) = box12313_8_gram19_run0 :=
  box12313_8_gram19_run0_eq

def box12313_8_gram19 : Tree 12 := .close 24 0x21a3a382a3727261823121306120321072b661a4718381a2a182a1426032213072ba32a8a3b7a7b687b6a2b642b63210
private theorem box12313_8_gram19_checked : box12313_8_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram19_run (by decide +kernel)

def box12313_8_gram17 : Tree 12 := .split 17 0x2130321021303210213032a8b49774a64296b295829585b964b9a3b763b7b39792b6 6 11 (-80006588117722) box12313_8_gram18 box12313_8_gram19
private theorem box12313_8_gram17_checked : box12313_8_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram17_run box12313_8_gram17_left_eq box12313_8_gram17_right_eq box12313_8_gram18_checked box12313_8_gram19_checked

private def box12313_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6))).map Grid.toRows)
private def box12313_8_gram20_run0 : Option (Grid 12) := box12313_8_gram20_run0Rows.map Grid.ofRows
private theorem box12313_8_gram20_run0_eq : (box12313_8_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6)) = box12313_8_gram20_run0 := by decide +kernel

private theorem box12313_8_gram20_run : box12313_8_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6) = box12313_8_gram20_run0 :=
  box12313_8_gram20_run0_eq

private def box12313_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram20_run0 0 0 6 11 (-80006588117722) false).map Grid.toRows)
private def box12313_8_gram20_left : Option (Grid 12) := box12313_8_gram20_leftRows.map Grid.ofRows
private theorem box12313_8_gram20_left_eq : splitChild? row12313Orientation.signs box12313_8_gram20_run0 0 0 6 11 (-80006588117722) false = box12313_8_gram20_left := by decide +kernel

private def box12313_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram20_run0 0 0 6 11 (-80006588117722) true).map Grid.toRows)
private def box12313_8_gram20_right : Option (Grid 12) := box12313_8_gram20_rightRows.map Grid.ofRows
private theorem box12313_8_gram20_right_eq : splitChild? row12313Orientation.signs box12313_8_gram20_run0 0 0 6 11 (-80006588117722) true = box12313_8_gram20_right := by decide +kernel

private def box12313_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram20_left.bind (run row12313Orientation.signs 32 0x219591a45142425121303210a1975197917591a451949174514221303210a19797a691a4213032a8a3b7a197a9b6a8b674a64296829591a486b964b9a9b7a197a9b6a7b697b692b6b386))).map Grid.toRows)
private def box12313_8_gram21_run0 : Option (Grid 12) := box12313_8_gram21_run0Rows.map Grid.ofRows
private theorem box12313_8_gram21_run0_eq : (box12313_8_gram20_left.bind (run row12313Orientation.signs 32 0x219591a45142425121303210a1975197917591a451949174514221303210a19797a691a4213032a8a3b7a197a9b6a8b674a64296829591a486b964b9a9b7a197a9b6a7b697b692b6b386)) = box12313_8_gram21_run0 := by decide +kernel

private def box12313_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram21_run0.bind (run row12313Orientation.signs 5 0x219591a4514242512130))).map Grid.toRows)
private def box12313_8_gram21_run32 : Option (Grid 12) := box12313_8_gram21_run32Rows.map Grid.ofRows
private theorem box12313_8_gram21_run32_eq : (box12313_8_gram21_run0.bind (run row12313Orientation.signs 5 0x219591a4514242512130)) = box12313_8_gram21_run32 := by decide +kernel

private theorem box12313_8_gram21_run : box12313_8_gram20_left.bind (run row12313Orientation.signs 37 0x219591a45142425121303210a1975197917591a451949174514221303210a19797a691a4213032a8a3b7a197a9b6a8b674a64296829591a486b964b9a9b7a197a9b6a7b697b692b6b386) = box12313_8_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 5 0x219591a45142425121303210a1975197917591a451949174514221303210a19797a691a4213032a8a3b7a197a9b6a8b674a64296829591a486b964b9a9b7a197a9b6a7b697b692b6b386 box12313_8_gram21_run0_eq (box12313_8_gram21_run32_eq)

def box12313_8_gram21 : Tree 12 := .close 37 0x219591a45142425121303210a1975197917591a451949174514221303210a19797a691a4213032a8a3b7a197a9b6a8b674a64296829591a486b964b9a9b7a197a9b6a7b697b692b6b386
private theorem box12313_8_gram21_checked : box12313_8_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram21_run (by decide +kernel)

private def box12313_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram20_right.bind (run row12313Orientation.signs 32 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a1425142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6))).map Grid.toRows)
private def box12313_8_gram22_run0 : Option (Grid 12) := box12313_8_gram22_run0Rows.map Grid.ofRows
private theorem box12313_8_gram22_run0_eq : (box12313_8_gram20_right.bind (run row12313Orientation.signs 32 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a1425142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6)) = box12313_8_gram22_run0 := by decide +kernel

private def box12313_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram22_run0.bind (run row12313Orientation.signs 18 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a14251429271))).map Grid.toRows)
private def box12313_8_gram22_run32 : Option (Grid 12) := box12313_8_gram22_run32Rows.map Grid.ofRows
private theorem box12313_8_gram22_run32_eq : (box12313_8_gram22_run0.bind (run row12313Orientation.signs 18 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a14251429271)) = box12313_8_gram22_run32 := by decide +kernel

private theorem box12313_8_gram22_run : box12313_8_gram20_right.bind (run row12313Orientation.signs 50 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a1425142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6) = box12313_8_gram22_run32 :=
  run_from_eq row12313Orientation.signs 32 18 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a1425142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6 box12313_8_gram22_run0_eq (box12313_8_gram22_run32_eq)

def box12313_8_gram22 : Tree 12 := .close 50 0x65212130321032a861975197a2968295917591a461a4a1945194917491a2a1425142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6
private theorem box12313_8_gram22_checked : box12313_8_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram22_run (by decide +kernel)

def box12313_8_gram20 : Tree 12 := .split 5 0x829586b985b9a9b797b6 6 11 (-80006588117722) box12313_8_gram21 box12313_8_gram22
private theorem box12313_8_gram20_checked : box12313_8_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram20_run box12313_8_gram20_left_eq box12313_8_gram20_right_eq box12313_8_gram21_checked box12313_8_gram22_checked

def box12313_8_gram16 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-90536815209987) box12313_8_gram17 box12313_8_gram20
private theorem box12313_8_gram16_checked : box12313_8_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram16_run box12313_8_gram16_left_eq box12313_8_gram16_right_eq box12313_8_gram17_checked box12313_8_gram20_checked

def box12313_8_gram10 : Tree 12 := .split 0 0x0 6 11 (-91561698861648) box12313_8_gram11 box12313_8_gram16
private theorem box12313_8_gram10_checked : box12313_8_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram10_run box12313_8_gram10_left_eq box12313_8_gram10_right_eq box12313_8_gram11_checked box12313_8_gram16_checked

private def box12313_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram9_right.bind (run row12313Orientation.signs 9 0x95b8b59898b5b89585b9b98585b9b98585b9))).map Grid.toRows)
private def box12313_8_gram23_run0 : Option (Grid 12) := box12313_8_gram23_run0Rows.map Grid.ofRows
private theorem box12313_8_gram23_run0_eq : (box12313_8_gram9_right.bind (run row12313Orientation.signs 9 0x95b8b59898b5b89585b9b98585b9b98585b9)) = box12313_8_gram23_run0 := by decide +kernel

private theorem box12313_8_gram23_run : box12313_8_gram9_right.bind (run row12313Orientation.signs 9 0x95b8b59898b5b89585b9b98585b9b98585b9) = box12313_8_gram23_run0 :=
  box12313_8_gram23_run0_eq

def box12313_8_gram23 : Tree 12 := .close 9 0x95b8b59898b5b89585b9b98585b9b98585b9
private theorem box12313_8_gram23_checked : box12313_8_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram23_run (by decide +kernel)

def box12313_8_gram9 : Tree 12 := .split 1 0xb386 9 11 (-67768221606022) box12313_8_gram10 box12313_8_gram23
private theorem box12313_8_gram9_checked : box12313_8_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_8_gram9_run box12313_8_gram9_left_eq box12313_8_gram9_right_eq box12313_8_gram10_checked box12313_8_gram23_checked

private def box12313_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram8_right.bind (run row12313Orientation.signs 26 0x32a8a3b763b7b6a7b387a8b6a7b687b6b3868295b6a7a7b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_8_gram24_run0 : Option (Grid 12) := box12313_8_gram24_run0Rows.map Grid.ofRows
private theorem box12313_8_gram24_run0_eq : (box12313_8_gram8_right.bind (run row12313Orientation.signs 26 0x32a8a3b763b7b6a7b387a8b6a7b687b6b3868295b6a7a7b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_8_gram24_run0 := by decide +kernel

private theorem box12313_8_gram24_run : box12313_8_gram8_right.bind (run row12313Orientation.signs 26 0x32a8a3b763b7b6a7b387a8b6a7b687b6b3868295b6a7a7b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_8_gram24_run0 :=
  box12313_8_gram24_run0_eq

private def box12313_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram24_run0 0 0 9 11 (-67768221606022) false).map Grid.toRows)
private def box12313_8_gram24_left : Option (Grid 12) := box12313_8_gram24_leftRows.map Grid.ofRows
private theorem box12313_8_gram24_left_eq : splitChild? row12313Orientation.signs box12313_8_gram24_run0 0 0 9 11 (-67768221606022) false = box12313_8_gram24_left := by decide +kernel

private def box12313_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_8_gram24_run0 0 0 9 11 (-67768221606022) true).map Grid.toRows)
private def box12313_8_gram24_right : Option (Grid 12) := box12313_8_gram24_rightRows.map Grid.ofRows
private theorem box12313_8_gram24_right_eq : splitChild? row12313Orientation.signs box12313_8_gram24_run0 0 0 9 11 (-67768221606022) true = box12313_8_gram24_right := by decide +kernel

private def box12313_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram24_left.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386729591a4a1322130321032a8a9b7a3b763b7b6a72130321032a8a8b6a7b6b38682952130321085b932a8a3b763b7b6a7b387a8b6a7b697b687b692b6b3862130))).map Grid.toRows)
private def box12313_8_gram25_run0 : Option (Grid 12) := box12313_8_gram25_run0Rows.map Grid.ofRows
private theorem box12313_8_gram25_run0_eq : (box12313_8_gram24_left.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386729591a4a1322130321032a8a9b7a3b763b7b6a72130321032a8a8b6a7b6b38682952130321085b932a8a3b763b7b6a7b387a8b6a7b697b687b692b6b3862130)) = box12313_8_gram25_run0 := by decide +kernel

private def box12313_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram25_run0.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386))).map Grid.toRows)
private def box12313_8_gram25_run32 : Option (Grid 12) := box12313_8_gram25_run32Rows.map Grid.ofRows
private theorem box12313_8_gram25_run32_eq : (box12313_8_gram25_run0.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386)) = box12313_8_gram25_run32 := by decide +kernel

private def box12313_8_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram25_run32.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296))).map Grid.toRows)
private def box12313_8_gram25_run64 : Option (Grid 12) := box12313_8_gram25_run64Rows.map Grid.ofRows
private theorem box12313_8_gram25_run64_eq : (box12313_8_gram25_run32.bind (run row12313Orientation.signs 32 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296)) = box12313_8_gram25_run64 := by decide +kernel

private def box12313_8_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram25_run64.bind (run row12313Orientation.signs 16 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a142))).map Grid.toRows)
private def box12313_8_gram25_run96 : Option (Grid 12) := box12313_8_gram25_run96Rows.map Grid.ofRows
private theorem box12313_8_gram25_run96_eq : (box12313_8_gram25_run64.bind (run row12313Orientation.signs 16 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a142)) = box12313_8_gram25_run96 := by decide +kernel

private theorem box12313_8_gram25_run : box12313_8_gram24_left.bind (run row12313Orientation.signs 112 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386729591a4a1322130321032a8a9b7a3b763b7b6a72130321032a8a8b6a7b6b38682952130321085b932a8a3b763b7b6a7b387a8b6a7b697b687b692b6b3862130) = box12313_8_gram25_run96 :=
  run_from_eq row12313Orientation.signs 32 80 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386729591a4a1322130321032a8a9b7a3b763b7b6a72130321032a8a8b6a7b6b38682952130321085b932a8a3b763b7b6a7b387a8b6a7b697b687b692b6b3862130 box12313_8_gram25_run0_eq (run_from_eq row12313Orientation.signs 32 48 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386 box12313_8_gram25_run32_eq (run_from_eq row12313Orientation.signs 32 16 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296 box12313_8_gram25_run64_eq (box12313_8_gram25_run96_eq)))

def box12313_8_gram25 : Tree 12 := .close 112 0x54212130321032a8a3b75197a2b64296b386b295829551949174718381a2a1425142927174512130321072ba32a8a2b692b674a64296b295829591a45142a13292712130321072ba64a932a8a3b763b7b387a9b6a8b687b6a2b692b672b64296b386b29591a451a29172a13292712130321072ba64a932a8b295829591a4a13292712130321032a8a9b7a3b763b7b6a7b387a9b6a8b6a7b697b687b672b6b386729591a4a1322130321032a8a9b7a3b763b7b6a72130321032a8a8b6a7b6b38682952130321085b932a8a3b763b7b6a7b387a8b6a7b697b687b692b6b3862130
private theorem box12313_8_gram25_checked : box12313_8_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_8_gram25_run (by decide +kernel)

private def box12313_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram24_right.bind (run row12313Orientation.signs 32 0x2186829592658194619491742130321086b985b965b984a974a964a965b832a8a3b7b6a76197a9b6a8b6a7b697b6b3868295b9852130321074ba85b932a8a9b7a3b763b7b6a7b387a8b6a7b687b692b6b496b3862130))).map Grid.toRows)
private def box12313_8_gram26_run0 : Option (Grid 12) := box12313_8_gram26_run0Rows.map Grid.ofRows
private theorem box12313_8_gram26_run0_eq : (box12313_8_gram24_right.bind (run row12313Orientation.signs 32 0x2186829592658194619491742130321086b985b965b984a974a964a965b832a8a3b7b6a76197a9b6a8b6a7b697b6b3868295b9852130321074ba85b932a8a9b7a3b763b7b6a7b387a8b6a7b687b692b6b496b3862130)) = box12313_8_gram26_run0 := by decide +kernel

private def box12313_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_8_gram26_run0.bind (run row12313Orientation.signs 11 0x2186829592658194619491742130321086b985b965b9))).map Grid.toRows)
private def box12313_8_gram26_run32 : Option (Grid 12) := box12313_8_gram26_run32Rows.map Grid.ofRows
private theorem box12313_8_gram26_run32_eq : (box12313_8_gram26_run0.bind (run row12313Orientation.signs 11 0x2186829592658194619491742130321086b985b965b9)) = box12313_8_gram26_run32 := by decide +kernel

private theorem box12313_8_gram26_run : box12313_8_gram24_right.bind (run row12313Orientation.signs 43 0x2186829592658194619491742130321086b985b965b984a974a964a965b832a8a3b7b6a76197a9b6a8b6a7b697b6b3868295b9852130321074ba85b932a8a9b7a3b763b7b6a7b387a8b6a7b687b692b6b496b3862130) = box12313_8_gram26_run32 :=
  run_from_eq row12313Orientation.signs 32 11 0x2186829592658194619491742130321086b985b965b984a974a964a965b832a8a3b7b6a76197a9b6a8b6a7b697b6b3868295b9852130321074ba85b932a8a9b7a3b763b7b6a7b387a8b6a7b687b692b6b496b3862130 box12313_8_gram26_run0_eq (box12313_8_gram26_run32_eq)

def box12313_8_gram26 : Tree 12 := .close 43 0x2186829592658194619491742130321086b985b965b984a974a964a965b832a8a3b7b6a76197a9b6a8b6a7b697b6b3868295b9852130321074ba85b932a8a9b7a3b763b7b6a7b387a8b6a7b687b692b6b496b3862130
private theorem box12313_8_gram26_checked : box12313_8_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_8_gram26_run (by decide +kernel)

def box12313_8_gram24 : Tree 12 := .split 26 0x32a8a3b763b7b6a7b387a8b6a7b687b6b3868295b6a7a7b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-67768221606022) box12313_8_gram25 box12313_8_gram26
private theorem box12313_8_gram24_checked : box12313_8_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram24_run box12313_8_gram24_left_eq box12313_8_gram24_right_eq box12313_8_gram25_checked box12313_8_gram26_checked

def box12313_8_gram8 : Tree 12 := .split 1 0x85b9 6 11 (-68451477373796) box12313_8_gram9 box12313_8_gram24
private theorem box12313_8_gram8_checked : box12313_8_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram8_run box12313_8_gram8_left_eq box12313_8_gram8_right_eq box12313_8_gram9_checked box12313_8_gram24_checked

def box12313_8_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113305408813951) box12313_8_gram5 box12313_8_gram8
private theorem box12313_8_gram4_checked : box12313_8_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_8_gram4_run box12313_8_gram4_left_eq box12313_8_gram4_right_eq box12313_8_gram5_checked box12313_8_gram8_checked

def box12313_8_gram0 : Tree 12 := .split 5 0x32102130321021305397 6 11 (-114671920349500) box12313_8_gram1 box12313_8_gram4
private theorem box12313_8_gram0_checked : box12313_8_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_8_start = true :=
  Tree.checkToFrom_split_eq box12313_8_gram0_run box12313_8_gram0_left_eq box12313_8_gram0_right_eq box12313_8_gram1_checked box12313_8_gram4_checked

def box12313_8 : CoherenceTree 12 := .box box12313_8_gram0

theorem box12313_8_checked : box12313_8.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12313_8_gram0)
    box12313_8_start_eq box12313_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
