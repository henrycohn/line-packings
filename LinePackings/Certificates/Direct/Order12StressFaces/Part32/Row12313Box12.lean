module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12313_12_start : Option (Grid 12) := box12313_12_startRows.map Grid.ofRows
private theorem box12313_12_start_eq : (some (angleStart row12313Pattern row12313Cuts (208221114021707, 208590549928640))) = box12313_12_start := by decide +kernel

private def box12313_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386))).map Grid.toRows)
private def box12313_12_gram0_run0 : Option (Grid 12) := box12313_12_gram0_run0Rows.map Grid.ofRows
private theorem box12313_12_gram0_run0_eq : (box12313_12_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386)) = box12313_12_gram0_run0 := by decide +kernel

private theorem box12313_12_gram0_run : box12313_12_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386) = box12313_12_gram0_run0 :=
  box12313_12_gram0_run0_eq

private def box12313_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram0_run0 0 0 6 11 (-115134239152676) false).map Grid.toRows)
private def box12313_12_gram0_left : Option (Grid 12) := box12313_12_gram0_leftRows.map Grid.ofRows
private theorem box12313_12_gram0_left_eq : splitChild? row12313Orientation.signs box12313_12_gram0_run0 0 0 6 11 (-115134239152676) false = box12313_12_gram0_left := by decide +kernel

private def box12313_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram0_run0 0 0 6 11 (-115134239152676) true).map Grid.toRows)
private def box12313_12_gram0_right : Option (Grid 12) := box12313_12_gram0_rightRows.map Grid.ofRows
private theorem box12313_12_gram0_right_eq : splitChild? row12313Orientation.signs box12313_12_gram0_run0 0 0 6 11 (-115134239152676) true = box12313_12_gram0_right := by decide +kernel

private def box12313_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram0_left.bind (run row12313Orientation.signs 20 0x21303210a386a3762130321032b863b7a7b6b286b682213032b8b286829564ba85b692b682b6b386))).map Grid.toRows)
private def box12313_12_gram1_run0 : Option (Grid 12) := box12313_12_gram1_run0Rows.map Grid.ofRows
private theorem box12313_12_gram1_run0_eq : (box12313_12_gram0_left.bind (run row12313Orientation.signs 20 0x21303210a386a3762130321032b863b7a7b6b286b682213032b8b286829564ba85b692b682b6b386)) = box12313_12_gram1_run0 := by decide +kernel

private theorem box12313_12_gram1_run : box12313_12_gram0_left.bind (run row12313Orientation.signs 20 0x21303210a386a3762130321032b863b7a7b6b286b682213032b8b286829564ba85b692b682b6b386) = box12313_12_gram1_run0 :=
  box12313_12_gram1_run0_eq

private def box12313_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram1_run0 0 0 9 11 (-82053781121252) false).map Grid.toRows)
private def box12313_12_gram1_left : Option (Grid 12) := box12313_12_gram1_leftRows.map Grid.ofRows
private theorem box12313_12_gram1_left_eq : splitChild? row12313Orientation.signs box12313_12_gram1_run0 0 0 9 11 (-82053781121252) false = box12313_12_gram1_left := by decide +kernel

private def box12313_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram1_run0 0 0 9 11 (-82053781121252) true).map Grid.toRows)
private def box12313_12_gram1_right : Option (Grid 12) := box12313_12_gram1_rightRows.map Grid.ofRows
private theorem box12313_12_gram1_right_eq : splitChild? row12313Orientation.signs box12313_12_gram1_run0 0 0 9 11 (-82053781121252) true = box12313_12_gram1_right := by decide +kernel

private def box12313_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram1_left.bind (run row12313Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box12313_12_gram2_run0 : Option (Grid 12) := box12313_12_gram2_run0Rows.map Grid.ofRows
private theorem box12313_12_gram2_run0_eq : (box12313_12_gram1_left.bind (run row12313Orientation.signs 1 0x92b6)) = box12313_12_gram2_run0 := by decide +kernel

private theorem box12313_12_gram2_run : box12313_12_gram1_left.bind (run row12313Orientation.signs 1 0x92b6) = box12313_12_gram2_run0 :=
  box12313_12_gram2_run0_eq

def box12313_12_gram2 : Tree 12 := .close 1 0x92b6
private theorem box12313_12_gram2_checked : box12313_12_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram2_run (by decide +kernel)

private def box12313_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram1_right.bind (run row12313Orientation.signs 18 0x30616031613061a46082a142a132213064b932b84296b2868295b985928585b964b93210))).map Grid.toRows)
private def box12313_12_gram3_run0 : Option (Grid 12) := box12313_12_gram3_run0Rows.map Grid.ofRows
private theorem box12313_12_gram3_run0_eq : (box12313_12_gram1_right.bind (run row12313Orientation.signs 18 0x30616031613061a46082a142a132213064b932b84296b2868295b985928585b964b93210)) = box12313_12_gram3_run0 := by decide +kernel

private theorem box12313_12_gram3_run : box12313_12_gram1_right.bind (run row12313Orientation.signs 18 0x30616031613061a46082a142a132213064b932b84296b2868295b985928585b964b93210) = box12313_12_gram3_run0 :=
  box12313_12_gram3_run0_eq

def box12313_12_gram3 : Tree 12 := .close 18 0x30616031613061a46082a142a132213064b932b84296b2868295b985928585b964b93210
private theorem box12313_12_gram3_checked : box12313_12_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram3_run (by decide +kernel)

def box12313_12_gram1 : Tree 12 := .split 20 0x21303210a386a3762130321032b863b7a7b6b286b682213032b8b286829564ba85b692b682b6b386 9 11 (-82053781121252) box12313_12_gram2 box12313_12_gram3
private theorem box12313_12_gram1_checked : box12313_12_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram1_run box12313_12_gram1_left_eq box12313_12_gram1_right_eq box12313_12_gram2_checked box12313_12_gram3_checked

private theorem box12313_12_gram4_run : box12313_12_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_12_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_12_gram0_right

private def box12313_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram0_right 0 0 9 11 (-113718984572453) false).map Grid.toRows)
private def box12313_12_gram4_left : Option (Grid 12) := box12313_12_gram4_leftRows.map Grid.ofRows
private theorem box12313_12_gram4_left_eq : splitChild? row12313Orientation.signs box12313_12_gram0_right 0 0 9 11 (-113718984572453) false = box12313_12_gram4_left := by decide +kernel

private def box12313_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram0_right 0 0 9 11 (-113718984572453) true).map Grid.toRows)
private def box12313_12_gram4_right : Option (Grid 12) := box12313_12_gram4_rightRows.map Grid.ofRows
private theorem box12313_12_gram4_right_eq : splitChild? row12313Orientation.signs box12313_12_gram0_right 0 0 9 11 (-113718984572453) true = box12313_12_gram4_right := by decide +kernel

private def box12313_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram4_left.bind (run row12313Orientation.signs 28 0x2130321043b7b49774a682b5b2952130321085b964b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b397b19792b692b5))).map Grid.toRows)
private def box12313_12_gram5_run0 : Option (Grid 12) := box12313_12_gram5_run0Rows.map Grid.ofRows
private theorem box12313_12_gram5_run0_eq : (box12313_12_gram4_left.bind (run row12313Orientation.signs 28 0x2130321043b7b49774a682b5b2952130321085b964b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b397b19792b692b5)) = box12313_12_gram5_run0 := by decide +kernel

private theorem box12313_12_gram5_run : box12313_12_gram4_left.bind (run row12313Orientation.signs 28 0x2130321043b7b49774a682b5b2952130321085b964b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b397b19792b692b5) = box12313_12_gram5_run0 :=
  box12313_12_gram5_run0_eq

private def box12313_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram5_run0 0 0 6 11 (-70861200318567) false).map Grid.toRows)
private def box12313_12_gram5_left : Option (Grid 12) := box12313_12_gram5_leftRows.map Grid.ofRows
private theorem box12313_12_gram5_left_eq : splitChild? row12313Orientation.signs box12313_12_gram5_run0 0 0 6 11 (-70861200318567) false = box12313_12_gram5_left := by decide +kernel

private def box12313_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram5_run0 0 0 6 11 (-70861200318567) true).map Grid.toRows)
private def box12313_12_gram5_right : Option (Grid 12) := box12313_12_gram5_rightRows.map Grid.ofRows
private theorem box12313_12_gram5_right_eq : splitChild? row12313Orientation.signs box12313_12_gram5_run0 0 0 6 11 (-70861200318567) true = box12313_12_gram5_right := by decide +kernel

private def box12313_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram5_left.bind (run row12313Orientation.signs 12 0x3241213043b7b49774a6429664b932a9a3b7a9b6a7b692b6))).map Grid.toRows)
private def box12313_12_gram6_run0 : Option (Grid 12) := box12313_12_gram6_run0Rows.map Grid.ofRows
private theorem box12313_12_gram6_run0_eq : (box12313_12_gram5_left.bind (run row12313Orientation.signs 12 0x3241213043b7b49774a6429664b932a9a3b7a9b6a7b692b6)) = box12313_12_gram6_run0 := by decide +kernel

private theorem box12313_12_gram6_run : box12313_12_gram5_left.bind (run row12313Orientation.signs 12 0x3241213043b7b49774a6429664b932a9a3b7a9b6a7b692b6) = box12313_12_gram6_run0 :=
  box12313_12_gram6_run0_eq

def box12313_12_gram6 : Tree 12 := .close 12 0x3241213043b7b49774a6429664b932a9a3b7a9b6a7b692b6
private theorem box12313_12_gram6_checked : box12313_12_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram6_run (by decide +kernel)

private def box12313_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram5_right.bind (run row12313Orientation.signs 26 0x21b6b176b295b1a461a492a361b2b1a2a1426142a1323241213064b932a8a9b7a3b7b6a7a7b682b642b6429642b5b29592a33210))).map Grid.toRows)
private def box12313_12_gram7_run0 : Option (Grid 12) := box12313_12_gram7_run0Rows.map Grid.ofRows
private theorem box12313_12_gram7_run0_eq : (box12313_12_gram5_right.bind (run row12313Orientation.signs 26 0x21b6b176b295b1a461a492a361b2b1a2a1426142a1323241213064b932a8a9b7a3b7b6a7a7b682b642b6429642b5b29592a33210)) = box12313_12_gram7_run0 := by decide +kernel

private theorem box12313_12_gram7_run : box12313_12_gram5_right.bind (run row12313Orientation.signs 26 0x21b6b176b295b1a461a492a361b2b1a2a1426142a1323241213064b932a8a9b7a3b7b6a7a7b682b642b6429642b5b29592a33210) = box12313_12_gram7_run0 :=
  box12313_12_gram7_run0_eq

def box12313_12_gram7 : Tree 12 := .close 26 0x21b6b176b295b1a461a492a361b2b1a2a1426142a1323241213064b932a8a9b7a3b7b6a7a7b682b642b6429642b5b29592a33210
private theorem box12313_12_gram7_checked : box12313_12_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram7_run (by decide +kernel)

def box12313_12_gram5 : Tree 12 := .split 28 0x2130321043b7b49774a682b5b2952130321085b964b932a993b8b974213032a9a3b774a6a7b974b964b993b8b398a9b7b397b19792b692b5 6 11 (-70861200318567) box12313_12_gram6 box12313_12_gram7
private theorem box12313_12_gram5_checked : box12313_12_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram5_run box12313_12_gram5_left_eq box12313_12_gram5_right_eq box12313_12_gram6_checked box12313_12_gram7_checked

private theorem box12313_12_gram8_run : box12313_12_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_12_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_12_gram4_right

private def box12313_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram4_right 0 0 6 11 (-70861200318567) false).map Grid.toRows)
private def box12313_12_gram8_left : Option (Grid 12) := box12313_12_gram8_leftRows.map Grid.ofRows
private theorem box12313_12_gram8_left_eq : splitChild? row12313Orientation.signs box12313_12_gram4_right 0 0 6 11 (-70861200318567) false = box12313_12_gram8_left := by decide +kernel

private def box12313_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram4_right 0 0 6 11 (-70861200318567) true).map Grid.toRows)
private def box12313_12_gram8_right : Option (Grid 12) := box12313_12_gram8_rightRows.map Grid.ofRows
private theorem box12313_12_gram8_right_eq : splitChild? row12313Orientation.signs box12313_12_gram4_right 0 0 6 11 (-70861200318567) true = box12313_12_gram8_right := by decide +kernel

private def box12313_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_12_gram9_run0 : Option (Grid 12) := box12313_12_gram9_run0Rows.map Grid.ofRows
private theorem box12313_12_gram9_run0_eq : (box12313_12_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_12_gram9_run0 := by decide +kernel

private theorem box12313_12_gram9_run : box12313_12_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_12_gram9_run0 :=
  box12313_12_gram9_run0_eq

private def box12313_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram9_run0 0 0 9 11 (-70153573028456) false).map Grid.toRows)
private def box12313_12_gram9_left : Option (Grid 12) := box12313_12_gram9_leftRows.map Grid.ofRows
private theorem box12313_12_gram9_left_eq : splitChild? row12313Orientation.signs box12313_12_gram9_run0 0 0 9 11 (-70153573028456) false = box12313_12_gram9_left := by decide +kernel

private def box12313_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram9_run0 0 0 9 11 (-70153573028456) true).map Grid.toRows)
private def box12313_12_gram9_right : Option (Grid 12) := box12313_12_gram9_rightRows.map Grid.ofRows
private theorem box12313_12_gram9_right_eq : splitChild? row12313Orientation.signs box12313_12_gram9_run0 0 0 9 11 (-70153573028456) true = box12313_12_gram9_right := by decide +kernel

private def box12313_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram9_left.bind (run row12313Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box12313_12_gram10_run0 : Option (Grid 12) := box12313_12_gram10_run0Rows.map Grid.ofRows
private theorem box12313_12_gram10_run0_eq : (box12313_12_gram9_left.bind (run row12313Orientation.signs 1 0x85b9)) = box12313_12_gram10_run0 := by decide +kernel

private theorem box12313_12_gram10_run : box12313_12_gram9_left.bind (run row12313Orientation.signs 1 0x85b9) = box12313_12_gram10_run0 :=
  box12313_12_gram10_run0_eq

private def box12313_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram10_run0 0 0 6 11 (-92997719735622) false).map Grid.toRows)
private def box12313_12_gram10_left : Option (Grid 12) := box12313_12_gram10_leftRows.map Grid.ofRows
private theorem box12313_12_gram10_left_eq : splitChild? row12313Orientation.signs box12313_12_gram10_run0 0 0 6 11 (-92997719735622) false = box12313_12_gram10_left := by decide +kernel

private def box12313_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram10_run0 0 0 6 11 (-92997719735622) true).map Grid.toRows)
private def box12313_12_gram10_right : Option (Grid 12) := box12313_12_gram10_rightRows.map Grid.ofRows
private theorem box12313_12_gram10_right_eq : splitChild? row12313Orientation.signs box12313_12_gram10_run0 0 0 6 11 (-92997719735622) true = box12313_12_gram10_right := by decide +kernel

private def box12313_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram10_left.bind (run row12313Orientation.signs 7 0xb295829563b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_12_gram11_run0 : Option (Grid 12) := box12313_12_gram11_run0Rows.map Grid.ofRows
private theorem box12313_12_gram11_run0_eq : (box12313_12_gram10_left.bind (run row12313Orientation.signs 7 0xb295829563b7a7b692b682b6b386)) = box12313_12_gram11_run0 := by decide +kernel

private theorem box12313_12_gram11_run : box12313_12_gram10_left.bind (run row12313Orientation.signs 7 0xb295829563b7a7b692b682b6b386) = box12313_12_gram11_run0 :=
  box12313_12_gram11_run0_eq

private def box12313_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram11_run0 0 0 9 11 (-91936278800455) false).map Grid.toRows)
private def box12313_12_gram11_left : Option (Grid 12) := box12313_12_gram11_leftRows.map Grid.ofRows
private theorem box12313_12_gram11_left_eq : splitChild? row12313Orientation.signs box12313_12_gram11_run0 0 0 9 11 (-91936278800455) false = box12313_12_gram11_left := by decide +kernel

private def box12313_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram11_run0 0 0 9 11 (-91936278800455) true).map Grid.toRows)
private def box12313_12_gram11_right : Option (Grid 12) := box12313_12_gram11_rightRows.map Grid.ofRows
private theorem box12313_12_gram11_right_eq : splitChild? row12313Orientation.signs box12313_12_gram11_run0 0 0 9 11 (-91936278800455) true = box12313_12_gram11_right := by decide +kernel

private def box12313_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295))).map Grid.toRows)
private def box12313_12_gram12_run0 : Option (Grid 12) := box12313_12_gram12_run0Rows.map Grid.ofRows
private theorem box12313_12_gram12_run0_eq : (box12313_12_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295)) = box12313_12_gram12_run0 := by decide +kernel

private theorem box12313_12_gram12_run : box12313_12_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295) = box12313_12_gram12_run0 :=
  box12313_12_gram12_run0_eq

def box12313_12_gram12 : Tree 12 := .close 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295
private theorem box12313_12_gram12_checked : box12313_12_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram12_run (by decide +kernel)

private def box12313_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9))).map Grid.toRows)
private def box12313_12_gram13_run0 : Option (Grid 12) := box12313_12_gram13_run0Rows.map Grid.ofRows
private theorem box12313_12_gram13_run0_eq : (box12313_12_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9)) = box12313_12_gram13_run0 := by decide +kernel

private theorem box12313_12_gram13_run : box12313_12_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9) = box12313_12_gram13_run0 :=
  box12313_12_gram13_run0_eq

private def box12313_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram13_run0 0 0 6 11 (-104065979444149) false).map Grid.toRows)
private def box12313_12_gram13_left : Option (Grid 12) := box12313_12_gram13_leftRows.map Grid.ofRows
private theorem box12313_12_gram13_left_eq : splitChild? row12313Orientation.signs box12313_12_gram13_run0 0 0 6 11 (-104065979444149) false = box12313_12_gram13_left := by decide +kernel

private def box12313_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram13_run0 0 0 6 11 (-104065979444149) true).map Grid.toRows)
private def box12313_12_gram13_right : Option (Grid 12) := box12313_12_gram13_rightRows.map Grid.ofRows
private theorem box12313_12_gram13_right_eq : splitChild? row12313Orientation.signs box12313_12_gram13_run0 0 0 6 11 (-104065979444149) true = box12313_12_gram13_right := by decide +kernel

private def box12313_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210))).map Grid.toRows)
private def box12313_12_gram14_run0 : Option (Grid 12) := box12313_12_gram14_run0Rows.map Grid.ofRows
private theorem box12313_12_gram14_run0_eq : (box12313_12_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210)) = box12313_12_gram14_run0 := by decide +kernel

private def box12313_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2))).map Grid.toRows)
private def box12313_12_gram14_run32 : Option (Grid 12) := box12313_12_gram14_run32Rows.map Grid.ofRows
private theorem box12313_12_gram14_run32_eq : (box12313_12_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2)) = box12313_12_gram14_run32 := by decide +kernel

private theorem box12313_12_gram14_run : box12313_12_gram13_left.bind (run row12313Orientation.signs 35 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210) = box12313_12_gram14_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210 box12313_12_gram14_run0_eq (box12313_12_gram14_run32_eq)

def box12313_12_gram14 : Tree 12 := .close 35 0x817387a281a2a142714242717451724121305120321032b887a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b672b6b3863210
private theorem box12313_12_gram14_checked : box12313_12_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram14_run (by decide +kernel)

private def box12313_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram13_right.bind (run row12313Orientation.signs 13 0x4031321043752130321087a674a6b2952130a7b692b672b63210))).map Grid.toRows)
private def box12313_12_gram15_run0 : Option (Grid 12) := box12313_12_gram15_run0Rows.map Grid.ofRows
private theorem box12313_12_gram15_run0_eq : (box12313_12_gram13_right.bind (run row12313Orientation.signs 13 0x4031321043752130321087a674a6b2952130a7b692b672b63210)) = box12313_12_gram15_run0 := by decide +kernel

private theorem box12313_12_gram15_run : box12313_12_gram13_right.bind (run row12313Orientation.signs 13 0x4031321043752130321087a674a6b2952130a7b692b672b63210) = box12313_12_gram15_run0 :=
  box12313_12_gram15_run0_eq

private def box12313_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram15_run0 0 0 9 11 (-81044925914456) false).map Grid.toRows)
private def box12313_12_gram15_left : Option (Grid 12) := box12313_12_gram15_leftRows.map Grid.ofRows
private theorem box12313_12_gram15_left_eq : splitChild? row12313Orientation.signs box12313_12_gram15_run0 0 0 9 11 (-81044925914456) false = box12313_12_gram15_left := by decide +kernel

private def box12313_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram15_run0 0 0 9 11 (-81044925914456) true).map Grid.toRows)
private def box12313_12_gram15_right : Option (Grid 12) := box12313_12_gram15_rightRows.map Grid.ofRows
private theorem box12313_12_gram15_right_eq : splitChild? row12313Orientation.signs box12313_12_gram15_run0 0 0 9 11 (-81044925914456) true = box12313_12_gram15_right := by decide +kernel

private def box12313_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram15_left.bind (run row12313Orientation.signs 32 0x1083814343a281a280a2a382a082a342a142a04242713241403121304310321032b8a3b7b39774a64296a276b29582957295437540312130431085b975b984b974b964b993b832b897b692b6b29540314310))).map Grid.toRows)
private def box12313_12_gram16_run0 : Option (Grid 12) := box12313_12_gram16_run0Rows.map Grid.ofRows
private theorem box12313_12_gram16_run0_eq : (box12313_12_gram15_left.bind (run row12313Orientation.signs 32 0x1083814343a281a280a2a382a082a342a142a04242713241403121304310321032b8a3b7b39774a64296a276b29582957295437540312130431085b975b984b974b964b993b832b897b692b6b29540314310)) = box12313_12_gram16_run0 := by decide +kernel

private def box12313_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram16_run0.bind (run row12313Orientation.signs 9 0x1083814343a281a280a2a382a082a342a142))).map Grid.toRows)
private def box12313_12_gram16_run32 : Option (Grid 12) := box12313_12_gram16_run32Rows.map Grid.ofRows
private theorem box12313_12_gram16_run32_eq : (box12313_12_gram16_run0.bind (run row12313Orientation.signs 9 0x1083814343a281a280a2a382a082a342a142)) = box12313_12_gram16_run32 := by decide +kernel

private theorem box12313_12_gram16_run : box12313_12_gram15_left.bind (run row12313Orientation.signs 41 0x1083814343a281a280a2a382a082a342a142a04242713241403121304310321032b8a3b7b39774a64296a276b29582957295437540312130431085b975b984b974b964b993b832b897b692b6b29540314310) = box12313_12_gram16_run32 :=
  run_from_eq row12313Orientation.signs 32 9 0x1083814343a281a280a2a382a082a342a142a04242713241403121304310321032b8a3b7b39774a64296a276b29582957295437540312130431085b975b984b974b964b993b832b897b692b6b29540314310 box12313_12_gram16_run0_eq (box12313_12_gram16_run32_eq)

def box12313_12_gram16 : Tree 12 := .close 41 0x1083814343a281a280a2a382a082a342a142a04242713241403121304310321032b8a3b7b39774a64296a276b29582957295437540312130431085b975b984b974b964b993b832b897b692b6b29540314310
private theorem box12313_12_gram16_checked : box12313_12_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram16_run (by decide +kernel)

private def box12313_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram15_right.bind (run row12313Orientation.signs 29 0x7195519491747183745381a2a14251422130431053b832b8a8b674a64296b386a276829572954031431087b986b985b975b964b997b640314310))).map Grid.toRows)
private def box12313_12_gram17_run0 : Option (Grid 12) := box12313_12_gram17_run0Rows.map Grid.ofRows
private theorem box12313_12_gram17_run0_eq : (box12313_12_gram15_right.bind (run row12313Orientation.signs 29 0x7195519491747183745381a2a14251422130431053b832b8a8b674a64296b386a276829572954031431087b986b985b975b964b997b640314310)) = box12313_12_gram17_run0 := by decide +kernel

private theorem box12313_12_gram17_run : box12313_12_gram15_right.bind (run row12313Orientation.signs 29 0x7195519491747183745381a2a14251422130431053b832b8a8b674a64296b386a276829572954031431087b986b985b975b964b997b640314310) = box12313_12_gram17_run0 :=
  box12313_12_gram17_run0_eq

def box12313_12_gram17 : Tree 12 := .close 29 0x7195519491747183745381a2a14251422130431053b832b8a8b674a64296b386a276829572954031431087b986b985b975b964b997b640314310
private theorem box12313_12_gram17_checked : box12313_12_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram17_run (by decide +kernel)

def box12313_12_gram15 : Tree 12 := .split 13 0x4031321043752130321087a674a6b2952130a7b692b672b63210 9 11 (-81044925914456) box12313_12_gram16 box12313_12_gram17
private theorem box12313_12_gram15_checked : box12313_12_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram15_run box12313_12_gram15_left_eq box12313_12_gram15_right_eq box12313_12_gram16_checked box12313_12_gram17_checked

def box12313_12_gram13 : Tree 12 := .split 7 0x213053b832b84296829585b964b9 6 11 (-104065979444149) box12313_12_gram14 box12313_12_gram15
private theorem box12313_12_gram13_checked : box12313_12_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram13_run box12313_12_gram13_left_eq box12313_12_gram13_right_eq box12313_12_gram14_checked box12313_12_gram15_checked

def box12313_12_gram11 : Tree 12 := .split 7 0xb295829563b7a7b692b682b6b386 9 11 (-91936278800455) box12313_12_gram12 box12313_12_gram13
private theorem box12313_12_gram11_checked : box12313_12_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram11_run box12313_12_gram11_left_eq box12313_12_gram11_right_eq box12313_12_gram12_checked box12313_12_gram13_checked

private def box12313_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6))).map Grid.toRows)
private def box12313_12_gram18_run0 : Option (Grid 12) := box12313_12_gram18_run0Rows.map Grid.ofRows
private theorem box12313_12_gram18_run0_eq : (box12313_12_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6)) = box12313_12_gram18_run0 := by decide +kernel

private theorem box12313_12_gram18_run : box12313_12_gram10_right.bind (run row12313Orientation.signs 2 0xa7b692b6) = box12313_12_gram18_run0 :=
  box12313_12_gram18_run0_eq

private def box12313_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram18_run0 0 0 9 11 (-91936278800455) false).map Grid.toRows)
private def box12313_12_gram18_left : Option (Grid 12) := box12313_12_gram18_leftRows.map Grid.ofRows
private theorem box12313_12_gram18_left_eq : splitChild? row12313Orientation.signs box12313_12_gram18_run0 0 0 9 11 (-91936278800455) false = box12313_12_gram18_left := by decide +kernel

private def box12313_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram18_run0 0 0 9 11 (-91936278800455) true).map Grid.toRows)
private def box12313_12_gram18_right : Option (Grid 12) := box12313_12_gram18_rightRows.map Grid.ofRows
private theorem box12313_12_gram18_right_eq : splitChild? row12313Orientation.signs box12313_12_gram18_run0 0 0 9 11 (-91936278800455) true = box12313_12_gram18_right := by decide +kernel

private def box12313_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_12_gram19_run0 : Option (Grid 12) := box12313_12_gram19_run0Rows.map Grid.ofRows
private theorem box12313_12_gram19_run0_eq : (box12313_12_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6)) = box12313_12_gram19_run0 := by decide +kernel

private theorem box12313_12_gram19_run : box12313_12_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6) = box12313_12_gram19_run0 :=
  box12313_12_gram19_run0_eq

private def box12313_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram19_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12313_12_gram19_left : Option (Grid 12) := box12313_12_gram19_leftRows.map Grid.ofRows
private theorem box12313_12_gram19_left_eq : splitChild? row12313Orientation.signs box12313_12_gram19_run0 0 0 6 11 (-81929460027095) false = box12313_12_gram19_left := by decide +kernel

private def box12313_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram19_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12313_12_gram19_right : Option (Grid 12) := box12313_12_gram19_rightRows.map Grid.ofRows
private theorem box12313_12_gram19_right_eq : splitChild? row12313Orientation.signs box12313_12_gram19_run0 0 0 6 11 (-81929460027095) true = box12313_12_gram19_right := by decide +kernel

private def box12313_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram19_left.bind (run row12313Orientation.signs 32 0x321032a8217661a4a183a8b281a2a142a3212130321032a8a276a142a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b6a2b692b682b63210))).map Grid.toRows)
private def box12313_12_gram20_run0 : Option (Grid 12) := box12313_12_gram20_run0Rows.map Grid.ofRows
private theorem box12313_12_gram20_run0_eq : (box12313_12_gram19_left.bind (run row12313Orientation.signs 32 0x321032a8217661a4a183a8b281a2a142a3212130321032a8a276a142a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b6a2b692b682b63210)) = box12313_12_gram20_run0 := by decide +kernel

private def box12313_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram20_run0.bind (run row12313Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12313_12_gram20_run32 : Option (Grid 12) := box12313_12_gram20_run32Rows.map Grid.ofRows
private theorem box12313_12_gram20_run32_eq : (box12313_12_gram20_run0.bind (run row12313Orientation.signs 1 0x3210)) = box12313_12_gram20_run32 := by decide +kernel

private theorem box12313_12_gram20_run : box12313_12_gram19_left.bind (run row12313Orientation.signs 33 0x321032a8217661a4a183a8b281a2a142a3212130321032a8a276a142a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b6a2b692b682b63210) = box12313_12_gram20_run32 :=
  run_from_eq row12313Orientation.signs 32 1 0x321032a8217661a4a183a8b281a2a142a3212130321032a8a276a142a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b6a2b692b682b63210 box12313_12_gram20_run0_eq (box12313_12_gram20_run32_eq)

def box12313_12_gram20 : Tree 12 := .close 33 0x321032a8217661a4a183a8b281a2a142a3212130321032a8a276a142a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b6a2b692b682b63210
private theorem box12313_12_gram20_checked : box12313_12_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram20_run (by decide +kernel)

private def box12313_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram19_right.bind (run row12313Orientation.signs 29 0x321032a8a3b7a276217661a4a1837183b3a281a2a142a3212130321032a8a8b687b672b687a6a142213072ba86b932a8a3b7a7b6a2b642b63210))).map Grid.toRows)
private def box12313_12_gram21_run0 : Option (Grid 12) := box12313_12_gram21_run0Rows.map Grid.ofRows
private theorem box12313_12_gram21_run0_eq : (box12313_12_gram19_right.bind (run row12313Orientation.signs 29 0x321032a8a3b7a276217661a4a1837183b3a281a2a142a3212130321032a8a8b687b672b687a6a142213072ba86b932a8a3b7a7b6a2b642b63210)) = box12313_12_gram21_run0 := by decide +kernel

private theorem box12313_12_gram21_run : box12313_12_gram19_right.bind (run row12313Orientation.signs 29 0x321032a8a3b7a276217661a4a1837183b3a281a2a142a3212130321032a8a8b687b672b687a6a142213072ba86b932a8a3b7a7b6a2b642b63210) = box12313_12_gram21_run0 :=
  box12313_12_gram21_run0_eq

def box12313_12_gram21 : Tree 12 := .close 29 0x321032a8a3b7a276217661a4a1837183b3a281a2a142a3212130321032a8a8b687b672b687a6a142213072ba86b932a8a3b7a7b6a2b642b63210
private theorem box12313_12_gram21_checked : box12313_12_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram21_run (by decide +kernel)

def box12313_12_gram19 : Tree 12 := .split 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6 6 11 (-81929460027095) box12313_12_gram20 box12313_12_gram21
private theorem box12313_12_gram19_checked : box12313_12_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram19_run box12313_12_gram19_left_eq box12313_12_gram19_right_eq box12313_12_gram20_checked box12313_12_gram21_checked

private def box12313_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9))).map Grid.toRows)
private def box12313_12_gram22_run0 : Option (Grid 12) := box12313_12_gram22_run0Rows.map Grid.ofRows
private theorem box12313_12_gram22_run0_eq : (box12313_12_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9)) = box12313_12_gram22_run0 := by decide +kernel

private theorem box12313_12_gram22_run : box12313_12_gram18_right.bind (run row12313Orientation.signs 5 0x87a6829586b985b974b9) = box12313_12_gram22_run0 :=
  box12313_12_gram22_run0_eq

private def box12313_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram22_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12313_12_gram22_left : Option (Grid 12) := box12313_12_gram22_leftRows.map Grid.ofRows
private theorem box12313_12_gram22_left_eq : splitChild? row12313Orientation.signs box12313_12_gram22_run0 0 0 6 11 (-81929460027095) false = box12313_12_gram22_left := by decide +kernel

private def box12313_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_12_gram22_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12313_12_gram22_right : Option (Grid 12) := box12313_12_gram22_rightRows.map Grid.ofRows
private theorem box12313_12_gram22_right_eq : splitChild? row12313Orientation.signs box12313_12_gram22_run0 0 0 6 11 (-81929460027095) true = box12313_12_gram22_right := by decide +kernel

private def box12313_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram22_left.bind (run row12313Orientation.signs 32 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210a1975197b1945194917451422130321091a421303210a19797a691a432a8a197a9b6a8b674a64296213086b964b932a8a9b7a3b763b7a7b697b682b672b6b386))).map Grid.toRows)
private def box12313_12_gram23_run0 : Option (Grid 12) := box12313_12_gram23_run0Rows.map Grid.ofRows
private theorem box12313_12_gram23_run0_eq : (box12313_12_gram22_left.bind (run row12313Orientation.signs 32 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210a1975197b1945194917451422130321091a421303210a19797a691a432a8a197a9b6a8b674a64296213086b964b932a8a9b7a3b763b7a7b697b682b672b6b386)) = box12313_12_gram23_run0 := by decide +kernel

private def box12313_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram23_run0.bind (run row12313Orientation.signs 32 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210))).map Grid.toRows)
private def box12313_12_gram23_run32 : Option (Grid 12) := box12313_12_gram23_run32Rows.map Grid.ofRows
private theorem box12313_12_gram23_run32_eq : (box12313_12_gram23_run0.bind (run row12313Orientation.signs 32 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210)) = box12313_12_gram23_run32 := by decide +kernel

private def box12313_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram23_run32.bind (run row12313Orientation.signs 7 0x8132823181606130213063203210))).map Grid.toRows)
private def box12313_12_gram23_run64 : Option (Grid 12) := box12313_12_gram23_run64Rows.map Grid.ofRows
private theorem box12313_12_gram23_run64_eq : (box12313_12_gram23_run32.bind (run row12313Orientation.signs 7 0x8132823181606130213063203210)) = box12313_12_gram23_run64 := by decide +kernel

private theorem box12313_12_gram23_run : box12313_12_gram22_left.bind (run row12313Orientation.signs 71 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210a1975197b1945194917451422130321091a421303210a19797a691a432a8a197a9b6a8b674a64296213086b964b932a8a9b7a3b763b7a7b697b682b672b6b386) = box12313_12_gram23_run64 :=
  run_from_eq row12313Orientation.signs 32 39 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210a1975197b1945194917451422130321091a421303210a19797a691a432a8a197a9b6a8b674a64296213086b964b932a8a9b7a3b763b7a7b697b682b672b6b386 box12313_12_gram23_run0_eq (run_from_eq row12313Orientation.signs 32 7 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210 box12313_12_gram23_run32_eq (box12313_12_gram23_run64_eq))

def box12313_12_gram23 : Tree 12 := .close 71 0x813282318160613021306320321081b932a8b197a296219691a461a481a2a1429271425161302130321032a8a1975197a29691a460829271725160a8a197519791a4a08251424251a04121303210a1975197b1945194917451422130321091a421303210a19797a691a432a8a197a9b6a8b674a64296213086b964b932a8a9b7a3b763b7a7b697b682b672b6b386
private theorem box12313_12_gram23_checked : box12313_12_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box12313_12_gram23_run (by decide +kernel)

private def box12313_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram22_right.bind (run row12313Orientation.signs 32 0xa176a19461949174718381a291526152a142514242512130519751949174514291a43210a19797a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6))).map Grid.toRows)
private def box12313_12_gram24_run0 : Option (Grid 12) := box12313_12_gram24_run0Rows.map Grid.ofRows
private theorem box12313_12_gram24_run0_eq : (box12313_12_gram22_right.bind (run row12313Orientation.signs 32 0xa176a19461949174718381a291526152a142514242512130519751949174514291a43210a19797a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6)) = box12313_12_gram24_run0 := by decide +kernel

private def box12313_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram24_run0.bind (run row12313Orientation.signs 13 0xa176a19461949174718381a291526152a1425142425121305197))).map Grid.toRows)
private def box12313_12_gram24_run32 : Option (Grid 12) := box12313_12_gram24_run32Rows.map Grid.ofRows
private theorem box12313_12_gram24_run32_eq : (box12313_12_gram24_run0.bind (run row12313Orientation.signs 13 0xa176a19461949174718381a291526152a1425142425121305197)) = box12313_12_gram24_run32 := by decide +kernel

private theorem box12313_12_gram24_run : box12313_12_gram22_right.bind (run row12313Orientation.signs 45 0xa176a19461949174718381a291526152a142514242512130519751949174514291a43210a19797a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6) = box12313_12_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 13 0xa176a19461949174718381a291526152a142514242512130519751949174514291a43210a19797a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6 box12313_12_gram24_run0_eq (box12313_12_gram24_run32_eq)

def box12313_12_gram24 : Tree 12 := .close 45 0xa176a19461949174718381a291526152a142514242512130519751949174514291a43210a19797a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a8b6a7b697b6
private theorem box12313_12_gram24_checked : box12313_12_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram24_run (by decide +kernel)

def box12313_12_gram22 : Tree 12 := .split 5 0x87a6829586b985b974b9 6 11 (-81929460027095) box12313_12_gram23 box12313_12_gram24
private theorem box12313_12_gram22_checked : box12313_12_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram22_run box12313_12_gram22_left_eq box12313_12_gram22_right_eq box12313_12_gram23_checked box12313_12_gram24_checked

def box12313_12_gram18 : Tree 12 := .split 2 0xa7b692b6 9 11 (-91936278800455) box12313_12_gram19 box12313_12_gram22
private theorem box12313_12_gram18_checked : box12313_12_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram18_run box12313_12_gram18_left_eq box12313_12_gram18_right_eq box12313_12_gram19_checked box12313_12_gram22_checked

def box12313_12_gram10 : Tree 12 := .split 1 0x85b9 6 11 (-92997719735622) box12313_12_gram11 box12313_12_gram18
private theorem box12313_12_gram10_checked : box12313_12_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram10_run box12313_12_gram10_left_eq box12313_12_gram10_right_eq box12313_12_gram11_checked box12313_12_gram18_checked

private def box12313_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram9_right.bind (run row12313Orientation.signs 3 0x85b9b98585b9))).map Grid.toRows)
private def box12313_12_gram25_run0 : Option (Grid 12) := box12313_12_gram25_run0Rows.map Grid.ofRows
private theorem box12313_12_gram25_run0_eq : (box12313_12_gram9_right.bind (run row12313Orientation.signs 3 0x85b9b98585b9)) = box12313_12_gram25_run0 := by decide +kernel

private theorem box12313_12_gram25_run : box12313_12_gram9_right.bind (run row12313Orientation.signs 3 0x85b9b98585b9) = box12313_12_gram25_run0 :=
  box12313_12_gram25_run0_eq

def box12313_12_gram25 : Tree 12 := .close 3 0x85b9b98585b9
private theorem box12313_12_gram25_checked : box12313_12_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram25_run (by decide +kernel)

def box12313_12_gram9 : Tree 12 := .split 1 0xb386 9 11 (-70153573028456) box12313_12_gram10 box12313_12_gram25
private theorem box12313_12_gram9_checked : box12313_12_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_12_gram9_run box12313_12_gram9_left_eq box12313_12_gram9_right_eq box12313_12_gram10_checked box12313_12_gram25_checked

private def box12313_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_12_gram8_right.bind (run row12313Orientation.signs 4 0xa6b7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_12_gram26_run0 : Option (Grid 12) := box12313_12_gram26_run0Rows.map Grid.ofRows
private theorem box12313_12_gram26_run0_eq : (box12313_12_gram8_right.bind (run row12313Orientation.signs 4 0xa6b7a7b6b6a7a7b6)) = box12313_12_gram26_run0 := by decide +kernel

private theorem box12313_12_gram26_run : box12313_12_gram8_right.bind (run row12313Orientation.signs 4 0xa6b7a7b6b6a7a7b6) = box12313_12_gram26_run0 :=
  box12313_12_gram26_run0_eq

def box12313_12_gram26 : Tree 12 := .close 4 0xa6b7a7b6b6a7a7b6
private theorem box12313_12_gram26_checked : box12313_12_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_12_gram26_run (by decide +kernel)

def box12313_12_gram8 : Tree 12 := .split 0 0x0 6 11 (-70861200318567) box12313_12_gram9 box12313_12_gram26
private theorem box12313_12_gram8_checked : box12313_12_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram8_run box12313_12_gram8_left_eq box12313_12_gram8_right_eq box12313_12_gram9_checked box12313_12_gram26_checked

def box12313_12_gram4 : Tree 12 := .split 0 0x0 9 11 (-113718984572453) box12313_12_gram5 box12313_12_gram8
private theorem box12313_12_gram4_checked : box12313_12_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_12_gram4_run box12313_12_gram4_left_eq box12313_12_gram4_right_eq box12313_12_gram5_checked box12313_12_gram8_checked

def box12313_12_gram0 : Tree 12 := .split 5 0x3210213032102130a386 6 11 (-115134239152676) box12313_12_gram1 box12313_12_gram4
private theorem box12313_12_gram0_checked : box12313_12_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_12_start = true :=
  Tree.checkToFrom_split_eq box12313_12_gram0_run box12313_12_gram0_left_eq box12313_12_gram0_right_eq box12313_12_gram1_checked box12313_12_gram4_checked

def box12313_12 : CoherenceTree 12 := .box box12313_12_gram0

theorem box12313_12_checked : box12313_12.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12313_12_gram0)
    box12313_12_start_eq box12313_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
