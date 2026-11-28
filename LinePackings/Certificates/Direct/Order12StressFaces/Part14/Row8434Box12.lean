module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box8434_12_start : Option (Grid 12) := box8434_12_startRows.map Grid.ofRows
private theorem box8434_12_start_eq : (some (angleStart row8434Pattern row8434Cuts (208221114021707, 208590549928640))) = box8434_12_start := by decide +kernel

private def box8434_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b9648787a6ba9575b49874b3748174))).map Grid.toRows)
private def box8434_12_gram0_run0 : Option (Grid 12) := box8434_12_gram0_run0Rows.map Grid.ofRows
private theorem box8434_12_gram0_run0_eq : (box8434_12_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b9648787a6ba9575b49874b3748174)) = box8434_12_gram0_run0 := by decide +kernel

private theorem box8434_12_gram0_run : box8434_12_start.bind (run row8434Orientation.signs 18 0x213032102130321021303210403121307143437154b9648787a6ba9575b49874b3748174) = box8434_12_gram0_run0 :=
  box8434_12_gram0_run0_eq

private def box8434_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram0_run0 0 0 1 8 (142085459440406) false).map Grid.toRows)
private def box8434_12_gram0_left : Option (Grid 12) := box8434_12_gram0_leftRows.map Grid.ofRows
private theorem box8434_12_gram0_left_eq : splitChild? row8434Orientation.signs box8434_12_gram0_run0 0 0 1 8 (142085459440406) false = box8434_12_gram0_left := by decide +kernel

private def box8434_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram0_run0 0 0 1 8 (142085459440406) true).map Grid.toRows)
private def box8434_12_gram0_right : Option (Grid 12) := box8434_12_gram0_rightRows.map Grid.ofRows
private theorem box8434_12_gram0_right_eq : splitChild? row8434Orientation.signs box8434_12_gram0_run0 0 0 1 8 (142085459440406) true = box8434_12_gram0_right := by decide +kernel

private def box8434_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_12_gram1_run0 : Option (Grid 12) := box8434_12_gram1_run0Rows.map Grid.ofRows
private theorem box8434_12_gram1_run0_eq : (box8434_12_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_12_gram1_run0 := by decide +kernel

private theorem box8434_12_gram1_run : box8434_12_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_12_gram1_run0 :=
  box8434_12_gram1_run0_eq

private def box8434_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram1_run0 0 0 1 7 (64820625199136) false).map Grid.toRows)
private def box8434_12_gram1_left : Option (Grid 12) := box8434_12_gram1_leftRows.map Grid.ofRows
private theorem box8434_12_gram1_left_eq : splitChild? row8434Orientation.signs box8434_12_gram1_run0 0 0 1 7 (64820625199136) false = box8434_12_gram1_left := by decide +kernel

private def box8434_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram1_run0 0 0 1 7 (64820625199136) true).map Grid.toRows)
private def box8434_12_gram1_right : Option (Grid 12) := box8434_12_gram1_rightRows.map Grid.ofRows
private theorem box8434_12_gram1_right_eq : splitChild? row8434Orientation.signs box8434_12_gram1_run0 0 0 1 7 (64820625199136) true = box8434_12_gram1_right := by decide +kernel

private def box8434_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031))).map Grid.toRows)
private def box8434_12_gram2_run0 : Option (Grid 12) := box8434_12_gram2_run0Rows.map Grid.ofRows
private theorem box8434_12_gram2_run0_eq : (box8434_12_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031)) = box8434_12_gram2_run0 := by decide +kernel

private theorem box8434_12_gram2_run : box8434_12_gram1_left.bind (run row8434Orientation.signs 7 0xa041904191a451a4a17440717031) = box8434_12_gram2_run0 :=
  box8434_12_gram2_run0_eq

private def box8434_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram2_run0 0 0 1 8 (108832914196289) false).map Grid.toRows)
private def box8434_12_gram2_left : Option (Grid 12) := box8434_12_gram2_leftRows.map Grid.ofRows
private theorem box8434_12_gram2_left_eq : splitChild? row8434Orientation.signs box8434_12_gram2_run0 0 0 1 8 (108832914196289) false = box8434_12_gram2_left := by decide +kernel

private def box8434_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram2_run0 0 0 1 8 (108832914196289) true).map Grid.toRows)
private def box8434_12_gram2_right : Option (Grid 12) := box8434_12_gram2_rightRows.map Grid.ofRows
private theorem box8434_12_gram2_right_eq : splitChild? row8434Orientation.signs box8434_12_gram2_run0 0 0 1 8 (108832914196289) true = box8434_12_gram2_right := by decide +kernel

private def box8434_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841))).map Grid.toRows)
private def box8434_12_gram3_run0 : Option (Grid 12) := box8434_12_gram3_run0Rows.map Grid.ofRows
private theorem box8434_12_gram3_run0_eq : (box8434_12_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841)) = box8434_12_gram3_run0 := by decide +kernel

private theorem box8434_12_gram3_run : box8434_12_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841) = box8434_12_gram3_run0 :=
  box8434_12_gram3_run0_eq

private def box8434_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram3_run0 0 0 1 7 (45704393341797) false).map Grid.toRows)
private def box8434_12_gram3_left : Option (Grid 12) := box8434_12_gram3_leftRows.map Grid.ofRows
private theorem box8434_12_gram3_left_eq : splitChild? row8434Orientation.signs box8434_12_gram3_run0 0 0 1 7 (45704393341797) false = box8434_12_gram3_left := by decide +kernel

private def box8434_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram3_run0 0 0 1 7 (45704393341797) true).map Grid.toRows)
private def box8434_12_gram3_right : Option (Grid 12) := box8434_12_gram3_rightRows.map Grid.ofRows
private theorem box8434_12_gram3_right_eq : splitChild? row8434Orientation.signs box8434_12_gram3_run0 0 0 1 7 (45704393341797) true = box8434_12_gram3_right := by decide +kernel

private def box8434_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram3_left.bind (run row8434Orientation.signs 29 0x3120218782967296928692b5b2918291926161702130321021989286b174769182916170b4878296928691a49874a17476918271607187417031))).map Grid.toRows)
private def box8434_12_gram4_run0 : Option (Grid 12) := box8434_12_gram4_run0Rows.map Grid.ofRows
private theorem box8434_12_gram4_run0_eq : (box8434_12_gram3_left.bind (run row8434Orientation.signs 29 0x3120218782967296928692b5b2918291926161702130321021989286b174769182916170b4878296928691a49874a17476918271607187417031)) = box8434_12_gram4_run0 := by decide +kernel

private theorem box8434_12_gram4_run : box8434_12_gram3_left.bind (run row8434Orientation.signs 29 0x3120218782967296928692b5b2918291926161702130321021989286b174769182916170b4878296928691a49874a17476918271607187417031) = box8434_12_gram4_run0 :=
  box8434_12_gram4_run0_eq

def box8434_12_gram4 : Tree 12 := .close 29 0x3120218782967296928692b5b2918291926161702130321021989286b174769182916170b4878296928691a49874a17476918271607187417031
private theorem box8434_12_gram4_checked : box8434_12_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram4_run (by decide +kernel)

private def box8434_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram3_right.bind (run row8434Orientation.signs 14 0x84308310431040978096908698748374907480716071407187417031))).map Grid.toRows)
private def box8434_12_gram5_run0 : Option (Grid 12) := box8434_12_gram5_run0Rows.map Grid.ofRows
private theorem box8434_12_gram5_run0_eq : (box8434_12_gram3_right.bind (run row8434Orientation.signs 14 0x84308310431040978096908698748374907480716071407187417031)) = box8434_12_gram5_run0 := by decide +kernel

private theorem box8434_12_gram5_run : box8434_12_gram3_right.bind (run row8434Orientation.signs 14 0x84308310431040978096908698748374907480716071407187417031) = box8434_12_gram5_run0 :=
  box8434_12_gram5_run0_eq

def box8434_12_gram5 : Tree 12 := .close 14 0x84308310431040978096908698748374907480716071407187417031
private theorem box8434_12_gram5_checked : box8434_12_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram5_run (by decide +kernel)

def box8434_12_gram3 : Tree 12 := .split 7 0x7296769176a872a861a8a8949841 1 7 (45704393341797) box8434_12_gram4 box8434_12_gram5
private theorem box8434_12_gram3_checked : box8434_12_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram3_run box8434_12_gram3_left_eq box8434_12_gram3_right_eq box8434_12_gram4_checked box8434_12_gram5_checked

private def box8434_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841))).map Grid.toRows)
private def box8434_12_gram6_run0 : Option (Grid 12) := box8434_12_gram6_run0Rows.map Grid.ofRows
private theorem box8434_12_gram6_run0_eq : (box8434_12_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841)) = box8434_12_gram6_run0 := by decide +kernel

private theorem box8434_12_gram6_run : box8434_12_gram2_right.bind (run row8434Orientation.signs 4 0x769161a8a8949841) = box8434_12_gram6_run0 :=
  box8434_12_gram6_run0_eq

private def box8434_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram6_run0 0 0 1 7 (45704393341797) false).map Grid.toRows)
private def box8434_12_gram6_left : Option (Grid 12) := box8434_12_gram6_leftRows.map Grid.ofRows
private theorem box8434_12_gram6_left_eq : splitChild? row8434Orientation.signs box8434_12_gram6_run0 0 0 1 7 (45704393341797) false = box8434_12_gram6_left := by decide +kernel

private def box8434_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram6_run0 0 0 1 7 (45704393341797) true).map Grid.toRows)
private def box8434_12_gram6_right : Option (Grid 12) := box8434_12_gram6_rightRows.map Grid.ofRows
private theorem box8434_12_gram6_right_eq : splitChild? row8434Orientation.signs box8434_12_gram6_run0 0 0 1 7 (45704393341797) true = box8434_12_gram6_right := by decide +kernel

private def box8434_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram6_left.bind (run row8434Orientation.signs 17 0x7691607161707691617091a451a4a174a0749074b073769143719071607140717031))).map Grid.toRows)
private def box8434_12_gram7_run0 : Option (Grid 12) := box8434_12_gram7_run0Rows.map Grid.ofRows
private theorem box8434_12_gram7_run0_eq : (box8434_12_gram6_left.bind (run row8434Orientation.signs 17 0x7691607161707691617091a451a4a174a0749074b073769143719071607140717031)) = box8434_12_gram7_run0 := by decide +kernel

private theorem box8434_12_gram7_run : box8434_12_gram6_left.bind (run row8434Orientation.signs 17 0x7691607161707691617091a451a4a174a0749074b073769143719071607140717031) = box8434_12_gram7_run0 :=
  box8434_12_gram7_run0_eq

private def box8434_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram7_run0 0 0 1 8 (125459186818347) false).map Grid.toRows)
private def box8434_12_gram7_left : Option (Grid 12) := box8434_12_gram7_leftRows.map Grid.ofRows
private theorem box8434_12_gram7_left_eq : splitChild? row8434Orientation.signs box8434_12_gram7_run0 0 0 1 8 (125459186818347) false = box8434_12_gram7_left := by decide +kernel

private def box8434_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram7_run0 0 0 1 8 (125459186818347) true).map Grid.toRows)
private def box8434_12_gram7_right : Option (Grid 12) := box8434_12_gram7_rightRows.map Grid.ofRows
private theorem box8434_12_gram7_right_eq : splitChild? row8434Orientation.signs box8434_12_gram7_run0 0 0 1 8 (125459186818347) true = box8434_12_gram7_right := by decide +kernel

private def box8434_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram7_left.bind (run row8434Orientation.signs 32 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a061707540652051b950b954a7b0a5506276916591b971b071607151a06170754051b9b174b0435062769165916071617061a8b487a894987476918071607187416170))).map Grid.toRows)
private def box8434_12_gram8_run0 : Option (Grid 12) := box8434_12_gram8_run0Rows.map Grid.ofRows
private theorem box8434_12_gram8_run0_eq : (box8434_12_gram7_left.bind (run row8434Orientation.signs 32 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a061707540652051b950b954a7b0a5506276916591b971b071607151a06170754051b9b174b0435062769165916071617061a8b487a894987476918071607187416170)) = box8434_12_gram8_run0 := by decide +kernel

private def box8434_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram8_run0.bind (run row8434Orientation.signs 28 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a06170))).map Grid.toRows)
private def box8434_12_gram8_run32 : Option (Grid 12) := box8434_12_gram8_run32Rows.map Grid.ofRows
private theorem box8434_12_gram8_run32_eq : (box8434_12_gram8_run0.bind (run row8434Orientation.signs 28 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a06170)) = box8434_12_gram8_run32 := by decide +kernel

private theorem box8434_12_gram8_run : box8434_12_gram7_left.bind (run row8434Orientation.signs 60 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a061707540652051b950b954a7b0a5506276916591b971b071607151a06170754051b9b174b0435062769165916071617061a8b487a894987476918071607187416170) = box8434_12_gram8_run32 :=
  run_from_eq row8434Orientation.signs 32 28 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a061707540652051b950b954a7b0a5506276916591b971b071607151a06170754051b9b174b0435062769165916071617061a8b487a894987476918071607187416170 box8434_12_gram8_run0_eq (box8434_12_gram8_run32_eq)

def box8434_12_gram8 : Tree 12 := .close 60 0x70b880b7809690b570b5b0959874907470545062605287b16591b971b071607151a0b1706170652050b954a7b09550627691659151a061707540652051b950b954a7b0a5506276916591b971b071607151a06170754051b9b174b0435062769165916071617061a8b487a894987476918071607187416170
private theorem box8434_12_gram8_checked : box8434_12_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram8_run (by decide +kernel)

private def box8434_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram7_right.bind (run row8434Orientation.signs 29 0xb0a5ba74a0745062605270b140b16591b481b07151a0b170b0a5ba74506250a1ba916591607151b9b187b174b07461a8b4877691a84187416170))).map Grid.toRows)
private def box8434_12_gram9_run0 : Option (Grid 12) := box8434_12_gram9_run0Rows.map Grid.ofRows
private theorem box8434_12_gram9_run0_eq : (box8434_12_gram7_right.bind (run row8434Orientation.signs 29 0xb0a5ba74a0745062605270b140b16591b481b07151a0b170b0a5ba74506250a1ba916591607151b9b187b174b07461a8b4877691a84187416170)) = box8434_12_gram9_run0 := by decide +kernel

private theorem box8434_12_gram9_run : box8434_12_gram7_right.bind (run row8434Orientation.signs 29 0xb0a5ba74a0745062605270b140b16591b481b07151a0b170b0a5ba74506250a1ba916591607151b9b187b174b07461a8b4877691a84187416170) = box8434_12_gram9_run0 :=
  box8434_12_gram9_run0_eq

def box8434_12_gram9 : Tree 12 := .close 29 0xb0a5ba74a0745062605270b140b16591b481b07151a0b170b0a5ba74506250a1ba916591607151b9b187b174b07461a8b4877691a84187416170
private theorem box8434_12_gram9_checked : box8434_12_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram9_run (by decide +kernel)

def box8434_12_gram7 : Tree 12 := .split 17 0x7691607161707691617091a451a4a174a0749074b073769143719071607140717031 1 8 (125459186818347) box8434_12_gram8 box8434_12_gram9
private theorem box8434_12_gram7_checked : box8434_12_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram7_run box8434_12_gram7_left_eq box8434_12_gram7_right_eq box8434_12_gram8_checked box8434_12_gram9_checked

private def box8434_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram6_right.bind (run row8434Orientation.signs 30 0x705454a3506260526591607151a061705340532053a9a3979374506276916591607151a0617061a893a491a4a174a074507450624371607140717031))).map Grid.toRows)
private def box8434_12_gram10_run0 : Option (Grid 12) := box8434_12_gram10_run0Rows.map Grid.ofRows
private theorem box8434_12_gram10_run0_eq : (box8434_12_gram6_right.bind (run row8434Orientation.signs 30 0x705454a3506260526591607151a061705340532053a9a3979374506276916591607151a0617061a893a491a4a174a074507450624371607140717031)) = box8434_12_gram10_run0 := by decide +kernel

private theorem box8434_12_gram10_run : box8434_12_gram6_right.bind (run row8434Orientation.signs 30 0x705454a3506260526591607151a061705340532053a9a3979374506276916591607151a0617061a893a491a4a174a074507450624371607140717031) = box8434_12_gram10_run0 :=
  box8434_12_gram10_run0_eq

def box8434_12_gram10 : Tree 12 := .close 30 0x705454a3506260526591607151a061705340532053a9a3979374506276916591607151a0617061a893a491a4a174a074507450624371607140717031
private theorem box8434_12_gram10_checked : box8434_12_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram10_run (by decide +kernel)

def box8434_12_gram6 : Tree 12 := .split 4 0x769161a8a8949841 1 7 (45704393341797) box8434_12_gram7 box8434_12_gram10
private theorem box8434_12_gram6_checked : box8434_12_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram6_run box8434_12_gram6_left_eq box8434_12_gram6_right_eq box8434_12_gram7_checked box8434_12_gram10_checked

def box8434_12_gram2 : Tree 12 := .split 7 0xa041904191a451a4a17440717031 1 8 (108832914196289) box8434_12_gram3 box8434_12_gram6
private theorem box8434_12_gram2_checked : box8434_12_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram2_run box8434_12_gram2_left_eq box8434_12_gram2_right_eq box8434_12_gram3_checked box8434_12_gram6_checked

private def box8434_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram1_right.bind (run row8434Orientation.signs 12 0xb07398a19041403176a8a17491748174a073714343717031))).map Grid.toRows)
private def box8434_12_gram11_run0 : Option (Grid 12) := box8434_12_gram11_run0Rows.map Grid.ofRows
private theorem box8434_12_gram11_run0_eq : (box8434_12_gram1_right.bind (run row8434Orientation.signs 12 0xb07398a19041403176a8a17491748174a073714343717031)) = box8434_12_gram11_run0 := by decide +kernel

private theorem box8434_12_gram11_run : box8434_12_gram1_right.bind (run row8434Orientation.signs 12 0xb07398a19041403176a8a17491748174a073714343717031) = box8434_12_gram11_run0 :=
  box8434_12_gram11_run0_eq

private def box8434_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram11_run0 0 0 1 8 (122540196327794) false).map Grid.toRows)
private def box8434_12_gram11_left : Option (Grid 12) := box8434_12_gram11_leftRows.map Grid.ofRows
private theorem box8434_12_gram11_left_eq : splitChild? row8434Orientation.signs box8434_12_gram11_run0 0 0 1 8 (122540196327794) false = box8434_12_gram11_left := by decide +kernel

private def box8434_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram11_run0 0 0 1 8 (122540196327794) true).map Grid.toRows)
private def box8434_12_gram11_right : Option (Grid 12) := box8434_12_gram11_rightRows.map Grid.ofRows
private theorem box8434_12_gram11_right_eq : splitChild? row8434Orientation.signs box8434_12_gram11_run0 0 0 1 8 (122540196327794) true = box8434_12_gram11_right := by decide +kernel

private def box8434_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram11_left.bind (run row8434Orientation.signs 31 0x60526591509151a051b950b961a860a8a097908691a451a4a894b1849874a174b074a0749074b0439071807160714071874170316198b487718498748741))).map Grid.toRows)
private def box8434_12_gram12_run0 : Option (Grid 12) := box8434_12_gram12_run0Rows.map Grid.ofRows
private theorem box8434_12_gram12_run0_eq : (box8434_12_gram11_left.bind (run row8434Orientation.signs 31 0x60526591509151a051b950b961a860a8a097908691a451a4a894b1849874a174b074a0749074b0439071807160714071874170316198b487718498748741)) = box8434_12_gram12_run0 := by decide +kernel

private theorem box8434_12_gram12_run : box8434_12_gram11_left.bind (run row8434Orientation.signs 31 0x60526591509151a051b950b961a860a8a097908691a451a4a894b1849874a174b074a0749074b0439071807160714071874170316198b487718498748741) = box8434_12_gram12_run0 :=
  box8434_12_gram12_run0_eq

def box8434_12_gram12 : Tree 12 := .close 31 0x60526591509151a051b950b961a860a8a097908691a451a4a894b1849874a174b074a0749074b0439071807160714071874170316198b487718498748741
private theorem box8434_12_gram12_checked : box8434_12_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram12_run (by decide +kernel)

private def box8434_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram11_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_12_gram13_run0 : Option (Grid 12) := box8434_12_gram13_run0Rows.map Grid.ofRows
private theorem box8434_12_gram13_run0_eq : (box8434_12_gram11_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_12_gram13_run0 := by decide +kernel

private theorem box8434_12_gram13_run : box8434_12_gram11_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_12_gram13_run0 :=
  box8434_12_gram13_run0_eq

private def box8434_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram13_run0 0 0 1 7 (83828499123006) false).map Grid.toRows)
private def box8434_12_gram13_left : Option (Grid 12) := box8434_12_gram13_leftRows.map Grid.ofRows
private theorem box8434_12_gram13_left_eq : splitChild? row8434Orientation.signs box8434_12_gram13_run0 0 0 1 7 (83828499123006) false = box8434_12_gram13_left := by decide +kernel

private def box8434_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram13_run0 0 0 1 7 (83828499123006) true).map Grid.toRows)
private def box8434_12_gram13_right : Option (Grid 12) := box8434_12_gram13_rightRows.map Grid.ofRows
private theorem box8434_12_gram13_right_eq : splitChild? row8434Orientation.signs box8434_12_gram13_run0 0 0 1 7 (83828499123006) true = box8434_12_gram13_right := by decide +kernel

private def box8434_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram13_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265915091907151a061a860a8b48791a451a4a8949874a174a0745062437180716071407187417031))).map Grid.toRows)
private def box8434_12_gram14_run0 : Option (Grid 12) := box8434_12_gram14_run0Rows.map Grid.ofRows
private theorem box8434_12_gram14_run0_eq : (box8434_12_gram13_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265915091907151a061a860a8b48791a451a4a8949874a174a0745062437180716071407187417031)) = box8434_12_gram14_run0 := by decide +kernel

private theorem box8434_12_gram14_run : box8434_12_gram13_left.bind (run row8434Orientation.signs 25 0xb095b074b0435062605265915091907151a061a860a8b48791a451a4a8949874a174a0745062437180716071407187417031) = box8434_12_gram14_run0 :=
  box8434_12_gram14_run0_eq

def box8434_12_gram14 : Tree 12 := .close 25 0xb095b074b0435062605265915091907151a061a860a8b48791a451a4a8949874a174a0745062437180716071407187417031
private theorem box8434_12_gram14_checked : box8434_12_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram14_run (by decide +kernel)

private def box8434_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram13_right.bind (run row8434Orientation.signs 31 0x8062605265918291609150919071807160719261703151a02170723061a8a0978296928691a451a4a8949874a17490745074714372914371907187417031))).map Grid.toRows)
private def box8434_12_gram15_run0 : Option (Grid 12) := box8434_12_gram15_run0Rows.map Grid.ofRows
private theorem box8434_12_gram15_run0_eq : (box8434_12_gram13_right.bind (run row8434Orientation.signs 31 0x8062605265918291609150919071807160719261703151a02170723061a8a0978296928691a451a4a8949874a17490745074714372914371907187417031)) = box8434_12_gram15_run0 := by decide +kernel

private theorem box8434_12_gram15_run : box8434_12_gram13_right.bind (run row8434Orientation.signs 31 0x8062605265918291609150919071807160719261703151a02170723061a8a0978296928691a451a4a8949874a17490745074714372914371907187417031) = box8434_12_gram15_run0 :=
  box8434_12_gram15_run0_eq

def box8434_12_gram15 : Tree 12 := .close 31 0x8062605265918291609150919071807160719261703151a02170723061a8a0978296928691a451a4a8949874a17490745074714372914371907187417031
private theorem box8434_12_gram15_checked : box8434_12_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram15_run (by decide +kernel)

def box8434_12_gram13 : Tree 12 := .split 1 0x61a8 1 7 (83828499123006) box8434_12_gram14 box8434_12_gram15
private theorem box8434_12_gram13_checked : box8434_12_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram13_run box8434_12_gram13_left_eq box8434_12_gram13_right_eq box8434_12_gram14_checked box8434_12_gram15_checked

def box8434_12_gram11 : Tree 12 := .split 12 0xb07398a19041403176a8a17491748174a073714343717031 1 8 (122540196327794) box8434_12_gram12 box8434_12_gram13
private theorem box8434_12_gram11_checked : box8434_12_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram11_run box8434_12_gram11_left_eq box8434_12_gram11_right_eq box8434_12_gram12_checked box8434_12_gram13_checked

def box8434_12_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (64820625199136) box8434_12_gram2 box8434_12_gram11
private theorem box8434_12_gram1_checked : box8434_12_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram1_run box8434_12_gram1_left_eq box8434_12_gram1_right_eq box8434_12_gram2_checked box8434_12_gram11_checked

private def box8434_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_12_gram16_run0 : Option (Grid 12) := box8434_12_gram16_run0Rows.map Grid.ofRows
private theorem box8434_12_gram16_run0_eq : (box8434_12_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_12_gram16_run0 := by decide +kernel

private theorem box8434_12_gram16_run : box8434_12_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_12_gram16_run0 :=
  box8434_12_gram16_run0_eq

private def box8434_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram16_run0 0 0 1 7 (70041860138305) false).map Grid.toRows)
private def box8434_12_gram16_left : Option (Grid 12) := box8434_12_gram16_leftRows.map Grid.ofRows
private theorem box8434_12_gram16_left_eq : splitChild? row8434Orientation.signs box8434_12_gram16_run0 0 0 1 7 (70041860138305) false = box8434_12_gram16_left := by decide +kernel

private def box8434_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram16_run0 0 0 1 7 (70041860138305) true).map Grid.toRows)
private def box8434_12_gram16_right : Option (Grid 12) := box8434_12_gram16_rightRows.map Grid.ofRows
private theorem box8434_12_gram16_right_eq : splitChild? row8434Orientation.signs box8434_12_gram16_run0 0 0 1 7 (70041860138305) true = box8434_12_gram16_right := by decide +kernel

private def box8434_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram16_left.bind (run row8434Orientation.signs 8 0x51a4a174a0419041a197917440717031))).map Grid.toRows)
private def box8434_12_gram17_run0 : Option (Grid 12) := box8434_12_gram17_run0Rows.map Grid.ofRows
private theorem box8434_12_gram17_run0_eq : (box8434_12_gram16_left.bind (run row8434Orientation.signs 8 0x51a4a174a0419041a197917440717031)) = box8434_12_gram17_run0 := by decide +kernel

private theorem box8434_12_gram17_run : box8434_12_gram16_left.bind (run row8434Orientation.signs 8 0x51a4a174a0419041a197917440717031) = box8434_12_gram17_run0 :=
  box8434_12_gram17_run0_eq

private def box8434_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_run0 0 0 1 8 (175338004684523) false).map Grid.toRows)
private def box8434_12_gram17_left : Option (Grid 12) := box8434_12_gram17_leftRows.map Grid.ofRows
private theorem box8434_12_gram17_left_eq : splitChild? row8434Orientation.signs box8434_12_gram17_run0 0 0 1 8 (175338004684523) false = box8434_12_gram17_left := by decide +kernel

private def box8434_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_run0 0 0 1 8 (175338004684523) true).map Grid.toRows)
private def box8434_12_gram17_right : Option (Grid 12) := box8434_12_gram17_rightRows.map Grid.ofRows
private theorem box8434_12_gram17_right_eq : splitChild? row8434Orientation.signs box8434_12_gram17_run0 0 0 1 8 (175338004684523) true = box8434_12_gram17_right := by decide +kernel

private theorem box8434_12_gram18_run : box8434_12_gram17_left.bind (run row8434Orientation.signs 0 0x0) = box8434_12_gram17_left :=
  run_from_zero row8434Orientation.signs 0 box8434_12_gram17_left

private def box8434_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_left 0 0 1 7 (48315010811381) false).map Grid.toRows)
private def box8434_12_gram18_left : Option (Grid 12) := box8434_12_gram18_leftRows.map Grid.ofRows
private theorem box8434_12_gram18_left_eq : splitChild? row8434Orientation.signs box8434_12_gram17_left 0 0 1 7 (48315010811381) false = box8434_12_gram18_left := by decide +kernel

private def box8434_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_left 0 0 1 7 (48315010811381) true).map Grid.toRows)
private def box8434_12_gram18_right : Option (Grid 12) := box8434_12_gram18_rightRows.map Grid.ofRows
private theorem box8434_12_gram18_right_eq : splitChild? row8434Orientation.signs box8434_12_gram17_left 0 0 1 7 (48315010811381) true = box8434_12_gram18_right := by decide +kernel

private def box8434_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram18_left.bind (run row8434Orientation.signs 2 0x91a4a174))).map Grid.toRows)
private def box8434_12_gram19_run0 : Option (Grid 12) := box8434_12_gram19_run0Rows.map Grid.ofRows
private theorem box8434_12_gram19_run0_eq : (box8434_12_gram18_left.bind (run row8434Orientation.signs 2 0x91a4a174)) = box8434_12_gram19_run0 := by decide +kernel

private theorem box8434_12_gram19_run : box8434_12_gram18_left.bind (run row8434Orientation.signs 2 0x91a4a174) = box8434_12_gram19_run0 :=
  box8434_12_gram19_run0_eq

private def box8434_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram19_run0 0 0 1 8 (158711732062464) false).map Grid.toRows)
private def box8434_12_gram19_left : Option (Grid 12) := box8434_12_gram19_leftRows.map Grid.ofRows
private theorem box8434_12_gram19_left_eq : splitChild? row8434Orientation.signs box8434_12_gram19_run0 0 0 1 8 (158711732062464) false = box8434_12_gram19_left := by decide +kernel

private def box8434_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram19_run0 0 0 1 8 (158711732062464) true).map Grid.toRows)
private def box8434_12_gram19_right : Option (Grid 12) := box8434_12_gram19_rightRows.map Grid.ofRows
private theorem box8434_12_gram19_right_eq : splitChild? row8434Orientation.signs box8434_12_gram19_run0 0 0 1 8 (158711732062464) true = box8434_12_gram19_right := by decide +kernel

private def box8434_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram19_left.bind (run row8434Orientation.signs 11 0x659151b9b971b041b187b174769161a8b487a8418741))).map Grid.toRows)
private def box8434_12_gram20_run0 : Option (Grid 12) := box8434_12_gram20_run0Rows.map Grid.ofRows
private theorem box8434_12_gram20_run0_eq : (box8434_12_gram19_left.bind (run row8434Orientation.signs 11 0x659151b9b971b041b187b174769161a8b487a8418741)) = box8434_12_gram20_run0 := by decide +kernel

private theorem box8434_12_gram20_run : box8434_12_gram19_left.bind (run row8434Orientation.signs 11 0x659151b9b971b041b187b174769161a8b487a8418741) = box8434_12_gram20_run0 :=
  box8434_12_gram20_run0_eq

private def box8434_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram20_run0 0 0 1 7 (37451586147919) false).map Grid.toRows)
private def box8434_12_gram20_left : Option (Grid 12) := box8434_12_gram20_leftRows.map Grid.ofRows
private theorem box8434_12_gram20_left_eq : splitChild? row8434Orientation.signs box8434_12_gram20_run0 0 0 1 7 (37451586147919) false = box8434_12_gram20_left := by decide +kernel

private def box8434_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram20_run0 0 0 1 7 (37451586147919) true).map Grid.toRows)
private def box8434_12_gram20_right : Option (Grid 12) := box8434_12_gram20_rightRows.map Grid.ofRows
private theorem box8434_12_gram20_right_eq : splitChild? row8434Orientation.signs box8434_12_gram20_run0 0 0 1 7 (37451586147919) true = box8434_12_gram20_right := by decide +kernel

private def box8434_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram20_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b1879174a07450626071407187417031))).map Grid.toRows)
private def box8434_12_gram21_run0 : Option (Grid 12) := box8434_12_gram21_run0Rows.map Grid.ofRows
private theorem box8434_12_gram21_run0_eq : (box8434_12_gram20_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b1879174a07450626071407187417031)) = box8434_12_gram21_run0 := by decide +kernel

private theorem box8434_12_gram21_run : box8434_12_gram20_left.bind (run row8434Orientation.signs 13 0x605250a1659151a051b9b1879174a07450626071407187417031) = box8434_12_gram21_run0 :=
  box8434_12_gram21_run0_eq

def box8434_12_gram21 : Tree 12 := .close 13 0x605250a1659151a051b9b1879174a07450626071407187417031
private theorem box8434_12_gram21_checked : box8434_12_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram21_run (by decide +kernel)

private def box8434_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram20_right.bind (run row8434Orientation.signs 8 0xb095506250a1b071a071907160717031))).map Grid.toRows)
private def box8434_12_gram22_run0 : Option (Grid 12) := box8434_12_gram22_run0Rows.map Grid.ofRows
private theorem box8434_12_gram22_run0_eq : (box8434_12_gram20_right.bind (run row8434Orientation.signs 8 0xb095506250a1b071a071907160717031)) = box8434_12_gram22_run0 := by decide +kernel

private theorem box8434_12_gram22_run : box8434_12_gram20_right.bind (run row8434Orientation.signs 8 0xb095506250a1b071a071907160717031) = box8434_12_gram22_run0 :=
  box8434_12_gram22_run0_eq

def box8434_12_gram22 : Tree 12 := .close 8 0xb095506250a1b071a071907160717031
private theorem box8434_12_gram22_checked : box8434_12_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram22_run (by decide +kernel)

def box8434_12_gram20 : Tree 12 := .split 11 0x659151b9b971b041b187b174769161a8b487a8418741 1 7 (37451586147919) box8434_12_gram21 box8434_12_gram22
private theorem box8434_12_gram20_checked : box8434_12_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram20_run box8434_12_gram20_left_eq box8434_12_gram20_right_eq box8434_12_gram21_checked box8434_12_gram22_checked

private def box8434_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram19_right.bind (run row8434Orientation.signs 10 0x81b7b18787b4b184b471b187b184b174b4878741))).map Grid.toRows)
private def box8434_12_gram23_run0 : Option (Grid 12) := box8434_12_gram23_run0Rows.map Grid.ofRows
private theorem box8434_12_gram23_run0_eq : (box8434_12_gram19_right.bind (run row8434Orientation.signs 10 0x81b7b18787b4b184b471b187b184b174b4878741)) = box8434_12_gram23_run0 := by decide +kernel

private theorem box8434_12_gram23_run : box8434_12_gram19_right.bind (run row8434Orientation.signs 10 0x81b7b18787b4b184b471b187b184b174b4878741) = box8434_12_gram23_run0 :=
  box8434_12_gram23_run0_eq

def box8434_12_gram23 : Tree 12 := .close 10 0x81b7b18787b4b184b471b187b184b174b4878741
private theorem box8434_12_gram23_checked : box8434_12_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram23_run (by decide +kernel)

def box8434_12_gram19 : Tree 12 := .split 2 0x91a4a174 1 8 (158711732062464) box8434_12_gram20 box8434_12_gram23
private theorem box8434_12_gram19_checked : box8434_12_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram19_run box8434_12_gram19_left_eq box8434_12_gram19_right_eq box8434_12_gram20_checked box8434_12_gram23_checked

private def box8434_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram18_right.bind (run row8434Orientation.signs 17 0x51a050626071769161a8a841b48791a4a174a07490745074b0734371a07140717031))).map Grid.toRows)
private def box8434_12_gram24_run0 : Option (Grid 12) := box8434_12_gram24_run0Rows.map Grid.ofRows
private theorem box8434_12_gram24_run0_eq : (box8434_12_gram18_right.bind (run row8434Orientation.signs 17 0x51a050626071769161a8a841b48791a4a174a07490745074b0734371a07140717031)) = box8434_12_gram24_run0 := by decide +kernel

private theorem box8434_12_gram24_run : box8434_12_gram18_right.bind (run row8434Orientation.signs 17 0x51a050626071769161a8a841b48791a4a174a07490745074b0734371a07140717031) = box8434_12_gram24_run0 :=
  box8434_12_gram24_run0_eq

private def box8434_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram24_run0 0 0 1 8 (158711732062464) false).map Grid.toRows)
private def box8434_12_gram24_left : Option (Grid 12) := box8434_12_gram24_leftRows.map Grid.ofRows
private theorem box8434_12_gram24_left_eq : splitChild? row8434Orientation.signs box8434_12_gram24_run0 0 0 1 8 (158711732062464) false = box8434_12_gram24_left := by decide +kernel

private def box8434_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram24_run0 0 0 1 8 (158711732062464) true).map Grid.toRows)
private def box8434_12_gram24_right : Option (Grid 12) := box8434_12_gram24_rightRows.map Grid.ofRows
private theorem box8434_12_gram24_right_eq : splitChild? row8434Orientation.signs box8434_12_gram24_run0 0 0 1 8 (158711732062464) true = box8434_12_gram24_right := by decide +kernel

private def box8434_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram24_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b0a5b074b04350626591607161a8b487a8418741))).map Grid.toRows)
private def box8434_12_gram25_run0 : Option (Grid 12) := box8434_12_gram25_run0Rows.map Grid.ofRows
private theorem box8434_12_gram25_run0_eq : (box8434_12_gram24_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b0a5b074b04350626591607161a8b487a8418741)) = box8434_12_gram25_run0 := by decide +kernel

private theorem box8434_12_gram25_run : box8434_12_gram24_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b0a5b074b04350626591607161a8b487a8418741) = box8434_12_gram25_run0 :=
  box8434_12_gram25_run0_eq

def box8434_12_gram25 : Tree 12 := .close 14 0x6052659151a050b9b0a5b074b04350626591607161a8b487a8418741
private theorem box8434_12_gram25_checked : box8434_12_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram25_run (by decide +kernel)

private def box8434_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram24_right.bind (run row8434Orientation.signs 20 0x80b7b0955062659151a0b0a5b074b04350626591607151b961a8b487b387b1848071a84187418341))).map Grid.toRows)
private def box8434_12_gram26_run0 : Option (Grid 12) := box8434_12_gram26_run0Rows.map Grid.ofRows
private theorem box8434_12_gram26_run0_eq : (box8434_12_gram24_right.bind (run row8434Orientation.signs 20 0x80b7b0955062659151a0b0a5b074b04350626591607151b961a8b487b387b1848071a84187418341)) = box8434_12_gram26_run0 := by decide +kernel

private theorem box8434_12_gram26_run : box8434_12_gram24_right.bind (run row8434Orientation.signs 20 0x80b7b0955062659151a0b0a5b074b04350626591607151b961a8b487b387b1848071a84187418341) = box8434_12_gram26_run0 :=
  box8434_12_gram26_run0_eq

def box8434_12_gram26 : Tree 12 := .close 20 0x80b7b0955062659151a0b0a5b074b04350626591607151b961a8b487b387b1848071a84187418341
private theorem box8434_12_gram26_checked : box8434_12_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram26_run (by decide +kernel)

def box8434_12_gram24 : Tree 12 := .split 17 0x51a050626071769161a8a841b48791a4a174a07490745074b0734371a07140717031 1 8 (158711732062464) box8434_12_gram25 box8434_12_gram26
private theorem box8434_12_gram24_checked : box8434_12_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram24_run box8434_12_gram24_left_eq box8434_12_gram24_right_eq box8434_12_gram25_checked box8434_12_gram26_checked

def box8434_12_gram18 : Tree 12 := .split 0 0x0 1 7 (48315010811381) box8434_12_gram19 box8434_12_gram24
private theorem box8434_12_gram18_checked : box8434_12_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram18_run box8434_12_gram18_left_eq box8434_12_gram18_right_eq box8434_12_gram19_checked box8434_12_gram24_checked

private theorem box8434_12_gram27_run : box8434_12_gram17_right.bind (run row8434Orientation.signs 0 0x0) = box8434_12_gram17_right :=
  run_from_zero row8434Orientation.signs 0 box8434_12_gram17_right

private def box8434_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_right 0 0 1 7 (48315010811381) false).map Grid.toRows)
private def box8434_12_gram27_left : Option (Grid 12) := box8434_12_gram27_leftRows.map Grid.ofRows
private theorem box8434_12_gram27_left_eq : splitChild? row8434Orientation.signs box8434_12_gram17_right 0 0 1 7 (48315010811381) false = box8434_12_gram27_left := by decide +kernel

private def box8434_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram17_right 0 0 1 7 (48315010811381) true).map Grid.toRows)
private def box8434_12_gram27_right : Option (Grid 12) := box8434_12_gram27_rightRows.map Grid.ofRows
private theorem box8434_12_gram27_right_eq : splitChild? row8434Orientation.signs box8434_12_gram17_right 0 0 1 7 (48315010811381) true = box8434_12_gram27_right := by decide +kernel

private def box8434_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram27_left.bind (run row8434Orientation.signs 6 0x74b8b471b184b174b4878741))).map Grid.toRows)
private def box8434_12_gram28_run0 : Option (Grid 12) := box8434_12_gram28_run0Rows.map Grid.ofRows
private theorem box8434_12_gram28_run0_eq : (box8434_12_gram27_left.bind (run row8434Orientation.signs 6 0x74b8b471b184b174b4878741)) = box8434_12_gram28_run0 := by decide +kernel

private theorem box8434_12_gram28_run : box8434_12_gram27_left.bind (run row8434Orientation.signs 6 0x74b8b471b184b174b4878741) = box8434_12_gram28_run0 :=
  box8434_12_gram28_run0_eq

def box8434_12_gram28 : Tree 12 := .close 6 0x74b8b471b184b174b4878741
private theorem box8434_12_gram28_checked : box8434_12_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram28_run (by decide +kernel)

private def box8434_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram27_right.bind (run row8434Orientation.signs 27 0xb074b07161746074b0437691b184b3749374b17461a8a397b487648793a491a4a3749374a174a0749074b0734371a071407187417031))).map Grid.toRows)
private def box8434_12_gram29_run0 : Option (Grid 12) := box8434_12_gram29_run0Rows.map Grid.ofRows
private theorem box8434_12_gram29_run0_eq : (box8434_12_gram27_right.bind (run row8434Orientation.signs 27 0xb074b07161746074b0437691b184b3749374b17461a8a397b487648793a491a4a3749374a174a0749074b0734371a071407187417031)) = box8434_12_gram29_run0 := by decide +kernel

private theorem box8434_12_gram29_run : box8434_12_gram27_right.bind (run row8434Orientation.signs 27 0xb074b07161746074b0437691b184b3749374b17461a8a397b487648793a491a4a3749374a174a0749074b0734371a071407187417031) = box8434_12_gram29_run0 :=
  box8434_12_gram29_run0_eq

private def box8434_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram29_run0 0 0 1 8 (191964277306581) false).map Grid.toRows)
private def box8434_12_gram29_left : Option (Grid 12) := box8434_12_gram29_leftRows.map Grid.ofRows
private theorem box8434_12_gram29_left_eq : splitChild? row8434Orientation.signs box8434_12_gram29_run0 0 0 1 8 (191964277306581) false = box8434_12_gram29_left := by decide +kernel

private def box8434_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram29_run0 0 0 1 8 (191964277306581) true).map Grid.toRows)
private def box8434_12_gram29_right : Option (Grid 12) := box8434_12_gram29_rightRows.map Grid.ofRows
private theorem box8434_12_gram29_right_eq : splitChild? row8434Orientation.signs box8434_12_gram29_run0 0 0 1 8 (191964277306581) true = box8434_12_gram29_right := by decide +kernel

private def box8434_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram29_left.bind (run row8434Orientation.signs 1 0xa841))).map Grid.toRows)
private def box8434_12_gram30_run0 : Option (Grid 12) := box8434_12_gram30_run0Rows.map Grid.ofRows
private theorem box8434_12_gram30_run0_eq : (box8434_12_gram29_left.bind (run row8434Orientation.signs 1 0xa841)) = box8434_12_gram30_run0 := by decide +kernel

private theorem box8434_12_gram30_run : box8434_12_gram29_left.bind (run row8434Orientation.signs 1 0xa841) = box8434_12_gram30_run0 :=
  box8434_12_gram30_run0_eq

private def box8434_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram30_run0 0 0 1 7 (59178435474843) false).map Grid.toRows)
private def box8434_12_gram30_left : Option (Grid 12) := box8434_12_gram30_leftRows.map Grid.ofRows
private theorem box8434_12_gram30_left_eq : splitChild? row8434Orientation.signs box8434_12_gram30_run0 0 0 1 7 (59178435474843) false = box8434_12_gram30_left := by decide +kernel

private def box8434_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram30_run0 0 0 1 7 (59178435474843) true).map Grid.toRows)
private def box8434_12_gram30_right : Option (Grid 12) := box8434_12_gram30_rightRows.map Grid.ofRows
private theorem box8434_12_gram30_right_eq : splitChild? row8434Orientation.signs box8434_12_gram30_run0 0 0 1 7 (59178435474843) true = box8434_12_gram30_right := by decide +kernel

private def box8434_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram30_left.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_12_gram31_run0 : Option (Grid 12) := box8434_12_gram31_run0Rows.map Grid.ofRows
private theorem box8434_12_gram31_run0_eq : (box8434_12_gram30_left.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_12_gram31_run0 := by decide +kernel

private theorem box8434_12_gram31_run : box8434_12_gram30_left.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_12_gram31_run0 :=
  box8434_12_gram31_run0_eq

def box8434_12_gram31 : Tree 12 := .close 2 0x74b88741
private theorem box8434_12_gram31_checked : box8434_12_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram31_run (by decide +kernel)

private def box8434_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram30_right.bind (run row8434Orientation.signs 15 0x60526591607151a050b961a8b087a1749174a07490748071407187417031))).map Grid.toRows)
private def box8434_12_gram32_run0 : Option (Grid 12) := box8434_12_gram32_run0Rows.map Grid.ofRows
private theorem box8434_12_gram32_run0_eq : (box8434_12_gram30_right.bind (run row8434Orientation.signs 15 0x60526591607151a050b961a8b087a1749174a07490748071407187417031)) = box8434_12_gram32_run0 := by decide +kernel

private theorem box8434_12_gram32_run : box8434_12_gram30_right.bind (run row8434Orientation.signs 15 0x60526591607151a050b961a8b087a1749174a07490748071407187417031) = box8434_12_gram32_run0 :=
  box8434_12_gram32_run0_eq

def box8434_12_gram32 : Tree 12 := .close 15 0x60526591607151a050b961a8b087a1749174a07490748071407187417031
private theorem box8434_12_gram32_checked : box8434_12_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram32_run (by decide +kernel)

def box8434_12_gram30 : Tree 12 := .split 1 0xa841 1 7 (59178435474843) box8434_12_gram31 box8434_12_gram32
private theorem box8434_12_gram30_checked : box8434_12_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram30_run box8434_12_gram30_left_eq box8434_12_gram30_right_eq box8434_12_gram31_checked box8434_12_gram32_checked

private def box8434_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram29_right.bind (run row8434Orientation.signs 32 0xb05454a3506260526591b07151a0b480b470534053b951b950b953b780b7b187b087b09587b4b374b174617460745062769175916591b07151b950b961a8b4876487b087b1848071a8418741))).map Grid.toRows)
private def box8434_12_gram33_run0 : Option (Grid 12) := box8434_12_gram33_run0Rows.map Grid.ofRows
private theorem box8434_12_gram33_run0_eq : (box8434_12_gram29_right.bind (run row8434Orientation.signs 32 0xb05454a3506260526591b07151a0b480b470534053b951b950b953b780b7b187b087b09587b4b374b174617460745062769175916591b07151b950b961a8b4876487b087b1848071a8418741)) = box8434_12_gram33_run0 := by decide +kernel

private def box8434_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram33_run0.bind (run row8434Orientation.signs 6 0xb05454a3506260526591b071))).map Grid.toRows)
private def box8434_12_gram33_run32 : Option (Grid 12) := box8434_12_gram33_run32Rows.map Grid.ofRows
private theorem box8434_12_gram33_run32_eq : (box8434_12_gram33_run0.bind (run row8434Orientation.signs 6 0xb05454a3506260526591b071)) = box8434_12_gram33_run32 := by decide +kernel

private theorem box8434_12_gram33_run : box8434_12_gram29_right.bind (run row8434Orientation.signs 38 0xb05454a3506260526591b07151a0b480b470534053b951b950b953b780b7b187b087b09587b4b374b174617460745062769175916591b07151b950b961a8b4876487b087b1848071a8418741) = box8434_12_gram33_run32 :=
  run_from_eq row8434Orientation.signs 32 6 0xb05454a3506260526591b07151a0b480b470534053b951b950b953b780b7b187b087b09587b4b374b174617460745062769175916591b07151b950b961a8b4876487b087b1848071a8418741 box8434_12_gram33_run0_eq (box8434_12_gram33_run32_eq)

def box8434_12_gram33 : Tree 12 := .close 38 0xb05454a3506260526591b07151a0b480b470534053b951b950b953b780b7b187b087b09587b4b374b174617460745062769175916591b07151b950b961a8b4876487b087b1848071a8418741
private theorem box8434_12_gram33_checked : box8434_12_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram33_run (by decide +kernel)

def box8434_12_gram29 : Tree 12 := .split 27 0xb074b07161746074b0437691b184b3749374b17461a8a397b487648793a491a4a3749374a174a0749074b0734371a071407187417031 1 8 (191964277306581) box8434_12_gram30 box8434_12_gram33
private theorem box8434_12_gram29_checked : box8434_12_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram29_run box8434_12_gram29_left_eq box8434_12_gram29_right_eq box8434_12_gram30_checked box8434_12_gram33_checked

def box8434_12_gram27 : Tree 12 := .split 0 0x0 1 7 (48315010811381) box8434_12_gram28 box8434_12_gram29
private theorem box8434_12_gram27_checked : box8434_12_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram27_run box8434_12_gram27_left_eq box8434_12_gram27_right_eq box8434_12_gram28_checked box8434_12_gram29_checked

def box8434_12_gram17 : Tree 12 := .split 8 0x51a4a174a0419041a197917440717031 1 8 (175338004684523) box8434_12_gram18 box8434_12_gram27
private theorem box8434_12_gram17_checked : box8434_12_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram17_run box8434_12_gram17_left_eq box8434_12_gram17_right_eq box8434_12_gram18_checked box8434_12_gram27_checked

private def box8434_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram16_right.bind (run row8434Orientation.signs 32 0xa39791a451a49374a1747143437151b991a4a174b07371434371714343717143437171434371a097714343719071904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_12_gram34_run0 : Option (Grid 12) := box8434_12_gram34_run0Rows.map Grid.ofRows
private theorem box8434_12_gram34_run0_eq : (box8434_12_gram16_right.bind (run row8434Orientation.signs 32 0xa39791a451a49374a1747143437151b991a4a174b07371434371714343717143437171434371a097714343719071904170314031a19793a4b174917471434371)) = box8434_12_gram34_run0 := by decide +kernel

private theorem box8434_12_gram34_run : box8434_12_gram16_right.bind (run row8434Orientation.signs 32 0xa39791a451a49374a1747143437151b991a4a174b07371434371714343717143437171434371a097714343719071904170314031a19793a4b174917471434371) = box8434_12_gram34_run0 :=
  box8434_12_gram34_run0_eq

private def box8434_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram34_run0 0 0 1 8 (175338004684523) false).map Grid.toRows)
private def box8434_12_gram34_left : Option (Grid 12) := box8434_12_gram34_leftRows.map Grid.ofRows
private theorem box8434_12_gram34_left_eq : splitChild? row8434Orientation.signs box8434_12_gram34_run0 0 0 1 8 (175338004684523) false = box8434_12_gram34_left := by decide +kernel

private def box8434_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram34_run0 0 0 1 8 (175338004684523) true).map Grid.toRows)
private def box8434_12_gram34_right : Option (Grid 12) := box8434_12_gram34_rightRows.map Grid.ofRows
private theorem box8434_12_gram34_right_eq : splitChild? row8434Orientation.signs box8434_12_gram34_run0 0 0 1 8 (175338004684523) true = box8434_12_gram34_right := by decide +kernel

private def box8434_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram34_left.bind (run row8434Orientation.signs 11 0x769161a8a097a8949074507498a14071a03170314031))).map Grid.toRows)
private def box8434_12_gram35_run0 : Option (Grid 12) := box8434_12_gram35_run0Rows.map Grid.ofRows
private theorem box8434_12_gram35_run0_eq : (box8434_12_gram34_left.bind (run row8434Orientation.signs 11 0x769161a8a097a8949074507498a14071a03170314031)) = box8434_12_gram35_run0 := by decide +kernel

private theorem box8434_12_gram35_run : box8434_12_gram34_left.bind (run row8434Orientation.signs 11 0x769161a8a097a8949074507498a14071a03170314031) = box8434_12_gram35_run0 :=
  box8434_12_gram35_run0_eq

private def box8434_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram35_run0 0 0 1 8 (158711732062464) false).map Grid.toRows)
private def box8434_12_gram35_left : Option (Grid 12) := box8434_12_gram35_leftRows.map Grid.ofRows
private theorem box8434_12_gram35_left_eq : splitChild? row8434Orientation.signs box8434_12_gram35_run0 0 0 1 8 (158711732062464) false = box8434_12_gram35_left := by decide +kernel

private def box8434_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram35_run0 0 0 1 8 (158711732062464) true).map Grid.toRows)
private def box8434_12_gram35_right : Option (Grid 12) := box8434_12_gram35_rightRows.map Grid.ofRows
private theorem box8434_12_gram35_right_eq : splitChild? row8434Orientation.signs box8434_12_gram35_run0 0 0 1 8 (158711732062464) true = box8434_12_gram35_right := by decide +kernel

private def box8434_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram35_left.bind (run row8434Orientation.signs 18 0x54a05470754054a75074506260526591607151a07540506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_12_gram36_run0 : Option (Grid 12) := box8434_12_gram36_run0Rows.map Grid.ofRows
private theorem box8434_12_gram36_run0_eq : (box8434_12_gram35_left.bind (run row8434Orientation.signs 18 0x54a05470754054a75074506260526591607151a07540506276916591607161a8a89498a1)) = box8434_12_gram36_run0 := by decide +kernel

private theorem box8434_12_gram36_run : box8434_12_gram35_left.bind (run row8434Orientation.signs 18 0x54a05470754054a75074506260526591607151a07540506276916591607161a8a89498a1) = box8434_12_gram36_run0 :=
  box8434_12_gram36_run0_eq

def box8434_12_gram36 : Tree 12 := .close 18 0x54a05470754054a75074506260526591607151a07540506276916591607161a8a89498a1
private theorem box8434_12_gram36_checked : box8434_12_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram36_run (by decide +kernel)

private def box8434_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram35_right.bind (run row8434Orientation.signs 3 0x7691659161a8))).map Grid.toRows)
private def box8434_12_gram37_run0 : Option (Grid 12) := box8434_12_gram37_run0Rows.map Grid.ofRows
private theorem box8434_12_gram37_run0_eq : (box8434_12_gram35_right.bind (run row8434Orientation.signs 3 0x7691659161a8)) = box8434_12_gram37_run0 := by decide +kernel

private theorem box8434_12_gram37_run : box8434_12_gram35_right.bind (run row8434Orientation.signs 3 0x7691659161a8) = box8434_12_gram37_run0 :=
  box8434_12_gram37_run0_eq

private def box8434_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram37_run0 0 0 1 7 (85518227813280) false).map Grid.toRows)
private def box8434_12_gram37_left : Option (Grid 12) := box8434_12_gram37_leftRows.map Grid.ofRows
private theorem box8434_12_gram37_left_eq : splitChild? row8434Orientation.signs box8434_12_gram37_run0 0 0 1 7 (85518227813280) false = box8434_12_gram37_left := by decide +kernel

private def box8434_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram37_run0 0 0 1 7 (85518227813280) true).map Grid.toRows)
private def box8434_12_gram37_right : Option (Grid 12) := box8434_12_gram37_rightRows.map Grid.ofRows
private theorem box8434_12_gram37_right_eq : splitChild? row8434Orientation.signs box8434_12_gram37_run0 0 0 1 7 (85518227813280) true = box8434_12_gram37_right := by decide +kernel

private def box8434_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram37_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07450745062907180716071407187417031))).map Grid.toRows)
private def box8434_12_gram38_run0 : Option (Grid 12) := box8434_12_gram38_run0Rows.map Grid.ofRows
private theorem box8434_12_gram38_run0_eq : (box8434_12_gram37_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07450745062907180716071407187417031)) = box8434_12_gram38_run0 := by decide +kernel

private theorem box8434_12_gram38_run : box8434_12_gram37_left.bind (run row8434Orientation.signs 20 0x60526591509151a061a860a891a451a4a8949874a174a07450745062907180716071407187417031) = box8434_12_gram38_run0 :=
  box8434_12_gram38_run0_eq

def box8434_12_gram38 : Tree 12 := .close 20 0x60526591509151a061a860a891a451a4a8949874a174a07450745062907180716071407187417031
private theorem box8434_12_gram38_checked : box8434_12_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram38_run (by decide +kernel)

private def box8434_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram37_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031))).map Grid.toRows)
private def box8434_12_gram39_run0 : Option (Grid 12) := box8434_12_gram39_run0Rows.map Grid.ofRows
private theorem box8434_12_gram39_run0_eq : (box8434_12_gram37_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031)) = box8434_12_gram39_run0 := by decide +kernel

private theorem box8434_12_gram39_run : box8434_12_gram37_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031) = box8434_12_gram39_run0 :=
  box8434_12_gram39_run0_eq

def box8434_12_gram39 : Tree 12 := .close 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031
private theorem box8434_12_gram39_checked : box8434_12_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram39_run (by decide +kernel)

def box8434_12_gram37 : Tree 12 := .split 3 0x7691659161a8 1 7 (85518227813280) box8434_12_gram38 box8434_12_gram39
private theorem box8434_12_gram37_checked : box8434_12_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram37_run box8434_12_gram37_left_eq box8434_12_gram37_right_eq box8434_12_gram38_checked box8434_12_gram39_checked

def box8434_12_gram35 : Tree 12 := .split 11 0x769161a8a097a8949074507498a14071a03170314031 1 8 (158711732062464) box8434_12_gram36 box8434_12_gram37
private theorem box8434_12_gram35_checked : box8434_12_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram35_run box8434_12_gram35_left_eq box8434_12_gram35_right_eq box8434_12_gram36_checked box8434_12_gram37_checked

private def box8434_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram34_right.bind (run row8434Orientation.signs 1 0x6397))).map Grid.toRows)
private def box8434_12_gram40_run0 : Option (Grid 12) := box8434_12_gram40_run0Rows.map Grid.ofRows
private theorem box8434_12_gram40_run0_eq : (box8434_12_gram34_right.bind (run row8434Orientation.signs 1 0x6397)) = box8434_12_gram40_run0 := by decide +kernel

private theorem box8434_12_gram40_run : box8434_12_gram34_right.bind (run row8434Orientation.signs 1 0x6397) = box8434_12_gram40_run0 :=
  box8434_12_gram40_run0_eq

private def box8434_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram40_run0 0 0 1 8 (191964277306581) false).map Grid.toRows)
private def box8434_12_gram40_left : Option (Grid 12) := box8434_12_gram40_leftRows.map Grid.ofRows
private theorem box8434_12_gram40_left_eq : splitChild? row8434Orientation.signs box8434_12_gram40_run0 0 0 1 8 (191964277306581) false = box8434_12_gram40_left := by decide +kernel

private def box8434_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram40_run0 0 0 1 8 (191964277306581) true).map Grid.toRows)
private def box8434_12_gram40_right : Option (Grid 12) := box8434_12_gram40_rightRows.map Grid.ofRows
private theorem box8434_12_gram40_right_eq : splitChild? row8434Orientation.signs box8434_12_gram40_run0 0 0 1 8 (191964277306581) true = box8434_12_gram40_right := by decide +kernel

private def box8434_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram40_left.bind (run row8434Orientation.signs 1 0x8341))).map Grid.toRows)
private def box8434_12_gram41_run0 : Option (Grid 12) := box8434_12_gram41_run0Rows.map Grid.ofRows
private theorem box8434_12_gram41_run0_eq : (box8434_12_gram40_left.bind (run row8434Orientation.signs 1 0x8341)) = box8434_12_gram41_run0 := by decide +kernel

private theorem box8434_12_gram41_run : box8434_12_gram40_left.bind (run row8434Orientation.signs 1 0x8341) = box8434_12_gram41_run0 :=
  box8434_12_gram41_run0_eq

private def box8434_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram41_run0 0 0 1 7 (85518227813280) false).map Grid.toRows)
private def box8434_12_gram41_left : Option (Grid 12) := box8434_12_gram41_leftRows.map Grid.ofRows
private theorem box8434_12_gram41_left_eq : splitChild? row8434Orientation.signs box8434_12_gram41_run0 0 0 1 7 (85518227813280) false = box8434_12_gram41_left := by decide +kernel

private def box8434_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram41_run0 0 0 1 7 (85518227813280) true).map Grid.toRows)
private def box8434_12_gram41_right : Option (Grid 12) := box8434_12_gram41_rightRows.map Grid.ofRows
private theorem box8434_12_gram41_right_eq : splitChild? row8434Orientation.signs box8434_12_gram41_run0 0 0 1 7 (85518227813280) true = box8434_12_gram41_right := by decide +kernel

private def box8434_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram41_left.bind (run row8434Orientation.signs 20 0xb087b095b0745074b0435062659151a061a860a8b48791a451a4a174a07490748071407187417031))).map Grid.toRows)
private def box8434_12_gram42_run0 : Option (Grid 12) := box8434_12_gram42_run0Rows.map Grid.ofRows
private theorem box8434_12_gram42_run0_eq : (box8434_12_gram41_left.bind (run row8434Orientation.signs 20 0xb087b095b0745074b0435062659151a061a860a8b48791a451a4a174a07490748071407187417031)) = box8434_12_gram42_run0 := by decide +kernel

private theorem box8434_12_gram42_run : box8434_12_gram41_left.bind (run row8434Orientation.signs 20 0xb087b095b0745074b0435062659151a061a860a8b48791a451a4a174a07490748071407187417031) = box8434_12_gram42_run0 :=
  box8434_12_gram42_run0_eq

def box8434_12_gram42 : Tree 12 := .close 20 0xb087b095b0745074b0435062659151a061a860a8b48791a451a4a174a07490748071407187417031
private theorem box8434_12_gram42_checked : box8434_12_gram42.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram42_run (by decide +kernel)

private def box8434_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram41_right.bind (run row8434Orientation.signs 30 0x705454a3536250626052759165916091437190717031403151a053a963a861a8a09791a451a4a17490745074a8437143837143719071407187417031))).map Grid.toRows)
private def box8434_12_gram43_run0 : Option (Grid 12) := box8434_12_gram43_run0Rows.map Grid.ofRows
private theorem box8434_12_gram43_run0_eq : (box8434_12_gram41_right.bind (run row8434Orientation.signs 30 0x705454a3536250626052759165916091437190717031403151a053a963a861a8a09791a451a4a17490745074a8437143837143719071407187417031)) = box8434_12_gram43_run0 := by decide +kernel

private theorem box8434_12_gram43_run : box8434_12_gram41_right.bind (run row8434Orientation.signs 30 0x705454a3536250626052759165916091437190717031403151a053a963a861a8a09791a451a4a17490745074a8437143837143719071407187417031) = box8434_12_gram43_run0 :=
  box8434_12_gram43_run0_eq

def box8434_12_gram43 : Tree 12 := .close 30 0x705454a3536250626052759165916091437190717031403151a053a963a861a8a09791a451a4a17490745074a8437143837143719071407187417031
private theorem box8434_12_gram43_checked : box8434_12_gram43.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram43_run (by decide +kernel)

def box8434_12_gram41 : Tree 12 := .split 1 0x8341 1 7 (85518227813280) box8434_12_gram42 box8434_12_gram43
private theorem box8434_12_gram41_checked : box8434_12_gram41.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box8434_12_gram41_run box8434_12_gram41_left_eq box8434_12_gram41_right_eq box8434_12_gram42_checked box8434_12_gram43_checked

private def box8434_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram40_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341))).map Grid.toRows)
private def box8434_12_gram44_run0 : Option (Grid 12) := box8434_12_gram44_run0Rows.map Grid.ofRows
private theorem box8434_12_gram44_run0_eq : (box8434_12_gram40_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341)) = box8434_12_gram44_run0 := by decide +kernel

private theorem box8434_12_gram44_run : box8434_12_gram40_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341) = box8434_12_gram44_run0 :=
  box8434_12_gram44_run0_eq

private def box8434_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram44_run0 0 0 1 7 (85518227813280) false).map Grid.toRows)
private def box8434_12_gram44_left : Option (Grid 12) := box8434_12_gram44_leftRows.map Grid.ofRows
private theorem box8434_12_gram44_left_eq : splitChild? row8434Orientation.signs box8434_12_gram44_run0 0 0 1 7 (85518227813280) false = box8434_12_gram44_left := by decide +kernel

private def box8434_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_12_gram44_run0 0 0 1 7 (85518227813280) true).map Grid.toRows)
private def box8434_12_gram44_right : Option (Grid 12) := box8434_12_gram44_rightRows.map Grid.ofRows
private theorem box8434_12_gram44_right_eq : splitChild? row8434Orientation.signs box8434_12_gram44_run0 0 0 1 7 (85518227813280) true = box8434_12_gram44_right := by decide +kernel

private def box8434_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram44_left.bind (run row8434Orientation.signs 31 0x6052659151a050b961a8b087b0a5ba74b0746074b043506276916591a84151a061a8b487648791a451a4a174a07460745074769190718071407187417031))).map Grid.toRows)
private def box8434_12_gram45_run0 : Option (Grid 12) := box8434_12_gram45_run0Rows.map Grid.ofRows
private theorem box8434_12_gram45_run0_eq : (box8434_12_gram44_left.bind (run row8434Orientation.signs 31 0x6052659151a050b961a8b087b0a5ba74b0746074b043506276916591a84151a061a8b487648791a451a4a174a07460745074769190718071407187417031)) = box8434_12_gram45_run0 := by decide +kernel

private theorem box8434_12_gram45_run : box8434_12_gram44_left.bind (run row8434Orientation.signs 31 0x6052659151a050b961a8b087b0a5ba74b0746074b043506276916591a84151a061a8b487648791a451a4a174a07460745074769190718071407187417031) = box8434_12_gram45_run0 :=
  box8434_12_gram45_run0_eq

def box8434_12_gram45 : Tree 12 := .close 31 0x6052659151a050b961a8b087b0a5ba74b0746074b043506276916591a84151a061a8b487648791a451a4a174a07460745074769190718071407187417031
private theorem box8434_12_gram45_checked : box8434_12_gram45.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box8434_12_gram45_run (by decide +kernel)

private def box8434_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_12_gram44_right.bind (run row8434Orientation.signs 27 0xb087b095b0745074b483b043506283a16591609190718741403151a061a8a097b487b38791a4a1747143837143719071807187417031))).map Grid.toRows)
private def box8434_12_gram46_run0 : Option (Grid 12) := box8434_12_gram46_run0Rows.map Grid.ofRows
private theorem box8434_12_gram46_run0_eq : (box8434_12_gram44_right.bind (run row8434Orientation.signs 27 0xb087b095b0745074b483b043506283a16591609190718741403151a061a8a097b487b38791a4a1747143837143719071807187417031)) = box8434_12_gram46_run0 := by decide +kernel

private theorem box8434_12_gram46_run : box8434_12_gram44_right.bind (run row8434Orientation.signs 27 0xb087b095b0745074b483b043506283a16591609190718741403151a061a8a097b487b38791a4a1747143837143719071807187417031) = box8434_12_gram46_run0 :=
  box8434_12_gram46_run0_eq

def box8434_12_gram46 : Tree 12 := .close 27 0xb087b095b0745074b483b043506283a16591609190718741403151a061a8a097b487b38791a4a1747143837143719071807187417031
private theorem box8434_12_gram46_checked : box8434_12_gram46.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box8434_12_gram46_run (by decide +kernel)

def box8434_12_gram44 : Tree 12 := .split 6 0x83a661a86487a84187418341 1 7 (85518227813280) box8434_12_gram45 box8434_12_gram46
private theorem box8434_12_gram44_checked : box8434_12_gram44.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram44_run box8434_12_gram44_left_eq box8434_12_gram44_right_eq box8434_12_gram45_checked box8434_12_gram46_checked

def box8434_12_gram40 : Tree 12 := .split 1 0x6397 1 8 (191964277306581) box8434_12_gram41 box8434_12_gram44
private theorem box8434_12_gram40_checked : box8434_12_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram40_run box8434_12_gram40_left_eq box8434_12_gram40_right_eq box8434_12_gram41_checked box8434_12_gram44_checked

def box8434_12_gram34 : Tree 12 := .split 32 0xa39791a451a49374a1747143437151b991a4a174b07371434371714343717143437171434371a097714343719071904170314031a19793a4b174917471434371 1 8 (175338004684523) box8434_12_gram35 box8434_12_gram40
private theorem box8434_12_gram34_checked : box8434_12_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram34_run box8434_12_gram34_left_eq box8434_12_gram34_right_eq box8434_12_gram35_checked box8434_12_gram40_checked

def box8434_12_gram16 : Tree 12 := .split 2 0xb1846184 1 7 (70041860138305) box8434_12_gram17 box8434_12_gram34
private theorem box8434_12_gram16_checked : box8434_12_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_12_gram16_run box8434_12_gram16_left_eq box8434_12_gram16_right_eq box8434_12_gram17_checked box8434_12_gram34_checked

def box8434_12_gram0 : Tree 12 := .split 18 0x213032102130321021303210403121307143437154b9648787a6ba9575b49874b3748174 1 8 (142085459440406) box8434_12_gram1 box8434_12_gram16
private theorem box8434_12_gram0_checked : box8434_12_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_12_start = true :=
  Tree.checkToFrom_split_eq box8434_12_gram0_run box8434_12_gram0_left_eq box8434_12_gram0_right_eq box8434_12_gram1_checked box8434_12_gram16_checked

def box8434_12 : CoherenceTree 12 := .box box8434_12_gram0

theorem box8434_12_checked : box8434_12.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box8434_12_gram0)
    box8434_12_start_eq box8434_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
