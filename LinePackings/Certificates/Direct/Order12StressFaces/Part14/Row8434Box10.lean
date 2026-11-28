module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box8434_10_start : Option (Grid 12) := box8434_10_startRows.map Grid.ofRows
private theorem box8434_10_start_eq : (some (angleStart row8434Pattern row8434Cuts (207482242207841, 207851678114774))) = box8434_10_start := by decide +kernel

private def box8434_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_start.bind (run row8434Orientation.signs 19 0x213032102130321040312130321071434371213054b9648787a6ba9575b4ba749874b3748174))).map Grid.toRows)
private def box8434_10_gram0_run0 : Option (Grid 12) := box8434_10_gram0_run0Rows.map Grid.ofRows
private theorem box8434_10_gram0_run0_eq : (box8434_10_start.bind (run row8434Orientation.signs 19 0x213032102130321040312130321071434371213054b9648787a6ba9575b4ba749874b3748174)) = box8434_10_gram0_run0 := by decide +kernel

private theorem box8434_10_gram0_run : box8434_10_start.bind (run row8434Orientation.signs 19 0x213032102130321040312130321071434371213054b9648787a6ba9575b4ba749874b3748174) = box8434_10_gram0_run0 :=
  box8434_10_gram0_run0_eq

private def box8434_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram0_run0 0 0 1 8 (138249229180568) false).map Grid.toRows)
private def box8434_10_gram0_left : Option (Grid 12) := box8434_10_gram0_leftRows.map Grid.ofRows
private theorem box8434_10_gram0_left_eq : splitChild? row8434Orientation.signs box8434_10_gram0_run0 0 0 1 8 (138249229180568) false = box8434_10_gram0_left := by decide +kernel

private def box8434_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram0_run0 0 0 1 8 (138249229180568) true).map Grid.toRows)
private def box8434_10_gram0_right : Option (Grid 12) := box8434_10_gram0_rightRows.map Grid.ofRows
private theorem box8434_10_gram0_right_eq : splitChild? row8434Orientation.signs box8434_10_gram0_run0 0 0 1 8 (138249229180568) true = box8434_10_gram0_right := by decide +kernel

private def box8434_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_10_gram1_run0 : Option (Grid 12) := box8434_10_gram1_run0Rows.map Grid.ofRows
private theorem box8434_10_gram1_run0_eq : (box8434_10_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_10_gram1_run0 := by decide +kernel

private theorem box8434_10_gram1_run : box8434_10_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_10_gram1_run0 :=
  box8434_10_gram1_run0_eq

private def box8434_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram1_run0 0 0 1 7 (65291284502108) false).map Grid.toRows)
private def box8434_10_gram1_left : Option (Grid 12) := box8434_10_gram1_leftRows.map Grid.ofRows
private theorem box8434_10_gram1_left_eq : splitChild? row8434Orientation.signs box8434_10_gram1_run0 0 0 1 7 (65291284502108) false = box8434_10_gram1_left := by decide +kernel

private def box8434_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram1_run0 0 0 1 7 (65291284502108) true).map Grid.toRows)
private def box8434_10_gram1_right : Option (Grid 12) := box8434_10_gram1_rightRows.map Grid.ofRows
private theorem box8434_10_gram1_right_eq : splitChild? row8434Orientation.signs box8434_10_gram1_run0 0 0 1 7 (65291284502108) true = box8434_10_gram1_right := by decide +kernel

private def box8434_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031))).map Grid.toRows)
private def box8434_10_gram2_run0 : Option (Grid 12) := box8434_10_gram2_run0Rows.map Grid.ofRows
private theorem box8434_10_gram2_run0_eq : (box8434_10_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031)) = box8434_10_gram2_run0 := by decide +kernel

private theorem box8434_10_gram2_run : box8434_10_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031) = box8434_10_gram2_run0 :=
  box8434_10_gram2_run0_eq

private def box8434_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram2_run0 0 0 1 8 (103448004713465) false).map Grid.toRows)
private def box8434_10_gram2_left : Option (Grid 12) := box8434_10_gram2_leftRows.map Grid.ofRows
private theorem box8434_10_gram2_left_eq : splitChild? row8434Orientation.signs box8434_10_gram2_run0 0 0 1 8 (103448004713465) false = box8434_10_gram2_left := by decide +kernel

private def box8434_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram2_run0 0 0 1 8 (103448004713465) true).map Grid.toRows)
private def box8434_10_gram2_right : Option (Grid 12) := box8434_10_gram2_rightRows.map Grid.ofRows
private theorem box8434_10_gram2_right_eq : splitChild? row8434Orientation.signs box8434_10_gram2_run0 0 0 1 8 (103448004713465) true = box8434_10_gram2_right := by decide +kernel

private def box8434_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram2_left.bind (run row8434Orientation.signs 7 0x7296769172a861a8a89498418041))).map Grid.toRows)
private def box8434_10_gram3_run0 : Option (Grid 12) := box8434_10_gram3_run0Rows.map Grid.ofRows
private theorem box8434_10_gram3_run0_eq : (box8434_10_gram2_left.bind (run row8434Orientation.signs 7 0x7296769172a861a8a89498418041)) = box8434_10_gram3_run0 := by decide +kernel

private theorem box8434_10_gram3_run : box8434_10_gram2_left.bind (run row8434Orientation.signs 7 0x7296769172a861a8a89498418041) = box8434_10_gram3_run0 :=
  box8434_10_gram3_run0_eq

private def box8434_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram3_run0 0 0 1 7 (44848501683179) false).map Grid.toRows)
private def box8434_10_gram3_left : Option (Grid 12) := box8434_10_gram3_leftRows.map Grid.ofRows
private theorem box8434_10_gram3_left_eq : splitChild? row8434Orientation.signs box8434_10_gram3_run0 0 0 1 7 (44848501683179) false = box8434_10_gram3_left := by decide +kernel

private def box8434_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram3_run0 0 0 1 7 (44848501683179) true).map Grid.toRows)
private def box8434_10_gram3_right : Option (Grid 12) := box8434_10_gram3_rightRows.map Grid.ofRows
private theorem box8434_10_gram3_right_eq : splitChild? row8434Orientation.signs box8434_10_gram3_run0 0 0 1 7 (44848501683179) true = box8434_10_gram3_right := by decide +kernel

private def box8434_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram3_left.bind (run row8434Orientation.signs 31 0x21a521955192926161702130321060a821988096a286928676918291617061a860a88296928691a451a49874a174a0747691827190718071407187417031))).map Grid.toRows)
private def box8434_10_gram4_run0 : Option (Grid 12) := box8434_10_gram4_run0Rows.map Grid.ofRows
private theorem box8434_10_gram4_run0_eq : (box8434_10_gram3_left.bind (run row8434Orientation.signs 31 0x21a521955192926161702130321060a821988096a286928676918291617061a860a88296928691a451a49874a174a0747691827190718071407187417031)) = box8434_10_gram4_run0 := by decide +kernel

private theorem box8434_10_gram4_run : box8434_10_gram3_left.bind (run row8434Orientation.signs 31 0x21a521955192926161702130321060a821988096a286928676918291617061a860a88296928691a451a49874a174a0747691827190718071407187417031) = box8434_10_gram4_run0 :=
  box8434_10_gram4_run0_eq

def box8434_10_gram4 : Tree 12 := .close 31 0x21a521955192926161702130321060a821988096a286928676918291617061a860a88296928691a451a49874a174a0747691827190718071407187417031
private theorem box8434_10_gram4_checked : box8434_10_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram4_run (by decide +kernel)

private def box8434_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031))).map Grid.toRows)
private def box8434_10_gram5_run0 : Option (Grid 12) := box8434_10_gram5_run0Rows.map Grid.ofRows
private theorem box8434_10_gram5_run0_eq : (box8434_10_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031)) = box8434_10_gram5_run0 := by decide +kernel

private theorem box8434_10_gram5_run : box8434_10_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031) = box8434_10_gram5_run0 :=
  box8434_10_gram5_run0_eq

def box8434_10_gram5 : Tree 12 := .close 8 0x90869874907480716071407187417031
private theorem box8434_10_gram5_checked : box8434_10_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram5_run (by decide +kernel)

def box8434_10_gram3 : Tree 12 := .split 7 0x7296769172a861a8a89498418041 1 7 (44848501683179) box8434_10_gram4 box8434_10_gram5
private theorem box8434_10_gram3_checked : box8434_10_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram3_run box8434_10_gram3_left_eq box8434_10_gram3_right_eq box8434_10_gram4_checked box8434_10_gram5_checked

private def box8434_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841))).map Grid.toRows)
private def box8434_10_gram6_run0 : Option (Grid 12) := box8434_10_gram6_run0Rows.map Grid.ofRows
private theorem box8434_10_gram6_run0_eq : (box8434_10_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841)) = box8434_10_gram6_run0 := by decide +kernel

private theorem box8434_10_gram6_run : box8434_10_gram2_right.bind (run row8434Orientation.signs 3 0x769161a89841) = box8434_10_gram6_run0 :=
  box8434_10_gram6_run0_eq

private def box8434_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram6_run0 0 0 1 7 (44848501683179) false).map Grid.toRows)
private def box8434_10_gram6_left : Option (Grid 12) := box8434_10_gram6_leftRows.map Grid.ofRows
private theorem box8434_10_gram6_left_eq : splitChild? row8434Orientation.signs box8434_10_gram6_run0 0 0 1 7 (44848501683179) false = box8434_10_gram6_left := by decide +kernel

private def box8434_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram6_run0 0 0 1 7 (44848501683179) true).map Grid.toRows)
private def box8434_10_gram6_right : Option (Grid 12) := box8434_10_gram6_rightRows.map Grid.ofRows
private theorem box8434_10_gram6_right_eq : splitChild? row8434Orientation.signs box8434_10_gram6_run0 0 0 1 7 (44848501683179) true = box8434_10_gram6_right := by decide +kernel

private def box8434_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram6_left.bind (run row8434Orientation.signs 13 0x7691617091a451a4a174a0749074b07376914371607140717031))).map Grid.toRows)
private def box8434_10_gram7_run0 : Option (Grid 12) := box8434_10_gram7_run0Rows.map Grid.ofRows
private theorem box8434_10_gram7_run0_eq : (box8434_10_gram6_left.bind (run row8434Orientation.signs 13 0x7691617091a451a4a174a0749074b07376914371607140717031)) = box8434_10_gram7_run0 := by decide +kernel

private theorem box8434_10_gram7_run : box8434_10_gram6_left.bind (run row8434Orientation.signs 13 0x7691617091a451a4a174a0749074b07376914371607140717031) = box8434_10_gram7_run0 :=
  box8434_10_gram7_run0_eq

private def box8434_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram7_run0 0 0 1 8 (120848616947016) false).map Grid.toRows)
private def box8434_10_gram7_left : Option (Grid 12) := box8434_10_gram7_leftRows.map Grid.ofRows
private theorem box8434_10_gram7_left_eq : splitChild? row8434Orientation.signs box8434_10_gram7_run0 0 0 1 8 (120848616947016) false = box8434_10_gram7_left := by decide +kernel

private def box8434_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram7_run0 0 0 1 8 (120848616947016) true).map Grid.toRows)
private def box8434_10_gram7_right : Option (Grid 12) := box8434_10_gram7_rightRows.map Grid.ofRows
private theorem box8434_10_gram7_right_eq : splitChild? row8434Orientation.signs box8434_10_gram7_run0 0 0 1 8 (120848616947016) true = box8434_10_gram7_right := by decide +kernel

private def box8434_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram7_left.bind (run row8434Orientation.signs 31 0x908690b550626052659151a06170652051b950b990b5b0a5b174b074b04350627691659160718031617061a8b487a8949874769183716071874183416170))).map Grid.toRows)
private def box8434_10_gram8_run0 : Option (Grid 12) := box8434_10_gram8_run0Rows.map Grid.ofRows
private theorem box8434_10_gram8_run0_eq : (box8434_10_gram7_left.bind (run row8434Orientation.signs 31 0x908690b550626052659151a06170652051b950b990b5b0a5b174b074b04350627691659160718031617061a8b487a8949874769183716071874183416170)) = box8434_10_gram8_run0 := by decide +kernel

private theorem box8434_10_gram8_run : box8434_10_gram7_left.bind (run row8434Orientation.signs 31 0x908690b550626052659151a06170652051b950b990b5b0a5b174b074b04350627691659160718031617061a8b487a8949874769183716071874183416170) = box8434_10_gram8_run0 :=
  box8434_10_gram8_run0_eq

def box8434_10_gram8 : Tree 12 := .close 31 0x908690b550626052659151a06170652051b950b990b5b0a5b174b074b04350627691659160718031617061a8b487a8949874769183716071874183416170
private theorem box8434_10_gram8_checked : box8434_10_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram8_run (by decide +kernel)

private def box8434_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram7_right.bind (run row8434Orientation.signs 18 0xb0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a8418741))).map Grid.toRows)
private def box8434_10_gram9_run0 : Option (Grid 12) := box8434_10_gram9_run0Rows.map Grid.ofRows
private theorem box8434_10_gram9_run0_eq : (box8434_10_gram7_right.bind (run row8434Orientation.signs 18 0xb0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a8418741)) = box8434_10_gram9_run0 := by decide +kernel

private theorem box8434_10_gram9_run : box8434_10_gram7_right.bind (run row8434Orientation.signs 18 0xb0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a8418741) = box8434_10_gram9_run0 :=
  box8434_10_gram9_run0_eq

def box8434_10_gram9 : Tree 12 := .close 18 0xb0a5ba745062605250a1ba916591b071607151b9b187b174b074769161a8b487a8418741
private theorem box8434_10_gram9_checked : box8434_10_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram9_run (by decide +kernel)

def box8434_10_gram7 : Tree 12 := .split 13 0x7691617091a451a4a174a0749074b07376914371607140717031 1 8 (120848616947016) box8434_10_gram8 box8434_10_gram9
private theorem box8434_10_gram7_checked : box8434_10_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram7_run box8434_10_gram7_left_eq box8434_10_gram7_right_eq box8434_10_gram8_checked box8434_10_gram9_checked

private def box8434_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a451a4a8949874a174a074907450626071407187417031))).map Grid.toRows)
private def box8434_10_gram10_run0 : Option (Grid 12) := box8434_10_gram10_run0Rows.map Grid.ofRows
private theorem box8434_10_gram10_run0_eq : (box8434_10_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a451a4a8949874a174a074907450626071407187417031)) = box8434_10_gram10_run0 := by decide +kernel

private theorem box8434_10_gram10_run : box8434_10_gram6_right.bind (run row8434Orientation.signs 25 0x605265915091607151a06170506276916591607151a0617061a891a451a4a8949874a174a074907450626071407187417031) = box8434_10_gram10_run0 :=
  box8434_10_gram10_run0_eq

def box8434_10_gram10 : Tree 12 := .close 25 0x605265915091607151a06170506276916591607151a0617061a891a451a4a8949874a174a074907450626071407187417031
private theorem box8434_10_gram10_checked : box8434_10_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram10_run (by decide +kernel)

def box8434_10_gram6 : Tree 12 := .split 3 0x769161a89841 1 7 (44848501683179) box8434_10_gram7 box8434_10_gram10
private theorem box8434_10_gram6_checked : box8434_10_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram6_run box8434_10_gram6_left_eq box8434_10_gram6_right_eq box8434_10_gram7_checked box8434_10_gram10_checked

def box8434_10_gram2 : Tree 12 := .split 6 0xa041904191a4a17440717031 1 8 (103448004713465) box8434_10_gram3 box8434_10_gram6
private theorem box8434_10_gram2_checked : box8434_10_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram2_run box8434_10_gram2_left_eq box8434_10_gram2_right_eq box8434_10_gram3_checked box8434_10_gram6_checked

private def box8434_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram1_right.bind (run row8434Orientation.signs 21 0xa09791a4a8949874874171434371a174714343719071714398a1437190417031a1749174817471434371))).map Grid.toRows)
private def box8434_10_gram11_run0 : Option (Grid 12) := box8434_10_gram11_run0Rows.map Grid.ofRows
private theorem box8434_10_gram11_run0_eq : (box8434_10_gram1_right.bind (run row8434Orientation.signs 21 0xa09791a4a8949874874171434371a174714343719071714398a1437190417031a1749174817471434371)) = box8434_10_gram11_run0 := by decide +kernel

private theorem box8434_10_gram11_run : box8434_10_gram1_right.bind (run row8434Orientation.signs 21 0xa09791a4a8949874874171434371a174714343719071714398a1437190417031a1749174817471434371) = box8434_10_gram11_run0 :=
  box8434_10_gram11_run0_eq

private def box8434_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram11_run0 0 0 1 8 (117544938738922) false).map Grid.toRows)
private def box8434_10_gram11_left : Option (Grid 12) := box8434_10_gram11_leftRows.map Grid.ofRows
private theorem box8434_10_gram11_left_eq : splitChild? row8434Orientation.signs box8434_10_gram11_run0 0 0 1 8 (117544938738922) false = box8434_10_gram11_left := by decide +kernel

private def box8434_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram11_run0 0 0 1 8 (117544938738922) true).map Grid.toRows)
private def box8434_10_gram11_right : Option (Grid 12) := box8434_10_gram11_rightRows.map Grid.ofRows
private theorem box8434_10_gram11_right_eq : splitChild? row8434Orientation.signs box8434_10_gram11_run0 0 0 1 8 (117544938738922) true = box8434_10_gram11_right := by decide +kernel

private def box8434_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram11_left.bind (run row8434Orientation.signs 32 0x82a082909280a2509250a21050b921988296809692869086b0a5ba749874b074a0749074b04350628291437190718071607140718741703176a861a8b0a8b487928691a4a894a1847184987480718741))).map Grid.toRows)
private def box8434_10_gram12_run0 : Option (Grid 12) := box8434_10_gram12_run0Rows.map Grid.ofRows
private theorem box8434_10_gram12_run0_eq : (box8434_10_gram11_left.bind (run row8434Orientation.signs 32 0x82a082909280a2509250a21050b921988296809692869086b0a5ba749874b074a0749074b04350628291437190718071607140718741703176a861a8b0a8b487928691a4a894a1847184987480718741)) = box8434_10_gram12_run0 := by decide +kernel

private def box8434_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram12_run0.bind (run row8434Orientation.signs 8 0x82a082909280a2509250a21050b92198))).map Grid.toRows)
private def box8434_10_gram12_run32 : Option (Grid 12) := box8434_10_gram12_run32Rows.map Grid.ofRows
private theorem box8434_10_gram12_run32_eq : (box8434_10_gram12_run0.bind (run row8434Orientation.signs 8 0x82a082909280a2509250a21050b92198)) = box8434_10_gram12_run32 := by decide +kernel

private theorem box8434_10_gram12_run : box8434_10_gram11_left.bind (run row8434Orientation.signs 40 0x82a082909280a2509250a21050b921988296809692869086b0a5ba749874b074a0749074b04350628291437190718071607140718741703176a861a8b0a8b487928691a4a894a1847184987480718741) = box8434_10_gram12_run32 :=
  run_from_eq row8434Orientation.signs 32 8 0x82a082909280a2509250a21050b921988296809692869086b0a5ba749874b074a0749074b04350628291437190718071607140718741703176a861a8b0a8b487928691a4a894a1847184987480718741 box8434_10_gram12_run0_eq (box8434_10_gram12_run32_eq)

def box8434_10_gram12 : Tree 12 := .close 40 0x82a082909280a2509250a21050b921988296809692869086b0a5ba749874b074a0749074b04350628291437190718071607140718741703176a861a8b0a8b487928691a4a894a1847184987480718741
private theorem box8434_10_gram12_checked : box8434_10_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram12_run (by decide +kernel)

private def box8434_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram11_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_10_gram13_run0 : Option (Grid 12) := box8434_10_gram13_run0Rows.map Grid.ofRows
private theorem box8434_10_gram13_run0_eq : (box8434_10_gram11_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_10_gram13_run0 := by decide +kernel

private theorem box8434_10_gram13_run : box8434_10_gram11_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_10_gram13_run0 :=
  box8434_10_gram13_run0_eq

private def box8434_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram13_run0 0 0 1 7 (84424920318944) false).map Grid.toRows)
private def box8434_10_gram13_left : Option (Grid 12) := box8434_10_gram13_leftRows.map Grid.ofRows
private theorem box8434_10_gram13_left_eq : splitChild? row8434Orientation.signs box8434_10_gram13_run0 0 0 1 7 (84424920318944) false = box8434_10_gram13_left := by decide +kernel

private def box8434_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram13_run0 0 0 1 7 (84424920318944) true).map Grid.toRows)
private def box8434_10_gram13_right : Option (Grid 12) := box8434_10_gram13_rightRows.map Grid.ofRows
private theorem box8434_10_gram13_right_eq : splitChild? row8434Orientation.signs box8434_10_gram13_run0 0 0 1 7 (84424920318944) true = box8434_10_gram13_right := by decide +kernel

private def box8434_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram13_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031))).map Grid.toRows)
private def box8434_10_gram14_run0 : Option (Grid 12) := box8434_10_gram14_run0Rows.map Grid.ofRows
private theorem box8434_10_gram14_run0_eq : (box8434_10_gram13_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031)) = box8434_10_gram14_run0 := by decide +kernel

private theorem box8434_10_gram14_run : box8434_10_gram13_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031) = box8434_10_gram14_run0 :=
  box8434_10_gram14_run0_eq

def box8434_10_gram14 : Tree 12 := .close 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031
private theorem box8434_10_gram14_checked : box8434_10_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram14_run (by decide +kernel)

private def box8434_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram13_right.bind (run row8434Orientation.signs 21 0x60526591609150919071703151a061a8a09791a451a4a8949874a1747143506243719071607187417031))).map Grid.toRows)
private def box8434_10_gram15_run0 : Option (Grid 12) := box8434_10_gram15_run0Rows.map Grid.ofRows
private theorem box8434_10_gram15_run0_eq : (box8434_10_gram13_right.bind (run row8434Orientation.signs 21 0x60526591609150919071703151a061a8a09791a451a4a8949874a1747143506243719071607187417031)) = box8434_10_gram15_run0 := by decide +kernel

private theorem box8434_10_gram15_run : box8434_10_gram13_right.bind (run row8434Orientation.signs 21 0x60526591609150919071703151a061a8a09791a451a4a8949874a1747143506243719071607187417031) = box8434_10_gram15_run0 :=
  box8434_10_gram15_run0_eq

def box8434_10_gram15 : Tree 12 := .close 21 0x60526591609150919071703151a061a8a09791a451a4a8949874a1747143506243719071607187417031
private theorem box8434_10_gram15_checked : box8434_10_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram15_run (by decide +kernel)

def box8434_10_gram13 : Tree 12 := .split 2 0x769161a8 1 7 (84424920318944) box8434_10_gram14 box8434_10_gram15
private theorem box8434_10_gram13_checked : box8434_10_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram13_run box8434_10_gram13_left_eq box8434_10_gram13_right_eq box8434_10_gram14_checked box8434_10_gram15_checked

def box8434_10_gram11 : Tree 12 := .split 21 0xa09791a4a8949874874171434371a174714343719071714398a1437190417031a1749174817471434371 1 8 (117544938738922) box8434_10_gram12 box8434_10_gram13
private theorem box8434_10_gram11_checked : box8434_10_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram11_run box8434_10_gram11_left_eq box8434_10_gram11_right_eq box8434_10_gram12_checked box8434_10_gram13_checked

def box8434_10_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (65291284502108) box8434_10_gram2 box8434_10_gram11
private theorem box8434_10_gram1_checked : box8434_10_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram1_run box8434_10_gram1_left_eq box8434_10_gram1_right_eq box8434_10_gram2_checked box8434_10_gram11_checked

private def box8434_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_10_gram16_run0 : Option (Grid 12) := box8434_10_gram16_run0Rows.map Grid.ofRows
private theorem box8434_10_gram16_run0_eq : (box8434_10_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_10_gram16_run0 := by decide +kernel

private theorem box8434_10_gram16_run : box8434_10_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_10_gram16_run0 :=
  box8434_10_gram16_run0_eq

private def box8434_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram16_run0 0 0 1 7 (69426939212290) false).map Grid.toRows)
private def box8434_10_gram16_left : Option (Grid 12) := box8434_10_gram16_leftRows.map Grid.ofRows
private theorem box8434_10_gram16_left_eq : splitChild? row8434Orientation.signs box8434_10_gram16_run0 0 0 1 7 (69426939212290) false = box8434_10_gram16_left := by decide +kernel

private def box8434_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram16_run0 0 0 1 7 (69426939212290) true).map Grid.toRows)
private def box8434_10_gram16_right : Option (Grid 12) := box8434_10_gram16_rightRows.map Grid.ofRows
private theorem box8434_10_gram16_right_eq : splitChild? row8434Orientation.signs box8434_10_gram16_run0 0 0 1 7 (69426939212290) true = box8434_10_gram16_right := by decide +kernel

private def box8434_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031))).map Grid.toRows)
private def box8434_10_gram17_run0 : Option (Grid 12) := box8434_10_gram17_run0Rows.map Grid.ofRows
private theorem box8434_10_gram17_run0_eq : (box8434_10_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031)) = box8434_10_gram17_run0 := by decide +kernel

private theorem box8434_10_gram17_run : box8434_10_gram16_left.bind (run row8434Orientation.signs 8 0x90a4a074a04151a4a174a19740717031) = box8434_10_gram17_run0 :=
  box8434_10_gram17_run0_eq

private def box8434_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_run0 0 0 1 8 (173050453647671) false).map Grid.toRows)
private def box8434_10_gram17_left : Option (Grid 12) := box8434_10_gram17_leftRows.map Grid.ofRows
private theorem box8434_10_gram17_left_eq : splitChild? row8434Orientation.signs box8434_10_gram17_run0 0 0 1 8 (173050453647671) false = box8434_10_gram17_left := by decide +kernel

private def box8434_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_run0 0 0 1 8 (173050453647671) true).map Grid.toRows)
private def box8434_10_gram17_right : Option (Grid 12) := box8434_10_gram17_rightRows.map Grid.ofRows
private theorem box8434_10_gram17_right_eq : splitChild? row8434Orientation.signs box8434_10_gram17_run0 0 0 1 8 (173050453647671) true = box8434_10_gram17_right := by decide +kernel

private theorem box8434_10_gram18_run : box8434_10_gram17_left.bind (run row8434Orientation.signs 0 0x0) = box8434_10_gram17_left :=
  run_from_zero row8434Orientation.signs 0 box8434_10_gram17_left

private def box8434_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_left 0 0 1 7 (46916329038270) false).map Grid.toRows)
private def box8434_10_gram18_left : Option (Grid 12) := box8434_10_gram18_leftRows.map Grid.ofRows
private theorem box8434_10_gram18_left_eq : splitChild? row8434Orientation.signs box8434_10_gram17_left 0 0 1 7 (46916329038270) false = box8434_10_gram18_left := by decide +kernel

private def box8434_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_left 0 0 1 7 (46916329038270) true).map Grid.toRows)
private def box8434_10_gram18_right : Option (Grid 12) := box8434_10_gram18_rightRows.map Grid.ofRows
private theorem box8434_10_gram18_right_eq : splitChild? row8434Orientation.signs box8434_10_gram17_left 0 0 1 7 (46916329038270) true = box8434_10_gram18_right := by decide +kernel

private def box8434_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram18_left.bind (run row8434Orientation.signs 12 0xb174a07490744071b48791a4a17470434371407187417031))).map Grid.toRows)
private def box8434_10_gram19_run0 : Option (Grid 12) := box8434_10_gram19_run0Rows.map Grid.ofRows
private theorem box8434_10_gram19_run0_eq : (box8434_10_gram18_left.bind (run row8434Orientation.signs 12 0xb174a07490744071b48791a4a17470434371407187417031)) = box8434_10_gram19_run0 := by decide +kernel

private theorem box8434_10_gram19_run : box8434_10_gram18_left.bind (run row8434Orientation.signs 12 0xb174a07490744071b48791a4a17470434371407187417031) = box8434_10_gram19_run0 :=
  box8434_10_gram19_run0_eq

private def box8434_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram19_run0 0 0 1 8 (155649841414119) false).map Grid.toRows)
private def box8434_10_gram19_left : Option (Grid 12) := box8434_10_gram19_leftRows.map Grid.ofRows
private theorem box8434_10_gram19_left_eq : splitChild? row8434Orientation.signs box8434_10_gram19_run0 0 0 1 8 (155649841414119) false = box8434_10_gram19_left := by decide +kernel

private def box8434_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram19_run0 0 0 1 8 (155649841414119) true).map Grid.toRows)
private def box8434_10_gram19_right : Option (Grid 12) := box8434_10_gram19_rightRows.map Grid.ofRows
private theorem box8434_10_gram19_right_eq : splitChild? row8434Orientation.signs box8434_10_gram19_run0 0 0 1 8 (155649841414119) true = box8434_10_gram19_right := by decide +kernel

private def box8434_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram19_left.bind (run row8434Orientation.signs 32 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b950b9b187b0a587b45062605290b170b16591b48051b950b9b0a5506250a1ba916591b971b0716071b04151b9b187b1747691803161a8b4878071a84187418341))).map Grid.toRows)
private def box8434_10_gram20_run0 : Option (Grid 12) := box8434_10_gram20_run0Rows.map Grid.ofRows
private theorem box8434_10_gram20_run0_eq : (box8434_10_gram19_left.bind (run row8434Orientation.signs 32 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b950b9b187b0a587b45062605290b170b16591b48051b950b9b0a5506250a1ba916591b971b0716071b04151b9b187b1747691803161a8b4878071a84187418341)) = box8434_10_gram20_run0 := by decide +kernel

private def box8434_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram20_run0.bind (run row8434Orientation.signs 23 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b9))).map Grid.toRows)
private def box8434_10_gram20_run32 : Option (Grid 12) := box8434_10_gram20_run32Rows.map Grid.ofRows
private theorem box8434_10_gram20_run32_eq : (box8434_10_gram20_run0.bind (run row8434Orientation.signs 23 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b9)) = box8434_10_gram20_run32 := by decide +kernel

private theorem box8434_10_gram20_run : box8434_10_gram19_left.bind (run row8434Orientation.signs 55 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b950b9b187b0a587b45062605290b170b16591b48051b950b9b0a5506250a1ba916591b971b0716071b04151b9b187b1747691803161a8b4878071a84187418341) = box8434_10_gram20_run32 :=
  run_from_eq row8434Orientation.signs 32 23 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b950b9b187b0a587b45062605290b170b16591b48051b950b9b0a5506250a1ba916591b971b0716071b04151b9b187b1747691803161a8b4878071a84187418341 box8434_10_gram20_run0_eq (box8434_10_gram20_run32_eq)

def box8434_10_gram20 : Tree 12 := .close 55 0x6052659151a0617050b970b860a880a6a0b5b0a5ba74a07490745062605270b16591b07160714071b480617051b950b9b187b0a587b45062605290b170b16591b48051b950b9b0a5506250a1ba916591b971b0716071b04151b9b187b1747691803161a8b4878071a84187418341
private theorem box8434_10_gram20_checked : box8434_10_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram20_run (by decide +kernel)

private def box8434_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram19_right.bind (run row8434Orientation.signs 7 0x81b7b184b471b198b18498418741))).map Grid.toRows)
private def box8434_10_gram21_run0 : Option (Grid 12) := box8434_10_gram21_run0Rows.map Grid.ofRows
private theorem box8434_10_gram21_run0_eq : (box8434_10_gram19_right.bind (run row8434Orientation.signs 7 0x81b7b184b471b198b18498418741)) = box8434_10_gram21_run0 := by decide +kernel

private theorem box8434_10_gram21_run : box8434_10_gram19_right.bind (run row8434Orientation.signs 7 0x81b7b184b471b198b18498418741) = box8434_10_gram21_run0 :=
  box8434_10_gram21_run0_eq

def box8434_10_gram21 : Tree 12 := .close 7 0x81b7b184b471b198b18498418741
private theorem box8434_10_gram21_checked : box8434_10_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram21_run (by decide +kernel)

def box8434_10_gram19 : Tree 12 := .split 12 0xb174a07490744071b48791a4a17470434371407187417031 1 8 (155649841414119) box8434_10_gram20 box8434_10_gram21
private theorem box8434_10_gram19_checked : box8434_10_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram19_run box8434_10_gram19_left_eq box8434_10_gram19_right_eq box8434_10_gram20_checked box8434_10_gram21_checked

private def box8434_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram18_right.bind (run row8434Orientation.signs 26 0x507450627691607161707540507450627691607161707691607161707691607161a8a84191a4a174a0749074b073437140717031))).map Grid.toRows)
private def box8434_10_gram22_run0 : Option (Grid 12) := box8434_10_gram22_run0Rows.map Grid.ofRows
private theorem box8434_10_gram22_run0_eq : (box8434_10_gram18_right.bind (run row8434Orientation.signs 26 0x507450627691607161707540507450627691607161707691607161707691607161a8a84191a4a174a0749074b073437140717031)) = box8434_10_gram22_run0 := by decide +kernel

private theorem box8434_10_gram22_run : box8434_10_gram18_right.bind (run row8434Orientation.signs 26 0x507450627691607161707540507450627691607161707691607161707691607161a8a84191a4a174a0749074b073437140717031) = box8434_10_gram22_run0 :=
  box8434_10_gram22_run0_eq

private def box8434_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram22_run0 0 0 1 8 (155649841414119) false).map Grid.toRows)
private def box8434_10_gram22_left : Option (Grid 12) := box8434_10_gram22_leftRows.map Grid.ofRows
private theorem box8434_10_gram22_left_eq : splitChild? row8434Orientation.signs box8434_10_gram22_run0 0 0 1 8 (155649841414119) false = box8434_10_gram22_left := by decide +kernel

private def box8434_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram22_run0 0 0 1 8 (155649841414119) true).map Grid.toRows)
private def box8434_10_gram22_right : Option (Grid 12) := box8434_10_gram22_rightRows.map Grid.ofRows
private theorem box8434_10_gram22_right_eq : splitChild? row8434Orientation.signs box8434_10_gram22_run0 0 0 1 8 (155649841414119) true = box8434_10_gram22_right := by decide +kernel

private def box8434_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram22_left.bind (run row8434Orientation.signs 11 0xb0a5b095b07450626591607151a061a8b487a8418741))).map Grid.toRows)
private def box8434_10_gram23_run0 : Option (Grid 12) := box8434_10_gram23_run0Rows.map Grid.ofRows
private theorem box8434_10_gram23_run0_eq : (box8434_10_gram22_left.bind (run row8434Orientation.signs 11 0xb0a5b095b07450626591607151a061a8b487a8418741)) = box8434_10_gram23_run0 := by decide +kernel

private theorem box8434_10_gram23_run : box8434_10_gram22_left.bind (run row8434Orientation.signs 11 0xb0a5b095b07450626591607151a061a8b487a8418741) = box8434_10_gram23_run0 :=
  box8434_10_gram23_run0_eq

def box8434_10_gram23 : Tree 12 := .close 11 0xb0a5b095b07450626591607151a061a8b487a8418741
private theorem box8434_10_gram23_checked : box8434_10_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram23_run (by decide +kernel)

private def box8434_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram22_right.bind (run row8434Orientation.signs 20 0x80b7b0a5ba74b074b04350626591607151a061a8b48750745062769180716071a841874161707540))).map Grid.toRows)
private def box8434_10_gram24_run0 : Option (Grid 12) := box8434_10_gram24_run0Rows.map Grid.ofRows
private theorem box8434_10_gram24_run0_eq : (box8434_10_gram22_right.bind (run row8434Orientation.signs 20 0x80b7b0a5ba74b074b04350626591607151a061a8b48750745062769180716071a841874161707540)) = box8434_10_gram24_run0 := by decide +kernel

private theorem box8434_10_gram24_run : box8434_10_gram22_right.bind (run row8434Orientation.signs 20 0x80b7b0a5ba74b074b04350626591607151a061a8b48750745062769180716071a841874161707540) = box8434_10_gram24_run0 :=
  box8434_10_gram24_run0_eq

def box8434_10_gram24 : Tree 12 := .close 20 0x80b7b0a5ba74b074b04350626591607151a061a8b48750745062769180716071a841874161707540
private theorem box8434_10_gram24_checked : box8434_10_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram24_run (by decide +kernel)

def box8434_10_gram22 : Tree 12 := .split 26 0x507450627691607161707540507450627691607161707691607161707691607161a8a84191a4a174a0749074b073437140717031 1 8 (155649841414119) box8434_10_gram23 box8434_10_gram24
private theorem box8434_10_gram22_checked : box8434_10_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram22_run box8434_10_gram22_left_eq box8434_10_gram22_right_eq box8434_10_gram23_checked box8434_10_gram24_checked

def box8434_10_gram18 : Tree 12 := .split 0 0x0 1 7 (46916329038270) box8434_10_gram19 box8434_10_gram22
private theorem box8434_10_gram18_checked : box8434_10_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram18_run box8434_10_gram18_left_eq box8434_10_gram18_right_eq box8434_10_gram19_checked box8434_10_gram22_checked

private theorem box8434_10_gram25_run : box8434_10_gram17_right.bind (run row8434Orientation.signs 0 0x0) = box8434_10_gram17_right :=
  run_from_zero row8434Orientation.signs 0 box8434_10_gram17_right

private def box8434_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_right 0 0 1 7 (46916329038270) false).map Grid.toRows)
private def box8434_10_gram25_left : Option (Grid 12) := box8434_10_gram25_leftRows.map Grid.ofRows
private theorem box8434_10_gram25_left_eq : splitChild? row8434Orientation.signs box8434_10_gram17_right 0 0 1 7 (46916329038270) false = box8434_10_gram25_left := by decide +kernel

private def box8434_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram17_right 0 0 1 7 (46916329038270) true).map Grid.toRows)
private def box8434_10_gram25_right : Option (Grid 12) := box8434_10_gram25_rightRows.map Grid.ofRows
private theorem box8434_10_gram25_right_eq : splitChild? row8434Orientation.signs box8434_10_gram17_right 0 0 1 7 (46916329038270) true = box8434_10_gram25_right := by decide +kernel

private def box8434_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram25_left.bind (run row8434Orientation.signs 11 0xb18787b4b184b471b487b18787b4b184b174b4878741))).map Grid.toRows)
private def box8434_10_gram26_run0 : Option (Grid 12) := box8434_10_gram26_run0Rows.map Grid.ofRows
private theorem box8434_10_gram26_run0_eq : (box8434_10_gram25_left.bind (run row8434Orientation.signs 11 0xb18787b4b184b471b487b18787b4b184b174b4878741)) = box8434_10_gram26_run0 := by decide +kernel

private theorem box8434_10_gram26_run : box8434_10_gram25_left.bind (run row8434Orientation.signs 11 0xb18787b4b184b471b487b18787b4b184b174b4878741) = box8434_10_gram26_run0 :=
  box8434_10_gram26_run0_eq

def box8434_10_gram26 : Tree 12 := .close 11 0xb18787b4b184b471b487b18787b4b184b174b4878741
private theorem box8434_10_gram26_checked : box8434_10_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram26_run (by decide +kernel)

private def box8434_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram25_right.bind (run row8434Orientation.signs 22 0x61747691b07151b9b184b17461746074b043769161a8b487648791a4a174a0749074b0734371407187417031))).map Grid.toRows)
private def box8434_10_gram27_run0 : Option (Grid 12) := box8434_10_gram27_run0Rows.map Grid.ofRows
private theorem box8434_10_gram27_run0_eq : (box8434_10_gram25_right.bind (run row8434Orientation.signs 22 0x61747691b07151b9b184b17461746074b043769161a8b487648791a4a174a0749074b0734371407187417031)) = box8434_10_gram27_run0 := by decide +kernel

private theorem box8434_10_gram27_run : box8434_10_gram25_right.bind (run row8434Orientation.signs 22 0x61747691b07151b9b184b17461746074b043769161a8b487648791a4a174a0749074b0734371407187417031) = box8434_10_gram27_run0 :=
  box8434_10_gram27_run0_eq

private def box8434_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram27_run0 0 0 1 8 (190451065881222) false).map Grid.toRows)
private def box8434_10_gram27_left : Option (Grid 12) := box8434_10_gram27_leftRows.map Grid.ofRows
private theorem box8434_10_gram27_left_eq : splitChild? row8434Orientation.signs box8434_10_gram27_run0 0 0 1 8 (190451065881222) false = box8434_10_gram27_left := by decide +kernel

private def box8434_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram27_run0 0 0 1 8 (190451065881222) true).map Grid.toRows)
private def box8434_10_gram27_right : Option (Grid 12) := box8434_10_gram27_rightRows.map Grid.ofRows
private theorem box8434_10_gram27_right_eq : splitChild? row8434Orientation.signs box8434_10_gram27_run0 0 0 1 8 (190451065881222) true = box8434_10_gram27_right := by decide +kernel

private def box8434_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram27_left.bind (run row8434Orientation.signs 18 0xb09550745062659151a07540b0876174b074607450627691659161a8b4878071a8418741))).map Grid.toRows)
private def box8434_10_gram28_run0 : Option (Grid 12) := box8434_10_gram28_run0Rows.map Grid.ofRows
private theorem box8434_10_gram28_run0_eq : (box8434_10_gram27_left.bind (run row8434Orientation.signs 18 0xb09550745062659151a07540b0876174b074607450627691659161a8b4878071a8418741)) = box8434_10_gram28_run0 := by decide +kernel

private theorem box8434_10_gram28_run : box8434_10_gram27_left.bind (run row8434Orientation.signs 18 0xb09550745062659151a07540b0876174b074607450627691659161a8b4878071a8418741) = box8434_10_gram28_run0 :=
  box8434_10_gram28_run0_eq

def box8434_10_gram28 : Tree 12 := .close 18 0xb09550745062659151a07540b0876174b074607450627691659161a8b4878071a8418741
private theorem box8434_10_gram28_checked : box8434_10_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram28_run (by decide +kernel)

private def box8434_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram27_right.bind (run row8434Orientation.signs 22 0xb087709690b5b09587b460745062605276916591b97151b950b961a8b198b487b087b18498748071a8418741))).map Grid.toRows)
private def box8434_10_gram29_run0 : Option (Grid 12) := box8434_10_gram29_run0Rows.map Grid.ofRows
private theorem box8434_10_gram29_run0_eq : (box8434_10_gram27_right.bind (run row8434Orientation.signs 22 0xb087709690b5b09587b460745062605276916591b97151b950b961a8b198b487b087b18498748071a8418741)) = box8434_10_gram29_run0 := by decide +kernel

private theorem box8434_10_gram29_run : box8434_10_gram27_right.bind (run row8434Orientation.signs 22 0xb087709690b5b09587b460745062605276916591b97151b950b961a8b198b487b087b18498748071a8418741) = box8434_10_gram29_run0 :=
  box8434_10_gram29_run0_eq

def box8434_10_gram29 : Tree 12 := .close 22 0xb087709690b5b09587b460745062605276916591b97151b950b961a8b198b487b087b18498748071a8418741
private theorem box8434_10_gram29_checked : box8434_10_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram29_run (by decide +kernel)

def box8434_10_gram27 : Tree 12 := .split 22 0x61747691b07151b9b184b17461746074b043769161a8b487648791a4a174a0749074b0734371407187417031 1 8 (190451065881222) box8434_10_gram28 box8434_10_gram29
private theorem box8434_10_gram27_checked : box8434_10_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram27_run box8434_10_gram27_left_eq box8434_10_gram27_right_eq box8434_10_gram28_checked box8434_10_gram29_checked

def box8434_10_gram25 : Tree 12 := .split 0 0x0 1 7 (46916329038270) box8434_10_gram26 box8434_10_gram27
private theorem box8434_10_gram25_checked : box8434_10_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram25_run box8434_10_gram25_left_eq box8434_10_gram25_right_eq box8434_10_gram26_checked box8434_10_gram27_checked

def box8434_10_gram17 : Tree 12 := .split 8 0x90a4a074a04151a4a174a19740717031 1 8 (173050453647671) box8434_10_gram18 box8434_10_gram25
private theorem box8434_10_gram17_checked : box8434_10_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram17_run box8434_10_gram17_left_eq box8434_10_gram17_right_eq box8434_10_gram18_checked box8434_10_gram25_checked

private def box8434_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram16_right.bind (run row8434Orientation.signs 32 0x53a9a09790745074b07390714071a03170314031a3976397a09791a451a49374a1747143437171434371907151b991a4a174714343717143437171434371904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_10_gram30_run0 : Option (Grid 12) := box8434_10_gram30_run0Rows.map Grid.ofRows
private theorem box8434_10_gram30_run0_eq : (box8434_10_gram16_right.bind (run row8434Orientation.signs 32 0x53a9a09790745074b07390714071a03170314031a3976397a09791a451a49374a1747143437171434371907151b991a4a174714343717143437171434371904170314031a19793a4b174917471434371)) = box8434_10_gram30_run0 := by decide +kernel

private def box8434_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram30_run0.bind (run row8434Orientation.signs 8 0x53a9a09790745074b07390714071a031))).map Grid.toRows)
private def box8434_10_gram30_run32 : Option (Grid 12) := box8434_10_gram30_run32Rows.map Grid.ofRows
private theorem box8434_10_gram30_run32_eq : (box8434_10_gram30_run0.bind (run row8434Orientation.signs 8 0x53a9a09790745074b07390714071a031)) = box8434_10_gram30_run32 := by decide +kernel

private theorem box8434_10_gram30_run : box8434_10_gram16_right.bind (run row8434Orientation.signs 40 0x53a9a09790745074b07390714071a03170314031a3976397a09791a451a49374a1747143437171434371907151b991a4a174714343717143437171434371904170314031a19793a4b174917471434371) = box8434_10_gram30_run32 :=
  run_from_eq row8434Orientation.signs 32 8 0x53a9a09790745074b07390714071a03170314031a3976397a09791a451a49374a1747143437171434371907151b991a4a174714343717143437171434371904170314031a19793a4b174917471434371 box8434_10_gram30_run0_eq (box8434_10_gram30_run32_eq)

private def box8434_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram30_run32 0 0 1 8 (173050453647671) false).map Grid.toRows)
private def box8434_10_gram30_left : Option (Grid 12) := box8434_10_gram30_leftRows.map Grid.ofRows
private theorem box8434_10_gram30_left_eq : splitChild? row8434Orientation.signs box8434_10_gram30_run32 0 0 1 8 (173050453647671) false = box8434_10_gram30_left := by decide +kernel

private def box8434_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram30_run32 0 0 1 8 (173050453647671) true).map Grid.toRows)
private def box8434_10_gram30_right : Option (Grid 12) := box8434_10_gram30_rightRows.map Grid.ofRows
private theorem box8434_10_gram30_right_eq : splitChild? row8434Orientation.signs box8434_10_gram30_run32 0 0 1 8 (173050453647671) true = box8434_10_gram30_right := by decide +kernel

private def box8434_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram30_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_10_gram31_run0 : Option (Grid 12) := box8434_10_gram31_run0Rows.map Grid.ofRows
private theorem box8434_10_gram31_run0_eq : (box8434_10_gram30_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_10_gram31_run0 := by decide +kernel

private theorem box8434_10_gram31_run : box8434_10_gram30_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_10_gram31_run0 :=
  box8434_10_gram31_run0_eq

private def box8434_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram31_run0 0 0 1 8 (155649841414119) false).map Grid.toRows)
private def box8434_10_gram31_left : Option (Grid 12) := box8434_10_gram31_leftRows.map Grid.ofRows
private theorem box8434_10_gram31_left_eq : splitChild? row8434Orientation.signs box8434_10_gram31_run0 0 0 1 8 (155649841414119) false = box8434_10_gram31_left := by decide +kernel

private def box8434_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram31_run0 0 0 1 8 (155649841414119) true).map Grid.toRows)
private def box8434_10_gram31_right : Option (Grid 12) := box8434_10_gram31_rightRows.map Grid.ofRows
private theorem box8434_10_gram31_right_eq : splitChild? row8434Orientation.signs box8434_10_gram31_run0 0 0 1 8 (155649841414119) true = box8434_10_gram31_right := by decide +kernel

private def box8434_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram31_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1))).map Grid.toRows)
private def box8434_10_gram32_run0 : Option (Grid 12) := box8434_10_gram32_run0Rows.map Grid.ofRows
private theorem box8434_10_gram32_run0_eq : (box8434_10_gram31_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1)) = box8434_10_gram32_run0 := by decide +kernel

private theorem box8434_10_gram32_run : box8434_10_gram31_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1) = box8434_10_gram32_run0 :=
  box8434_10_gram32_run0_eq

def box8434_10_gram32 : Tree 12 := .close 13 0x5470754054a75062659151a0754050626591607161a8a89498a1
private theorem box8434_10_gram32_checked : box8434_10_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram32_run (by decide +kernel)

private def box8434_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram31_right.bind (run row8434Orientation.signs 32 0x5130531051b9b1845374507454a35062659151a0b470754053405310b09550745062659151a07590b0a55062659151a0506260717691659161a8a894987498a18741))).map Grid.toRows)
private def box8434_10_gram33_run0 : Option (Grid 12) := box8434_10_gram33_run0Rows.map Grid.ofRows
private theorem box8434_10_gram33_run0_eq : (box8434_10_gram31_right.bind (run row8434Orientation.signs 32 0x5130531051b9b1845374507454a35062659151a0b470754053405310b09550745062659151a07590b0a55062659151a0506260717691659161a8a894987498a18741)) = box8434_10_gram33_run0 := by decide +kernel

private def box8434_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram33_run0.bind (run row8434Orientation.signs 1 0x5130))).map Grid.toRows)
private def box8434_10_gram33_run32 : Option (Grid 12) := box8434_10_gram33_run32Rows.map Grid.ofRows
private theorem box8434_10_gram33_run32_eq : (box8434_10_gram33_run0.bind (run row8434Orientation.signs 1 0x5130)) = box8434_10_gram33_run32 := by decide +kernel

private theorem box8434_10_gram33_run : box8434_10_gram31_right.bind (run row8434Orientation.signs 33 0x5130531051b9b1845374507454a35062659151a0b470754053405310b09550745062659151a07590b0a55062659151a0506260717691659161a8a894987498a18741) = box8434_10_gram33_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x5130531051b9b1845374507454a35062659151a0b470754053405310b09550745062659151a07590b0a55062659151a0506260717691659161a8a894987498a18741 box8434_10_gram33_run0_eq (box8434_10_gram33_run32_eq)

def box8434_10_gram33 : Tree 12 := .close 33 0x5130531051b9b1845374507454a35062659151a0b470754053405310b09550745062659151a07590b0a55062659151a0506260717691659161a8a894987498a18741
private theorem box8434_10_gram33_checked : box8434_10_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram33_run (by decide +kernel)

def box8434_10_gram31 : Tree 12 := .split 2 0x769161a8 1 8 (155649841414119) box8434_10_gram32 box8434_10_gram33
private theorem box8434_10_gram31_checked : box8434_10_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram31_run box8434_10_gram31_left_eq box8434_10_gram31_right_eq box8434_10_gram32_checked box8434_10_gram33_checked

private theorem box8434_10_gram34_run : box8434_10_gram30_right.bind (run row8434Orientation.signs 0 0x0) = box8434_10_gram30_right :=
  run_from_zero row8434Orientation.signs 0 box8434_10_gram30_right

private def box8434_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram30_right 0 0 1 8 (190451065881222) false).map Grid.toRows)
private def box8434_10_gram34_left : Option (Grid 12) := box8434_10_gram34_leftRows.map Grid.ofRows
private theorem box8434_10_gram34_left_eq : splitChild? row8434Orientation.signs box8434_10_gram30_right 0 0 1 8 (190451065881222) false = box8434_10_gram34_left := by decide +kernel

private def box8434_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram30_right 0 0 1 8 (190451065881222) true).map Grid.toRows)
private def box8434_10_gram34_right : Option (Grid 12) := box8434_10_gram34_rightRows.map Grid.ofRows
private theorem box8434_10_gram34_right_eq : splitChild? row8434Orientation.signs box8434_10_gram30_right 0 0 1 8 (190451065881222) true = box8434_10_gram34_right := by decide +kernel

private def box8434_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram34_left.bind (run row8434Orientation.signs 3 0x61a898a18341))).map Grid.toRows)
private def box8434_10_gram35_run0 : Option (Grid 12) := box8434_10_gram35_run0Rows.map Grid.ofRows
private theorem box8434_10_gram35_run0_eq : (box8434_10_gram34_left.bind (run row8434Orientation.signs 3 0x61a898a18341)) = box8434_10_gram35_run0 := by decide +kernel

private theorem box8434_10_gram35_run : box8434_10_gram34_left.bind (run row8434Orientation.signs 3 0x61a898a18341) = box8434_10_gram35_run0 :=
  box8434_10_gram35_run0_eq

private def box8434_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram35_run0 0 0 1 7 (85810957517450) false).map Grid.toRows)
private def box8434_10_gram35_left : Option (Grid 12) := box8434_10_gram35_leftRows.map Grid.ofRows
private theorem box8434_10_gram35_left_eq : splitChild? row8434Orientation.signs box8434_10_gram35_run0 0 0 1 7 (85810957517450) false = box8434_10_gram35_left := by decide +kernel

private def box8434_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram35_run0 0 0 1 7 (85810957517450) true).map Grid.toRows)
private def box8434_10_gram35_right : Option (Grid 12) := box8434_10_gram35_rightRows.map Grid.ofRows
private theorem box8434_10_gram35_right_eq : splitChild? row8434Orientation.signs box8434_10_gram35_run0 0 0 1 7 (85810957517450) true = box8434_10_gram35_right := by decide +kernel

private def box8434_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram35_left.bind (run row8434Orientation.signs 32 0x70b5b095507454a3b04353625062759165916371607151a061a8a397b487b38791a451a4a894638498749374a174a0749074507483a1769183714371407187417031))).map Grid.toRows)
private def box8434_10_gram36_run0 : Option (Grid 12) := box8434_10_gram36_run0Rows.map Grid.ofRows
private theorem box8434_10_gram36_run0_eq : (box8434_10_gram35_left.bind (run row8434Orientation.signs 32 0x70b5b095507454a3b04353625062759165916371607151a061a8a397b487b38791a451a4a894638498749374a174a0749074507483a1769183714371407187417031)) = box8434_10_gram36_run0 := by decide +kernel

private def box8434_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram36_run0.bind (run row8434Orientation.signs 1 0x70b5))).map Grid.toRows)
private def box8434_10_gram36_run32 : Option (Grid 12) := box8434_10_gram36_run32Rows.map Grid.ofRows
private theorem box8434_10_gram36_run32_eq : (box8434_10_gram36_run0.bind (run row8434Orientation.signs 1 0x70b5)) = box8434_10_gram36_run32 := by decide +kernel

private theorem box8434_10_gram36_run : box8434_10_gram35_left.bind (run row8434Orientation.signs 33 0x70b5b095507454a3b04353625062759165916371607151a061a8a397b487b38791a451a4a894638498749374a174a0749074507483a1769183714371407187417031) = box8434_10_gram36_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x70b5b095507454a3b04353625062759165916371607151a061a8a397b487b38791a451a4a894638498749374a174a0749074507483a1769183714371407187417031 box8434_10_gram36_run0_eq (box8434_10_gram36_run32_eq)

def box8434_10_gram36 : Tree 12 := .close 33 0x70b5b095507454a3b04353625062759165916371607151a061a8a397b487b38791a451a4a894638498749374a174a0749074507483a1769183714371407187417031
private theorem box8434_10_gram36_checked : box8434_10_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram36_run (by decide +kernel)

private def box8434_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram35_right.bind (run row8434Orientation.signs 26 0x705454a3536250627591659160919071403151a063a861a8a397a09791a49374a174a07490745074a84383714371407187417031))).map Grid.toRows)
private def box8434_10_gram37_run0 : Option (Grid 12) := box8434_10_gram37_run0Rows.map Grid.ofRows
private theorem box8434_10_gram37_run0_eq : (box8434_10_gram35_right.bind (run row8434Orientation.signs 26 0x705454a3536250627591659160919071403151a063a861a8a397a09791a49374a174a07490745074a84383714371407187417031)) = box8434_10_gram37_run0 := by decide +kernel

private theorem box8434_10_gram37_run : box8434_10_gram35_right.bind (run row8434Orientation.signs 26 0x705454a3536250627591659160919071403151a063a861a8a397a09791a49374a174a07490745074a84383714371407187417031) = box8434_10_gram37_run0 :=
  box8434_10_gram37_run0_eq

def box8434_10_gram37 : Tree 12 := .close 26 0x705454a3536250627591659160919071403151a063a861a8a397a09791a49374a174a07490745074a84383714371407187417031
private theorem box8434_10_gram37_checked : box8434_10_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram37_run (by decide +kernel)

def box8434_10_gram35 : Tree 12 := .split 3 0x61a898a18341 1 7 (85810957517450) box8434_10_gram36 box8434_10_gram37
private theorem box8434_10_gram35_checked : box8434_10_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box8434_10_gram35_run box8434_10_gram35_left_eq box8434_10_gram35_right_eq box8434_10_gram36_checked box8434_10_gram37_checked

private def box8434_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram34_right.bind (run row8434Orientation.signs 3 0x83a661a88341))).map Grid.toRows)
private def box8434_10_gram38_run0 : Option (Grid 12) := box8434_10_gram38_run0Rows.map Grid.ofRows
private theorem box8434_10_gram38_run0_eq : (box8434_10_gram34_right.bind (run row8434Orientation.signs 3 0x83a661a88341)) = box8434_10_gram38_run0 := by decide +kernel

private theorem box8434_10_gram38_run : box8434_10_gram34_right.bind (run row8434Orientation.signs 3 0x83a661a88341) = box8434_10_gram38_run0 :=
  box8434_10_gram38_run0_eq

private def box8434_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram38_run0 0 0 1 7 (85810957517450) false).map Grid.toRows)
private def box8434_10_gram38_left : Option (Grid 12) := box8434_10_gram38_leftRows.map Grid.ofRows
private theorem box8434_10_gram38_left_eq : splitChild? row8434Orientation.signs box8434_10_gram38_run0 0 0 1 7 (85810957517450) false = box8434_10_gram38_left := by decide +kernel

private def box8434_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_10_gram38_run0 0 0 1 7 (85810957517450) true).map Grid.toRows)
private def box8434_10_gram38_right : Option (Grid 12) := box8434_10_gram38_rightRows.map Grid.ofRows
private theorem box8434_10_gram38_right_eq : splitChild? row8434Orientation.signs box8434_10_gram38_run0 0 0 1 7 (85810957517450) true = box8434_10_gram38_right := by decide +kernel

private def box8434_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram38_left.bind (run row8434Orientation.signs 21 0x80b7b095b074b04350626591509151a0b48791a451a4a174a07490746074507476918071407187417031))).map Grid.toRows)
private def box8434_10_gram39_run0 : Option (Grid 12) := box8434_10_gram39_run0Rows.map Grid.ofRows
private theorem box8434_10_gram39_run0_eq : (box8434_10_gram38_left.bind (run row8434Orientation.signs 21 0x80b7b095b074b04350626591509151a0b48791a451a4a174a07490746074507476918071407187417031)) = box8434_10_gram39_run0 := by decide +kernel

private theorem box8434_10_gram39_run : box8434_10_gram38_left.bind (run row8434Orientation.signs 21 0x80b7b095b074b04350626591509151a0b48791a451a4a174a07490746074507476918071407187417031) = box8434_10_gram39_run0 :=
  box8434_10_gram39_run0_eq

def box8434_10_gram39 : Tree 12 := .close 21 0x80b7b095b074b04350626591509151a0b48791a451a4a174a07490746074507476918071407187417031
private theorem box8434_10_gram39_checked : box8434_10_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box8434_10_gram39_run (by decide +kernel)

private def box8434_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_10_gram38_right.bind (run row8434Orientation.signs 27 0xb095b074b483506283a16591b0916091437190717031403151a061a8a397a097b38791a49374a174a843714383714371907187417031))).map Grid.toRows)
private def box8434_10_gram40_run0 : Option (Grid 12) := box8434_10_gram40_run0Rows.map Grid.ofRows
private theorem box8434_10_gram40_run0_eq : (box8434_10_gram38_right.bind (run row8434Orientation.signs 27 0xb095b074b483506283a16591b0916091437190717031403151a061a8a397a097b38791a49374a174a843714383714371907187417031)) = box8434_10_gram40_run0 := by decide +kernel

private theorem box8434_10_gram40_run : box8434_10_gram38_right.bind (run row8434Orientation.signs 27 0xb095b074b483506283a16591b0916091437190717031403151a061a8a397a097b38791a49374a174a843714383714371907187417031) = box8434_10_gram40_run0 :=
  box8434_10_gram40_run0_eq

def box8434_10_gram40 : Tree 12 := .close 27 0xb095b074b483506283a16591b0916091437190717031403151a061a8a397a097b38791a49374a174a843714383714371907187417031
private theorem box8434_10_gram40_checked : box8434_10_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box8434_10_gram40_run (by decide +kernel)

def box8434_10_gram38 : Tree 12 := .split 3 0x83a661a88341 1 7 (85810957517450) box8434_10_gram39 box8434_10_gram40
private theorem box8434_10_gram38_checked : box8434_10_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram38_run box8434_10_gram38_left_eq box8434_10_gram38_right_eq box8434_10_gram39_checked box8434_10_gram40_checked

def box8434_10_gram34 : Tree 12 := .split 0 0x0 1 8 (190451065881222) box8434_10_gram35 box8434_10_gram38
private theorem box8434_10_gram34_checked : box8434_10_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram34_run box8434_10_gram34_left_eq box8434_10_gram34_right_eq box8434_10_gram35_checked box8434_10_gram38_checked

def box8434_10_gram30 : Tree 12 := .split 40 0x53a9a09790745074b07390714071a03170314031a3976397a09791a451a49374a1747143437171434371907151b991a4a174714343717143437171434371904170314031a19793a4b174917471434371 1 8 (173050453647671) box8434_10_gram31 box8434_10_gram34
private theorem box8434_10_gram30_checked : box8434_10_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram30_run box8434_10_gram30_left_eq box8434_10_gram30_right_eq box8434_10_gram31_checked box8434_10_gram34_checked

def box8434_10_gram16 : Tree 12 := .split 2 0xb1846184 1 7 (69426939212290) box8434_10_gram17 box8434_10_gram30
private theorem box8434_10_gram16_checked : box8434_10_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_10_gram16_run box8434_10_gram16_left_eq box8434_10_gram16_right_eq box8434_10_gram17_checked box8434_10_gram30_checked

def box8434_10_gram0 : Tree 12 := .split 19 0x213032102130321040312130321071434371213054b9648787a6ba9575b4ba749874b3748174 1 8 (138249229180568) box8434_10_gram1 box8434_10_gram16
private theorem box8434_10_gram0_checked : box8434_10_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_10_start = true :=
  Tree.checkToFrom_split_eq box8434_10_gram0_run box8434_10_gram0_left_eq box8434_10_gram0_right_eq box8434_10_gram1_checked box8434_10_gram16_checked

def box8434_10 : CoherenceTree 12 := .box box8434_10_gram0

theorem box8434_10_checked : box8434_10.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box8434_10_gram0)
    box8434_10_start_eq box8434_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
