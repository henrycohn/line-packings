module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12313_13_start : Option (Grid 12) := box12313_13_startRows.map Grid.ofRows
private theorem box12313_13_start_eq : (some (angleStart row12313Pattern row12313Cuts (208590549928640, 208959985835573))) = box12313_13_start := by decide +kernel

private def box12313_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_start.bind (run row12313Orientation.signs 4 0x3210a38621303210))).map Grid.toRows)
private def box12313_13_gram0_run0 : Option (Grid 12) := box12313_13_gram0_run0Rows.map Grid.ofRows
private theorem box12313_13_gram0_run0_eq : (box12313_13_start.bind (run row12313Orientation.signs 4 0x3210a38621303210)) = box12313_13_gram0_run0 := by decide +kernel

private theorem box12313_13_gram0_run : box12313_13_start.bind (run row12313Orientation.signs 4 0x3210a38621303210) = box12313_13_gram0_run0 :=
  box12313_13_gram0_run0_eq

private def box12313_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram0_run0 0 0 6 11 (-115210183657350) false).map Grid.toRows)
private def box12313_13_gram0_left : Option (Grid 12) := box12313_13_gram0_leftRows.map Grid.ofRows
private theorem box12313_13_gram0_left_eq : splitChild? row12313Orientation.signs box12313_13_gram0_run0 0 0 6 11 (-115210183657350) false = box12313_13_gram0_left := by decide +kernel

private def box12313_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram0_run0 0 0 6 11 (-115210183657350) true).map Grid.toRows)
private def box12313_13_gram0_right : Option (Grid 12) := box12313_13_gram0_rightRows.map Grid.ofRows
private theorem box12313_13_gram0_right_eq : splitChild? row12313Orientation.signs box12313_13_gram0_run0 0 0 6 11 (-115210183657350) true = box12313_13_gram0_right := by decide +kernel

private def box12313_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram0_left.bind (run row12313Orientation.signs 19 0xa37621306120321063b7a7b6b68260826032213032b8b286829564ba63b785b692b682b6b386))).map Grid.toRows)
private def box12313_13_gram1_run0 : Option (Grid 12) := box12313_13_gram1_run0Rows.map Grid.ofRows
private theorem box12313_13_gram1_run0_eq : (box12313_13_gram0_left.bind (run row12313Orientation.signs 19 0xa37621306120321063b7a7b6b68260826032213032b8b286829564ba63b785b692b682b6b386)) = box12313_13_gram1_run0 := by decide +kernel

private theorem box12313_13_gram1_run : box12313_13_gram0_left.bind (run row12313Orientation.signs 19 0xa37621306120321063b7a7b6b68260826032213032b8b286829564ba63b785b692b682b6b386) = box12313_13_gram1_run0 :=
  box12313_13_gram1_run0_eq

private def box12313_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram1_run0 0 0 9 11 (-80417783757587) false).map Grid.toRows)
private def box12313_13_gram1_left : Option (Grid 12) := box12313_13_gram1_leftRows.map Grid.ofRows
private theorem box12313_13_gram1_left_eq : splitChild? row12313Orientation.signs box12313_13_gram1_run0 0 0 9 11 (-80417783757587) false = box12313_13_gram1_left := by decide +kernel

private def box12313_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram1_run0 0 0 9 11 (-80417783757587) true).map Grid.toRows)
private def box12313_13_gram1_right : Option (Grid 12) := box12313_13_gram1_rightRows.map Grid.ofRows
private theorem box12313_13_gram1_right_eq : splitChild? row12313Orientation.signs box12313_13_gram1_run0 0 0 9 11 (-80417783757587) true = box12313_13_gram1_right := by decide +kernel

private def box12313_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram1_left.bind (run row12313Orientation.signs 21 0x43212130431032b843b774b64296b695b2958295b96585926592402174ba64b942a9a9b692b6b4963210))).map Grid.toRows)
private def box12313_13_gram2_run0 : Option (Grid 12) := box12313_13_gram2_run0Rows.map Grid.ofRows
private theorem box12313_13_gram2_run0_eq : (box12313_13_gram1_left.bind (run row12313Orientation.signs 21 0x43212130431032b843b774b64296b695b2958295b96585926592402174ba64b942a9a9b692b6b4963210)) = box12313_13_gram2_run0 := by decide +kernel

private theorem box12313_13_gram2_run : box12313_13_gram1_left.bind (run row12313Orientation.signs 21 0x43212130431032b843b774b64296b695b2958295b96585926592402174ba64b942a9a9b692b6b4963210) = box12313_13_gram2_run0 :=
  box12313_13_gram2_run0_eq

def box12313_13_gram2 : Tree 12 := .close 21 0x43212130431032b843b774b64296b695b2958295b96585926592402174ba64b942a9a9b692b6b4963210
private theorem box12313_13_gram2_checked : box12313_13_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram2_run (by decide +kernel)

private def box12313_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram1_right.bind (run row12313Orientation.signs 25 0xb1a6b17661a4a194a9b291b2b1a2b182b162a142b132a13281326132213064b932b84296b2868295b985928585b964b93210))).map Grid.toRows)
private def box12313_13_gram3_run0 : Option (Grid 12) := box12313_13_gram3_run0Rows.map Grid.ofRows
private theorem box12313_13_gram3_run0_eq : (box12313_13_gram1_right.bind (run row12313Orientation.signs 25 0xb1a6b17661a4a194a9b291b2b1a2b182b162a142b132a13281326132213064b932b84296b2868295b985928585b964b93210)) = box12313_13_gram3_run0 := by decide +kernel

private theorem box12313_13_gram3_run : box12313_13_gram1_right.bind (run row12313Orientation.signs 25 0xb1a6b17661a4a194a9b291b2b1a2b182b162a142b132a13281326132213064b932b84296b2868295b985928585b964b93210) = box12313_13_gram3_run0 :=
  box12313_13_gram3_run0_eq

def box12313_13_gram3 : Tree 12 := .close 25 0xb1a6b17661a4a194a9b291b2b1a2b182b162a142b132a13281326132213064b932b84296b2868295b985928585b964b93210
private theorem box12313_13_gram3_checked : box12313_13_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram3_run (by decide +kernel)

def box12313_13_gram1 : Tree 12 := .split 19 0xa37621306120321063b7a7b6b68260826032213032b8b286829564ba63b785b692b682b6b386 9 11 (-80417783757587) box12313_13_gram2 box12313_13_gram3
private theorem box12313_13_gram1_checked : box12313_13_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram1_run box12313_13_gram1_left_eq box12313_13_gram1_right_eq box12313_13_gram2_checked box12313_13_gram3_checked

private theorem box12313_13_gram4_run : box12313_13_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_13_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_13_gram0_right

private def box12313_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram0_right 0 0 9 11 (-113807947509048) false).map Grid.toRows)
private def box12313_13_gram4_left : Option (Grid 12) := box12313_13_gram4_leftRows.map Grid.ofRows
private theorem box12313_13_gram4_left_eq : splitChild? row12313Orientation.signs box12313_13_gram0_right 0 0 9 11 (-113807947509048) false = box12313_13_gram4_left := by decide +kernel

private def box12313_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram0_right 0 0 9 11 (-113807947509048) true).map Grid.toRows)
private def box12313_13_gram4_right : Option (Grid 12) := box12313_13_gram4_rightRows.map Grid.ofRows
private theorem box12313_13_gram4_right_eq : splitChild? row12313Orientation.signs box12313_13_gram0_right 0 0 9 11 (-113807947509048) true = box12313_13_gram4_right := by decide +kernel

private def box12313_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram4_left.bind (run row12313Orientation.signs 27 0x43b7b49774a6213032102130321064b932a992a321303210213032a993b8b974a3b774a6a7b974b964b9b398a9b7b397b19792b692b5))).map Grid.toRows)
private def box12313_13_gram5_run0 : Option (Grid 12) := box12313_13_gram5_run0Rows.map Grid.ofRows
private theorem box12313_13_gram5_run0_eq : (box12313_13_gram4_left.bind (run row12313Orientation.signs 27 0x43b7b49774a6213032102130321064b932a992a321303210213032a993b8b974a3b774a6a7b974b964b9b398a9b7b397b19792b692b5)) = box12313_13_gram5_run0 := by decide +kernel

private theorem box12313_13_gram5_run : box12313_13_gram4_left.bind (run row12313Orientation.signs 27 0x43b7b49774a6213032102130321064b932a992a321303210213032a993b8b974a3b774a6a7b974b964b9b398a9b7b397b19792b692b5) = box12313_13_gram5_run0 :=
  box12313_13_gram5_run0_eq

private def box12313_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram5_run0 0 0 6 11 (-71446237879839) false).map Grid.toRows)
private def box12313_13_gram5_left : Option (Grid 12) := box12313_13_gram5_leftRows.map Grid.ofRows
private theorem box12313_13_gram5_left_eq : splitChild? row12313Orientation.signs box12313_13_gram5_run0 0 0 6 11 (-71446237879839) false = box12313_13_gram5_left := by decide +kernel

private def box12313_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram5_run0 0 0 6 11 (-71446237879839) true).map Grid.toRows)
private def box12313_13_gram5_right : Option (Grid 12) := box12313_13_gram5_rightRows.map Grid.ofRows
private theorem box12313_13_gram5_right_eq : splitChild? row12313Orientation.signs box12313_13_gram5_run0 0 0 6 11 (-71446237879839) true = box12313_13_gram5_right := by decide +kernel

private def box12313_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram5_left.bind (run row12313Orientation.signs 18 0x423143212130321032b843b774a6429682b5b295213085b964b932a9a9b692b682b6b974))).map Grid.toRows)
private def box12313_13_gram6_run0 : Option (Grid 12) := box12313_13_gram6_run0Rows.map Grid.ofRows
private theorem box12313_13_gram6_run0_eq : (box12313_13_gram5_left.bind (run row12313Orientation.signs 18 0x423143212130321032b843b774a6429682b5b295213085b964b932a9a9b692b682b6b974)) = box12313_13_gram6_run0 := by decide +kernel

private theorem box12313_13_gram6_run : box12313_13_gram5_left.bind (run row12313Orientation.signs 18 0x423143212130321032b843b774a6429682b5b295213085b964b932a9a9b692b682b6b974) = box12313_13_gram6_run0 :=
  box12313_13_gram6_run0_eq

def box12313_13_gram6 : Tree 12 := .close 18 0x423143212130321032b843b774a6429682b5b295213085b964b932a9a9b692b682b6b974
private theorem box12313_13_gram6_checked : box12313_13_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram6_run (by decide +kernel)

private def box12313_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram5_right.bind (run row12313Orientation.signs 30 0x21b6b176b29561a492a3a293b18381b261b2b1a2b142a1426142a1323241213032a8a9b7a3b7b6a7a7b682b642b6429682b542b5b295b97492a33210))).map Grid.toRows)
private def box12313_13_gram7_run0 : Option (Grid 12) := box12313_13_gram7_run0Rows.map Grid.ofRows
private theorem box12313_13_gram7_run0_eq : (box12313_13_gram5_right.bind (run row12313Orientation.signs 30 0x21b6b176b29561a492a3a293b18381b261b2b1a2b142a1426142a1323241213032a8a9b7a3b7b6a7a7b682b642b6429682b542b5b295b97492a33210)) = box12313_13_gram7_run0 := by decide +kernel

private theorem box12313_13_gram7_run : box12313_13_gram5_right.bind (run row12313Orientation.signs 30 0x21b6b176b29561a492a3a293b18381b261b2b1a2b142a1426142a1323241213032a8a9b7a3b7b6a7a7b682b642b6429682b542b5b295b97492a33210) = box12313_13_gram7_run0 :=
  box12313_13_gram7_run0_eq

def box12313_13_gram7 : Tree 12 := .close 30 0x21b6b176b29561a492a3a293b18381b261b2b1a2b142a1426142a1323241213032a8a9b7a3b7b6a7a7b682b642b6429682b542b5b295b97492a33210
private theorem box12313_13_gram7_checked : box12313_13_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram7_run (by decide +kernel)

def box12313_13_gram5 : Tree 12 := .split 27 0x43b7b49774a6213032102130321064b932a992a321303210213032a993b8b974a3b774a6a7b974b964b9b398a9b7b397b19792b692b5 6 11 (-71446237879839) box12313_13_gram6 box12313_13_gram7
private theorem box12313_13_gram5_checked : box12313_13_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram5_run box12313_13_gram5_left_eq box12313_13_gram5_right_eq box12313_13_gram6_checked box12313_13_gram7_checked

private theorem box12313_13_gram8_run : box12313_13_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_13_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_13_gram4_right

private def box12313_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram4_right 0 0 6 11 (-71446237879839) false).map Grid.toRows)
private def box12313_13_gram8_left : Option (Grid 12) := box12313_13_gram8_leftRows.map Grid.ofRows
private theorem box12313_13_gram8_left_eq : splitChild? row12313Orientation.signs box12313_13_gram4_right 0 0 6 11 (-71446237879839) false = box12313_13_gram8_left := by decide +kernel

private def box12313_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram4_right 0 0 6 11 (-71446237879839) true).map Grid.toRows)
private def box12313_13_gram8_right : Option (Grid 12) := box12313_13_gram8_rightRows.map Grid.ofRows
private theorem box12313_13_gram8_right_eq : splitChild? row12313Orientation.signs box12313_13_gram4_right 0 0 6 11 (-71446237879839) true = box12313_13_gram8_right := by decide +kernel

private def box12313_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_13_gram9_run0 : Option (Grid 12) := box12313_13_gram9_run0Rows.map Grid.ofRows
private theorem box12313_13_gram9_run0_eq : (box12313_13_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_13_gram9_run0 := by decide +kernel

private theorem box12313_13_gram9_run : box12313_13_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_13_gram9_run0 :=
  box12313_13_gram9_run0_eq

private def box12313_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram9_run0 0 0 9 11 (-70745119805688) false).map Grid.toRows)
private def box12313_13_gram9_left : Option (Grid 12) := box12313_13_gram9_leftRows.map Grid.ofRows
private theorem box12313_13_gram9_left_eq : splitChild? row12313Orientation.signs box12313_13_gram9_run0 0 0 9 11 (-70745119805688) false = box12313_13_gram9_left := by decide +kernel

private def box12313_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram9_run0 0 0 9 11 (-70745119805688) true).map Grid.toRows)
private def box12313_13_gram9_right : Option (Grid 12) := box12313_13_gram9_rightRows.map Grid.ofRows
private theorem box12313_13_gram9_right_eq : splitChild? row12313Orientation.signs box12313_13_gram9_run0 0 0 9 11 (-70745119805688) true = box12313_13_gram9_right := by decide +kernel

private def box12313_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6))).map Grid.toRows)
private def box12313_13_gram10_run0 : Option (Grid 12) := box12313_13_gram10_run0Rows.map Grid.ofRows
private theorem box12313_13_gram10_run0_eq : (box12313_13_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6)) = box12313_13_gram10_run0 := by decide +kernel

private theorem box12313_13_gram10_run : box12313_13_gram9_left.bind (run row12313Orientation.signs 3 0x829585b992b6) = box12313_13_gram10_run0 :=
  box12313_13_gram10_run0_eq

private def box12313_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram10_run0 0 0 6 11 (-93328210768595) false).map Grid.toRows)
private def box12313_13_gram10_left : Option (Grid 12) := box12313_13_gram10_leftRows.map Grid.ofRows
private theorem box12313_13_gram10_left_eq : splitChild? row12313Orientation.signs box12313_13_gram10_run0 0 0 6 11 (-93328210768595) false = box12313_13_gram10_left := by decide +kernel

private def box12313_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram10_run0 0 0 6 11 (-93328210768595) true).map Grid.toRows)
private def box12313_13_gram10_right : Option (Grid 12) := box12313_13_gram10_rightRows.map Grid.ofRows
private theorem box12313_13_gram10_right_eq : splitChild? row12313Orientation.signs box12313_13_gram10_run0 0 0 6 11 (-93328210768595) true = box12313_13_gram10_right := by decide +kernel

private def box12313_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram10_left.bind (run row12313Orientation.signs 6 0xb29563b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_13_gram11_run0 : Option (Grid 12) := box12313_13_gram11_run0Rows.map Grid.ofRows
private theorem box12313_13_gram11_run0_eq : (box12313_13_gram10_left.bind (run row12313Orientation.signs 6 0xb29563b7a7b692b682b6b386)) = box12313_13_gram11_run0 := by decide +kernel

private theorem box12313_13_gram11_run : box12313_13_gram10_left.bind (run row12313Orientation.signs 6 0xb29563b7a7b692b682b6b386) = box12313_13_gram11_run0 :=
  box12313_13_gram11_run0_eq

private def box12313_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram11_run0 0 0 9 11 (-92276533657368) false).map Grid.toRows)
private def box12313_13_gram11_left : Option (Grid 12) := box12313_13_gram11_leftRows.map Grid.ofRows
private theorem box12313_13_gram11_left_eq : splitChild? row12313Orientation.signs box12313_13_gram11_run0 0 0 9 11 (-92276533657368) false = box12313_13_gram11_left := by decide +kernel

private def box12313_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram11_run0 0 0 9 11 (-92276533657368) true).map Grid.toRows)
private def box12313_13_gram11_right : Option (Grid 12) := box12313_13_gram11_rightRows.map Grid.ofRows
private theorem box12313_13_gram11_right_eq : splitChild? row12313Orientation.signs box12313_13_gram11_run0 0 0 9 11 (-92276533657368) true = box12313_13_gram11_right := by decide +kernel

private def box12313_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295))).map Grid.toRows)
private def box12313_13_gram12_run0 : Option (Grid 12) := box12313_13_gram12_run0Rows.map Grid.ofRows
private theorem box12313_13_gram12_run0_eq : (box12313_13_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295)) = box12313_13_gram12_run0 := by decide +kernel

private theorem box12313_13_gram12_run : box12313_13_gram11_left.bind (run row12313Orientation.signs 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295) = box12313_13_gram12_run0 :=
  box12313_13_gram12_run0_eq

def box12313_13_gram12 : Tree 12 := .close 26 0xb194b1749174b1a2a14274212130321032b8a2b672b6b4a674a64296b2958295213085b974b964b972a932b8b197a9b692b6b295
private theorem box12313_13_gram12_checked : box12313_13_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram12_run (by decide +kernel)

private def box12313_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9))).map Grid.toRows)
private def box12313_13_gram13_run0 : Option (Grid 12) := box12313_13_gram13_run0Rows.map Grid.ofRows
private theorem box12313_13_gram13_run0_eq : (box12313_13_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9)) = box12313_13_gram13_run0 := by decide +kernel

private theorem box12313_13_gram13_run : box12313_13_gram11_right.bind (run row12313Orientation.signs 7 0x213053b832b84296829585b964b9) = box12313_13_gram13_run0 :=
  box12313_13_gram13_run0_eq

private def box12313_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram13_run0 0 0 6 11 (-104269197212973) false).map Grid.toRows)
private def box12313_13_gram13_left : Option (Grid 12) := box12313_13_gram13_leftRows.map Grid.ofRows
private theorem box12313_13_gram13_left_eq : splitChild? row12313Orientation.signs box12313_13_gram13_run0 0 0 6 11 (-104269197212973) false = box12313_13_gram13_left := by decide +kernel

private def box12313_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram13_run0 0 0 6 11 (-104269197212973) true).map Grid.toRows)
private def box12313_13_gram13_right : Option (Grid 12) := box12313_13_gram13_rightRows.map Grid.ofRows
private theorem box12313_13_gram13_right_eq : splitChild? row12313Orientation.signs box12313_13_gram13_run0 0 0 6 11 (-104269197212973) true = box12313_13_gram13_right := by decide +kernel

private def box12313_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b872b687a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b6b3863210))).map Grid.toRows)
private def box12313_13_gram14_run0 : Option (Grid 12) := box12313_13_gram14_run0Rows.map Grid.ofRows
private theorem box12313_13_gram14_run0_eq : (box12313_13_gram13_left.bind (run row12313Orientation.signs 32 0x817387a281a2a142714242717451724121305120321032b872b687a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b6b3863210)) = box12313_13_gram14_run0 := by decide +kernel

private def box12313_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2))).map Grid.toRows)
private def box12313_13_gram14_run32 : Option (Grid 12) := box12313_13_gram14_run32Rows.map Grid.ofRows
private theorem box12313_13_gram14_run32_eq : (box12313_13_gram14_run0.bind (run row12313Orientation.signs 3 0x817387a281a2)) = box12313_13_gram14_run32 := by decide +kernel

private theorem box12313_13_gram14_run : box12313_13_gram13_left.bind (run row12313Orientation.signs 35 0x817387a281a2a142714242717451724121305120321032b872b687a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b6b3863210) = box12313_13_gram14_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0x817387a281a2a142714242717451724121305120321032b872b687a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b6b3863210 box12313_13_gram14_run0_eq (box12313_13_gram14_run32_eq)

def box12313_13_gram14 : Tree 12 := .close 35 0x817387a281a2a142714242717451724121305120321032b872b687a674a642965086a276b295608251426032213064ba65b964b972a932b863b7a9b6a7b692b682b6b3863210
private theorem box12313_13_gram14_checked : box12313_13_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram14_run (by decide +kernel)

private def box12313_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram13_right.bind (run row12313Orientation.signs 10 0x4031321021303210437587a674a6a7b692b672b6))).map Grid.toRows)
private def box12313_13_gram15_run0 : Option (Grid 12) := box12313_13_gram15_run0Rows.map Grid.ofRows
private theorem box12313_13_gram15_run0_eq : (box12313_13_gram13_right.bind (run row12313Orientation.signs 10 0x4031321021303210437587a674a6a7b692b672b6)) = box12313_13_gram15_run0 := by decide +kernel

private theorem box12313_13_gram15_run : box12313_13_gram13_right.bind (run row12313Orientation.signs 10 0x4031321021303210437587a674a6a7b692b672b6) = box12313_13_gram15_run0 :=
  box12313_13_gram15_run0_eq

private def box12313_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram15_run0 0 0 9 11 (-81510826731528) false).map Grid.toRows)
private def box12313_13_gram15_left : Option (Grid 12) := box12313_13_gram15_leftRows.map Grid.ofRows
private theorem box12313_13_gram15_left_eq : splitChild? row12313Orientation.signs box12313_13_gram15_run0 0 0 9 11 (-81510826731528) false = box12313_13_gram15_left := by decide +kernel

private def box12313_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram15_run0 0 0 9 11 (-81510826731528) true).map Grid.toRows)
private def box12313_13_gram15_right : Option (Grid 12) := box12313_13_gram15_rightRows.map Grid.ofRows
private theorem box12313_13_gram15_right_eq : splitChild? row12313Orientation.signs box12313_13_gram15_run0 0 0 9 11 (-81510826731528) true = box12313_13_gram15_right := by decide +kernel

private def box12313_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram15_left.bind (run row12313Orientation.signs 32 0x10a3a382a082a142a042427132414031a32121304310321032b8a3b7b397a2b672b674a64296b295829572954375a14240312130431085b975b974b964b993b832b897b6a2b692b6b29540314310))).map Grid.toRows)
private def box12313_13_gram16_run0 : Option (Grid 12) := box12313_13_gram16_run0Rows.map Grid.ofRows
private theorem box12313_13_gram16_run0_eq : (box12313_13_gram15_left.bind (run row12313Orientation.signs 32 0x10a3a382a082a142a042427132414031a32121304310321032b8a3b7b397a2b672b674a64296b295829572954375a14240312130431085b975b974b964b993b832b897b6a2b692b6b29540314310)) = box12313_13_gram16_run0 := by decide +kernel

private def box12313_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram16_run0.bind (run row12313Orientation.signs 7 0x10a3a382a082a142a04242713241))).map Grid.toRows)
private def box12313_13_gram16_run32 : Option (Grid 12) := box12313_13_gram16_run32Rows.map Grid.ofRows
private theorem box12313_13_gram16_run32_eq : (box12313_13_gram16_run0.bind (run row12313Orientation.signs 7 0x10a3a382a082a142a04242713241)) = box12313_13_gram16_run32 := by decide +kernel

private theorem box12313_13_gram16_run : box12313_13_gram15_left.bind (run row12313Orientation.signs 39 0x10a3a382a082a142a042427132414031a32121304310321032b8a3b7b397a2b672b674a64296b295829572954375a14240312130431085b975b974b964b993b832b897b6a2b692b6b29540314310) = box12313_13_gram16_run32 :=
  run_from_eq row12313Orientation.signs 32 7 0x10a3a382a082a142a042427132414031a32121304310321032b8a3b7b397a2b672b674a64296b295829572954375a14240312130431085b975b974b964b993b832b897b6a2b692b6b29540314310 box12313_13_gram16_run0_eq (box12313_13_gram16_run32_eq)

def box12313_13_gram16 : Tree 12 := .close 39 0x10a3a382a082a142a042427132414031a32121304310321032b8a3b7b397a2b672b674a64296b295829572954375a14240312130431085b975b974b964b993b832b897b6a2b692b6b29540314310
private theorem box12313_13_gram16_checked : box12313_13_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram16_run (by decide +kernel)

private def box12313_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram15_right.bind (run row12313Orientation.signs 23 0x519797a651949174718381a2a1425142213032b8a9b6a8b6b386a2768295729587b986b985b975b974b9a9b797b6))).map Grid.toRows)
private def box12313_13_gram17_run0 : Option (Grid 12) := box12313_13_gram17_run0Rows.map Grid.ofRows
private theorem box12313_13_gram17_run0_eq : (box12313_13_gram15_right.bind (run row12313Orientation.signs 23 0x519797a651949174718381a2a1425142213032b8a9b6a8b6b386a2768295729587b986b985b975b974b9a9b797b6)) = box12313_13_gram17_run0 := by decide +kernel

private theorem box12313_13_gram17_run : box12313_13_gram15_right.bind (run row12313Orientation.signs 23 0x519797a651949174718381a2a1425142213032b8a9b6a8b6b386a2768295729587b986b985b975b974b9a9b797b6) = box12313_13_gram17_run0 :=
  box12313_13_gram17_run0_eq

def box12313_13_gram17 : Tree 12 := .close 23 0x519797a651949174718381a2a1425142213032b8a9b6a8b6b386a2768295729587b986b985b975b974b9a9b797b6
private theorem box12313_13_gram17_checked : box12313_13_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram17_run (by decide +kernel)

def box12313_13_gram15 : Tree 12 := .split 10 0x4031321021303210437587a674a6a7b692b672b6 9 11 (-81510826731528) box12313_13_gram16 box12313_13_gram17
private theorem box12313_13_gram15_checked : box12313_13_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram15_run box12313_13_gram15_left_eq box12313_13_gram15_right_eq box12313_13_gram16_checked box12313_13_gram17_checked

def box12313_13_gram13 : Tree 12 := .split 7 0x213053b832b84296829585b964b9 6 11 (-104269197212973) box12313_13_gram14 box12313_13_gram15
private theorem box12313_13_gram13_checked : box12313_13_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram13_run box12313_13_gram13_left_eq box12313_13_gram13_right_eq box12313_13_gram14_checked box12313_13_gram15_checked

def box12313_13_gram11 : Tree 12 := .split 6 0xb29563b7a7b692b682b6b386 9 11 (-92276533657368) box12313_13_gram12 box12313_13_gram13
private theorem box12313_13_gram11_checked : box12313_13_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram11_run box12313_13_gram11_left_eq box12313_13_gram11_right_eq box12313_13_gram12_checked box12313_13_gram13_checked

private def box12313_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_13_gram18_run0 : Option (Grid 12) := box12313_13_gram18_run0Rows.map Grid.ofRows
private theorem box12313_13_gram18_run0_eq : (box12313_13_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_13_gram18_run0 := by decide +kernel

private theorem box12313_13_gram18_run : box12313_13_gram10_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_13_gram18_run0 :=
  box12313_13_gram18_run0_eq

private def box12313_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram18_run0 0 0 9 11 (-92276533657368) false).map Grid.toRows)
private def box12313_13_gram18_left : Option (Grid 12) := box12313_13_gram18_leftRows.map Grid.ofRows
private theorem box12313_13_gram18_left_eq : splitChild? row12313Orientation.signs box12313_13_gram18_run0 0 0 9 11 (-92276533657368) false = box12313_13_gram18_left := by decide +kernel

private def box12313_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram18_run0 0 0 9 11 (-92276533657368) true).map Grid.toRows)
private def box12313_13_gram18_right : Option (Grid 12) := box12313_13_gram18_rightRows.map Grid.ofRows
private theorem box12313_13_gram18_right_eq : splitChild? row12313Orientation.signs box12313_13_gram18_run0 0 0 9 11 (-92276533657368) true = box12313_13_gram18_right := by decide +kernel

private def box12313_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_13_gram19_run0 : Option (Grid 12) := box12313_13_gram19_run0Rows.map Grid.ofRows
private theorem box12313_13_gram19_run0_eq : (box12313_13_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6)) = box12313_13_gram19_run0 := by decide +kernel

private theorem box12313_13_gram19_run : box12313_13_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6) = box12313_13_gram19_run0 :=
  box12313_13_gram19_run0_eq

private def box12313_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram19_run0 0 0 6 11 (-82387224324217) false).map Grid.toRows)
private def box12313_13_gram19_left : Option (Grid 12) := box12313_13_gram19_leftRows.map Grid.ofRows
private theorem box12313_13_gram19_left_eq : splitChild? row12313Orientation.signs box12313_13_gram19_run0 0 0 6 11 (-82387224324217) false = box12313_13_gram19_left := by decide +kernel

private def box12313_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram19_run0 0 0 6 11 (-82387224324217) true).map Grid.toRows)
private def box12313_13_gram19_right : Option (Grid 12) := box12313_13_gram19_rightRows.map Grid.ofRows
private theorem box12313_13_gram19_right_eq : splitChild? row12313Orientation.signs box12313_13_gram19_run0 0 0 6 11 (-82387224324217) true = box12313_13_gram19_right := by decide +kernel

private def box12313_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram19_left.bind (run row12313Orientation.signs 32 0x54212130321032a85174a8b25142a32121305120321032a85086a27660826072a142213032a8a2b672b674a64296b29565b964b972a9a3b7a9b6a7b692b682b6))).map Grid.toRows)
private def box12313_13_gram20_run0 : Option (Grid 12) := box12313_13_gram20_run0Rows.map Grid.ofRows
private theorem box12313_13_gram20_run0_eq : (box12313_13_gram19_left.bind (run row12313Orientation.signs 32 0x54212130321032a85174a8b25142a32121305120321032a85086a27660826072a142213032a8a2b672b674a64296b29565b964b972a9a3b7a9b6a7b692b682b6)) = box12313_13_gram20_run0 := by decide +kernel

private theorem box12313_13_gram20_run : box12313_13_gram19_left.bind (run row12313Orientation.signs 32 0x54212130321032a85174a8b25142a32121305120321032a85086a27660826072a142213032a8a2b672b674a64296b29565b964b972a9a3b7a9b6a7b692b682b6) = box12313_13_gram20_run0 :=
  box12313_13_gram20_run0_eq

def box12313_13_gram20 : Tree 12 := .close 32 0x54212130321032a85174a8b25142a32121305120321032a85086a27660826072a142213032a8a2b672b674a64296b29565b964b972a9a3b7a9b6a7b692b682b6
private theorem box12313_13_gram20_checked : box12313_13_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram20_run (by decide +kernel)

private def box12313_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram19_right.bind (run row12313Orientation.signs 28 0x217661a4a142a132a3212130321032a8a276a3212130321032a8a2b672b642b64296b295a142213072ba32a8a3b7a7b6a2b692b642b63210))).map Grid.toRows)
private def box12313_13_gram21_run0 : Option (Grid 12) := box12313_13_gram21_run0Rows.map Grid.ofRows
private theorem box12313_13_gram21_run0_eq : (box12313_13_gram19_right.bind (run row12313Orientation.signs 28 0x217661a4a142a132a3212130321032a8a276a3212130321032a8a2b672b642b64296b295a142213072ba32a8a3b7a7b6a2b692b642b63210)) = box12313_13_gram21_run0 := by decide +kernel

private theorem box12313_13_gram21_run : box12313_13_gram19_right.bind (run row12313Orientation.signs 28 0x217661a4a142a132a3212130321032a8a276a3212130321032a8a2b672b642b64296b295a142213072ba32a8a3b7a7b6a2b692b642b63210) = box12313_13_gram21_run0 :=
  box12313_13_gram21_run0_eq

def box12313_13_gram21 : Tree 12 := .close 28 0x217661a4a142a132a3212130321032a8a276a3212130321032a8a2b672b642b64296b295a142213072ba32a8a3b7a7b6a2b692b642b63210
private theorem box12313_13_gram21_checked : box12313_13_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram21_run (by decide +kernel)

def box12313_13_gram19 : Tree 12 := .split 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6 6 11 (-82387224324217) box12313_13_gram20 box12313_13_gram21
private theorem box12313_13_gram19_checked : box12313_13_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram19_run box12313_13_gram19_left_eq box12313_13_gram19_right_eq box12313_13_gram20_checked box12313_13_gram21_checked

private def box12313_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9))).map Grid.toRows)
private def box12313_13_gram22_run0 : Option (Grid 12) := box12313_13_gram22_run0Rows.map Grid.ofRows
private theorem box12313_13_gram22_run0_eq : (box12313_13_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9)) = box12313_13_gram22_run0 := by decide +kernel

private theorem box12313_13_gram22_run : box12313_13_gram18_right.bind (run row12313Orientation.signs 4 0x87a6829586b985b9) = box12313_13_gram22_run0 :=
  box12313_13_gram22_run0_eq

private def box12313_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram22_run0 0 0 6 11 (-82387224324217) false).map Grid.toRows)
private def box12313_13_gram22_left : Option (Grid 12) := box12313_13_gram22_leftRows.map Grid.ofRows
private theorem box12313_13_gram22_left_eq : splitChild? row12313Orientation.signs box12313_13_gram22_run0 0 0 6 11 (-82387224324217) false = box12313_13_gram22_left := by decide +kernel

private def box12313_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram22_run0 0 0 6 11 (-82387224324217) true).map Grid.toRows)
private def box12313_13_gram22_right : Option (Grid 12) := box12313_13_gram22_rightRows.map Grid.ofRows
private theorem box12313_13_gram22_right_eq : splitChild? row12313Orientation.signs box12313_13_gram22_run0 0 0 6 11 (-82387224324217) true = box12313_13_gram22_right := by decide +kernel

private def box12313_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram22_left.bind (run row12313Orientation.signs 7 0xa8b686b9a9b7a3b7a7b697b692b6))).map Grid.toRows)
private def box12313_13_gram23_run0 : Option (Grid 12) := box12313_13_gram23_run0Rows.map Grid.ofRows
private theorem box12313_13_gram23_run0_eq : (box12313_13_gram22_left.bind (run row12313Orientation.signs 7 0xa8b686b9a9b7a3b7a7b697b692b6)) = box12313_13_gram23_run0 := by decide +kernel

private theorem box12313_13_gram23_run : box12313_13_gram22_left.bind (run row12313Orientation.signs 7 0xa8b686b9a9b7a3b7a7b697b692b6) = box12313_13_gram23_run0 :=
  box12313_13_gram23_run0_eq

private def box12313_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram23_run0 0 0 9 11 (-81510826731528) false).map Grid.toRows)
private def box12313_13_gram23_left : Option (Grid 12) := box12313_13_gram23_leftRows.map Grid.ofRows
private theorem box12313_13_gram23_left_eq : splitChild? row12313Orientation.signs box12313_13_gram23_run0 0 0 9 11 (-81510826731528) false = box12313_13_gram23_left := by decide +kernel

private def box12313_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_13_gram23_run0 0 0 9 11 (-81510826731528) true).map Grid.toRows)
private def box12313_13_gram23_right : Option (Grid 12) := box12313_13_gram23_rightRows.map Grid.ofRows
private theorem box12313_13_gram23_right_eq : splitChild? row12313Orientation.signs box12313_13_gram23_run0 0 0 9 11 (-81510826731528) true = box12313_13_gram23_right := by decide +kernel

private def box12313_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram23_left.bind (run row12313Orientation.signs 32 0x719551949174718381a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8a197a9b697b6a2b692b6b295))).map Grid.toRows)
private def box12313_13_gram24_run0 : Option (Grid 12) := box12313_13_gram24_run0Rows.map Grid.ofRows
private theorem box12313_13_gram24_run0_eq : (box12313_13_gram23_left.bind (run row12313Orientation.signs 32 0x719551949174718381a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8a197a9b697b6a2b692b6b295)) = box12313_13_gram24_run0 := by decide +kernel

private def box12313_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram24_run0.bind (run row12313Orientation.signs 2 0x71955194))).map Grid.toRows)
private def box12313_13_gram24_run32 : Option (Grid 12) := box12313_13_gram24_run32Rows.map Grid.ofRows
private theorem box12313_13_gram24_run32_eq : (box12313_13_gram24_run0.bind (run row12313Orientation.signs 2 0x71955194)) = box12313_13_gram24_run32 := by decide +kernel

private theorem box12313_13_gram24_run : box12313_13_gram23_left.bind (run row12313Orientation.signs 34 0x719551949174718381a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8a197a9b697b6a2b692b6b295) = box12313_13_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 2 0x719551949174718381a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8a197a9b697b6a2b692b6b295 box12313_13_gram24_run0_eq (box12313_13_gram24_run32_eq)

def box12313_13_gram24 : Tree 12 := .close 34 0x719551949174718381a2a14251422130321032a8a3b75497a8b6a2b674a64296b386b295829591a4213087b986b985b975b974b964b932a8a197a9b697b6a2b692b6b295
private theorem box12313_13_gram24_checked : box12313_13_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box12313_13_gram24_run (by decide +kernel)

private def box12313_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6))).map Grid.toRows)
private def box12313_13_gram25_run0 : Option (Grid 12) := box12313_13_gram25_run0Rows.map Grid.ofRows
private theorem box12313_13_gram25_run0_eq : (box12313_13_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6)) = box12313_13_gram25_run0 := by decide +kernel

private theorem box12313_13_gram25_run : box12313_13_gram23_right.bind (run row12313Orientation.signs 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6) = box12313_13_gram25_run0 :=
  box12313_13_gram25_run0_eq

def box12313_13_gram25 : Tree 12 := .close 24 0x917551949174718381a2a1425142213087b975b932a8a3b7a8b697a674a6a2964296b386829586b985b964b964a9a9b6
private theorem box12313_13_gram25_checked : box12313_13_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram25_run (by decide +kernel)

def box12313_13_gram23 : Tree 12 := .split 7 0xa8b686b9a9b7a3b7a7b697b692b6 9 11 (-81510826731528) box12313_13_gram24 box12313_13_gram25
private theorem box12313_13_gram23_checked : box12313_13_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram23_run box12313_13_gram23_left_eq box12313_13_gram23_right_eq box12313_13_gram24_checked box12313_13_gram25_checked

private def box12313_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram22_right.bind (run row12313Orientation.signs 32 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a4519491745142a19791a4a19742a591a4a1322130321097a674a6a59642962130321065b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a7b697b6))).map Grid.toRows)
private def box12313_13_gram26_run0 : Option (Grid 12) := box12313_13_gram26_run0Rows.map Grid.ofRows
private theorem box12313_13_gram26_run0_eq : (box12313_13_gram22_right.bind (run row12313Orientation.signs 32 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a4519491745142a19791a4a19742a591a4a1322130321097a674a6a59642962130321065b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a7b697b6)) = box12313_13_gram26_run0 := by decide +kernel

private def box12313_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram26_run0.bind (run row12313Orientation.signs 17 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a45194))).map Grid.toRows)
private def box12313_13_gram26_run32 : Option (Grid 12) := box12313_13_gram26_run32Rows.map Grid.ofRows
private theorem box12313_13_gram26_run32_eq : (box12313_13_gram26_run0.bind (run row12313Orientation.signs 17 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a45194)) = box12313_13_gram26_run32 := by decide +kernel

private theorem box12313_13_gram26_run : box12313_13_gram22_right.bind (run row12313Orientation.signs 49 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a4519491745142a19791a4a19742a591a4a1322130321097a674a6a59642962130321065b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a7b697b6) = box12313_13_gram26_run32 :=
  run_from_eq row12313Orientation.signs 32 17 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a4519491745142a19791a4a19742a591a4a1322130321097a674a6a59642962130321065b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a7b697b6 box12313_13_gram26_run0_eq (box12313_13_gram26_run32_eq)

def box12313_13_gram26 : Tree 12 := .close 49 0x312032a8a2962196917592a491a461a46152a142425121303210a197519791a4519491745142a19791a4a19742a591a4a1322130321097a674a6a59642962130321065b964a965b832a8a3b7b387a9b6a8b687b6213086b932a8a9b7a3b7a7b697b6
private theorem box12313_13_gram26_checked : box12313_13_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram26_run (by decide +kernel)

def box12313_13_gram22 : Tree 12 := .split 4 0x87a6829586b985b9 6 11 (-82387224324217) box12313_13_gram23 box12313_13_gram26
private theorem box12313_13_gram22_checked : box12313_13_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram22_run box12313_13_gram22_left_eq box12313_13_gram22_right_eq box12313_13_gram23_checked box12313_13_gram26_checked

def box12313_13_gram18 : Tree 12 := .split 1 0xa7b6 9 11 (-92276533657368) box12313_13_gram19 box12313_13_gram22
private theorem box12313_13_gram18_checked : box12313_13_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram18_run box12313_13_gram18_left_eq box12313_13_gram18_right_eq box12313_13_gram19_checked box12313_13_gram22_checked

def box12313_13_gram10 : Tree 12 := .split 3 0x829585b992b6 6 11 (-93328210768595) box12313_13_gram11 box12313_13_gram18
private theorem box12313_13_gram10_checked : box12313_13_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram10_run box12313_13_gram10_left_eq box12313_13_gram10_right_eq box12313_13_gram11_checked box12313_13_gram18_checked

private def box12313_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9))).map Grid.toRows)
private def box12313_13_gram27_run0 : Option (Grid 12) := box12313_13_gram27_run0Rows.map Grid.ofRows
private theorem box12313_13_gram27_run0_eq : (box12313_13_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9)) = box12313_13_gram27_run0 := by decide +kernel

private theorem box12313_13_gram27_run : box12313_13_gram9_right.bind (run row12313Orientation.signs 2 0xb89585b9) = box12313_13_gram27_run0 :=
  box12313_13_gram27_run0_eq

def box12313_13_gram27 : Tree 12 := .close 2 0xb89585b9
private theorem box12313_13_gram27_checked : box12313_13_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram27_run (by decide +kernel)

def box12313_13_gram9 : Tree 12 := .split 1 0xb386 9 11 (-70745119805688) box12313_13_gram10 box12313_13_gram27
private theorem box12313_13_gram9_checked : box12313_13_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_13_gram9_run box12313_13_gram9_left_eq box12313_13_gram9_right_eq box12313_13_gram10_checked box12313_13_gram27_checked

private def box12313_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_13_gram8_right.bind (run row12313Orientation.signs 4 0xb6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_13_gram28_run0 : Option (Grid 12) := box12313_13_gram28_run0Rows.map Grid.ofRows
private theorem box12313_13_gram28_run0_eq : (box12313_13_gram8_right.bind (run row12313Orientation.signs 4 0xb6a7a7b6b6a7a7b6)) = box12313_13_gram28_run0 := by decide +kernel

private theorem box12313_13_gram28_run : box12313_13_gram8_right.bind (run row12313Orientation.signs 4 0xb6a7a7b6b6a7a7b6) = box12313_13_gram28_run0 :=
  box12313_13_gram28_run0_eq

def box12313_13_gram28 : Tree 12 := .close 4 0xb6a7a7b6b6a7a7b6
private theorem box12313_13_gram28_checked : box12313_13_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_13_gram28_run (by decide +kernel)

def box12313_13_gram8 : Tree 12 := .split 0 0x0 6 11 (-71446237879839) box12313_13_gram9 box12313_13_gram28
private theorem box12313_13_gram8_checked : box12313_13_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram8_run box12313_13_gram8_left_eq box12313_13_gram8_right_eq box12313_13_gram9_checked box12313_13_gram28_checked

def box12313_13_gram4 : Tree 12 := .split 0 0x0 9 11 (-113807947509048) box12313_13_gram5 box12313_13_gram8
private theorem box12313_13_gram4_checked : box12313_13_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_13_gram4_run box12313_13_gram4_left_eq box12313_13_gram4_right_eq box12313_13_gram5_checked box12313_13_gram8_checked

def box12313_13_gram0 : Tree 12 := .split 4 0x3210a38621303210 6 11 (-115210183657350) box12313_13_gram1 box12313_13_gram4
private theorem box12313_13_gram0_checked : box12313_13_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_13_start = true :=
  Tree.checkToFrom_split_eq box12313_13_gram0_run box12313_13_gram0_left_eq box12313_13_gram0_right_eq box12313_13_gram1_checked box12313_13_gram4_checked

def box12313_13 : CoherenceTree 12 := .box box12313_13_gram0

theorem box12313_13_checked : box12313_13.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12313_13_gram0)
    box12313_13_start_eq box12313_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
