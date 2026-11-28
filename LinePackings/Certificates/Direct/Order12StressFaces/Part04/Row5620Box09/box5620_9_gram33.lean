module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

/-! # Gram checks for row 5620 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram3_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_9_gram33_run0 : Option (Grid 12) := box5620_9_gram33_run0Rows.map Grid.ofRows
private theorem box5620_9_gram33_run0_eq : (box5620_9_gram3_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_9_gram33_run0 := by decide +kernel

private theorem box5620_9_gram33_run : box5620_9_gram3_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_9_gram33_run0 :=
  box5620_9_gram33_run0_eq

private def box5620_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram33_run0 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5620_9_gram33_left : Option (Grid 12) := box5620_9_gram33_leftRows.map Grid.ofRows
private theorem box5620_9_gram33_left_eq : splitChild? row5620Orientation.signs box5620_9_gram33_run0 0 0 1 9 (65390315839521) false = box5620_9_gram33_left := by decide +kernel

private def box5620_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram33_run0 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5620_9_gram33_right : Option (Grid 12) := box5620_9_gram33_rightRows.map Grid.ofRows
private theorem box5620_9_gram33_right_eq : splitChild? row5620Orientation.signs box5620_9_gram33_run0 0 0 1 9 (65390315839521) true = box5620_9_gram33_right := by decide +kernel

private theorem box5620_9_gram34_run : box5620_9_gram33_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram33_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram33_left

private def box5620_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram33_left 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5620_9_gram34_left : Option (Grid 12) := box5620_9_gram34_leftRows.map Grid.ofRows
private theorem box5620_9_gram34_left_eq : splitChild? row5620Orientation.signs box5620_9_gram33_left 0 0 3 9 (-168056585588213) false = box5620_9_gram34_left := by decide +kernel

private def box5620_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram33_left 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5620_9_gram34_right : Option (Grid 12) := box5620_9_gram34_rightRows.map Grid.ofRows
private theorem box5620_9_gram34_right_eq : splitChild? row5620Orientation.signs box5620_9_gram33_left 0 0 3 9 (-168056585588213) true = box5620_9_gram34_right := by decide +kernel

private def box5620_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram34_left.bind (run row5620Orientation.signs 8 0x40314391926191737163a063a697a3977693))).map Grid.toRows)
private def box5620_9_gram35_run0 : Option (Grid 12) := box5620_9_gram35_run0Rows.map Grid.ofRows
private theorem box5620_9_gram35_run0_eq : (box5620_9_gram34_left.bind (run row5620Orientation.signs 8 0x40314391926191737163a063a697a3977693)) = box5620_9_gram35_run0 := by decide +kernel

private def box5620_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram35_run0.bind (run row5620Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5620_9_gram35_run8 : Option (Grid 12) := box5620_9_gram35_run8Rows.map Grid.ofRows
private theorem box5620_9_gram35_run8_eq : (box5620_9_gram35_run0.bind (run row5620Orientation.signs 1 0x4031)) = box5620_9_gram35_run8 := by decide +kernel

private theorem box5620_9_gram35_run : box5620_9_gram34_left.bind (run row5620Orientation.signs 9 0x40314391926191737163a063a697a3977693) = box5620_9_gram35_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x40314391926191737163a063a697a3977693 box5620_9_gram35_run0_eq (box5620_9_gram35_run8_eq)

private def box5620_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram35_run8 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5620_9_gram35_left : Option (Grid 12) := box5620_9_gram35_leftRows.map Grid.ofRows
private theorem box5620_9_gram35_left_eq : splitChild? row5620Orientation.signs box5620_9_gram35_run8 0 0 7 9 (-138420428953119) false = box5620_9_gram35_left := by decide +kernel

private def box5620_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram35_run8 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5620_9_gram35_right : Option (Grid 12) := box5620_9_gram35_rightRows.map Grid.ofRows
private theorem box5620_9_gram35_right_eq : splitChild? row5620Orientation.signs box5620_9_gram35_run8 0 0 7 9 (-138420428953119) true = box5620_9_gram35_right := by decide +kernel

private theorem box5620_9_gram36_run : box5620_9_gram35_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram35_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram35_left

private def box5620_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram35_left 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5620_9_gram36_left : Option (Grid 12) := box5620_9_gram36_leftRows.map Grid.ofRows
private theorem box5620_9_gram36_left_eq : splitChild? row5620Orientation.signs box5620_9_gram35_left 0 0 3 9 (-187769413898027) false = box5620_9_gram36_left := by decide +kernel

private def box5620_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram35_left 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5620_9_gram36_right : Option (Grid 12) := box5620_9_gram36_rightRows.map Grid.ofRows
private theorem box5620_9_gram36_right_eq : splitChild? row5620Orientation.signs box5620_9_gram35_left 0 0 3 9 (-187769413898027) true = box5620_9_gram36_right := by decide +kernel

private def box5620_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram36_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram37_run0 : Option (Grid 12) := box5620_9_gram37_run0Rows.map Grid.ofRows
private theorem box5620_9_gram37_run0_eq : (box5620_9_gram36_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram37_run0 := by decide +kernel

private theorem box5620_9_gram37_run : box5620_9_gram36_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram37_run0 :=
  box5620_9_gram37_run0_eq

def box5620_9_gram37 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram37_checked : box5620_9_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram37_run (by decide +kernel)

private def box5620_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram36_right.bind (run row5620Orientation.signs 8 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163506292612190a3977693609390639043))).map Grid.toRows)
private def box5620_9_gram38_run0 : Option (Grid 12) := box5620_9_gram38_run0Rows.map Grid.ofRows
private theorem box5620_9_gram38_run0_eq : (box5620_9_gram36_right.bind (run row5620Orientation.signs 8 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163506292612190a3977693609390639043)) = box5620_9_gram38_run0 := by decide +kernel

private def box5620_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram38_run0.bind (run row5620Orientation.signs 8 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163))).map Grid.toRows)
private def box5620_9_gram38_run8 : Option (Grid 12) := box5620_9_gram38_run8Rows.map Grid.ofRows
private theorem box5620_9_gram38_run8_eq : (box5620_9_gram38_run0.bind (run row5620Orientation.signs 8 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163)) = box5620_9_gram38_run8 := by decide +kernel

private def box5620_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram38_run8.bind (run row5620Orientation.signs 7 0x72a992a5a29595a2a29192619521))).map Grid.toRows)
private def box5620_9_gram38_run16 : Option (Grid 12) := box5620_9_gram38_run16Rows.map Grid.ofRows
private theorem box5620_9_gram38_run16_eq : (box5620_9_gram38_run8.bind (run row5620Orientation.signs 7 0x72a992a5a29595a2a29192619521)) = box5620_9_gram38_run16 := by decide +kernel

private theorem box5620_9_gram38_run : box5620_9_gram36_right.bind (run row5620Orientation.signs 23 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163506292612190a3977693609390639043) = box5620_9_gram38_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163506292612190a3977693609390639043 box5620_9_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163 box5620_9_gram38_run8_eq (box5620_9_gram38_run16_eq))

def box5620_9_gram38 : Tree 12 := .close 23 0x72a992a5a29595a2a2919261952172902190512051a9a176a19391737163506292612190a3977693609390639043
private theorem box5620_9_gram38_checked : box5620_9_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram38_run (by decide +kernel)

def box5620_9_gram36 : Tree 12 := .split 0 0x0 3 9 (-187769413898027) box5620_9_gram37 box5620_9_gram38
private theorem box5620_9_gram36_checked : box5620_9_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram36_run box5620_9_gram36_left_eq box5620_9_gram36_right_eq box5620_9_gram37_checked box5620_9_gram38_checked

private def box5620_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram35_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163716343919261a697a39776939173))).map Grid.toRows)
private def box5620_9_gram39_run0 : Option (Grid 12) := box5620_9_gram39_run0Rows.map Grid.ofRows
private theorem box5620_9_gram39_run0_eq : (box5620_9_gram35_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163716343919261a697a39776939173)) = box5620_9_gram39_run0 := by decide +kernel

private def box5620_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram39_run0.bind (run row5620Orientation.signs 4 0xa29595a2a291a173))).map Grid.toRows)
private def box5620_9_gram39_run8 : Option (Grid 12) := box5620_9_gram39_run8Rows.map Grid.ofRows
private theorem box5620_9_gram39_run8_eq : (box5620_9_gram39_run0.bind (run row5620Orientation.signs 4 0xa29595a2a291a173)) = box5620_9_gram39_run8 := by decide +kernel

private theorem box5620_9_gram39_run : box5620_9_gram35_right.bind (run row5620Orientation.signs 12 0xa29595a2a291a173a163716343919261a697a39776939173) = box5620_9_gram39_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa29595a2a291a173a163716343919261a697a39776939173 box5620_9_gram39_run0_eq (box5620_9_gram39_run8_eq)

private def box5620_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram39_run8 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5620_9_gram39_left : Option (Grid 12) := box5620_9_gram39_leftRows.map Grid.ofRows
private theorem box5620_9_gram39_left_eq : splitChild? row5620Orientation.signs box5620_9_gram39_run8 0 0 3 9 (-187769413898027) false = box5620_9_gram39_left := by decide +kernel

private def box5620_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram39_run8 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5620_9_gram39_right : Option (Grid 12) := box5620_9_gram39_rightRows.map Grid.ofRows
private theorem box5620_9_gram39_right_eq : splitChild? row5620Orientation.signs box5620_9_gram39_run8 0 0 3 9 (-187769413898027) true = box5620_9_gram39_right := by decide +kernel

private def box5620_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram39_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram40_run0 : Option (Grid 12) := box5620_9_gram40_run0Rows.map Grid.ofRows
private theorem box5620_9_gram40_run0_eq : (box5620_9_gram39_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram40_run0 := by decide +kernel

private theorem box5620_9_gram40_run : box5620_9_gram39_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram40_run0 :=
  box5620_9_gram40_run0_eq

def box5620_9_gram40 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram40_checked : box5620_9_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram40_run (by decide +kernel)

private def box5620_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram39_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a17676934093917390639043))).map Grid.toRows)
private def box5620_9_gram41_run0 : Option (Grid 12) := box5620_9_gram41_run0Rows.map Grid.ofRows
private theorem box5620_9_gram41_run0_eq : (box5620_9_gram39_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a17676934093917390639043)) = box5620_9_gram41_run0 := by decide +kernel

private def box5620_9_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190))).map Grid.toRows)
private def box5620_9_gram41_run8 : Option (Grid 12) := box5620_9_gram41_run8Rows.map Grid.ofRows
private theorem box5620_9_gram41_run8_eq : (box5620_9_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190)) = box5620_9_gram41_run8 := by decide +kernel

private def box5620_9_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163))).map Grid.toRows)
private def box5620_9_gram41_run16 : Option (Grid 12) := box5620_9_gram41_run16Rows.map Grid.ofRows
private theorem box5620_9_gram41_run16_eq : (box5620_9_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163)) = box5620_9_gram41_run16 := by decide +kernel

private def box5620_9_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram41_run16.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_9_gram41_run24 : Option (Grid 12) := box5620_9_gram41_run24Rows.map Grid.ofRows
private theorem box5620_9_gram41_run24_eq : (box5620_9_gram41_run16.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_9_gram41_run24 := by decide +kernel

private theorem box5620_9_gram41_run : box5620_9_gram39_right.bind (run row5620Orientation.signs 26 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a17676934093917390639043) = box5620_9_gram41_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a17676934093917390639043 box5620_9_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190 box5620_9_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a29595a2a29175907290a295a193a1737163 box5620_9_gram41_run16_eq (box5620_9_gram41_run24_eq)))

def box5620_9_gram41 : Tree 12 := .close 26 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a17676934093917390639043
private theorem box5620_9_gram41_checked : box5620_9_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram41_run (by decide +kernel)

def box5620_9_gram39 : Tree 12 := .split 12 0xa29595a2a291a173a163716343919261a697a39776939173 3 9 (-187769413898027) box5620_9_gram40 box5620_9_gram41
private theorem box5620_9_gram39_checked : box5620_9_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram39_run box5620_9_gram39_left_eq box5620_9_gram39_right_eq box5620_9_gram40_checked box5620_9_gram41_checked

def box5620_9_gram35 : Tree 12 := .split 9 0x40314391926191737163a063a697a3977693 7 9 (-138420428953119) box5620_9_gram36 box5620_9_gram39
private theorem box5620_9_gram35_checked : box5620_9_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram35_run box5620_9_gram35_left_eq box5620_9_gram35_right_eq box5620_9_gram36_checked box5620_9_gram39_checked

private def box5620_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram34_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_9_gram42_run0 : Option (Grid 12) := box5620_9_gram42_run0Rows.map Grid.ofRows
private theorem box5620_9_gram42_run0_eq : (box5620_9_gram34_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_9_gram42_run0 := by decide +kernel

private theorem box5620_9_gram42_run : box5620_9_gram34_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_9_gram42_run0 :=
  box5620_9_gram42_run0_eq

private def box5620_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram42_run0 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5620_9_gram42_left : Option (Grid 12) := box5620_9_gram42_leftRows.map Grid.ofRows
private theorem box5620_9_gram42_left_eq : splitChild? row5620Orientation.signs box5620_9_gram42_run0 0 0 7 9 (-138420428953119) false = box5620_9_gram42_left := by decide +kernel

private def box5620_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram42_run0 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5620_9_gram42_right : Option (Grid 12) := box5620_9_gram42_rightRows.map Grid.ofRows
private theorem box5620_9_gram42_right_eq : splitChild? row5620Orientation.signs box5620_9_gram42_run0 0 0 7 9 (-138420428953119) true = box5620_9_gram42_right := by decide +kernel

private def box5620_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram42_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_9_gram43_run0 : Option (Grid 12) := box5620_9_gram43_run0Rows.map Grid.ofRows
private theorem box5620_9_gram43_run0_eq : (box5620_9_gram42_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_9_gram43_run0 := by decide +kernel

private theorem box5620_9_gram43_run : box5620_9_gram42_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_9_gram43_run0 :=
  box5620_9_gram43_run0_eq

private def box5620_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram43_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram43_left : Option (Grid 12) := box5620_9_gram43_leftRows.map Grid.ofRows
private theorem box5620_9_gram43_left_eq : splitChild? row5620Orientation.signs box5620_9_gram43_run0 0 0 1 9 (44353861350717) false = box5620_9_gram43_left := by decide +kernel

private def box5620_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram43_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram43_right : Option (Grid 12) := box5620_9_gram43_rightRows.map Grid.ofRows
private theorem box5620_9_gram43_right_eq : splitChild? row5620Orientation.signs box5620_9_gram43_run0 0 0 1 9 (44353861350717) true = box5620_9_gram43_right := by decide +kernel

private def box5620_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram43_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a29392617190))).map Grid.toRows)
private def box5620_9_gram44_run0 : Option (Grid 12) := box5620_9_gram44_run0Rows.map Grid.ofRows
private theorem box5620_9_gram44_run0_eq : (box5620_9_gram43_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a29392617190)) = box5620_9_gram44_run0 := by decide +kernel

private theorem box5620_9_gram44_run : box5620_9_gram43_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a29392617190) = box5620_9_gram44_run0 :=
  box5620_9_gram44_run0_eq

private def box5620_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram44_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram44_left : Option (Grid 12) := box5620_9_gram44_leftRows.map Grid.ofRows
private theorem box5620_9_gram44_left_eq : splitChild? row5620Orientation.signs box5620_9_gram44_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram44_left := by decide +kernel

private def box5620_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram44_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram44_right : Option (Grid 12) := box5620_9_gram44_rightRows.map Grid.ofRows
private theorem box5620_9_gram44_right_eq : splitChild? row5620Orientation.signs box5620_9_gram44_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram44_right := by decide +kernel

private def box5620_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram44_left.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a291926132612190a397a176a6937693a1939063))).map Grid.toRows)
private def box5620_9_gram45_run0 : Option (Grid 12) := box5620_9_gram45_run0Rows.map Grid.ofRows
private theorem box5620_9_gram45_run0_eq : (box5620_9_gram44_left.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a291926132612190a397a176a6937693a1939063)) = box5620_9_gram45_run0 := by decide +kernel

private def box5620_9_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run0.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a2919261))).map Grid.toRows)
private def box5620_9_gram45_run8 : Option (Grid 12) := box5620_9_gram45_run8Rows.map Grid.ofRows
private theorem box5620_9_gram45_run8_eq : (box5620_9_gram45_run0.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a2919261)) = box5620_9_gram45_run8 := by decide +kernel

private def box5620_9_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run8.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295))).map Grid.toRows)
private def box5620_9_gram45_run16 : Option (Grid 12) := box5620_9_gram45_run16Rows.map Grid.ofRows
private theorem box5620_9_gram45_run16_eq : (box5620_9_gram45_run8.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295)) = box5620_9_gram45_run16 := by decide +kernel

private def box5620_9_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run16.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a132))).map Grid.toRows)
private def box5620_9_gram45_run24 : Option (Grid 12) := box5620_9_gram45_run24Rows.map Grid.ofRows
private theorem box5620_9_gram45_run24_eq : (box5620_9_gram45_run16.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a132)) = box5620_9_gram45_run24 := by decide +kernel

private def box5620_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run24.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120))).map Grid.toRows)
private def box5620_9_gram45_run32 : Option (Grid 12) := box5620_9_gram45_run32Rows.map Grid.ofRows
private theorem box5620_9_gram45_run32_eq : (box5620_9_gram45_run24.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120)) = box5620_9_gram45_run32 := by decide +kernel

private def box5620_9_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run32.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062))).map Grid.toRows)
private def box5620_9_gram45_run40 : Option (Grid 12) := box5620_9_gram45_run40Rows.map Grid.ofRows
private theorem box5620_9_gram45_run40_eq : (box5620_9_gram45_run32.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062)) = box5620_9_gram45_run40 := by decide +kernel

private def box5620_9_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run40.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a29192619521))).map Grid.toRows)
private def box5620_9_gram45_run48 : Option (Grid 12) := box5620_9_gram45_run48Rows.map Grid.ofRows
private theorem box5620_9_gram45_run48_eq : (box5620_9_gram45_run40.bind (run row5620Orientation.signs 8 0x9372973272a932a992a5a295729395a2a29192619521)) = box5620_9_gram45_run48 := by decide +kernel

private def box5620_9_gram45_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram45_run48.bind (run row5620Orientation.signs 3 0x9372973272a9))).map Grid.toRows)
private def box5620_9_gram45_run56 : Option (Grid 12) := box5620_9_gram45_run56Rows.map Grid.ofRows
private theorem box5620_9_gram45_run56_eq : (box5620_9_gram45_run48.bind (run row5620Orientation.signs 3 0x9372973272a9)) = box5620_9_gram45_run56 := by decide +kernel

private theorem box5620_9_gram45_run : box5620_9_gram44_left.bind (run row5620Orientation.signs 59 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a291926132612190a397a176a6937693a1939063) = box5620_9_gram45_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a291926132612190a397a176a6937693a1939063 box5620_9_gram45_run0_eq (run_from_eq row5620Orientation.signs 8 43 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a2919261 box5620_9_gram45_run8_eq (run_from_eq row5620Orientation.signs 8 35 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295 box5620_9_gram45_run16_eq (run_from_eq row5620Orientation.signs 8 27 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a132 box5620_9_gram45_run24_eq (run_from_eq row5620Orientation.signs 8 19 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120 box5620_9_gram45_run32_eq (run_from_eq row5620Orientation.signs 8 11 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062 box5620_9_gram45_run40_eq (run_from_eq row5620Orientation.signs 8 3 0x9372973272a932a992a5a295729395a2a29192619521 box5620_9_gram45_run48_eq (box5620_9_gram45_run56_eq)))))))

def box5620_9_gram45 : Tree 12 := .close 59 0x9372973272a932a992a5a295729395a2a2919261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a2919261326121903210a176a295a6937163906395a2a1326032a291926132612190a397a176a6937693a1939063
private theorem box5620_9_gram45_checked : box5620_9_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram45_run (by decide +kernel)

private def box5620_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram44_right.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9a1765062a13260323291926171902130a3973296a176a6937693a1939031))).map Grid.toRows)
private def box5620_9_gram46_run0 : Option (Grid 12) := box5620_9_gram46_run0Rows.map Grid.ofRows
private theorem box5620_9_gram46_run0_eq : (box5620_9_gram44_right.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9a1765062a13260323291926171902130a3973296a176a6937693a1939031)) = box5620_9_gram46_run0 := by decide +kernel

private def box5620_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram46_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9a1765062a1326032329192617190))).map Grid.toRows)
private def box5620_9_gram46_run8 : Option (Grid 12) := box5620_9_gram46_run8Rows.map Grid.ofRows
private theorem box5620_9_gram46_run8_eq : (box5620_9_gram46_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9a1765062a1326032329192617190)) = box5620_9_gram46_run8 := by decide +kernel

private def box5620_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram46_run8.bind (run row5620Orientation.signs 7 0x92a5a29192619521213051203210))).map Grid.toRows)
private def box5620_9_gram46_run16 : Option (Grid 12) := box5620_9_gram46_run16Rows.map Grid.ofRows
private theorem box5620_9_gram46_run16_eq : (box5620_9_gram46_run8.bind (run row5620Orientation.signs 7 0x92a5a29192619521213051203210)) = box5620_9_gram46_run16 := by decide +kernel

private theorem box5620_9_gram46_run : box5620_9_gram44_right.bind (run row5620Orientation.signs 23 0x92a5a2919261952121305120321051a9a1765062a13260323291926171902130a3973296a176a6937693a1939031) = box5620_9_gram46_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x92a5a2919261952121305120321051a9a1765062a13260323291926171902130a3973296a176a6937693a1939031 box5620_9_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x92a5a2919261952121305120321051a9a1765062a1326032329192617190 box5620_9_gram46_run8_eq (box5620_9_gram46_run16_eq))

def box5620_9_gram46 : Tree 12 := .close 23 0x92a5a2919261952121305120321051a9a1765062a13260323291926171902130a3973296a176a6937693a1939031
private theorem box5620_9_gram46_checked : box5620_9_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram46_run (by decide +kernel)

def box5620_9_gram44 : Tree 12 := .split 7 0xa29595a2a29595a2a29392617190 3 9 (-148343757278399) box5620_9_gram45 box5620_9_gram46
private theorem box5620_9_gram44_checked : box5620_9_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram44_run box5620_9_gram44_left_eq box5620_9_gram44_right_eq box5620_9_gram45_checked box5620_9_gram46_checked

private def box5620_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram43_right.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_9_gram47_run0 : Option (Grid 12) := box5620_9_gram47_run0Rows.map Grid.ofRows
private theorem box5620_9_gram47_run0_eq : (box5620_9_gram43_right.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_9_gram47_run0 := by decide +kernel

private theorem box5620_9_gram47_run : box5620_9_gram43_right.bind (run row5620Orientation.signs 2 0x40314391) = box5620_9_gram47_run0 :=
  box5620_9_gram47_run0_eq

private def box5620_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram47_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram47_left : Option (Grid 12) := box5620_9_gram47_leftRows.map Grid.ofRows
private theorem box5620_9_gram47_left_eq : splitChild? row5620Orientation.signs box5620_9_gram47_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram47_left := by decide +kernel

private def box5620_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram47_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram47_right : Option (Grid 12) := box5620_9_gram47_rightRows.map Grid.ofRows
private theorem box5620_9_gram47_right_eq : splitChild? row5620Orientation.signs box5620_9_gram47_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram47_right := by decide +kernel

private def box5620_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram47_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a3978396819480947693a19390639843439140919031))).map Grid.toRows)
private def box5620_9_gram48_run0 : Option (Grid 12) := box5620_9_gram48_run0Rows.map Grid.ofRows
private theorem box5620_9_gram48_run0_eq : (box5620_9_gram47_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a3978396819480947693a19390639843439140919031)) = box5620_9_gram48_run0 := by decide +kernel

private def box5620_9_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram48_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a39783968194))).map Grid.toRows)
private def box5620_9_gram48_run8 : Option (Grid 12) := box5620_9_gram48_run8Rows.map Grid.ofRows
private theorem box5620_9_gram48_run8_eq : (box5620_9_gram48_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a39783968194)) = box5620_9_gram48_run8 := by decide +kernel

private def box5620_9_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram48_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a1767163))).map Grid.toRows)
private def box5620_9_gram48_run16 : Option (Grid 12) := box5620_9_gram48_run16Rows.map Grid.ofRows
private theorem box5620_9_gram48_run16_eq : (box5620_9_gram48_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a1767163)) = box5620_9_gram48_run16 := by decide +kernel

private def box5620_9_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram48_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a2))).map Grid.toRows)
private def box5620_9_gram48_run24 : Option (Grid 12) := box5620_9_gram48_run24Rows.map Grid.ofRows
private theorem box5620_9_gram48_run24_eq : (box5620_9_gram48_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a2)) = box5620_9_gram48_run24 := by decide +kernel

private def box5620_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram48_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291))).map Grid.toRows)
private def box5620_9_gram48_run32 : Option (Grid 12) := box5620_9_gram48_run32Rows.map Grid.ofRows
private theorem box5620_9_gram48_run32_eq : (box5620_9_gram48_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291)) = box5620_9_gram48_run32 := by decide +kernel

private def box5620_9_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram48_run32.bind (run row5620Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box5620_9_gram48_run40 : Option (Grid 12) := box5620_9_gram48_run40Rows.map Grid.ofRows
private theorem box5620_9_gram48_run40_eq : (box5620_9_gram48_run32.bind (run row5620Orientation.signs 2 0x321032a9)) = box5620_9_gram48_run40 := by decide +kernel

private theorem box5620_9_gram48_run : box5620_9_gram47_left.bind (run row5620Orientation.signs 42 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a3978396819480947693a19390639843439140919031) = box5620_9_gram48_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a3978396819480947693a19390639843439140919031 box5620_9_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a39783968194 box5620_9_gram48_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a1767163 box5620_9_gram48_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a2 box5620_9_gram48_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x321032a99286a2952194428395a2a29182914291 box5620_9_gram48_run32_eq (box5620_9_gram48_run40_eq)))))

def box5620_9_gram48 : Tree 12 := .close 42 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a2918291984142908130a17671638043806282912190a697a3978396819480947693a19390639843439140919031
private theorem box5620_9_gram48_checked : box5620_9_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram48_run (by decide +kernel)

private def box5620_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram47_right.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a87381629832829121303210819498322130a39732968293a193))).map Grid.toRows)
private def box5620_9_gram49_run0 : Option (Grid 12) := box5620_9_gram49_run0Rows.map Grid.ofRows
private theorem box5620_9_gram49_run0_eq : (box5620_9_gram47_right.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a87381629832829121303210819498322130a39732968293a193)) = box5620_9_gram49_run0 := by decide +kernel

private def box5620_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run0.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a8738162983282912130))).map Grid.toRows)
private def box5620_9_gram49_run8 : Option (Grid 12) := box5620_9_gram49_run8Rows.map Grid.ofRows
private theorem box5620_9_gram49_run8_eq : (box5620_9_gram49_run0.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a8738162983282912130)) = box5620_9_gram49_run8 := by decide +kernel

private def box5620_9_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run8.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a281629832829198412130))).map Grid.toRows)
private def box5620_9_gram49_run16 : Option (Grid 12) := box5620_9_gram49_run16Rows.map Grid.ofRows
private theorem box5620_9_gram49_run16_eq : (box5620_9_gram49_run8.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a281629832829198412130)) = box5620_9_gram49_run16 := by decide +kernel

private def box5620_9_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run16.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a2958194816298328291))).map Grid.toRows)
private def box5620_9_gram49_run24 : Option (Grid 12) := box5620_9_gram49_run24Rows.map Grid.ofRows
private theorem box5620_9_gram49_run24_eq : (box5620_9_gram49_run16.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a2958194816298328291)) = box5620_9_gram49_run24 := by decide +kernel

private def box5620_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run24.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841))).map Grid.toRows)
private def box5620_9_gram49_run32 : Option (Grid 12) := box5620_9_gram49_run32Rows.map Grid.ofRows
private theorem box5620_9_gram49_run32_eq : (box5620_9_gram49_run24.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841)) = box5620_9_gram49_run32 := by decide +kernel

private def box5620_9_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run32.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a295))).map Grid.toRows)
private def box5620_9_gram49_run40 : Option (Grid 12) := box5620_9_gram49_run40Rows.map Grid.ofRows
private theorem box5620_9_gram49_run40_eq : (box5620_9_gram49_run32.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a295)) = box5620_9_gram49_run40 := by decide +kernel

private def box5620_9_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run40.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a13260328291))).map Grid.toRows)
private def box5620_9_gram49_run48 : Option (Grid 12) := box5620_9_gram49_run48Rows.map Grid.ofRows
private theorem box5620_9_gram49_run48_eq : (box5620_9_gram49_run40.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a13260328291)) = box5620_9_gram49_run48 := by decide +kernel

private def box5620_9_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run48.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a293))).map Grid.toRows)
private def box5620_9_gram49_run56 : Option (Grid 12) := box5620_9_gram49_run56Rows.map Grid.ofRows
private theorem box5620_9_gram49_run56_eq : (box5620_9_gram49_run48.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a293)) = box5620_9_gram49_run56 := by decide +kernel

private def box5620_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run56.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a83298328291429143819841803195218130213051203210))).map Grid.toRows)
private def box5620_9_gram49_run64 : Option (Grid 12) := box5620_9_gram49_run64Rows.map Grid.ofRows
private theorem box5620_9_gram49_run64_eq : (box5620_9_gram49_run56.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a83298328291429143819841803195218130213051203210)) = box5620_9_gram49_run64 := by decide +kernel

private def box5620_9_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run64.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a832983282914291))).map Grid.toRows)
private def box5620_9_gram49_run72 : Option (Grid 12) := box5620_9_gram49_run72Rows.map Grid.ofRows
private theorem box5620_9_gram49_run72_eq : (box5620_9_gram49_run64.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a832983282914291)) = box5620_9_gram49_run72 := by decide +kernel

private def box5620_9_gram49_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run72.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a2))).map Grid.toRows)
private def box5620_9_gram49_run80 : Option (Grid 12) := box5620_9_gram49_run80Rows.map Grid.ofRows
private theorem box5620_9_gram49_run80_eq : (box5620_9_gram49_run72.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a2)) = box5620_9_gram49_run80 := by decide +kernel

private def box5620_9_gram49_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run80.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286))).map Grid.toRows)
private def box5620_9_gram49_run88 : Option (Grid 12) := box5620_9_gram49_run88Rows.map Grid.ofRows
private theorem box5620_9_gram49_run88_eq : (box5620_9_gram49_run80.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286)) = box5620_9_gram49_run88 := by decide +kernel

private def box5620_9_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run88.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a8325432603282914291984140319821652154214321423081302130))).map Grid.toRows)
private def box5620_9_gram49_run96 : Option (Grid 12) := box5620_9_gram49_run96Rows.map Grid.ofRows
private theorem box5620_9_gram49_run96_eq : (box5620_9_gram49_run88.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a8325432603282914291984140319821652154214321423081302130)) = box5620_9_gram49_run96 := by decide +kernel

private def box5620_9_gram49_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run96.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a83254326032829142919841))).map Grid.toRows)
private def box5620_9_gram49_run104 : Option (Grid 12) := box5620_9_gram49_run104Rows.map Grid.ofRows
private theorem box5620_9_gram49_run104_eq : (box5620_9_gram49_run96.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a092536280625062a83254326032829142919841)) = box5620_9_gram49_run104 := by decide +kernel

private def box5620_9_gram49_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run104.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a0925362))).map Grid.toRows)
private def box5620_9_gram49_run112 : Option (Grid 12) := box5620_9_gram49_run112Rows.map Grid.ofRows
private theorem box5620_9_gram49_run112_eq : (box5620_9_gram49_run104.bind (run row5620Orientation.signs 8 0xa05454a3a0834083a453a8435043a4925492a0925362)) = box5620_9_gram49_run112 := by decide +kernel

private def box5620_9_gram49_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram49_run112.bind (run row5620Orientation.signs 3 0xa05454a3a083))).map Grid.toRows)
private def box5620_9_gram49_run120 : Option (Grid 12) := box5620_9_gram49_run120Rows.map Grid.ofRows
private theorem box5620_9_gram49_run120_eq : (box5620_9_gram49_run112.bind (run row5620Orientation.signs 3 0xa05454a3a083)) = box5620_9_gram49_run120 := by decide +kernel

private theorem box5620_9_gram49_run : box5620_9_gram47_right.bind (run row5620Orientation.signs 123 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a87381629832829121303210819498322130a39732968293a193) = box5620_9_gram49_run120 :=
  run_from_eq row5620Orientation.signs 8 115 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a87381629832829121303210819498322130a39732968293a193 box5620_9_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 107 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a8738162983282912130 box5620_9_gram49_run8_eq (run_from_eq row5620Orientation.signs 8 99 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a281629832829198412130 box5620_9_gram49_run16_eq (run_from_eq row5620Orientation.signs 8 91 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a2958194816298328291 box5620_9_gram49_run24_eq (run_from_eq row5620Orientation.signs 8 83 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841 box5620_9_gram49_run32_eq (run_from_eq row5620Orientation.signs 8 75 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a295 box5620_9_gram49_run40_eq (run_from_eq row5620Orientation.signs 8 67 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a13260328291 box5620_9_gram49_run48_eq (run_from_eq row5620Orientation.signs 8 59 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a293 box5620_9_gram49_run56_eq (run_from_eq row5620Orientation.signs 8 51 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a83298328291429143819841803195218130213051203210 box5620_9_gram49_run64_eq (run_from_eq row5620Orientation.signs 8 43 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a832983282914291 box5620_9_gram49_run72_eq (run_from_eq row5620Orientation.signs 8 35 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a2 box5620_9_gram49_run80_eq (run_from_eq row5620Orientation.signs 8 27 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286 box5620_9_gram49_run88_eq (run_from_eq row5620Orientation.signs 8 19 0xa05454a3a0834083a453a8435043a4925492a092536280625062a8325432603282914291984140319821652154214321423081302130 box5620_9_gram49_run96_eq (run_from_eq row5620Orientation.signs 8 11 0xa05454a3a0834083a453a8435043a4925492a092536280625062a83254326032829142919841 box5620_9_gram49_run104_eq (run_from_eq row5620Orientation.signs 8 3 0xa05454a3a0834083a453a8435043a4925492a0925362 box5620_9_gram49_run112_eq (box5620_9_gram49_run120_eq)))))))))))))))

def box5620_9_gram49 : Tree 12 := .close 123 0xa05454a3a0834083a453a8435043a4925492a092536280625062a832543260328291429198414031982165215421432142308130213053205120321053a951a9839632969286a2958194a2934283a1834083906395a26592816280625062a8329832829142914381984180319521813021305120321051a9839632969286a2958194a893a29395a26592806250629832a132603282919841803121303210839632969286a2958194a29395a265928162983282919841213032969286a29581948162983282919841819495a28162983282919841213032108194a293a87381629832829121303210819498322130a39732968293a193
private theorem box5620_9_gram49_checked : box5620_9_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram49_run (by decide +kernel)

def box5620_9_gram47 : Tree 12 := .split 2 0x40314391 3 9 (-148343757278399) box5620_9_gram48 box5620_9_gram49
private theorem box5620_9_gram47_checked : box5620_9_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram47_run box5620_9_gram47_left_eq box5620_9_gram47_right_eq box5620_9_gram48_checked box5620_9_gram49_checked

def box5620_9_gram43 : Tree 12 := .split 1 0xa397 1 9 (44353861350717) box5620_9_gram44 box5620_9_gram47
private theorem box5620_9_gram43_checked : box5620_9_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram43_run box5620_9_gram43_left_eq box5620_9_gram43_right_eq box5620_9_gram44_checked box5620_9_gram47_checked

private def box5620_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram42_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_9_gram50_run0 : Option (Grid 12) := box5620_9_gram50_run0Rows.map Grid.ofRows
private theorem box5620_9_gram50_run0_eq : (box5620_9_gram42_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_9_gram50_run0 := by decide +kernel

private theorem box5620_9_gram50_run : box5620_9_gram42_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_9_gram50_run0 :=
  box5620_9_gram50_run0_eq

private def box5620_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram50_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram50_left : Option (Grid 12) := box5620_9_gram50_leftRows.map Grid.ofRows
private theorem box5620_9_gram50_left_eq : splitChild? row5620Orientation.signs box5620_9_gram50_run0 0 0 1 9 (44353861350717) false = box5620_9_gram50_left := by decide +kernel

private def box5620_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram50_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram50_right : Option (Grid 12) := box5620_9_gram50_rightRows.map Grid.ofRows
private theorem box5620_9_gram50_right_eq : splitChild? row5620Orientation.signs box5620_9_gram50_run0 0 0 1 9 (44353861350717) true = box5620_9_gram50_right := by decide +kernel

private def box5620_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram50_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190))).map Grid.toRows)
private def box5620_9_gram51_run0 : Option (Grid 12) := box5620_9_gram51_run0Rows.map Grid.ofRows
private theorem box5620_9_gram51_run0_eq : (box5620_9_gram50_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190)) = box5620_9_gram51_run0 := by decide +kernel

private theorem box5620_9_gram51_run : box5620_9_gram50_left.bind (run row5620Orientation.signs 5 0xa295a17395a292617190) = box5620_9_gram51_run0 :=
  box5620_9_gram51_run0_eq

private def box5620_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram51_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram51_left : Option (Grid 12) := box5620_9_gram51_leftRows.map Grid.ofRows
private theorem box5620_9_gram51_left_eq : splitChild? row5620Orientation.signs box5620_9_gram51_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram51_left := by decide +kernel

private def box5620_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram51_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram51_right : Option (Grid 12) := box5620_9_gram51_rightRows.map Grid.ofRows
private theorem box5620_9_gram51_right_eq : splitChild? row5620Orientation.signs box5620_9_gram51_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram51_right := by decide +kernel

private def box5620_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram51_left.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291926132612190a697a176a69376939063))).map Grid.toRows)
private def box5620_9_gram52_run0 : Option (Grid 12) := box5620_9_gram52_run0Rows.map Grid.ofRows
private theorem box5620_9_gram52_run0_eq : (box5620_9_gram51_left.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291926132612190a697a176a69376939063)) = box5620_9_gram52_run0 := by decide +kernel

private def box5620_9_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291))).map Grid.toRows)
private def box5620_9_gram52_run8 : Option (Grid 12) := box5620_9_gram52_run8Rows.map Grid.ofRows
private theorem box5620_9_gram52_run8_eq : (box5620_9_gram52_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291)) = box5620_9_gram52_run8 := by decide +kernel

private def box5620_9_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032))).map Grid.toRows)
private def box5620_9_gram52_run16 : Option (Grid 12) := box5620_9_gram52_run16Rows.map Grid.ofRows
private theorem box5620_9_gram52_run16_eq : (box5620_9_gram52_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032)) = box5620_9_gram52_run16 := by decide +kernel

private def box5620_9_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a2919261))).map Grid.toRows)
private def box5620_9_gram52_run24 : Option (Grid 12) := box5620_9_gram52_run24Rows.map Grid.ofRows
private theorem box5620_9_gram52_run24_eq : (box5620_9_gram52_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a2919261)) = box5620_9_gram52_run24 := by decide +kernel

private def box5620_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210))).map Grid.toRows)
private def box5620_9_gram52_run32 : Option (Grid 12) := box5620_9_gram52_run32Rows.map Grid.ofRows
private theorem box5620_9_gram52_run32_eq : (box5620_9_gram52_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210)) = box5620_9_gram52_run32 := by decide +kernel

private def box5620_9_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run32.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295))).map Grid.toRows)
private def box5620_9_gram52_run40 : Option (Grid 12) := box5620_9_gram52_run40Rows.map Grid.ofRows
private theorem box5620_9_gram52_run40_eq : (box5620_9_gram52_run32.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295)) = box5620_9_gram52_run40 := by decide +kernel

private def box5620_9_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram52_run40.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a2))).map Grid.toRows)
private def box5620_9_gram52_run48 : Option (Grid 12) := box5620_9_gram52_run48Rows.map Grid.ofRows
private theorem box5620_9_gram52_run48_eq : (box5620_9_gram52_run40.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a2)) = box5620_9_gram52_run48 := by decide +kernel

private theorem box5620_9_gram52_run : box5620_9_gram51_left.bind (run row5620Orientation.signs 56 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291926132612190a697a176a69376939063) = box5620_9_gram52_run48 :=
  run_from_eq row5620Orientation.signs 8 48 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291926132612190a697a176a69376939063 box5620_9_gram52_run0_eq (run_from_eq row5620Orientation.signs 8 40 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291 box5620_9_gram52_run8_eq (run_from_eq row5620Orientation.signs 8 32 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032 box5620_9_gram52_run16_eq (run_from_eq row5620Orientation.signs 8 24 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a2919261 box5620_9_gram52_run24_eq (run_from_eq row5620Orientation.signs 8 16 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210 box5620_9_gram52_run32_eq (run_from_eq row5620Orientation.signs 8 8 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295 box5620_9_gram52_run40_eq (box5620_9_gram52_run48_eq))))))

def box5620_9_gram52 : Tree 12 := .close 56 0x713221303210329772a5a295729395a27192926175902130a297329772a5a295906395a250626032a291759021903210a295729395a25062a1326032a291926121903210a295906395a26592a1326032a29121903210a176a295716395a2a291926132612190a697a176a69376939063
private theorem box5620_9_gram52_checked : box5620_9_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram52_run (by decide +kernel)

private def box5620_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram51_right.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a1326032329171902130a697a39732967693a2939031))).map Grid.toRows)
private def box5620_9_gram53_run0 : Option (Grid 12) := box5620_9_gram53_run0Rows.map Grid.ofRows
private theorem box5620_9_gram53_run0_eq : (box5620_9_gram51_right.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a1326032329171902130a697a39732967693a2939031)) = box5620_9_gram53_run0 := by decide +kernel

private def box5620_9_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram53_run0.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a13260323291))).map Grid.toRows)
private def box5620_9_gram53_run8 : Option (Grid 12) := box5620_9_gram53_run8Rows.map Grid.ofRows
private theorem box5620_9_gram53_run8_eq : (box5620_9_gram53_run0.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a13260323291)) = box5620_9_gram53_run8 := by decide +kernel

private def box5620_9_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram53_run8.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a295))).map Grid.toRows)
private def box5620_9_gram53_run16 : Option (Grid 12) := box5620_9_gram53_run16Rows.map Grid.ofRows
private theorem box5620_9_gram53_run16_eq : (box5620_9_gram53_run8.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a295)) = box5620_9_gram53_run16 := by decide +kernel

private def box5620_9_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram53_run16.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a132))).map Grid.toRows)
private def box5620_9_gram53_run24 : Option (Grid 12) := box5620_9_gram53_run24Rows.map Grid.ofRows
private theorem box5620_9_gram53_run24_eq : (box5620_9_gram53_run16.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a132)) = box5620_9_gram53_run24 := by decide +kernel

private def box5620_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram53_run24.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a291923195216521519051203210))).map Grid.toRows)
private def box5620_9_gram53_run32 : Option (Grid 12) := box5620_9_gram53_run32Rows.map Grid.ofRows
private theorem box5620_9_gram53_run32_eq : (box5620_9_gram53_run24.bind (run row5620Orientation.signs 8 0xa2757593729395a253a25362a291923195216521519051203210)) = box5620_9_gram53_run32 := by decide +kernel

private def box5620_9_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram53_run32.bind (run row5620Orientation.signs 5 0xa2757593729395a253a2))).map Grid.toRows)
private def box5620_9_gram53_run40 : Option (Grid 12) := box5620_9_gram53_run40Rows.map Grid.ofRows
private theorem box5620_9_gram53_run40_eq : (box5620_9_gram53_run32.bind (run row5620Orientation.signs 5 0xa2757593729395a253a2)) = box5620_9_gram53_run40 := by decide +kernel

private theorem box5620_9_gram53_run : box5620_9_gram51_right.bind (run row5620Orientation.signs 45 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a1326032329171902130a697a39732967693a2939031) = box5620_9_gram53_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a1326032329171902130a697a39732967693a2939031 box5620_9_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 29 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a13260323291 box5620_9_gram53_run8_eq (run_from_eq row5620Orientation.signs 8 21 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a295 box5620_9_gram53_run16_eq (run_from_eq row5620Orientation.signs 8 13 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a132 box5620_9_gram53_run24_eq (run_from_eq row5620Orientation.signs 8 5 0xa2757593729395a253a25362a291923195216521519051203210 box5620_9_gram53_run32_eq (box5620_9_gram53_run40_eq)))))

def box5620_9_gram53 : Tree 12 := .close 45 0xa2757593729395a253a25362a29192319521652151905120321053a951a972a5906395a250a26592a1326032a2919261759021303210a176a2957193a063906395a25062a1326032329171902130a697a39732967693a2939031
private theorem box5620_9_gram53_checked : box5620_9_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram53_run (by decide +kernel)

def box5620_9_gram51 : Tree 12 := .split 5 0xa295a17395a292617190 3 9 (-148343757278399) box5620_9_gram52 box5620_9_gram53
private theorem box5620_9_gram51_checked : box5620_9_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram51_run box5620_9_gram51_left_eq box5620_9_gram51_right_eq box5620_9_gram52_checked box5620_9_gram53_checked

private def box5620_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram50_right.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_9_gram54_run0 : Option (Grid 12) := box5620_9_gram54_run0Rows.map Grid.ofRows
private theorem box5620_9_gram54_run0_eq : (box5620_9_gram50_right.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_9_gram54_run0 := by decide +kernel

private theorem box5620_9_gram54_run : box5620_9_gram50_right.bind (run row5620Orientation.signs 2 0x40314391) = box5620_9_gram54_run0 :=
  box5620_9_gram54_run0_eq

private def box5620_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram54_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram54_left : Option (Grid 12) := box5620_9_gram54_leftRows.map Grid.ofRows
private theorem box5620_9_gram54_left_eq : splitChild? row5620Orientation.signs box5620_9_gram54_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram54_left := by decide +kernel

private def box5620_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram54_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram54_right : Option (Grid 12) := box5620_9_gram54_rightRows.map Grid.ofRows
private theorem box5620_9_gram54_right_eq : splitChild? row5620Orientation.signs box5620_9_gram54_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram54_right := by decide +kernel

private def box5620_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram54_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a3978396819480947693a19390639843439140919031))).map Grid.toRows)
private def box5620_9_gram55_run0 : Option (Grid 12) := box5620_9_gram55_run0Rows.map Grid.ofRows
private theorem box5620_9_gram55_run0_eq : (box5620_9_gram54_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a3978396819480947693a19390639843439140919031)) = box5620_9_gram55_run0 := by decide +kernel

private def box5620_9_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a39783968194))).map Grid.toRows)
private def box5620_9_gram55_run8 : Option (Grid 12) := box5620_9_gram55_run8Rows.map Grid.ofRows
private theorem box5620_9_gram55_run8_eq : (box5620_9_gram55_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a39783968194)) = box5620_9_gram55_run8 := by decide +kernel

private def box5620_9_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a1637163))).map Grid.toRows)
private def box5620_9_gram55_run16 : Option (Grid 12) := box5620_9_gram55_run16Rows.map Grid.ofRows
private theorem box5620_9_gram55_run16_eq : (box5620_9_gram55_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a1637163)) = box5620_9_gram55_run16 := by decide +kernel

private def box5620_9_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091))).map Grid.toRows)
private def box5620_9_gram55_run24 : Option (Grid 12) := box5620_9_gram55_run24Rows.map Grid.ofRows
private theorem box5620_9_gram55_run24_eq : (box5620_9_gram55_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091)) = box5620_9_gram55_run24 := by decide +kernel

private def box5620_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a295))).map Grid.toRows)
private def box5620_9_gram55_run32 : Option (Grid 12) := box5620_9_gram55_run32Rows.map Grid.ofRows
private theorem box5620_9_gram55_run32_eq : (box5620_9_gram55_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a295)) = box5620_9_gram55_run32 := by decide +kernel

private def box5620_9_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run32.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291))).map Grid.toRows)
private def box5620_9_gram55_run40 : Option (Grid 12) := box5620_9_gram55_run40Rows.map Grid.ofRows
private theorem box5620_9_gram55_run40_eq : (box5620_9_gram55_run32.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291)) = box5620_9_gram55_run40 := by decide +kernel

private def box5620_9_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram55_run40.bind (run row5620Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box5620_9_gram55_run48 : Option (Grid 12) := box5620_9_gram55_run48Rows.map Grid.ofRows
private theorem box5620_9_gram55_run48_eq : (box5620_9_gram55_run40.bind (run row5620Orientation.signs 2 0x321032a9)) = box5620_9_gram55_run48 := by decide +kernel

private theorem box5620_9_gram55_run : box5620_9_gram54_left.bind (run row5620Orientation.signs 50 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a3978396819480947693a19390639843439140919031) = box5620_9_gram55_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a3978396819480947693a19390639843439140919031 box5620_9_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a39783968194 box5620_9_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a1637163 box5620_9_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091 box5620_9_gram55_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a295 box5620_9_gram55_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x321032a99286a2952194428395a2a29182914291 box5620_9_gram55_run40_eq (box5620_9_gram55_run48_eq))))))

def box5620_9_gram55 : Tree 12 := .close 50 0x321032a99286a2952194428395a2a291829142919841219081303210839632969286a2958194804395a280624391a29182914091984190314290219081309173a16371638043806282912190a697a3978396819480947693a19390639843439140919031
private theorem box5620_9_gram55_checked : box5620_9_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram55_run (by decide +kernel)

private def box5620_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram54_right.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130321032969286816282919841819481629832829198412130321081948162983282912130321081949832213032968293))).map Grid.toRows)
private def box5620_9_gram56_run0 : Option (Grid 12) := box5620_9_gram56_run0Rows.map Grid.ofRows
private theorem box5620_9_gram56_run0_eq : (box5620_9_gram54_right.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130321032969286816282919841819481629832829198412130321081948162983282912130321081949832213032968293)) = box5620_9_gram56_run0 := by decide +kernel

private def box5620_9_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run0.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396329692868194816298328291984121303210329692868162829198418194816298328291984121303210819481629832))).map Grid.toRows)
private def box5620_9_gram56_run8 : Option (Grid 12) := box5620_9_gram56_run8Rows.map Grid.ofRows
private theorem box5620_9_gram56_run8_eq : (box5620_9_gram56_run0.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396329692868194816298328291984121303210329692868162829198418194816298328291984121303210819481629832)) = box5620_9_gram56_run8 := by decide +kernel

private def box5620_9_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run8.bind (run row5620Orientation.signs 8 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194806298328291984180312130321083963296928681948162983282919841213032103296928681628291984181948162))).map Grid.toRows)
private def box5620_9_gram56_run16 : Option (Grid 12) := box5620_9_gram56_run16Rows.map Grid.ofRows
private theorem box5620_9_gram56_run16_eq : (box5620_9_gram56_run8.bind (run row5620Orientation.signs 8 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194806298328291984180312130321083963296928681948162983282919841213032103296928681628291984181948162)) = box5620_9_gram56_run16 := by decide +kernel

private def box5620_9_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run16.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130))).map Grid.toRows)
private def box5620_9_gram56_run24 : Option (Grid 12) := box5620_9_gram56_run24Rows.map Grid.ofRows
private theorem box5620_9_gram56_run24_eq : (box5620_9_gram56_run16.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130)) = box5620_9_gram56_run24 := by decide +kernel

private def box5620_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run24.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396))).map Grid.toRows)
private def box5620_9_gram56_run32 : Option (Grid 12) := box5620_9_gram56_run32Rows.map Grid.ofRows
private theorem box5620_9_gram56_run32_eq : (box5620_9_gram56_run24.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396)) = box5620_9_gram56_run32 := by decide +kernel

private def box5620_9_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run32.bind (run row5620Orientation.signs 8 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194))).map Grid.toRows)
private def box5620_9_gram56_run40 : Option (Grid 12) := box5620_9_gram56_run40Rows.map Grid.ofRows
private theorem box5620_9_gram56_run40_eq : (box5620_9_gram56_run32.bind (run row5620Orientation.signs 8 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194)) = box5620_9_gram56_run40 := by decide +kernel

private def box5620_9_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run40.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381))).map Grid.toRows)
private def box5620_9_gram56_run48 : Option (Grid 12) := box5620_9_gram56_run48Rows.map Grid.ofRows
private theorem box5620_9_gram56_run48_eq : (box5620_9_gram56_run40.bind (run row5620Orientation.signs 8 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381)) = box5620_9_gram56_run48 := by decide +kernel

private def box5620_9_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run48.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286))).map Grid.toRows)
private def box5620_9_gram56_run56 : Option (Grid 12) := box5620_9_gram56_run56Rows.map Grid.ofRows
private theorem box5620_9_gram56_run56_eq : (box5620_9_gram56_run48.bind (run row5620Orientation.signs 8 0x21949284428382914291984198214321423021303210839632969286)) = box5620_9_gram56_run56 := by decide +kernel

private def box5620_9_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram56_run56.bind (run row5620Orientation.signs 6 0x219492844283829142919841))).map Grid.toRows)
private def box5620_9_gram56_run64 : Option (Grid 12) := box5620_9_gram56_run64Rows.map Grid.ofRows
private theorem box5620_9_gram56_run64_eq : (box5620_9_gram56_run56.bind (run row5620Orientation.signs 6 0x219492844283829142919841)) = box5620_9_gram56_run64 := by decide +kernel

private theorem box5620_9_gram56_run : box5620_9_gram54_right.bind (run row5620Orientation.signs 70 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130321032969286816282919841819481629832829198412130321081948162983282912130321081949832213032968293) = box5620_9_gram56_run64 :=
  run_from_eq row5620Orientation.signs 8 62 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130321032969286816282919841819481629832829198412130321081948162983282912130321081949832213032968293 box5620_9_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 54 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396329692868194816298328291984121303210329692868162829198418194816298328291984121303210819481629832 box5620_9_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 46 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194806298328291984180312130321083963296928681948162983282919841213032103296928681628291984181948162 box5620_9_gram56_run16_eq (run_from_eq row5620Orientation.signs 8 38 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130 box5620_9_gram56_run24_eq (run_from_eq row5620Orientation.signs 8 30 0x21949284428382914291984198214321423021303210839632969286819442834083816298328291429143819841813021303210839632969286819480629832829198418031213032108396 box5620_9_gram56_run32_eq (run_from_eq row5620Orientation.signs 8 22 0x219492844283829142919841982143214230213032108396329692868194428340838162983282914291438198418130213032108396329692868194 box5620_9_gram56_run40_eq (run_from_eq row5620Orientation.signs 8 14 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381 box5620_9_gram56_run48_eq (run_from_eq row5620Orientation.signs 8 6 0x21949284428382914291984198214321423021303210839632969286 box5620_9_gram56_run56_eq (box5620_9_gram56_run64_eq))))))))

def box5620_9_gram56 : Tree 12 := .close 70 0x2194928442838291429198419821432142302130321083963296928681944283408381629832829142914381984181302130321083963296928681948062983282919841803121303210839632969286819481629832829198412130321032969286816282919841819481629832829198412130321081948162983282912130321081949832213032968293
private theorem box5620_9_gram56_checked : box5620_9_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram56_run (by decide +kernel)

def box5620_9_gram54 : Tree 12 := .split 2 0x40314391 3 9 (-148343757278399) box5620_9_gram55 box5620_9_gram56
private theorem box5620_9_gram54_checked : box5620_9_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram54_run box5620_9_gram54_left_eq box5620_9_gram54_right_eq box5620_9_gram55_checked box5620_9_gram56_checked

def box5620_9_gram50 : Tree 12 := .split 1 0xa397 1 9 (44353861350717) box5620_9_gram51 box5620_9_gram54
private theorem box5620_9_gram50_checked : box5620_9_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram50_run box5620_9_gram50_left_eq box5620_9_gram50_right_eq box5620_9_gram51_checked box5620_9_gram54_checked

def box5620_9_gram42 : Tree 12 := .split 1 0x9063 7 9 (-138420428953119) box5620_9_gram43 box5620_9_gram50
private theorem box5620_9_gram42_checked : box5620_9_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram42_run box5620_9_gram42_left_eq box5620_9_gram42_right_eq box5620_9_gram43_checked box5620_9_gram50_checked

def box5620_9_gram34 : Tree 12 := .split 0 0x0 3 9 (-168056585588213) box5620_9_gram35 box5620_9_gram42
private theorem box5620_9_gram34_checked : box5620_9_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram34_run box5620_9_gram34_left_eq box5620_9_gram34_right_eq box5620_9_gram35_checked box5620_9_gram42_checked

private def box5620_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram33_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_9_gram57_run0 : Option (Grid 12) := box5620_9_gram57_run0Rows.map Grid.ofRows
private theorem box5620_9_gram57_run0_eq : (box5620_9_gram33_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321)) = box5620_9_gram57_run0 := by decide +kernel

private def box5620_9_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram57_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194806282618031982181302186806282919841))).map Grid.toRows)
private def box5620_9_gram57_run8 : Option (Grid 12) := box5620_9_gram57_run8Rows.map Grid.ofRows
private theorem box5620_9_gram57_run8_eq : (box5620_9_gram57_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194806282618031982181302186806282919841)) = box5620_9_gram57_run8 := by decide +kernel

private def box5620_9_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram57_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681948062))).map Grid.toRows)
private def box5620_9_gram57_run16 : Option (Grid 12) := box5620_9_gram57_run16Rows.map Grid.ofRows
private theorem box5620_9_gram57_run16_eq : (box5620_9_gram57_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681948062)) = box5620_9_gram57_run16 := by decide +kernel

private def box5620_9_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram57_run16.bind (run row5620Orientation.signs 1 0x9841))).map Grid.toRows)
private def box5620_9_gram57_run24 : Option (Grid 12) := box5620_9_gram57_run24Rows.map Grid.ofRows
private theorem box5620_9_gram57_run24_eq : (box5620_9_gram57_run16.bind (run row5620Orientation.signs 1 0x9841)) = box5620_9_gram57_run24 := by decide +kernel

private theorem box5620_9_gram57_run : box5620_9_gram33_right.bind (run row5620Orientation.signs 25 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321) = box5620_9_gram57_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321 box5620_9_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x98419821813021303210839621868194806282618031982181302186806282919841 box5620_9_gram57_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x984198218130213032108396218681948062 box5620_9_gram57_run16_eq (box5620_9_gram57_run24_eq)))

def box5620_9_gram57 : Tree 12 := .close 25 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321
private theorem box5620_9_gram57_checked : box5620_9_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram57_run (by decide +kernel)

def box5620_9_gram33 : Tree 12 := .split 2 0x72637693 1 9 (65390315839521) box5620_9_gram34 box5620_9_gram57
theorem box5620_9_gram33_checked : box5620_9_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram33_run box5620_9_gram33_left_eq box5620_9_gram33_right_eq box5620_9_gram34_checked box5620_9_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
