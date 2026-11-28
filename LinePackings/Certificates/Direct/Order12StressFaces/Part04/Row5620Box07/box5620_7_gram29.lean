module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_7_gram29_run : box5620_7_gram3_right.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram3_right :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram3_right

private def box5620_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_right 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5620_7_gram29_left : Option (Grid 12) := box5620_7_gram29_leftRows.map Grid.ofRows
private theorem box5620_7_gram29_left_eq : splitChild? row5620Orientation.signs box5620_7_gram3_right 0 0 1 9 (63942655578427) false = box5620_7_gram29_left := by decide +kernel

private def box5620_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_right 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5620_7_gram29_right : Option (Grid 12) := box5620_7_gram29_rightRows.map Grid.ofRows
private theorem box5620_7_gram29_right_eq : splitChild? row5620Orientation.signs box5620_7_gram3_right 0 0 1 9 (63942655578427) true = box5620_7_gram29_right := by decide +kernel

private theorem box5620_7_gram30_run : box5620_7_gram29_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram29_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram29_left

private def box5620_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram29_left 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5620_7_gram30_left : Option (Grid 12) := box5620_7_gram30_leftRows.map Grid.ofRows
private theorem box5620_7_gram30_left_eq : splitChild? row5620Orientation.signs box5620_7_gram29_left 0 0 3 9 (-167382825374790) false = box5620_7_gram30_left := by decide +kernel

private def box5620_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram29_left 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5620_7_gram30_right : Option (Grid 12) := box5620_7_gram30_rightRows.map Grid.ofRows
private theorem box5620_7_gram30_right_eq : splitChild? row5620Orientation.signs box5620_7_gram29_left 0 0 3 9 (-167382825374790) true = box5620_7_gram30_right := by decide +kernel

private def box5620_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram30_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_7_gram31_run0 : Option (Grid 12) := box5620_7_gram31_run0Rows.map Grid.ofRows
private theorem box5620_7_gram31_run0_eq : (box5620_7_gram30_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_7_gram31_run0 := by decide +kernel

private theorem box5620_7_gram31_run : box5620_7_gram30_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_7_gram31_run0 :=
  box5620_7_gram31_run0_eq

private def box5620_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram31_run0 0 0 7 9 (-137144582048528) false).map Grid.toRows)
private def box5620_7_gram31_left : Option (Grid 12) := box5620_7_gram31_leftRows.map Grid.ofRows
private theorem box5620_7_gram31_left_eq : splitChild? row5620Orientation.signs box5620_7_gram31_run0 0 0 7 9 (-137144582048528) false = box5620_7_gram31_left := by decide +kernel

private def box5620_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram31_run0 0 0 7 9 (-137144582048528) true).map Grid.toRows)
private def box5620_7_gram31_right : Option (Grid 12) := box5620_7_gram31_rightRows.map Grid.ofRows
private theorem box5620_7_gram31_right_eq : splitChild? row5620Orientation.signs box5620_7_gram31_run0 0 0 7 9 (-137144582048528) true = box5620_7_gram31_right := by decide +kernel

private def box5620_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram31_left.bind (run row5620Orientation.signs 4 0x4031439191737163))).map Grid.toRows)
private def box5620_7_gram32_run0 : Option (Grid 12) := box5620_7_gram32_run0Rows.map Grid.ofRows
private theorem box5620_7_gram32_run0_eq : (box5620_7_gram31_left.bind (run row5620Orientation.signs 4 0x4031439191737163)) = box5620_7_gram32_run0 := by decide +kernel

private theorem box5620_7_gram32_run : box5620_7_gram31_left.bind (run row5620Orientation.signs 4 0x4031439191737163) = box5620_7_gram32_run0 :=
  box5620_7_gram32_run0_eq

private def box5620_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram32_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5620_7_gram32_left : Option (Grid 12) := box5620_7_gram32_leftRows.map Grid.ofRows
private theorem box5620_7_gram32_left_eq : splitChild? row5620Orientation.signs box5620_7_gram32_run0 0 0 3 9 (-187063097884383) false = box5620_7_gram32_left := by decide +kernel

private def box5620_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram32_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5620_7_gram32_right : Option (Grid 12) := box5620_7_gram32_rightRows.map Grid.ofRows
private theorem box5620_7_gram32_right_eq : splitChild? row5620Orientation.signs box5620_7_gram32_run0 0 0 3 9 (-187063097884383) true = box5620_7_gram32_right := by decide +kernel

private def box5620_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram32_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_7_gram33_run0 : Option (Grid 12) := box5620_7_gram33_run0Rows.map Grid.ofRows
private theorem box5620_7_gram33_run0_eq : (box5620_7_gram32_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_7_gram33_run0 := by decide +kernel

private theorem box5620_7_gram33_run : box5620_7_gram32_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_7_gram33_run0 :=
  box5620_7_gram33_run0_eq

def box5620_7_gram33 : Tree 12 := .close 1 0x9031
private theorem box5620_7_gram33_checked : box5620_7_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram33_run (by decide +kernel)

private def box5620_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram32_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a193917371639261a697a397a097769390639043))).map Grid.toRows)
private def box5620_7_gram34_run0 : Option (Grid 12) := box5620_7_gram34_run0Rows.map Grid.ofRows
private theorem box5620_7_gram34_run0_eq : (box5620_7_gram32_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a193917371639261a697a397a097769390639043)) = box5620_7_gram34_run0 := by decide +kernel

private def box5620_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram34_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a1939173))).map Grid.toRows)
private def box5620_7_gram34_run8 : Option (Grid 12) := box5620_7_gram34_run8Rows.map Grid.ofRows
private theorem box5620_7_gram34_run8_eq : (box5620_7_gram34_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a1939173)) = box5620_7_gram34_run8 := by decide +kernel

private def box5620_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram34_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a092))).map Grid.toRows)
private def box5620_7_gram34_run16 : Option (Grid 12) := box5620_7_gram34_run16Rows.map Grid.ofRows
private theorem box5620_7_gram34_run16_eq : (box5620_7_gram34_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a092)) = box5620_7_gram34_run16 := by decide +kernel

private def box5620_7_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram34_run16.bind (run row5620Orientation.signs 7 0x90a5904350a2a092a29192614031))).map Grid.toRows)
private def box5620_7_gram34_run24 : Option (Grid 12) := box5620_7_gram34_run24Rows.map Grid.ofRows
private theorem box5620_7_gram34_run24_eq : (box5620_7_gram34_run16.bind (run row5620Orientation.signs 7 0x90a5904350a2a092a29192614031)) = box5620_7_gram34_run24 := by decide +kernel

private theorem box5620_7_gram34_run : box5620_7_gram32_right.bind (run row5620Orientation.signs 31 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a193917371639261a697a397a097769390639043) = box5620_7_gram34_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a193917371639261a697a397a097769390639043 box5620_7_gram34_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a1939173 box5620_7_gram34_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a092 box5620_7_gram34_run16_eq (box5620_7_gram34_run24_eq)))

def box5620_7_gram34 : Tree 12 := .close 31 0x90a5904350a2a092a29192614031952121905120a295904395a250a2a0924391a2919261219051a9a176a193917371639261a697a397a097769390639043
private theorem box5620_7_gram34_checked : box5620_7_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram34_run (by decide +kernel)

def box5620_7_gram32 : Tree 12 := .split 4 0x4031439191737163 3 9 (-187063097884383) box5620_7_gram33 box5620_7_gram34
private theorem box5620_7_gram32_checked : box5620_7_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram32_run box5620_7_gram32_left_eq box5620_7_gram32_right_eq box5620_7_gram33_checked box5620_7_gram34_checked

private def box5620_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram31_right.bind (run row5620Orientation.signs 8 0x4031a173716343919261a69776939173))).map Grid.toRows)
private def box5620_7_gram35_run0 : Option (Grid 12) := box5620_7_gram35_run0Rows.map Grid.ofRows
private theorem box5620_7_gram35_run0_eq : (box5620_7_gram31_right.bind (run row5620Orientation.signs 8 0x4031a173716343919261a69776939173)) = box5620_7_gram35_run0 := by decide +kernel

private theorem box5620_7_gram35_run : box5620_7_gram31_right.bind (run row5620Orientation.signs 8 0x4031a173716343919261a69776939173) = box5620_7_gram35_run0 :=
  box5620_7_gram35_run0_eq

private def box5620_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram35_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5620_7_gram35_left : Option (Grid 12) := box5620_7_gram35_leftRows.map Grid.ofRows
private theorem box5620_7_gram35_left_eq : splitChild? row5620Orientation.signs box5620_7_gram35_run0 0 0 3 9 (-187063097884383) false = box5620_7_gram35_left := by decide +kernel

private def box5620_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram35_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5620_7_gram35_right : Option (Grid 12) := box5620_7_gram35_rightRows.map Grid.ofRows
private theorem box5620_7_gram35_right_eq : splitChild? row5620Orientation.signs box5620_7_gram35_run0 0 0 3 9 (-187063097884383) true = box5620_7_gram35_right := by decide +kernel

private def box5620_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram35_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_7_gram36_run0 : Option (Grid 12) := box5620_7_gram36_run0Rows.map Grid.ofRows
private theorem box5620_7_gram36_run0_eq : (box5620_7_gram35_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_7_gram36_run0 := by decide +kernel

private theorem box5620_7_gram36_run : box5620_7_gram35_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_7_gram36_run0 :=
  box5620_7_gram36_run0_eq

def box5620_7_gram36 : Tree 12 := .close 1 0x9031
private theorem box5620_7_gram36_checked : box5620_7_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram36_run (by decide +kernel)

private def box5620_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram35_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043))).map Grid.toRows)
private def box5620_7_gram37_run0 : Option (Grid 12) := box5620_7_gram37_run0Rows.map Grid.ofRows
private theorem box5620_7_gram37_run0_eq : (box5620_7_gram35_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043)) = box5620_7_gram37_run0 := by decide +kernel

private def box5620_7_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram37_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a2919261))).map Grid.toRows)
private def box5620_7_gram37_run8 : Option (Grid 12) := box5620_7_gram37_run8Rows.map Grid.ofRows
private theorem box5620_7_gram37_run8_eq : (box5620_7_gram37_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a2919261)) = box5620_7_gram37_run8 := by decide +kernel

private def box5620_7_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram37_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a173))).map Grid.toRows)
private def box5620_7_gram37_run16 : Option (Grid 12) := box5620_7_gram37_run16Rows.map Grid.ofRows
private theorem box5620_7_gram37_run16_eq : (box5620_7_gram37_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290219072a9a193a173)) = box5620_7_gram37_run16 := by decide +kernel

private def box5620_7_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram37_run16.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_7_gram37_run24 : Option (Grid 12) := box5620_7_gram37_run24Rows.map Grid.ofRows
private theorem box5620_7_gram37_run24_eq : (box5620_7_gram37_run16.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_7_gram37_run24 := by decide +kernel

private theorem box5620_7_gram37_run : box5620_7_gram35_right.bind (run row5620Orientation.signs 26 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043) = box5620_7_gram37_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043 box5620_7_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a2919261 box5620_7_gram37_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a29595a2a29175907290219072a9a193a173 box5620_7_gram37_run16_eq (box5620_7_gram37_run24_eq)))

def box5620_7_gram37 : Tree 12 := .close 26 0x72a5a29595a2a29175907290219072a9a193a1737163904395a250a2a0924391a29192612190a397a097a1767693917390639043
private theorem box5620_7_gram37_checked : box5620_7_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram37_run (by decide +kernel)

def box5620_7_gram35 : Tree 12 := .split 8 0x4031a173716343919261a69776939173 3 9 (-187063097884383) box5620_7_gram36 box5620_7_gram37
private theorem box5620_7_gram35_checked : box5620_7_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram35_run box5620_7_gram35_left_eq box5620_7_gram35_right_eq box5620_7_gram36_checked box5620_7_gram37_checked

def box5620_7_gram31 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-137144582048528) box5620_7_gram32 box5620_7_gram35
private theorem box5620_7_gram31_checked : box5620_7_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram31_run box5620_7_gram31_left_eq box5620_7_gram31_right_eq box5620_7_gram32_checked box5620_7_gram35_checked

private def box5620_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram30_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_7_gram38_run0 : Option (Grid 12) := box5620_7_gram38_run0Rows.map Grid.ofRows
private theorem box5620_7_gram38_run0_eq : (box5620_7_gram30_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_7_gram38_run0 := by decide +kernel

private theorem box5620_7_gram38_run : box5620_7_gram30_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_7_gram38_run0 :=
  box5620_7_gram38_run0_eq

private def box5620_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram38_run0 0 0 7 9 (-137144582048528) false).map Grid.toRows)
private def box5620_7_gram38_left : Option (Grid 12) := box5620_7_gram38_leftRows.map Grid.ofRows
private theorem box5620_7_gram38_left_eq : splitChild? row5620Orientation.signs box5620_7_gram38_run0 0 0 7 9 (-137144582048528) false = box5620_7_gram38_left := by decide +kernel

private def box5620_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram38_run0 0 0 7 9 (-137144582048528) true).map Grid.toRows)
private def box5620_7_gram38_right : Option (Grid 12) := box5620_7_gram38_rightRows.map Grid.ofRows
private theorem box5620_7_gram38_right_eq : splitChild? row5620Orientation.signs box5620_7_gram38_run0 0 0 7 9 (-137144582048528) true = box5620_7_gram38_right := by decide +kernel

private def box5620_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram38_left.bind (run row5620Orientation.signs 2 0xa697a397))).map Grid.toRows)
private def box5620_7_gram39_run0 : Option (Grid 12) := box5620_7_gram39_run0Rows.map Grid.ofRows
private theorem box5620_7_gram39_run0_eq : (box5620_7_gram38_left.bind (run row5620Orientation.signs 2 0xa697a397)) = box5620_7_gram39_run0 := by decide +kernel

private theorem box5620_7_gram39_run : box5620_7_gram38_left.bind (run row5620Orientation.signs 2 0xa697a397) = box5620_7_gram39_run0 :=
  box5620_7_gram39_run0_eq

private def box5620_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram39_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram39_left : Option (Grid 12) := box5620_7_gram39_leftRows.map Grid.ofRows
private theorem box5620_7_gram39_left_eq : splitChild? row5620Orientation.signs box5620_7_gram39_run0 0 0 1 9 (42544628525603) false = box5620_7_gram39_left := by decide +kernel

private def box5620_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram39_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram39_right : Option (Grid 12) := box5620_7_gram39_rightRows.map Grid.ofRows
private theorem box5620_7_gram39_right_eq : splitChild? row5620Orientation.signs box5620_7_gram39_run0 0 0 1 9 (42544628525603) true = box5620_7_gram39_right := by decide +kernel

private def box5620_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram39_left.bind (run row5620Orientation.signs 2 0x65929261))).map Grid.toRows)
private def box5620_7_gram40_run0 : Option (Grid 12) := box5620_7_gram40_run0Rows.map Grid.ofRows
private theorem box5620_7_gram40_run0_eq : (box5620_7_gram39_left.bind (run row5620Orientation.signs 2 0x65929261)) = box5620_7_gram40_run0 := by decide +kernel

private theorem box5620_7_gram40_run : box5620_7_gram39_left.bind (run row5620Orientation.signs 2 0x65929261) = box5620_7_gram40_run0 :=
  box5620_7_gram40_run0_eq

private def box5620_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram40_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram40_left : Option (Grid 12) := box5620_7_gram40_leftRows.map Grid.ofRows
private theorem box5620_7_gram40_left_eq : splitChild? row5620Orientation.signs box5620_7_gram40_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram40_left := by decide +kernel

private def box5620_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram40_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram40_right : Option (Grid 12) := box5620_7_gram40_rightRows.map Grid.ofRows
private theorem box5620_7_gram40_right_eq : splitChild? row5620Orientation.signs box5620_7_gram40_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram40_right := by decide +kernel

private def box5620_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram40_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032a291926132613210a176a693716321907693a1939063))).map Grid.toRows)
private def box5620_7_gram41_run0 : Option (Grid 12) := box5620_7_gram41_run0Rows.map Grid.ofRows
private theorem box5620_7_gram41_run0_eq : (box5620_7_gram40_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032a291926132613210a176a693716321907693a1939063)) = box5620_7_gram41_run0 := by decide +kernel

private def box5620_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram41_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032a29192613261))).map Grid.toRows)
private def box5620_7_gram41_run8 : Option (Grid 12) := box5620_7_gram41_run8Rows.map Grid.ofRows
private theorem box5620_7_gram41_run8_eq : (box5620_7_gram41_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032a29192613261)) = box5620_7_gram41_run8 := by decide +kernel

private def box5620_7_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram41_run8.bind (run row5620Orientation.signs 3 0x92a5a2919521))).map Grid.toRows)
private def box5620_7_gram41_run16 : Option (Grid 12) := box5620_7_gram41_run16Rows.map Grid.ofRows
private theorem box5620_7_gram41_run16_eq : (box5620_7_gram41_run8.bind (run row5620Orientation.signs 3 0x92a5a2919521)) = box5620_7_gram41_run16 := by decide +kernel

private theorem box5620_7_gram41_run : box5620_7_gram40_left.bind (run row5620Orientation.signs 19 0x92a5a2919521512051a95062a1326032a291926132613210a176a693716321907693a1939063) = box5620_7_gram41_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x92a5a2919521512051a95062a1326032a291926132613210a176a693716321907693a1939063 box5620_7_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x92a5a2919521512051a95062a1326032a29192613261 box5620_7_gram41_run8_eq (box5620_7_gram41_run16_eq))

def box5620_7_gram41 : Tree 12 := .close 19 0x92a5a2919521512051a95062a1326032a291926132613210a176a693716321907693a1939063
private theorem box5620_7_gram41_checked : box5620_7_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram41_run (by decide +kernel)

private def box5620_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram40_right.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397a097a2932193a0639063603232919031))).map Grid.toRows)
private def box5620_7_gram42_run0 : Option (Grid 12) := box5620_7_gram42_run0Rows.map Grid.ofRows
private theorem box5620_7_gram42_run0_eq : (box5620_7_gram40_right.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397a097a2932193a0639063603232919031)) = box5620_7_gram42_run0 := by decide +kernel

private def box5620_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram42_run0.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397))).map Grid.toRows)
private def box5620_7_gram42_run8 : Option (Grid 12) := box5620_7_gram42_run8Rows.map Grid.ofRows
private theorem box5620_7_gram42_run8_eq : (box5620_7_gram42_run0.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397)) = box5620_7_gram42_run8 := by decide +kernel

private def box5620_7_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram42_run8.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062))).map Grid.toRows)
private def box5620_7_gram42_run16 : Option (Grid 12) := box5620_7_gram42_run16Rows.map Grid.ofRows
private theorem box5620_7_gram42_run16_eq : (box5620_7_gram42_run8.bind (run row5620Orientation.signs 8 0xa291a2519231a19051905120321051a9906395a2a0925062)) = box5620_7_gram42_run16 := by decide +kernel

private def box5620_7_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram42_run16.bind (run row5620Orientation.signs 4 0xa291a2519231a190))).map Grid.toRows)
private def box5620_7_gram42_run24 : Option (Grid 12) := box5620_7_gram42_run24Rows.map Grid.ofRows
private theorem box5620_7_gram42_run24_eq : (box5620_7_gram42_run16.bind (run row5620Orientation.signs 4 0xa291a2519231a190)) = box5620_7_gram42_run24 := by decide +kernel

private theorem box5620_7_gram42_run : box5620_7_gram40_right.bind (run row5620Orientation.signs 28 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397a097a2932193a0639063603232919031) = box5620_7_gram42_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397a097a2932193a0639063603232919031 box5620_7_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 12 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397 box5620_7_gram42_run8_eq (run_from_eq row5620Orientation.signs 8 4 0xa291a2519231a19051905120321051a9906395a2a0925062 box5620_7_gram42_run16_eq (box5620_7_gram42_run24_eq)))

def box5620_7_gram42 : Tree 12 := .close 28 0xa291a2519231a19051905120321051a9906395a2a0925062a132603232912130a12092103210a397a097a2932193a0639063603232919031
private theorem box5620_7_gram42_checked : box5620_7_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram42_run (by decide +kernel)

def box5620_7_gram40 : Tree 12 := .split 2 0x65929261 3 9 (-147702552865197) box5620_7_gram41 box5620_7_gram42
private theorem box5620_7_gram40_checked : box5620_7_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram40_run box5620_7_gram40_left_eq box5620_7_gram40_right_eq box5620_7_gram41_checked box5620_7_gram42_checked

private def box5620_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram39_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_7_gram43_run0 : Option (Grid 12) := box5620_7_gram43_run0Rows.map Grid.ofRows
private theorem box5620_7_gram43_run0_eq : (box5620_7_gram39_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_7_gram43_run0 := by decide +kernel

private theorem box5620_7_gram43_run : box5620_7_gram39_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_7_gram43_run0 :=
  box5620_7_gram43_run0_eq

private def box5620_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram43_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram43_left : Option (Grid 12) := box5620_7_gram43_leftRows.map Grid.ofRows
private theorem box5620_7_gram43_left_eq : splitChild? row5620Orientation.signs box5620_7_gram43_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram43_left := by decide +kernel

private def box5620_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram43_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram43_right : Option (Grid 12) := box5620_7_gram43_rightRows.map Grid.ofRows
private theorem box5620_7_gram43_right_eq : splitChild? row5620Orientation.signs box5620_7_gram43_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram43_right := by decide +kernel

private def box5620_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram43_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094a6937693a19390639843439140919031))).map Grid.toRows)
private def box5620_7_gram44_run0 : Option (Grid 12) := box5620_7_gram44_run0Rows.map Grid.ofRows
private theorem box5620_7_gram44_run0_eq : (box5620_7_gram43_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094a6937693a19390639843439140919031)) = box5620_7_gram44_run0 := by decide +kernel

private def box5620_7_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram44_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094))).map Grid.toRows)
private def box5620_7_gram44_run8 : Option (Grid 12) := box5620_7_gram44_run8Rows.map Grid.ofRows
private theorem box5620_7_gram44_run8_eq : (box5620_7_gram44_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094)) = box5620_7_gram44_run8 := by decide +kernel

private def box5620_7_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram44_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a17671638043))).map Grid.toRows)
private def box5620_7_gram44_run16 : Option (Grid 12) := box5620_7_gram44_run16Rows.map Grid.ofRows
private theorem box5620_7_gram44_run16_eq : (box5620_7_gram44_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a17671638043)) = box5620_7_gram44_run16 := by decide +kernel

private def box5620_7_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram44_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a291))).map Grid.toRows)
private def box5620_7_gram44_run24 : Option (Grid 12) := box5620_7_gram44_run24Rows.map Grid.ofRows
private theorem box5620_7_gram44_run24_eq : (box5620_7_gram44_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a291)) = box5620_7_gram44_run24 := by decide +kernel

private def box5620_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram44_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2984142308130))).map Grid.toRows)
private def box5620_7_gram44_run32 : Option (Grid 12) := box5620_7_gram44_run32Rows.map Grid.ofRows
private theorem box5620_7_gram44_run32_eq : (box5620_7_gram44_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2984142308130)) = box5620_7_gram44_run32 := by decide +kernel

private def box5620_7_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram44_run32.bind (run row5620Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box5620_7_gram44_run40 : Option (Grid 12) := box5620_7_gram44_run40Rows.map Grid.ofRows
private theorem box5620_7_gram44_run40_eq : (box5620_7_gram44_run32.bind (run row5620Orientation.signs 2 0x321032a9)) = box5620_7_gram44_run40 := by decide +kernel

private theorem box5620_7_gram44_run : box5620_7_gram43_left.bind (run row5620Orientation.signs 42 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094a6937693a19390639843439140919031) = box5620_7_gram44_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094a6937693a19390639843439140919031 box5620_7_gram44_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094 box5620_7_gram44_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a17671638043 box5620_7_gram44_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a291 box5620_7_gram44_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x321032a99286a2952194428395a2984142308130 box5620_7_gram44_run32_eq (box5620_7_gram44_run40_eq)))))

def box5620_7_gram44 : Tree 12 := .close 42 0x321032a99286a2952194428395a298414230813032a983969286a295408395a28062a29182919841813042103210a176716380438062829142912190a397839681948094a6937693a19390639843439140919031
private theorem box5620_7_gram44_checked : box5620_7_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram44_run (by decide +kernel)

private def box5620_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram43_right.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162983282912130a39732968194a1939832))).map Grid.toRows)
private def box5620_7_gram45_run0 : Option (Grid 12) := box5620_7_gram45_run0Rows.map Grid.ofRows
private theorem box5620_7_gram45_run0_eq : (box5620_7_gram43_right.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162983282912130a39732968194a1939832)) = box5620_7_gram45_run0 := by decide +kernel

private def box5620_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram45_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162))).map Grid.toRows)
private def box5620_7_gram45_run8 : Option (Grid 12) := box5620_7_gram45_run8Rows.map Grid.ofRows
private theorem box5620_7_gram45_run8_eq : (box5620_7_gram45_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162)) = box5620_7_gram45_run8 := by decide +kernel

private def box5620_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram45_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2))).map Grid.toRows)
private def box5620_7_gram45_run16 : Option (Grid 12) := box5620_7_gram45_run16Rows.map Grid.ofRows
private theorem box5620_7_gram45_run16_eq : (box5620_7_gram45_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2)) = box5620_7_gram45_run16 := by decide +kernel

private def box5620_7_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram45_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a132603282919841))).map Grid.toRows)
private def box5620_7_gram45_run24 : Option (Grid 12) := box5620_7_gram45_run24Rows.map Grid.ofRows
private theorem box5620_7_gram45_run24_eq : (box5620_7_gram45_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a132603282919841)) = box5620_7_gram45_run24 := by decide +kernel

private def box5620_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram45_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295))).map Grid.toRows)
private def box5620_7_gram45_run32 : Option (Grid 12) := box5620_7_gram45_run32Rows.map Grid.ofRows
private theorem box5620_7_gram45_run32_eq : (box5620_7_gram45_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295)) = box5620_7_gram45_run32 := by decide +kernel

private def box5620_7_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram45_run32.bind (run row5620Orientation.signs 7 0x72a992a5a295a293729395a29521))).map Grid.toRows)
private def box5620_7_gram45_run40 : Option (Grid 12) := box5620_7_gram45_run40Rows.map Grid.ofRows
private theorem box5620_7_gram45_run40_eq : (box5620_7_gram45_run32.bind (run row5620Orientation.signs 7 0x72a992a5a295a293729395a29521)) = box5620_7_gram45_run40 := by decide +kernel

private theorem box5620_7_gram45_run : box5620_7_gram43_right.bind (run row5620Orientation.signs 47 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162983282912130a39732968194a1939832) = box5620_7_gram45_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162983282912130a39732968194a1939832 box5620_7_gram45_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162 box5620_7_gram45_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2 box5620_7_gram45_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a132603282919841 box5620_7_gram45_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295 box5620_7_gram45_run32_eq (box5620_7_gram45_run40_eq)))))

def box5620_7_gram45 : Tree 12 := .close 47 0x72a992a5a295a293729395a2952121305120321072a951a932969286a295a29395a250629832a1326032829198412130321032969286a2958194a29395a2816298328291984121303210a2938162983282912130a39732968194a1939832
private theorem box5620_7_gram45_checked : box5620_7_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram45_run (by decide +kernel)

def box5620_7_gram43 : Tree 12 := .split 2 0x82918194 3 9 (-147702552865197) box5620_7_gram44 box5620_7_gram45
private theorem box5620_7_gram43_checked : box5620_7_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram43_run box5620_7_gram43_left_eq box5620_7_gram43_right_eq box5620_7_gram44_checked box5620_7_gram45_checked

def box5620_7_gram39 : Tree 12 := .split 2 0xa697a397 1 9 (42544628525603) box5620_7_gram40 box5620_7_gram43
private theorem box5620_7_gram39_checked : box5620_7_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram39_run box5620_7_gram39_left_eq box5620_7_gram39_right_eq box5620_7_gram40_checked box5620_7_gram43_checked

private def box5620_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram38_right.bind (run row5620Orientation.signs 3 0xa697a3977693))).map Grid.toRows)
private def box5620_7_gram46_run0 : Option (Grid 12) := box5620_7_gram46_run0Rows.map Grid.ofRows
private theorem box5620_7_gram46_run0_eq : (box5620_7_gram38_right.bind (run row5620Orientation.signs 3 0xa697a3977693)) = box5620_7_gram46_run0 := by decide +kernel

private theorem box5620_7_gram46_run : box5620_7_gram38_right.bind (run row5620Orientation.signs 3 0xa697a3977693) = box5620_7_gram46_run0 :=
  box5620_7_gram46_run0_eq

private def box5620_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram46_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram46_left : Option (Grid 12) := box5620_7_gram46_leftRows.map Grid.ofRows
private theorem box5620_7_gram46_left_eq : splitChild? row5620Orientation.signs box5620_7_gram46_run0 0 0 1 9 (42544628525603) false = box5620_7_gram46_left := by decide +kernel

private def box5620_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram46_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram46_right : Option (Grid 12) := box5620_7_gram46_rightRows.map Grid.ofRows
private theorem box5620_7_gram46_right_eq : splitChild? row5620Orientation.signs box5620_7_gram46_run0 0 0 1 9 (42544628525603) true = box5620_7_gram46_right := by decide +kernel

private def box5620_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram46_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a291a1767196a173659292617190))).map Grid.toRows)
private def box5620_7_gram47_run0 : Option (Grid 12) := box5620_7_gram47_run0Rows.map Grid.ofRows
private theorem box5620_7_gram47_run0_eq : (box5620_7_gram46_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a291a1767196a173659292617190)) = box5620_7_gram47_run0 := by decide +kernel

private def box5620_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram47_run0.bind (run row5620Orientation.signs 2 0x95a2a295))).map Grid.toRows)
private def box5620_7_gram47_run8 : Option (Grid 12) := box5620_7_gram47_run8Rows.map Grid.ofRows
private theorem box5620_7_gram47_run8_eq : (box5620_7_gram47_run0.bind (run row5620Orientation.signs 2 0x95a2a295)) = box5620_7_gram47_run8 := by decide +kernel

private theorem box5620_7_gram47_run : box5620_7_gram46_left.bind (run row5620Orientation.signs 10 0x95a2a29595a2a291a1767196a173659292617190) = box5620_7_gram47_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x95a2a29595a2a291a1767196a173659292617190 box5620_7_gram47_run0_eq (box5620_7_gram47_run8_eq)

private def box5620_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram47_run8 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram47_left : Option (Grid 12) := box5620_7_gram47_leftRows.map Grid.ofRows
private theorem box5620_7_gram47_left_eq : splitChild? row5620Orientation.signs box5620_7_gram47_run8 0 0 3 9 (-147702552865197) false = box5620_7_gram47_left := by decide +kernel

private def box5620_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram47_run8 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram47_right : Option (Grid 12) := box5620_7_gram47_rightRows.map Grid.ofRows
private theorem box5620_7_gram47_right_eq : splitChild? row5620Orientation.signs box5620_7_gram47_run8 0 0 3 9 (-147702552865197) true = box5620_7_gram47_right := by decide +kernel

private def box5620_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram47_left.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176a295716395a22190a6977693a2939063))).map Grid.toRows)
private def box5620_7_gram48_run0 : Option (Grid 12) := box5620_7_gram48_run0Rows.map Grid.ofRows
private theorem box5620_7_gram48_run0_eq : (box5620_7_gram47_left.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176a295716395a22190a6977693a2939063)) = box5620_7_gram48_run0 := by decide +kernel

private def box5620_7_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram48_run0.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176))).map Grid.toRows)
private def box5620_7_gram48_run8 : Option (Grid 12) := box5620_7_gram48_run8Rows.map Grid.ofRows
private theorem box5620_7_gram48_run8_eq : (box5620_7_gram48_run0.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176)) = box5620_7_gram48_run8 := by decide +kernel

private def box5620_7_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram48_run8.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062))).map Grid.toRows)
private def box5620_7_gram48_run16 : Option (Grid 12) := box5620_7_gram48_run16Rows.map Grid.ofRows
private theorem box5620_7_gram48_run16_eq : (box5620_7_gram48_run8.bind (run row5620Orientation.signs 8 0x72a5a2957293a2917590906395a25062)) = box5620_7_gram48_run16 := by decide +kernel

private theorem box5620_7_gram48_run : box5620_7_gram47_left.bind (run row5620Orientation.signs 24 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176a295716395a22190a6977693a2939063) = box5620_7_gram48_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176a295716395a22190a6977693a2939063 box5620_7_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176 box5620_7_gram48_run8_eq (box5620_7_gram48_run16_eq))

def box5620_7_gram48 : Tree 12 := .close 24 0x72a5a2957293a2917590906395a25062a1326032a29192613261321072a9a176a295716395a22190a6977693a2939063
private theorem box5620_7_gram48_checked : box5620_7_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram48_run (by decide +kernel)

private def box5620_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram47_right.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a17676932193a06390635062603232919031))).map Grid.toRows)
private def box5620_7_gram49_run0 : Option (Grid 12) := box5620_7_gram49_run0Rows.map Grid.ofRows
private theorem box5620_7_gram49_run0_eq : (box5620_7_gram47_right.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a17676932193a06390635062603232919031)) = box5620_7_gram49_run0 := by decide +kernel

private def box5620_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram49_run0.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a176))).map Grid.toRows)
private def box5620_7_gram49_run8 : Option (Grid 12) := box5620_7_gram49_run8Rows.map Grid.ofRows
private theorem box5620_7_gram49_run8_eq : (box5620_7_gram49_run0.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a176)) = box5620_7_gram49_run8 := by decide +kernel

private def box5620_7_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram49_run8.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a291329193217590))).map Grid.toRows)
private def box5620_7_gram49_run16 : Option (Grid 12) := box5620_7_gram49_run16Rows.map Grid.ofRows
private theorem box5620_7_gram49_run16_eq : (box5620_7_gram49_run8.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295a2937293719395a2a291329193217590)) = box5620_7_gram49_run16 := by decide +kernel

private def box5620_7_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram49_run16.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295))).map Grid.toRows)
private def box5620_7_gram49_run24 : Option (Grid 12) := box5620_7_gram49_run24Rows.map Grid.ofRows
private theorem box5620_7_gram49_run24_eq : (box5620_7_gram49_run16.bind (run row5620Orientation.signs 8 0x97329231723193212130321072a992a772a5a295)) = box5620_7_gram49_run24 := by decide +kernel

private def box5620_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram49_run24.bind (run row5620Orientation.signs 2 0x97329231))).map Grid.toRows)
private def box5620_7_gram49_run32 : Option (Grid 12) := box5620_7_gram49_run32Rows.map Grid.ofRows
private theorem box5620_7_gram49_run32_eq : (box5620_7_gram49_run24.bind (run row5620Orientation.signs 2 0x97329231)) = box5620_7_gram49_run32 := by decide +kernel

private theorem box5620_7_gram49_run : box5620_7_gram47_right.bind (run row5620Orientation.signs 34 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a17676932193a06390635062603232919031) = box5620_7_gram49_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a17676932193a06390635062603232919031 box5620_7_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a176 box5620_7_gram49_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x97329231723193212130321072a992a772a5a295a2937293719395a2a291329193217590 box5620_7_gram49_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x97329231723193212130321072a992a772a5a295 box5620_7_gram49_run24_eq (box5620_7_gram49_run32_eq))))

def box5620_7_gram49 : Tree 12 := .close 34 0x97329231723193212130321072a992a772a5a295a2937293719395a2a29132919321759071902130a12092103210a397a097a17676932193a06390635062603232919031
private theorem box5620_7_gram49_checked : box5620_7_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram49_run (by decide +kernel)

def box5620_7_gram47 : Tree 12 := .split 10 0x95a2a29595a2a291a1767196a173659292617190 3 9 (-147702552865197) box5620_7_gram48 box5620_7_gram49
private theorem box5620_7_gram47_checked : box5620_7_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram47_run box5620_7_gram47_left_eq box5620_7_gram47_right_eq box5620_7_gram48_checked box5620_7_gram49_checked

private def box5620_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram46_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_7_gram50_run0 : Option (Grid 12) := box5620_7_gram50_run0Rows.map Grid.ofRows
private theorem box5620_7_gram50_run0_eq : (box5620_7_gram46_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_7_gram50_run0 := by decide +kernel

private theorem box5620_7_gram50_run : box5620_7_gram46_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_7_gram50_run0 :=
  box5620_7_gram50_run0_eq

private def box5620_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram50_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram50_left : Option (Grid 12) := box5620_7_gram50_leftRows.map Grid.ofRows
private theorem box5620_7_gram50_left_eq : splitChild? row5620Orientation.signs box5620_7_gram50_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram50_left := by decide +kernel

private def box5620_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram50_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram50_right : Option (Grid 12) := box5620_7_gram50_rightRows.map Grid.ofRows
private theorem box5620_7_gram50_right_eq : splitChild? row5620Orientation.signs box5620_7_gram50_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram50_right := by decide +kernel

private def box5620_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram50_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a3978396819480947693a293a19390639843439140919031))).map Grid.toRows)
private def box5620_7_gram51_run0 : Option (Grid 12) := box5620_7_gram51_run0Rows.map Grid.ofRows
private theorem box5620_7_gram51_run0_eq : (box5620_7_gram50_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a3978396819480947693a293a19390639843439140919031)) = box5620_7_gram51_run0 := by decide +kernel

private def box5620_7_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram51_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a397839681948094))).map Grid.toRows)
private def box5620_7_gram51_run8 : Option (Grid 12) := box5620_7_gram51_run8Rows.map Grid.ofRows
private theorem box5620_7_gram51_run8_eq : (box5620_7_gram51_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a397839681948094)) = box5620_7_gram51_run8 := by decide +kernel

private def box5620_7_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram51_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a17671638043))).map Grid.toRows)
private def box5620_7_gram51_run16 : Option (Grid 12) := box5620_7_gram51_run16Rows.map Grid.ofRows
private theorem box5620_7_gram51_run16_eq : (box5620_7_gram51_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a17671638043)) = box5620_7_gram51_run16 := by decide +kernel

private def box5620_7_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram51_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a2958062))).map Grid.toRows)
private def box5620_7_gram51_run24 : Option (Grid 12) := box5620_7_gram51_run24Rows.map Grid.ofRows
private theorem box5620_7_gram51_run24_eq : (box5620_7_gram51_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a2958062)) = box5620_7_gram51_run24 := by decide +kernel

private def box5620_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram51_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261))).map Grid.toRows)
private def box5620_7_gram51_run32 : Option (Grid 12) := box5620_7_gram51_run32Rows.map Grid.ofRows
private theorem box5620_7_gram51_run32_eq : (box5620_7_gram51_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142913261)) = box5620_7_gram51_run32 := by decide +kernel

private def box5620_7_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram51_run32.bind (run row5620Orientation.signs 3 0x321032a99286))).map Grid.toRows)
private def box5620_7_gram51_run40 : Option (Grid 12) := box5620_7_gram51_run40Rows.map Grid.ofRows
private theorem box5620_7_gram51_run40_eq : (box5620_7_gram51_run32.bind (run row5620Orientation.signs 3 0x321032a99286)) = box5620_7_gram51_run40 := by decide +kernel

private theorem box5620_7_gram51_run : box5620_7_gram50_left.bind (run row5620Orientation.signs 43 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a3978396819480947693a293a19390639843439140919031) = box5620_7_gram51_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a3978396819480947693a293a19390639843439140919031 box5620_7_gram51_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a397839681948094 box5620_7_gram51_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a17671638043 box5620_7_gram51_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a2958062 box5620_7_gram51_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x321032a99286a2952194428395a2a291829142913261 box5620_7_gram51_run32_eq (box5620_7_gram51_run40_eq)))))

def box5620_7_gram51 : Tree 12 := .close 43 0x321032a99286a2952194428395a2a291829142913261984142902190813083969286a295806282919841803181303210a1767163804395a2806282912190a3978396819480947693a293a19390639843439140919031
private theorem box5620_7_gram51_checked : box5620_7_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram51_run (by decide +kernel)

private def box5620_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram50_right.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832))).map Grid.toRows)
private def box5620_7_gram52_run0 : Option (Grid 12) := box5620_7_gram52_run0Rows.map Grid.ofRows
private theorem box5620_7_gram52_run0_eq : (box5620_7_gram50_right.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832)) = box5620_7_gram52_run0 := by decide +kernel

private def box5620_7_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram52_run0.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210))).map Grid.toRows)
private def box5620_7_gram52_run8 : Option (Grid 12) := box5620_7_gram52_run8Rows.map Grid.ofRows
private theorem box5620_7_gram52_run8_eq : (box5620_7_gram52_run0.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210)) = box5620_7_gram52_run8 := by decide +kernel

private def box5620_7_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram52_run8.bind (run row5620Orientation.signs 8 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296))).map Grid.toRows)
private def box5620_7_gram52_run16 : Option (Grid 12) := box5620_7_gram52_run16Rows.map Grid.ofRows
private theorem box5620_7_gram52_run16_eq : (box5620_7_gram52_run8.bind (run row5620Orientation.signs 8 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296)) = box5620_7_gram52_run16 := by decide +kernel

private def box5620_7_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram52_run16.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062))).map Grid.toRows)
private def box5620_7_gram52_run24 : Option (Grid 12) := box5620_7_gram52_run24Rows.map Grid.ofRows
private theorem box5620_7_gram52_run24_eq : (box5620_7_gram52_run16.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062)) = box5620_7_gram52_run24 := by decide +kernel

private def box5620_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram52_run24.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031))).map Grid.toRows)
private def box5620_7_gram52_run32 : Option (Grid 12) := box5620_7_gram52_run32Rows.map Grid.ofRows
private theorem box5620_7_gram52_run32_eq : (box5620_7_gram52_run24.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031)) = box5620_7_gram52_run32 := by decide +kernel

private def box5620_7_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram52_run32.bind (run row5620Orientation.signs 4 0x9281984181302130))).map Grid.toRows)
private def box5620_7_gram52_run40 : Option (Grid 12) := box5620_7_gram52_run40Rows.map Grid.ofRows
private theorem box5620_7_gram52_run40_eq : (box5620_7_gram52_run32.bind (run row5620Orientation.signs 4 0x9281984181302130)) = box5620_7_gram52_run40 := by decide +kernel

private theorem box5620_7_gram52_run : box5620_7_gram50_right.bind (run row5620Orientation.signs 44 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832) = box5620_7_gram52_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832 box5620_7_gram52_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210 box5620_7_gram52_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296 box5620_7_gram52_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062 box5620_7_gram52_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x928198418130213083963296928681948062829198418031 box5620_7_gram52_run32_eq (box5620_7_gram52_run40_eq)))))

def box5620_7_gram52 : Tree 12 := .close 44 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832
private theorem box5620_7_gram52_checked : box5620_7_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram52_run (by decide +kernel)

def box5620_7_gram50 : Tree 12 := .split 2 0x82918194 3 9 (-147702552865197) box5620_7_gram51 box5620_7_gram52
private theorem box5620_7_gram50_checked : box5620_7_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram50_run box5620_7_gram50_left_eq box5620_7_gram50_right_eq box5620_7_gram51_checked box5620_7_gram52_checked

def box5620_7_gram46 : Tree 12 := .split 3 0xa697a3977693 1 9 (42544628525603) box5620_7_gram47 box5620_7_gram50
private theorem box5620_7_gram46_checked : box5620_7_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram46_run box5620_7_gram46_left_eq box5620_7_gram46_right_eq box5620_7_gram47_checked box5620_7_gram50_checked

def box5620_7_gram38 : Tree 12 := .split 1 0x9063 7 9 (-137144582048528) box5620_7_gram39 box5620_7_gram46
private theorem box5620_7_gram38_checked : box5620_7_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram38_run box5620_7_gram38_left_eq box5620_7_gram38_right_eq box5620_7_gram39_checked box5620_7_gram46_checked

def box5620_7_gram30 : Tree 12 := .split 0 0x0 3 9 (-167382825374790) box5620_7_gram31 box5620_7_gram38
private theorem box5620_7_gram30_checked : box5620_7_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram30_run box5620_7_gram30_left_eq box5620_7_gram30_right_eq box5620_7_gram31_checked box5620_7_gram38_checked

private def box5620_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram29_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_7_gram53_run0 : Option (Grid 12) := box5620_7_gram53_run0Rows.map Grid.ofRows
private theorem box5620_7_gram53_run0_eq : (box5620_7_gram29_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321)) = box5620_7_gram53_run0 := by decide +kernel

private def box5620_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram53_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031))).map Grid.toRows)
private def box5620_7_gram53_run8 : Option (Grid 12) := box5620_7_gram53_run8Rows.map Grid.ofRows
private theorem box5620_7_gram53_run8_eq : (box5620_7_gram53_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031)) = box5620_7_gram53_run8 := by decide +kernel

private def box5620_7_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram53_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210))).map Grid.toRows)
private def box5620_7_gram53_run16 : Option (Grid 12) := box5620_7_gram53_run16Rows.map Grid.ofRows
private theorem box5620_7_gram53_run16_eq : (box5620_7_gram53_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210)) = box5620_7_gram53_run16 := by decide +kernel

private def box5620_7_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram53_run16.bind (run row5620Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5620_7_gram53_run24 : Option (Grid 12) := box5620_7_gram53_run24Rows.map Grid.ofRows
private theorem box5620_7_gram53_run24_eq : (box5620_7_gram53_run16.bind (run row5620Orientation.signs 1 0x9362)) = box5620_7_gram53_run24 := by decide +kernel

private theorem box5620_7_gram53_run : box5620_7_gram29_right.bind (run row5620Orientation.signs 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321) = box5620_7_gram53_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321 box5620_7_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x93629281326198419821932181302130321083969286218681948062829198418031 box5620_7_gram53_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x936292813261984198219321813021303210 box5620_7_gram53_run16_eq (box5620_7_gram53_run24_eq)))

def box5620_7_gram53 : Tree 12 := .close 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321
private theorem box5620_7_gram53_checked : box5620_7_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram53_run (by decide +kernel)

def box5620_7_gram29 : Tree 12 := .split 0 0x0 1 9 (63942655578427) box5620_7_gram30 box5620_7_gram53
theorem box5620_7_gram29_checked : box5620_7_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram29_run box5620_7_gram29_left_eq box5620_7_gram29_right_eq box5620_7_gram30_checked box5620_7_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
