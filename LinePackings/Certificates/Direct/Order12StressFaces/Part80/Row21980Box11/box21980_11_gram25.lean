module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210))).map Grid.toRows)
private def box21980_11_gram25_run0 : Option (Grid 12) := box21980_11_gram25_run0Rows.map Grid.ofRows
private theorem box21980_11_gram25_run0_eq : (box21980_11_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210)) = box21980_11_gram25_run0 := by decide +kernel

private theorem box21980_11_gram25_run : box21980_11_gram1_right.bind (run row21980Orientation.signs 6 0x543243212130321021303210) = box21980_11_gram25_run0 :=
  box21980_11_gram25_run0_eq

private def box21980_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram25_run0 0 0 1 6 (-122375797778643) false).map Grid.toRows)
private def box21980_11_gram25_left : Option (Grid 12) := box21980_11_gram25_leftRows.map Grid.ofRows
private theorem box21980_11_gram25_left_eq : splitChild? row21980Orientation.signs box21980_11_gram25_run0 0 0 1 6 (-122375797778643) false = box21980_11_gram25_left := by decide +kernel

private def box21980_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram25_run0 0 0 1 6 (-122375797778643) true).map Grid.toRows)
private def box21980_11_gram25_right : Option (Grid 12) := box21980_11_gram25_rightRows.map Grid.ofRows
private theorem box21980_11_gram25_right_eq : splitChild? row21980Orientation.signs box21980_11_gram25_run0 0 0 1 6 (-122375797778643) true = box21980_11_gram25_right := by decide +kernel

private def box21980_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram25_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_11_gram26_run0 : Option (Grid 12) := box21980_11_gram26_run0Rows.map Grid.ofRows
private theorem box21980_11_gram26_run0_eq : (box21980_11_gram25_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_11_gram26_run0 := by decide +kernel

private theorem box21980_11_gram26_run : box21980_11_gram25_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_11_gram26_run0 :=
  box21980_11_gram26_run0_eq

def box21980_11_gram26 : Tree 12 := .close 1 0x6021
private theorem box21980_11_gram26_checked : box21980_11_gram26.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram26_run (by decide +kernel)

private theorem box21980_11_gram27_run : box21980_11_gram25_right.bind (run row21980Orientation.signs 0 0x0) = box21980_11_gram25_right :=
  run_from_zero row21980Orientation.signs 0 box21980_11_gram25_right

private def box21980_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram25_right 0 0 1 6 (-108572898986987) false).map Grid.toRows)
private def box21980_11_gram27_left : Option (Grid 12) := box21980_11_gram27_leftRows.map Grid.ofRows
private theorem box21980_11_gram27_left_eq : splitChild? row21980Orientation.signs box21980_11_gram25_right 0 0 1 6 (-108572898986987) false = box21980_11_gram27_left := by decide +kernel

private def box21980_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram25_right 0 0 1 6 (-108572898986987) true).map Grid.toRows)
private def box21980_11_gram27_right : Option (Grid 12) := box21980_11_gram27_rightRows.map Grid.ofRows
private theorem box21980_11_gram27_right_eq : splitChild? row21980Orientation.signs box21980_11_gram25_right 0 0 1 6 (-108572898986987) true = box21980_11_gram27_right := by decide +kernel

private theorem box21980_11_gram28_run : box21980_11_gram27_left.bind (run row21980Orientation.signs 0 0x0) = box21980_11_gram27_left :=
  run_from_zero row21980Orientation.signs 0 box21980_11_gram27_left

private def box21980_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram27_left 0 0 1 2 (97394315974148) false).map Grid.toRows)
private def box21980_11_gram28_left : Option (Grid 12) := box21980_11_gram28_leftRows.map Grid.ofRows
private theorem box21980_11_gram28_left_eq : splitChild? row21980Orientation.signs box21980_11_gram27_left 0 0 1 2 (97394315974148) false = box21980_11_gram28_left := by decide +kernel

private def box21980_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram27_left 0 0 1 2 (97394315974148) true).map Grid.toRows)
private def box21980_11_gram28_right : Option (Grid 12) := box21980_11_gram28_rightRows.map Grid.ofRows
private theorem box21980_11_gram28_right_eq : splitChild? row21980Orientation.signs box21980_11_gram27_left 0 0 1 2 (97394315974148) true = box21980_11_gram28_right := by decide +kernel

private def box21980_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram28_left.bind (run row21980Orientation.signs 6 0xa13254216321532150213210))).map Grid.toRows)
private def box21980_11_gram29_run0 : Option (Grid 12) := box21980_11_gram29_run0Rows.map Grid.ofRows
private theorem box21980_11_gram29_run0_eq : (box21980_11_gram28_left.bind (run row21980Orientation.signs 6 0xa13254216321532150213210)) = box21980_11_gram29_run0 := by decide +kernel

private theorem box21980_11_gram29_run : box21980_11_gram28_left.bind (run row21980Orientation.signs 6 0xa13254216321532150213210) = box21980_11_gram29_run0 :=
  box21980_11_gram29_run0_eq

private def box21980_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram29_run0 0 0 1 6 (-115474348382815) false).map Grid.toRows)
private def box21980_11_gram29_left : Option (Grid 12) := box21980_11_gram29_leftRows.map Grid.ofRows
private theorem box21980_11_gram29_left_eq : splitChild? row21980Orientation.signs box21980_11_gram29_run0 0 0 1 6 (-115474348382815) false = box21980_11_gram29_left := by decide +kernel

private def box21980_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram29_run0 0 0 1 6 (-115474348382815) true).map Grid.toRows)
private def box21980_11_gram29_right : Option (Grid 12) := box21980_11_gram29_rightRows.map Grid.ofRows
private theorem box21980_11_gram29_right_eq : splitChild? row21980Orientation.signs box21980_11_gram29_run0 0 0 1 6 (-115474348382815) true = box21980_11_gram29_right := by decide +kernel

private def box21980_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram29_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_11_gram30_run0 : Option (Grid 12) := box21980_11_gram30_run0Rows.map Grid.ofRows
private theorem box21980_11_gram30_run0_eq : (box21980_11_gram29_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_11_gram30_run0 := by decide +kernel

private theorem box21980_11_gram30_run : box21980_11_gram29_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_11_gram30_run0 :=
  box21980_11_gram30_run0_eq

def box21980_11_gram30 : Tree 12 := .close 1 0x6021
private theorem box21980_11_gram30_checked : box21980_11_gram30.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram30_run (by decide +kernel)

private def box21980_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram29_right.bind (run row21980Orientation.signs 18 0xb641b1a5a1659043653243616031946063b9b352b2514051b641b4a5b1a5a16554616521))).map Grid.toRows)
private def box21980_11_gram31_run0 : Option (Grid 12) := box21980_11_gram31_run0Rows.map Grid.ofRows
private theorem box21980_11_gram31_run0_eq : (box21980_11_gram29_right.bind (run row21980Orientation.signs 18 0xb641b1a5a1659043653243616031946063b9b352b2514051b641b4a5b1a5a16554616521)) = box21980_11_gram31_run0 := by decide +kernel

private theorem box21980_11_gram31_run : box21980_11_gram29_right.bind (run row21980Orientation.signs 18 0xb641b1a5a1659043653243616031946063b9b352b2514051b641b4a5b1a5a16554616521) = box21980_11_gram31_run0 :=
  box21980_11_gram31_run0_eq

private def box21980_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram31_run0 0 0 1 2 (92404074395312) false).map Grid.toRows)
private def box21980_11_gram31_left : Option (Grid 12) := box21980_11_gram31_leftRows.map Grid.ofRows
private theorem box21980_11_gram31_left_eq : splitChild? row21980Orientation.signs box21980_11_gram31_run0 0 0 1 2 (92404074395312) false = box21980_11_gram31_left := by decide +kernel

private def box21980_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram31_run0 0 0 1 2 (92404074395312) true).map Grid.toRows)
private def box21980_11_gram31_right : Option (Grid 12) := box21980_11_gram31_rightRows.map Grid.ofRows
private theorem box21980_11_gram31_right_eq : splitChild? row21980Orientation.signs box21980_11_gram31_run0 0 0 1 2 (92404074395312) true = box21980_11_gram31_right := by decide +kernel

private def box21980_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram31_left.bind (run row21980Orientation.signs 32 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690946063b9b296b065b693926392439043b35265324361b251b64143219460923063b9b4a5b1a59043b352a152a1324261b2514051542163215321502194603210))).map Grid.toRows)
private def box21980_11_gram32_run0 : Option (Grid 12) := box21980_11_gram32_run0Rows.map Grid.ofRows
private theorem box21980_11_gram32_run0_eq : (box21980_11_gram31_left.bind (run row21980Orientation.signs 32 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690946063b9b296b065b693926392439043b35265324361b251b64143219460923063b9b4a5b1a59043b352a152a1324261b2514051542163215321502194603210)) = box21980_11_gram32_run0 := by decide +kernel

private def box21980_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram32_run0.bind (run row21980Orientation.signs 22 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690))).map Grid.toRows)
private def box21980_11_gram32_run32 : Option (Grid 12) := box21980_11_gram32_run32Rows.map Grid.ofRows
private theorem box21980_11_gram32_run32_eq : (box21980_11_gram32_run0.bind (run row21980Orientation.signs 22 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690)) = box21980_11_gram32_run32 := by decide +kernel

private theorem box21980_11_gram32_run : box21980_11_gram31_left.bind (run row21980Orientation.signs 54 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690946063b9b296b065b693926392439043b35265324361b251b64143219460923063b9b4a5b1a59043b352a152a1324261b2514051542163215321502194603210) = box21980_11_gram32_run32 :=
  run_from_eq row21980Orientation.signs 32 22 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690946063b9b296b065b693926392439043b35265324361b251b64143219460923063b9b4a5b1a59043b352a152a1324261b2514051542163215321502194603210 box21980_11_gram32_run0_eq (box21980_11_gram32_run32_eq)

def box21980_11_gram32 : Tree 12 := .close 54 0x60b5b094904343614051543194b0b690b490946063b9b4a5b065b0949043b352653243614051543194b0b690946063b9b296b065b693926392439043b35265324361b251b64143219460923063b9b4a5b1a59043b352a152a1324261b2514051542163215321502194603210
private theorem box21980_11_gram32_checked : box21980_11_gram32.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram32_run (by decide +kernel)

private def box21980_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram31_right.bind (run row21980Orientation.signs 10 0x61b9b1a5a165b6939163b3526521632153213210))).map Grid.toRows)
private def box21980_11_gram33_run0 : Option (Grid 12) := box21980_11_gram33_run0Rows.map Grid.ofRows
private theorem box21980_11_gram33_run0_eq : (box21980_11_gram31_right.bind (run row21980Orientation.signs 10 0x61b9b1a5a165b6939163b3526521632153213210)) = box21980_11_gram33_run0 := by decide +kernel

private theorem box21980_11_gram33_run : box21980_11_gram31_right.bind (run row21980Orientation.signs 10 0x61b9b1a5a165b6939163b3526521632153213210) = box21980_11_gram33_run0 :=
  box21980_11_gram33_run0_eq

def box21980_11_gram33 : Tree 12 := .close 10 0x61b9b1a5a165b6939163b3526521632153213210
private theorem box21980_11_gram33_checked : box21980_11_gram33.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram33_run (by decide +kernel)

def box21980_11_gram31 : Tree 12 := .split 18 0xb641b1a5a1659043653243616031946063b9b352b2514051b641b4a5b1a5a16554616521 1 2 (92404074395312) box21980_11_gram32 box21980_11_gram33
private theorem box21980_11_gram31_checked : box21980_11_gram31.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram31_run box21980_11_gram31_left_eq box21980_11_gram31_right_eq box21980_11_gram32_checked box21980_11_gram33_checked

def box21980_11_gram29 : Tree 12 := .split 6 0xa13254216321532150213210 1 6 (-115474348382815) box21980_11_gram30 box21980_11_gram31
private theorem box21980_11_gram29_checked : box21980_11_gram29.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram29_run box21980_11_gram29_left_eq box21980_11_gram29_right_eq box21980_11_gram30_checked box21980_11_gram31_checked

private def box21980_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram28_right.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_11_gram34_run0 : Option (Grid 12) := box21980_11_gram34_run0Rows.map Grid.ofRows
private theorem box21980_11_gram34_run0_eq : (box21980_11_gram28_right.bind (run row21980Orientation.signs 1 0x6021)) = box21980_11_gram34_run0 := by decide +kernel

private theorem box21980_11_gram34_run : box21980_11_gram28_right.bind (run row21980Orientation.signs 1 0x6021) = box21980_11_gram34_run0 :=
  box21980_11_gram34_run0_eq

def box21980_11_gram34 : Tree 12 := .close 1 0x6021
private theorem box21980_11_gram34_checked : box21980_11_gram34.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram34_run (by decide +kernel)

def box21980_11_gram28 : Tree 12 := .split 0 0x0 1 2 (97394315974148) box21980_11_gram29 box21980_11_gram34
private theorem box21980_11_gram28_checked : box21980_11_gram28.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram28_run box21980_11_gram28_left_eq box21980_11_gram28_right_eq box21980_11_gram29_checked box21980_11_gram34_checked

private theorem box21980_11_gram35_run : box21980_11_gram27_right.bind (run row21980Orientation.signs 0 0x0) = box21980_11_gram27_right :=
  run_from_zero row21980Orientation.signs 0 box21980_11_gram27_right

private def box21980_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram27_right 0 0 1 2 (97394315974148) false).map Grid.toRows)
private def box21980_11_gram35_left : Option (Grid 12) := box21980_11_gram35_leftRows.map Grid.ofRows
private theorem box21980_11_gram35_left_eq : splitChild? row21980Orientation.signs box21980_11_gram27_right 0 0 1 2 (97394315974148) false = box21980_11_gram35_left := by decide +kernel

private def box21980_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram27_right 0 0 1 2 (97394315974148) true).map Grid.toRows)
private def box21980_11_gram35_right : Option (Grid 12) := box21980_11_gram35_rightRows.map Grid.ofRows
private theorem box21980_11_gram35_right_eq : splitChild? row21980Orientation.signs box21980_11_gram27_right 0 0 1 2 (97394315974148) true = box21980_11_gram35_right := by decide +kernel

private def box21980_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram35_left.bind (run row21980Orientation.signs 14 0x637271327420b1a57385a152a1327032405154215321432150213210))).map Grid.toRows)
private def box21980_11_gram36_run0 : Option (Grid 12) := box21980_11_gram36_run0Rows.map Grid.ofRows
private theorem box21980_11_gram36_run0_eq : (box21980_11_gram35_left.bind (run row21980Orientation.signs 14 0x637271327420b1a57385a152a1327032405154215321432150213210)) = box21980_11_gram36_run0 := by decide +kernel

private theorem box21980_11_gram36_run : box21980_11_gram35_left.bind (run row21980Orientation.signs 14 0x637271327420b1a57385a152a1327032405154215321432150213210) = box21980_11_gram36_run0 :=
  box21980_11_gram36_run0_eq

private def box21980_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram36_run0 0 0 1 6 (-101671449591159) false).map Grid.toRows)
private def box21980_11_gram36_left : Option (Grid 12) := box21980_11_gram36_leftRows.map Grid.ofRows
private theorem box21980_11_gram36_left_eq : splitChild? row21980Orientation.signs box21980_11_gram36_run0 0 0 1 6 (-101671449591159) false = box21980_11_gram36_left := by decide +kernel

private def box21980_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram36_run0 0 0 1 6 (-101671449591159) true).map Grid.toRows)
private def box21980_11_gram36_right : Option (Grid 12) := box21980_11_gram36_rightRows.map Grid.ofRows
private theorem box21980_11_gram36_right_eq : splitChild? row21980Orientation.signs box21980_11_gram36_run0 0 0 1 6 (-101671449591159) true = box21980_11_gram36_right := by decide +kernel

private def box21980_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram36_left.bind (run row21980Orientation.signs 4 0x94605461b6416031))).map Grid.toRows)
private def box21980_11_gram37_run0 : Option (Grid 12) := box21980_11_gram37_run0Rows.map Grid.ofRows
private theorem box21980_11_gram37_run0_eq : (box21980_11_gram36_left.bind (run row21980Orientation.signs 4 0x94605461b6416031)) = box21980_11_gram37_run0 := by decide +kernel

private theorem box21980_11_gram37_run : box21980_11_gram36_left.bind (run row21980Orientation.signs 4 0x94605461b6416031) = box21980_11_gram37_run0 :=
  box21980_11_gram37_run0_eq

private def box21980_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram37_run0 0 0 1 2 (92404074395312) false).map Grid.toRows)
private def box21980_11_gram37_left : Option (Grid 12) := box21980_11_gram37_leftRows.map Grid.ofRows
private theorem box21980_11_gram37_left_eq : splitChild? row21980Orientation.signs box21980_11_gram37_run0 0 0 1 2 (92404074395312) false = box21980_11_gram37_left := by decide +kernel

private def box21980_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram37_run0 0 0 1 2 (92404074395312) true).map Grid.toRows)
private def box21980_11_gram37_right : Option (Grid 12) := box21980_11_gram37_rightRows.map Grid.ofRows
private theorem box21980_11_gram37_right_eq : splitChild? row21980Orientation.signs box21980_11_gram37_run0 0 0 1 2 (92404074395312) true = box21980_11_gram37_right := by decide +kernel

private def box21980_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram37_left.bind (run row21980Orientation.signs 32 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b265904370626532436160316321946063b99043b352b052b251a051b64160314321946063b94276b4a5b1a590436372b352a152a1327461b25140515421732153214321502171203210))).map Grid.toRows)
private def box21980_11_gram38_run0 : Option (Grid 12) := box21980_11_gram38_run0Rows.map Grid.ofRows
private theorem box21980_11_gram38_run0_eq : (box21980_11_gram37_left.bind (run row21980Orientation.signs 32 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b265904370626532436160316321946063b99043b352b052b251a051b64160314321946063b94276b4a5b1a590436372b352a152a1327461b25140515421732153214321502171203210)) = box21980_11_gram38_run0 := by decide +kernel

private def box21980_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram38_run0.bind (run row21980Orientation.signs 32 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b2659043706265324361))).map Grid.toRows)
private def box21980_11_gram38_run32 : Option (Grid 12) := box21980_11_gram38_run32Rows.map Grid.ofRows
private theorem box21980_11_gram38_run32_eq : (box21980_11_gram38_run0.bind (run row21980Orientation.signs 32 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b2659043706265324361)) = box21980_11_gram38_run32 := by decide +kernel

private def box21980_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram38_run32.bind (run row21980Orientation.signs 20 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b9))).map Grid.toRows)
private def box21980_11_gram38_run64 : Option (Grid 12) := box21980_11_gram38_run64Rows.map Grid.ofRows
private theorem box21980_11_gram38_run64_eq : (box21980_11_gram38_run32.bind (run row21980Orientation.signs 20 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b9)) = box21980_11_gram38_run64 := by decide +kernel

private theorem box21980_11_gram38_run : box21980_11_gram37_left.bind (run row21980Orientation.signs 84 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b265904370626532436160316321946063b99043b352b052b251a051b64160314321946063b94276b4a5b1a590436372b352a152a1327461b25140515421732153214321502171203210) = box21980_11_gram38_run64 :=
  run_from_eq row21980Orientation.signs 32 52 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b265904370626532436160316321946063b99043b352b052b251a051b64160314321946063b94276b4a5b1a590436372b352a152a1327461b25140515421732153214321502171203210 box21980_11_gram38_run0_eq (run_from_eq row21980Orientation.signs 32 20 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b2659043706265324361 box21980_11_gram38_run32_eq (box21980_11_gram38_run64_eq))

def box21980_11_gram38 : Tree 12 := .close 84 0xb4a0b490946040b9a0b5b4a5b065a0b4b09490436532546143615421432194b0b690b490946063b94276b065b0949043b352653274614361405194b0b6909460b640b24063b9b4a5b065b09490437162b35254614361b690946071206310b265904370626532436160316321946063b99043b352b052b251a051b64160314321946063b94276b4a5b1a590436372b352a152a1327461b25140515421732153214321502171203210
private theorem box21980_11_gram38_checked : box21980_11_gram38.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram38_run (by decide +kernel)

private def box21980_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram37_right.bind (run row21980Orientation.signs 32 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321b690946063b942769043b352b05274614361b251b64160314321946063b94276b4a5b1a56372b352a152a13271327461b2514051542173215321502171203210))).map Grid.toRows)
private def box21980_11_gram39_run0 : Option (Grid 12) := box21980_11_gram39_run0Rows.map Grid.ofRows
private theorem box21980_11_gram39_run0_eq : (box21980_11_gram37_right.bind (run row21980Orientation.signs 32 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321b690946063b942769043b352b05274614361b251b64160314321946063b94276b4a5b1a56372b352a152a13271327461b2514051542173215321502171203210)) = box21980_11_gram39_run0 := by decide +kernel

private def box21980_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram39_run0.bind (run row21980Orientation.signs 32 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321))).map Grid.toRows)
private def box21980_11_gram39_run32 : Option (Grid 12) := box21980_11_gram39_run32Rows.map Grid.ofRows
private theorem box21980_11_gram39_run32_eq : (box21980_11_gram39_run0.bind (run row21980Orientation.signs 32 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321)) = box21980_11_gram39_run32 := by decide +kernel

private def box21980_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram39_run32.bind (run row21980Orientation.signs 10 0xa5b45421b490946054ba4276b4a5b065b0949043))).map Grid.toRows)
private def box21980_11_gram39_run64 : Option (Grid 12) := box21980_11_gram39_run64Rows.map Grid.ofRows
private theorem box21980_11_gram39_run64_eq : (box21980_11_gram39_run32.bind (run row21980Orientation.signs 10 0xa5b45421b490946054ba4276b4a5b065b0949043)) = box21980_11_gram39_run64 := by decide +kernel

private theorem box21980_11_gram39_run : box21980_11_gram37_right.bind (run row21980Orientation.signs 74 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321b690946063b942769043b352b05274614361b251b64160314321946063b94276b4a5b1a56372b352a152a13271327461b2514051542173215321502171203210) = box21980_11_gram39_run64 :=
  run_from_eq row21980Orientation.signs 32 42 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321b690946063b942769043b352b05274614361b251b64160314321946063b94276b4a5b1a56372b352a152a13271327461b2514051542173215321502171203210 box21980_11_gram39_run0_eq (run_from_eq row21980Orientation.signs 32 10 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321 box21980_11_gram39_run32_eq (box21980_11_gram39_run64_eq))

def box21980_11_gram39 : Tree 12 := .close 74 0xa5b45421b490946054ba4276b4a5b065b09490436532746143615421432194b0b690b490946063b94276b4a5b065b0949043b3527132746140515431b69094607120b265b0659043736270626532436160314321b690946063b942769043b352b05274614361b251b64160314321946063b94276b4a5b1a56372b352a152a13271327461b2514051542173215321502171203210
private theorem box21980_11_gram39_checked : box21980_11_gram39.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram39_run (by decide +kernel)

def box21980_11_gram37 : Tree 12 := .split 4 0x94605461b6416031 1 2 (92404074395312) box21980_11_gram38 box21980_11_gram39
private theorem box21980_11_gram37_checked : box21980_11_gram37.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram37_run box21980_11_gram37_left_eq box21980_11_gram37_right_eq box21980_11_gram38_checked box21980_11_gram39_checked

private def box21980_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram36_right.bind (run row21980Orientation.signs 7 0x9043946043614051631054616031))).map Grid.toRows)
private def box21980_11_gram40_run0 : Option (Grid 12) := box21980_11_gram40_run0Rows.map Grid.ofRows
private theorem box21980_11_gram40_run0_eq : (box21980_11_gram36_right.bind (run row21980Orientation.signs 7 0x9043946043614051631054616031)) = box21980_11_gram40_run0 := by decide +kernel

private theorem box21980_11_gram40_run : box21980_11_gram36_right.bind (run row21980Orientation.signs 7 0x9043946043614051631054616031) = box21980_11_gram40_run0 :=
  box21980_11_gram40_run0_eq

private def box21980_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram40_run0 0 0 1 2 (92404074395312) false).map Grid.toRows)
private def box21980_11_gram40_left : Option (Grid 12) := box21980_11_gram40_leftRows.map Grid.ofRows
private theorem box21980_11_gram40_left_eq : splitChild? row21980Orientation.signs box21980_11_gram40_run0 0 0 1 2 (92404074395312) false = box21980_11_gram40_left := by decide +kernel

private def box21980_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram40_run0 0 0 1 2 (92404074395312) true).map Grid.toRows)
private def box21980_11_gram40_right : Option (Grid 12) := box21980_11_gram40_rightRows.map Grid.ofRows
private theorem box21980_11_gram40_right_eq : splitChild? row21980Orientation.signs box21980_11_gram40_run0 0 0 1 2 (92404074395312) true = box21980_11_gram40_right := by decide +kernel

private def box21980_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram40_left.bind (run row21980Orientation.signs 4 0x6042426140616021))).map Grid.toRows)
private def box21980_11_gram41_run0 : Option (Grid 12) := box21980_11_gram41_run0Rows.map Grid.ofRows
private theorem box21980_11_gram41_run0_eq : (box21980_11_gram40_left.bind (run row21980Orientation.signs 4 0x6042426140616021)) = box21980_11_gram41_run0 := by decide +kernel

private theorem box21980_11_gram41_run : box21980_11_gram40_left.bind (run row21980Orientation.signs 4 0x6042426140616021) = box21980_11_gram41_run0 :=
  box21980_11_gram41_run0_eq

def box21980_11_gram41 : Tree 12 := .close 4 0x6042426140616021
private theorem box21980_11_gram41_checked : box21980_11_gram41.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram41_run (by decide +kernel)

private def box21980_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram40_right.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b94276b4a59043b352b05271327461b2514051b6416031542194604276b4a5b1a5738590436372a1527532a1327132746140515421532143215021946071203210))).map Grid.toRows)
private def box21980_11_gram42_run0 : Option (Grid 12) := box21980_11_gram42_run0Rows.map Grid.ofRows
private theorem box21980_11_gram42_run0_eq : (box21980_11_gram40_right.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b94276b4a59043b352b05271327461b2514051b6416031542194604276b4a5b1a5738590436372a1527532a1327132746140515421532143215021946071203210)) = box21980_11_gram42_run0 := by decide +kernel

private def box21980_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram42_run0.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b9))).map Grid.toRows)
private def box21980_11_gram42_run32 : Option (Grid 12) := box21980_11_gram42_run32Rows.map Grid.ofRows
private theorem box21980_11_gram42_run32_eq : (box21980_11_gram42_run0.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b9)) = box21980_11_gram42_run32 := by decide +kernel

private def box21980_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram42_run32.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b641))).map Grid.toRows)
private def box21980_11_gram42_run64 : Option (Grid 12) := box21980_11_gram42_run64Rows.map Grid.ofRows
private theorem box21980_11_gram42_run64_eq : (box21980_11_gram42_run32.bind (run row21980Orientation.signs 32 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b641)) = box21980_11_gram42_run64 := by decide +kernel

private def box21980_11_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram42_run64.bind (run row21980Orientation.signs 22 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b0949463546390436532436140616031))).map Grid.toRows)
private def box21980_11_gram42_run96 : Option (Grid 12) := box21980_11_gram42_run96Rows.map Grid.ofRows
private theorem box21980_11_gram42_run96_eq : (box21980_11_gram42_run64.bind (run row21980Orientation.signs 22 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b0949463546390436532436140616031)) = box21980_11_gram42_run96 := by decide +kernel

private theorem box21980_11_gram42_run : box21980_11_gram40_right.bind (run row21980Orientation.signs 118 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b94276b4a59043b352b05271327461b2514051b6416031542194604276b4a5b1a5738590436372a1527532a1327132746140515421532143215021946071203210) = box21980_11_gram42_run96 :=
  run_from_eq row21980Orientation.signs 32 86 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b94276b4a59043b352b05271327461b2514051b6416031542194604276b4a5b1a5738590436372a1527532a1327132746140515421532143215021946071203210 box21980_11_gram42_run0_eq (run_from_eq row21980Orientation.signs 32 54 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b9 box21980_11_gram42_run32_eq (run_from_eq row21980Orientation.signs 32 22 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b641 box21980_11_gram42_run64_eq (box21980_11_gram42_run96_eq)))

def box21980_11_gram42 : Tree 12 := .close 118 0xb094b064904343614051542194b0b690b490946042606310b4a5b065b09494635463904365324361406160315421632194b0b6909460631063b94276b4a5b065b0949043653274614361405160315421b6909460b6407120631063b94276b06590437062653274614361b6416031b69094607120631063b9b4a5b06590437062653243614051b64160315421b6909460631063b94276b4a59043746143614051b641603154219460631063b94276b4a59043b352b05271327461b2514051b6416031542194604276b4a5b1a5738590436372a1527532a1327132746140515421532143215021946071203210
private theorem box21980_11_gram42_checked : box21980_11_gram42.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram42_run (by decide +kernel)

def box21980_11_gram40 : Tree 12 := .split 7 0x9043946043614051631054616031 1 2 (92404074395312) box21980_11_gram41 box21980_11_gram42
private theorem box21980_11_gram40_checked : box21980_11_gram40.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram40_run box21980_11_gram40_left_eq box21980_11_gram40_right_eq box21980_11_gram41_checked box21980_11_gram42_checked

def box21980_11_gram36 : Tree 12 := .split 14 0x637271327420b1a57385a152a1327032405154215321432150213210 1 6 (-101671449591159) box21980_11_gram37 box21980_11_gram40
private theorem box21980_11_gram36_checked : box21980_11_gram36.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram36_run box21980_11_gram36_left_eq box21980_11_gram36_right_eq box21980_11_gram37_checked box21980_11_gram40_checked

private def box21980_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram35_right.bind (run row21980Orientation.signs 26 0x6372a132713253215021213071203210738575322130321073857532532121303210213074203210738570324051502121303210))).map Grid.toRows)
private def box21980_11_gram43_run0 : Option (Grid 12) := box21980_11_gram43_run0Rows.map Grid.ofRows
private theorem box21980_11_gram43_run0_eq : (box21980_11_gram35_right.bind (run row21980Orientation.signs 26 0x6372a132713253215021213071203210738575322130321073857532532121303210213074203210738570324051502121303210)) = box21980_11_gram43_run0 := by decide +kernel

private theorem box21980_11_gram43_run : box21980_11_gram35_right.bind (run row21980Orientation.signs 26 0x6372a132713253215021213071203210738575322130321073857532532121303210213074203210738570324051502121303210) = box21980_11_gram43_run0 :=
  box21980_11_gram43_run0_eq

private def box21980_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram43_run0 0 0 1 6 (-101671449591159) false).map Grid.toRows)
private def box21980_11_gram43_left : Option (Grid 12) := box21980_11_gram43_leftRows.map Grid.ofRows
private theorem box21980_11_gram43_left_eq : splitChild? row21980Orientation.signs box21980_11_gram43_run0 0 0 1 6 (-101671449591159) false = box21980_11_gram43_left := by decide +kernel

private def box21980_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram43_run0 0 0 1 6 (-101671449591159) true).map Grid.toRows)
private def box21980_11_gram43_right : Option (Grid 12) := box21980_11_gram43_rightRows.map Grid.ofRows
private theorem box21980_11_gram43_right_eq : splitChild? row21980Orientation.signs box21980_11_gram43_run0 0 0 1 6 (-101671449591159) true = box21980_11_gram43_right := by decide +kernel

private def box21980_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram43_left.bind (run row21980Orientation.signs 32 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0b690b096b0659043946140515431b6909460b0659163904343616031b69063b99043b352b0529461b251b6419460b1a59163a142546143614261603165216321))).map Grid.toRows)
private def box21980_11_gram44_run0 : Option (Grid 12) := box21980_11_gram44_run0Rows.map Grid.ofRows
private theorem box21980_11_gram44_run0_eq : (box21980_11_gram43_left.bind (run row21980Orientation.signs 32 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0b690b096b0659043946140515431b6909460b0659163904343616031b69063b99043b352b0529461b251b6419460b1a59163a142546143614261603165216321)) = box21980_11_gram44_run0 := by decide +kernel

private def box21980_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram44_run0.bind (run row21980Orientation.signs 15 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0))).map Grid.toRows)
private def box21980_11_gram44_run32 : Option (Grid 12) := box21980_11_gram44_run32Rows.map Grid.ofRows
private theorem box21980_11_gram44_run32_eq : (box21980_11_gram44_run0.bind (run row21980Orientation.signs 15 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0)) = box21980_11_gram44_run32 := by decide +kernel

private theorem box21980_11_gram44_run : box21980_11_gram43_left.bind (run row21980Orientation.signs 47 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0b690b096b0659043946140515431b6909460b0659163904343616031b69063b99043b352b0529461b251b6419460b1a59163a142546143614261603165216321) = box21980_11_gram44_run32 :=
  run_from_eq row21980Orientation.signs 32 15 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0b690b096b0659043946140515431b6909460b0659163904343616031b69063b99043b352b0529461b251b6419460b1a59163a142546143614261603165216321 box21980_11_gram44_run0_eq (box21980_11_gram44_run32_eq)

def box21980_11_gram44 : Tree 12 := .close 47 0x4162425154bab490b065b0949043946194b0b690b096b0659164904394b0b690b096b0659043946140515431b6909460b0659163904343616031b69063b99043b352b0529461b251b6419460b1a59163a142546143614261603165216321
private theorem box21980_11_gram44_checked : box21980_11_gram44.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram44_run (by decide +kernel)

private def box21980_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram43_right.bind (run row21980Orientation.signs 10 0xb6419460b1a5a142405154214276746143616031))).map Grid.toRows)
private def box21980_11_gram45_run0 : Option (Grid 12) := box21980_11_gram45_run0Rows.map Grid.ofRows
private theorem box21980_11_gram45_run0_eq : (box21980_11_gram43_right.bind (run row21980Orientation.signs 10 0xb6419460b1a5a142405154214276746143616031)) = box21980_11_gram45_run0 := by decide +kernel

private theorem box21980_11_gram45_run : box21980_11_gram43_right.bind (run row21980Orientation.signs 10 0xb6419460b1a5a142405154214276746143616031) = box21980_11_gram45_run0 :=
  box21980_11_gram45_run0_eq

private def box21980_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram45_run0 0 0 1 2 (101044291779887) false).map Grid.toRows)
private def box21980_11_gram45_left : Option (Grid 12) := box21980_11_gram45_leftRows.map Grid.ofRows
private theorem box21980_11_gram45_left_eq : splitChild? row21980Orientation.signs box21980_11_gram45_run0 0 0 1 2 (101044291779887) false = box21980_11_gram45_left := by decide +kernel

private def box21980_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram45_run0 0 0 1 2 (101044291779887) true).map Grid.toRows)
private def box21980_11_gram45_right : Option (Grid 12) := box21980_11_gram45_rightRows.map Grid.ofRows
private theorem box21980_11_gram45_right_eq : splitChild? row21980Orientation.signs box21980_11_gram45_run0 0 0 1 2 (101044291779887) true = box21980_11_gram45_right := by decide +kernel

private def box21980_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram45_left.bind (run row21980Orientation.signs 32 0xb094b0649043405194b0b690b4909460b4a5b065b0949043546140515431542194b0b6909460b065b693904365324361946063b942769043b3524361b2514051b641603163b9b4a5b1a56372b352a1327461b251542173215321502171203210))).map Grid.toRows)
private def box21980_11_gram46_run0 : Option (Grid 12) := box21980_11_gram46_run0Rows.map Grid.ofRows
private theorem box21980_11_gram46_run0_eq : (box21980_11_gram45_left.bind (run row21980Orientation.signs 32 0xb094b0649043405194b0b690b4909460b4a5b065b0949043546140515431542194b0b6909460b065b693904365324361946063b942769043b3524361b2514051b641603163b9b4a5b1a56372b352a1327461b251542173215321502171203210)) = box21980_11_gram46_run0 := by decide +kernel

private def box21980_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram46_run0.bind (run row21980Orientation.signs 16 0xb094b0649043405194b0b690b4909460b4a5b065b09490435461405154315421))).map Grid.toRows)
private def box21980_11_gram46_run32 : Option (Grid 12) := box21980_11_gram46_run32Rows.map Grid.ofRows
private theorem box21980_11_gram46_run32_eq : (box21980_11_gram46_run0.bind (run row21980Orientation.signs 16 0xb094b0649043405194b0b690b4909460b4a5b065b09490435461405154315421)) = box21980_11_gram46_run32 := by decide +kernel

private theorem box21980_11_gram46_run : box21980_11_gram45_left.bind (run row21980Orientation.signs 48 0xb094b0649043405194b0b690b4909460b4a5b065b0949043546140515431542194b0b6909460b065b693904365324361946063b942769043b3524361b2514051b641603163b9b4a5b1a56372b352a1327461b251542173215321502171203210) = box21980_11_gram46_run32 :=
  run_from_eq row21980Orientation.signs 32 16 0xb094b0649043405194b0b690b4909460b4a5b065b0949043546140515431542194b0b6909460b065b693904365324361946063b942769043b3524361b2514051b641603163b9b4a5b1a56372b352a1327461b251542173215321502171203210 box21980_11_gram46_run0_eq (box21980_11_gram46_run32_eq)

def box21980_11_gram46 : Tree 12 := .close 48 0xb094b0649043405194b0b690b4909460b4a5b065b0949043546140515431542194b0b6909460b065b693904365324361946063b942769043b3524361b2514051b641603163b9b4a5b1a56372b352a1327461b251542173215321502171203210
private theorem box21980_11_gram46_checked : box21980_11_gram46.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram46_run (by decide +kernel)

private def box21980_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram45_right.bind (run row21980Orientation.signs 32 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b64160315421732153214321502194b0946021307120321063b94276b7a5b4a5b1a5b065b69390436372b352b052a1426532a13271327461b2514051542173216321532143215021213071203210))).map Grid.toRows)
private def box21980_11_gram47_run0 : Option (Grid 12) := box21980_11_gram47_run0Rows.map Grid.ofRows
private theorem box21980_11_gram47_run0_eq : (box21980_11_gram45_right.bind (run row21980Orientation.signs 32 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b64160315421732153214321502194b0946021307120321063b94276b7a5b4a5b1a5b065b69390436372b352b052a1426532a13271327461b2514051542173216321532143215021213071203210)) = box21980_11_gram47_run0 := by decide +kernel

private def box21980_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram47_run0.bind (run row21980Orientation.signs 32 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b641603154217321532143215021))).map Grid.toRows)
private def box21980_11_gram47_run32 : Option (Grid 12) := box21980_11_gram47_run32Rows.map Grid.ofRows
private theorem box21980_11_gram47_run32_eq : (box21980_11_gram47_run0.bind (run row21980Orientation.signs 32 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b641603154217321532143215021)) = box21980_11_gram47_run32 := by decide +kernel

private def box21980_11_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram47_run32.bind (run row21980Orientation.signs 25 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432))).map Grid.toRows)
private def box21980_11_gram47_run64 : Option (Grid 12) := box21980_11_gram47_run64Rows.map Grid.ofRows
private theorem box21980_11_gram47_run64_eq : (box21980_11_gram47_run32.bind (run row21980Orientation.signs 25 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432)) = box21980_11_gram47_run64 := by decide +kernel

private theorem box21980_11_gram47_run : box21980_11_gram45_right.bind (run row21980Orientation.signs 89 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b64160315421732153214321502194b0946021307120321063b94276b7a5b4a5b1a5b065b69390436372b352b052a1426532a13271327461b2514051542173216321532143215021213071203210) = box21980_11_gram47_run64 :=
  run_from_eq row21980Orientation.signs 32 57 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b64160315421732153214321502194b0946021307120321063b94276b7a5b4a5b1a5b065b69390436372b352b052a1426532a13271327461b2514051542173216321532143215021213071203210 box21980_11_gram47_run0_eq (run_from_eq row21980Orientation.signs 32 25 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b641603154217321532143215021 box21980_11_gram47_run32_eq (box21980_11_gram47_run64_eq))

def box21980_11_gram47 : Tree 12 := .close 89 0xb6936372b352b271b76173215321b690b64021307120b210321063b9b396b4a5b1a5b365b065b09490437062a14265325432436140515431423160315421432194b0b6909460b64063b94276b4a5b065b69390436372b3526532a13274614361b2514051b64160315421732153214321502194b0946021307120321063b94276b7a5b4a5b1a5b065b69390436372b352b052a1426532a13271327461b2514051542173216321532143215021213071203210
private theorem box21980_11_gram47_checked : box21980_11_gram47.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram47_run (by decide +kernel)

def box21980_11_gram45 : Tree 12 := .split 10 0xb6419460b1a5a142405154214276746143616031 1 2 (101044291779887) box21980_11_gram46 box21980_11_gram47
private theorem box21980_11_gram45_checked : box21980_11_gram45.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram45_run box21980_11_gram45_left_eq box21980_11_gram45_right_eq box21980_11_gram46_checked box21980_11_gram47_checked

def box21980_11_gram43 : Tree 12 := .split 26 0x6372a132713253215021213071203210738575322130321073857532532121303210213074203210738570324051502121303210 1 6 (-101671449591159) box21980_11_gram44 box21980_11_gram45
private theorem box21980_11_gram43_checked : box21980_11_gram43.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram43_run box21980_11_gram43_left_eq box21980_11_gram43_right_eq box21980_11_gram44_checked box21980_11_gram45_checked

def box21980_11_gram35 : Tree 12 := .split 0 0x0 1 2 (97394315974148) box21980_11_gram36 box21980_11_gram43
private theorem box21980_11_gram35_checked : box21980_11_gram35.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram35_run box21980_11_gram35_left_eq box21980_11_gram35_right_eq box21980_11_gram36_checked box21980_11_gram43_checked

def box21980_11_gram27 : Tree 12 := .split 0 0x0 1 6 (-108572898986987) box21980_11_gram28 box21980_11_gram35
private theorem box21980_11_gram27_checked : box21980_11_gram27.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram27_run box21980_11_gram27_left_eq box21980_11_gram27_right_eq box21980_11_gram28_checked box21980_11_gram35_checked

def box21980_11_gram25 : Tree 12 := .split 6 0x543243212130321021303210 1 6 (-122375797778643) box21980_11_gram26 box21980_11_gram27
theorem box21980_11_gram25_checked : box21980_11_gram25.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram25_run box21980_11_gram25_left_eq box21980_11_gram25_right_eq box21980_11_gram26_checked box21980_11_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
