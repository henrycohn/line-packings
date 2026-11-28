module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

/-! # Gram checks for row 12263 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_13_gram21_run : box12263_13_gram20_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram20_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram20_left

private def box12263_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram20_left 0 0 6 8 (-73001715535640) false).map Grid.toRows)
private def box12263_13_gram21_left : Option (Grid 12) := box12263_13_gram21_leftRows.map Grid.ofRows
private theorem box12263_13_gram21_left_eq : splitChild? row12263Orientation.signs box12263_13_gram20_left 0 0 6 8 (-73001715535640) false = box12263_13_gram21_left := by decide +kernel

private def box12263_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram20_left 0 0 6 8 (-73001715535640) true).map Grid.toRows)
private def box12263_13_gram21_right : Option (Grid 12) := box12263_13_gram21_rightRows.map Grid.ofRows
private theorem box12263_13_gram21_right_eq : splitChild? row12263Orientation.signs box12263_13_gram20_left 0 0 6 8 (-73001715535640) true = box12263_13_gram21_right := by decide +kernel

private theorem box12263_13_gram22_run : box12263_13_gram21_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram21_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram21_left

private def box12263_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram21_left 0 0 8 11 (-163640562402262) false).map Grid.toRows)
private def box12263_13_gram22_left : Option (Grid 12) := box12263_13_gram22_leftRows.map Grid.ofRows
private theorem box12263_13_gram22_left_eq : splitChild? row12263Orientation.signs box12263_13_gram21_left 0 0 8 11 (-163640562402262) false = box12263_13_gram22_left := by decide +kernel

private def box12263_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram21_left 0 0 8 11 (-163640562402262) true).map Grid.toRows)
private def box12263_13_gram22_right : Option (Grid 12) := box12263_13_gram22_rightRows.map Grid.ofRows
private theorem box12263_13_gram22_right_eq : splitChild? row12263Orientation.signs box12263_13_gram21_left 0 0 8 11 (-163640562402262) true = box12263_13_gram22_right := by decide +kernel

private theorem box12263_13_gram23_run : box12263_13_gram22_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram22_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram22_left

private def box12263_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram22_left 0 0 6 8 (-95661427252296) false).map Grid.toRows)
private def box12263_13_gram23_left : Option (Grid 12) := box12263_13_gram23_leftRows.map Grid.ofRows
private theorem box12263_13_gram23_left_eq : splitChild? row12263Orientation.signs box12263_13_gram22_left 0 0 6 8 (-95661427252296) false = box12263_13_gram23_left := by decide +kernel

private def box12263_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram22_left 0 0 6 8 (-95661427252296) true).map Grid.toRows)
private def box12263_13_gram23_right : Option (Grid 12) := box12263_13_gram23_rightRows.map Grid.ofRows
private theorem box12263_13_gram23_right_eq : splitChild? row12263Orientation.signs box12263_13_gram22_left 0 0 6 8 (-95661427252296) true = box12263_13_gram23_right := by decide +kernel

private theorem box12263_13_gram24_run : box12263_13_gram23_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram23_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram23_left

private def box12263_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram23_left 0 0 8 11 (-186300274118918) false).map Grid.toRows)
private def box12263_13_gram24_left : Option (Grid 12) := box12263_13_gram24_leftRows.map Grid.ofRows
private theorem box12263_13_gram24_left_eq : splitChild? row12263Orientation.signs box12263_13_gram23_left 0 0 8 11 (-186300274118918) false = box12263_13_gram24_left := by decide +kernel

private def box12263_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram23_left 0 0 8 11 (-186300274118918) true).map Grid.toRows)
private def box12263_13_gram24_right : Option (Grid 12) := box12263_13_gram24_rightRows.map Grid.ofRows
private theorem box12263_13_gram24_right_eq : splitChild? row12263Orientation.signs box12263_13_gram23_left 0 0 8 11 (-186300274118918) true = box12263_13_gram24_right := by decide +kernel

private def box12263_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram24_left.bind (run row12263Orientation.signs 15 0x75b8a27672b682b5b28582b5b28582b5b2857296928682b5b28587b682b6))).map Grid.toRows)
private def box12263_13_gram25_run0 : Option (Grid 12) := box12263_13_gram25_run0Rows.map Grid.ofRows
private theorem box12263_13_gram25_run0_eq : (box12263_13_gram24_left.bind (run row12263Orientation.signs 15 0x75b8a27672b682b5b28582b5b28582b5b2857296928682b5b28587b682b6)) = box12263_13_gram25_run0 := by decide +kernel

private theorem box12263_13_gram25_run : box12263_13_gram24_left.bind (run row12263Orientation.signs 15 0x75b8a27672b682b5b28582b5b28582b5b2857296928682b5b28587b682b6) = box12263_13_gram25_run0 :=
  box12263_13_gram25_run0_eq

private def box12263_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram25_run0 0 0 6 8 (-106991283110624) false).map Grid.toRows)
private def box12263_13_gram25_left : Option (Grid 12) := box12263_13_gram25_leftRows.map Grid.ofRows
private theorem box12263_13_gram25_left_eq : splitChild? row12263Orientation.signs box12263_13_gram25_run0 0 0 6 8 (-106991283110624) false = box12263_13_gram25_left := by decide +kernel

private def box12263_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram25_run0 0 0 6 8 (-106991283110624) true).map Grid.toRows)
private def box12263_13_gram25_right : Option (Grid 12) := box12263_13_gram25_rightRows.map Grid.ofRows
private theorem box12263_13_gram25_right_eq : splitChild? row12263Orientation.signs box12263_13_gram25_run0 0 0 6 8 (-106991283110624) true = box12263_13_gram25_right := by decide +kernel

private def box12263_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram25_left.bind (run row12263Orientation.signs 21 0x3120219772b6928682b5b28591a47194a1838173a8639172a962a3b7a8b687b692b682b6b986b3869286))).map Grid.toRows)
private def box12263_13_gram26_run0 : Option (Grid 12) := box12263_13_gram26_run0Rows.map Grid.ofRows
private theorem box12263_13_gram26_run0_eq : (box12263_13_gram25_left.bind (run row12263Orientation.signs 21 0x3120219772b6928682b5b28591a47194a1838173a8639172a962a3b7a8b687b692b682b6b986b3869286)) = box12263_13_gram26_run0 := by decide +kernel

private theorem box12263_13_gram26_run : box12263_13_gram25_left.bind (run row12263Orientation.signs 21 0x3120219772b6928682b5b28591a47194a1838173a8639172a962a3b7a8b687b692b682b6b986b3869286) = box12263_13_gram26_run0 :=
  box12263_13_gram26_run0_eq

def box12263_13_gram26 : Tree 12 := .close 21 0x3120219772b6928682b5b28591a47194a1838173a8639172a962a3b7a8b687b692b682b6b986b3869286
private theorem box12263_13_gram26_checked : box12263_13_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram26_run (by decide +kernel)

private def box12263_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram25_right.bind (run row12263Orientation.signs 16 0x917491722130321032a82197a8b691a4a1838173a962a8b7a8b687b6928687b5))).map Grid.toRows)
private def box12263_13_gram27_run0 : Option (Grid 12) := box12263_13_gram27_run0Rows.map Grid.ofRows
private theorem box12263_13_gram27_run0_eq : (box12263_13_gram25_right.bind (run row12263Orientation.signs 16 0x917491722130321032a82197a8b691a4a1838173a962a8b7a8b687b6928687b5)) = box12263_13_gram27_run0 := by decide +kernel

private theorem box12263_13_gram27_run : box12263_13_gram25_right.bind (run row12263Orientation.signs 16 0x917491722130321032a82197a8b691a4a1838173a962a8b7a8b687b6928687b5) = box12263_13_gram27_run0 :=
  box12263_13_gram27_run0_eq

def box12263_13_gram27 : Tree 12 := .close 16 0x917491722130321032a82197a8b691a4a1838173a962a8b7a8b687b6928687b5
private theorem box12263_13_gram27_checked : box12263_13_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram27_run (by decide +kernel)

def box12263_13_gram25 : Tree 12 := .split 15 0x75b8a27672b682b5b28582b5b28582b5b2857296928682b5b28587b682b6 6 8 (-106991283110624) box12263_13_gram26 box12263_13_gram27
private theorem box12263_13_gram25_checked : box12263_13_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram25_run box12263_13_gram25_left_eq box12263_13_gram25_right_eq box12263_13_gram26_checked box12263_13_gram27_checked

private def box12263_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram24_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_13_gram28_run0 : Option (Grid 12) := box12263_13_gram28_run0Rows.map Grid.ofRows
private theorem box12263_13_gram28_run0_eq : (box12263_13_gram24_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_13_gram28_run0 := by decide +kernel

private theorem box12263_13_gram28_run : box12263_13_gram24_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_13_gram28_run0 :=
  box12263_13_gram28_run0_eq

private def box12263_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram28_run0 0 0 8 11 (-174970418260590) false).map Grid.toRows)
private def box12263_13_gram28_left : Option (Grid 12) := box12263_13_gram28_leftRows.map Grid.ofRows
private theorem box12263_13_gram28_left_eq : splitChild? row12263Orientation.signs box12263_13_gram28_run0 0 0 8 11 (-174970418260590) false = box12263_13_gram28_left := by decide +kernel

private def box12263_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram28_run0 0 0 8 11 (-174970418260590) true).map Grid.toRows)
private def box12263_13_gram28_right : Option (Grid 12) := box12263_13_gram28_rightRows.map Grid.ofRows
private theorem box12263_13_gram28_right_eq : splitChild? row12263Orientation.signs box12263_13_gram28_run0 0 0 8 11 (-174970418260590) true = box12263_13_gram28_right := by decide +kernel

private def box12263_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram28_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12263_13_gram29_run0 : Option (Grid 12) := box12263_13_gram29_run0Rows.map Grid.ofRows
private theorem box12263_13_gram29_run0_eq : (box12263_13_gram28_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6)) = box12263_13_gram29_run0 := by decide +kernel

private theorem box12263_13_gram29_run : box12263_13_gram28_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6) = box12263_13_gram29_run0 :=
  box12263_13_gram29_run0_eq

private def box12263_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram29_run0 0 0 6 8 (-106991283110624) false).map Grid.toRows)
private def box12263_13_gram29_left : Option (Grid 12) := box12263_13_gram29_leftRows.map Grid.ofRows
private theorem box12263_13_gram29_left_eq : splitChild? row12263Orientation.signs box12263_13_gram29_run0 0 0 6 8 (-106991283110624) false = box12263_13_gram29_left := by decide +kernel

private def box12263_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram29_run0 0 0 6 8 (-106991283110624) true).map Grid.toRows)
private def box12263_13_gram29_right : Option (Grid 12) := box12263_13_gram29_rightRows.map Grid.ofRows
private theorem box12263_13_gram29_right_eq : splitChild? row12263Orientation.signs box12263_13_gram29_run0 0 0 6 8 (-106991283110624) true = box12263_13_gram29_right := by decide +kernel

private def box12263_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram29_left.bind (run row12263Orientation.signs 21 0x312032a82197a2b672b697a67296a986b285826591a4a1838173a98265b8a3b7b387a8b687b682b69286))).map Grid.toRows)
private def box12263_13_gram30_run0 : Option (Grid 12) := box12263_13_gram30_run0Rows.map Grid.ofRows
private theorem box12263_13_gram30_run0_eq : (box12263_13_gram29_left.bind (run row12263Orientation.signs 21 0x312032a82197a2b672b697a67296a986b285826591a4a1838173a98265b8a3b7b387a8b687b682b69286)) = box12263_13_gram30_run0 := by decide +kernel

private theorem box12263_13_gram30_run : box12263_13_gram29_left.bind (run row12263Orientation.signs 21 0x312032a82197a2b672b697a67296a986b285826591a4a1838173a98265b8a3b7b387a8b687b682b69286) = box12263_13_gram30_run0 :=
  box12263_13_gram30_run0_eq

def box12263_13_gram30 : Tree 12 := .close 21 0x312032a82197a2b672b697a67296a986b285826591a4a1838173a98265b8a3b7b387a8b687b682b69286
private theorem box12263_13_gram30_checked : box12263_13_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram30_run (by decide +kernel)

private def box12263_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram29_right.bind (run row12263Orientation.signs 16 0x312032a821979286826591a4a1838173a98265b8a3b7b387a8b687b672969286))).map Grid.toRows)
private def box12263_13_gram31_run0 : Option (Grid 12) := box12263_13_gram31_run0Rows.map Grid.ofRows
private theorem box12263_13_gram31_run0_eq : (box12263_13_gram29_right.bind (run row12263Orientation.signs 16 0x312032a821979286826591a4a1838173a98265b8a3b7b387a8b687b672969286)) = box12263_13_gram31_run0 := by decide +kernel

private theorem box12263_13_gram31_run : box12263_13_gram29_right.bind (run row12263Orientation.signs 16 0x312032a821979286826591a4a1838173a98265b8a3b7b387a8b687b672969286) = box12263_13_gram31_run0 :=
  box12263_13_gram31_run0_eq

def box12263_13_gram31 : Tree 12 := .close 16 0x312032a821979286826591a4a1838173a98265b8a3b7b387a8b687b672969286
private theorem box12263_13_gram31_checked : box12263_13_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram31_run (by decide +kernel)

def box12263_13_gram29 : Tree 12 := .split 3 0x82b5b28582b6 6 8 (-106991283110624) box12263_13_gram30 box12263_13_gram31
private theorem box12263_13_gram29_checked : box12263_13_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram29_run box12263_13_gram29_left_eq box12263_13_gram29_right_eq box12263_13_gram30_checked box12263_13_gram31_checked

private def box12263_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram28_right.bind (run row12263Orientation.signs 3 0xb985958665b8))).map Grid.toRows)
private def box12263_13_gram32_run0 : Option (Grid 12) := box12263_13_gram32_run0Rows.map Grid.ofRows
private theorem box12263_13_gram32_run0_eq : (box12263_13_gram28_right.bind (run row12263Orientation.signs 3 0xb985958665b8)) = box12263_13_gram32_run0 := by decide +kernel

private theorem box12263_13_gram32_run : box12263_13_gram28_right.bind (run row12263Orientation.signs 3 0xb985958665b8) = box12263_13_gram32_run0 :=
  box12263_13_gram32_run0_eq

private def box12263_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram32_run0 0 0 6 8 (-106991283110624) false).map Grid.toRows)
private def box12263_13_gram32_left : Option (Grid 12) := box12263_13_gram32_leftRows.map Grid.ofRows
private theorem box12263_13_gram32_left_eq : splitChild? row12263Orientation.signs box12263_13_gram32_run0 0 0 6 8 (-106991283110624) false = box12263_13_gram32_left := by decide +kernel

private def box12263_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram32_run0 0 0 6 8 (-106991283110624) true).map Grid.toRows)
private def box12263_13_gram32_right : Option (Grid 12) := box12263_13_gram32_rightRows.map Grid.ofRows
private theorem box12263_13_gram32_right_eq : splitChild? row12263Orientation.signs box12263_13_gram32_run0 0 0 6 8 (-106991283110624) true = box12263_13_gram32_right := by decide +kernel

private def box12263_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram32_left.bind (run row12263Orientation.signs 20 0x312021b932a8b197b9869286b985b285826591a4b183a183817365b8a3b7b387a8b687b682b69586))).map Grid.toRows)
private def box12263_13_gram33_run0 : Option (Grid 12) := box12263_13_gram33_run0Rows.map Grid.ofRows
private theorem box12263_13_gram33_run0_eq : (box12263_13_gram32_left.bind (run row12263Orientation.signs 20 0x312021b932a8b197b9869286b985b285826591a4b183a183817365b8a3b7b387a8b687b682b69586)) = box12263_13_gram33_run0 := by decide +kernel

private theorem box12263_13_gram33_run : box12263_13_gram32_left.bind (run row12263Orientation.signs 20 0x312021b932a8b197b9869286b985b285826591a4b183a183817365b8a3b7b387a8b687b682b69586) = box12263_13_gram33_run0 :=
  box12263_13_gram33_run0_eq

def box12263_13_gram33 : Tree 12 := .close 20 0x312021b932a8b197b9869286b985b285826591a4b183a183817365b8a3b7b387a8b687b682b69586
private theorem box12263_13_gram33_checked : box12263_13_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram33_run (by decide +kernel)

private def box12263_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram32_right.bind (run row12263Orientation.signs 11 0x719491749183817374ba93b7b497b38797b687b6b986))).map Grid.toRows)
private def box12263_13_gram34_run0 : Option (Grid 12) := box12263_13_gram34_run0Rows.map Grid.ofRows
private theorem box12263_13_gram34_run0_eq : (box12263_13_gram32_right.bind (run row12263Orientation.signs 11 0x719491749183817374ba93b7b497b38797b687b6b986)) = box12263_13_gram34_run0 := by decide +kernel

private theorem box12263_13_gram34_run : box12263_13_gram32_right.bind (run row12263Orientation.signs 11 0x719491749183817374ba93b7b497b38797b687b6b986) = box12263_13_gram34_run0 :=
  box12263_13_gram34_run0_eq

def box12263_13_gram34 : Tree 12 := .close 11 0x719491749183817374ba93b7b497b38797b687b6b986
private theorem box12263_13_gram34_checked : box12263_13_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram34_run (by decide +kernel)

def box12263_13_gram32 : Tree 12 := .split 3 0xb985958665b8 6 8 (-106991283110624) box12263_13_gram33 box12263_13_gram34
private theorem box12263_13_gram32_checked : box12263_13_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram32_run box12263_13_gram32_left_eq box12263_13_gram32_right_eq box12263_13_gram33_checked box12263_13_gram34_checked

def box12263_13_gram28 : Tree 12 := .split 2 0xa8b787b6 8 11 (-174970418260590) box12263_13_gram29 box12263_13_gram32
private theorem box12263_13_gram28_checked : box12263_13_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram28_run box12263_13_gram28_left_eq box12263_13_gram28_right_eq box12263_13_gram29_checked box12263_13_gram32_checked

def box12263_13_gram24 : Tree 12 := .split 0 0x0 8 11 (-186300274118918) box12263_13_gram25 box12263_13_gram28
private theorem box12263_13_gram24_checked : box12263_13_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram24_run box12263_13_gram24_left_eq box12263_13_gram24_right_eq box12263_13_gram25_checked box12263_13_gram28_checked

private theorem box12263_13_gram35_run : box12263_13_gram23_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram23_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram23_right

private def box12263_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram23_right 0 0 8 11 (-186300274118918) false).map Grid.toRows)
private def box12263_13_gram35_left : Option (Grid 12) := box12263_13_gram35_leftRows.map Grid.ofRows
private theorem box12263_13_gram35_left_eq : splitChild? row12263Orientation.signs box12263_13_gram23_right 0 0 8 11 (-186300274118918) false = box12263_13_gram35_left := by decide +kernel

private def box12263_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram23_right 0 0 8 11 (-186300274118918) true).map Grid.toRows)
private def box12263_13_gram35_right : Option (Grid 12) := box12263_13_gram35_rightRows.map Grid.ofRows
private theorem box12263_13_gram35_right_eq : splitChild? row12263Orientation.signs box12263_13_gram23_right 0 0 8 11 (-186300274118918) true = box12263_13_gram35_right := by decide +kernel

private def box12263_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram35_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6))).map Grid.toRows)
private def box12263_13_gram36_run0 : Option (Grid 12) := box12263_13_gram36_run0Rows.map Grid.ofRows
private theorem box12263_13_gram36_run0_eq : (box12263_13_gram35_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6)) = box12263_13_gram36_run0 := by decide +kernel

private theorem box12263_13_gram36_run : box12263_13_gram35_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6) = box12263_13_gram36_run0 :=
  box12263_13_gram36_run0_eq

private def box12263_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram36_run0 0 0 6 8 (-84331571393968) false).map Grid.toRows)
private def box12263_13_gram36_left : Option (Grid 12) := box12263_13_gram36_leftRows.map Grid.ofRows
private theorem box12263_13_gram36_left_eq : splitChild? row12263Orientation.signs box12263_13_gram36_run0 0 0 6 8 (-84331571393968) false = box12263_13_gram36_left := by decide +kernel

private def box12263_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram36_run0 0 0 6 8 (-84331571393968) true).map Grid.toRows)
private def box12263_13_gram36_right : Option (Grid 12) := box12263_13_gram36_rightRows.map Grid.ofRows
private theorem box12263_13_gram36_right_eq : splitChild? row12263Orientation.signs box12263_13_gram36_run0 0 0 6 8 (-84331571393968) true = box12263_13_gram36_right := by decide +kernel

private def box12263_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram36_left.bind (run row12263Orientation.signs 11 0x82b5b296928682b5b296928682b5a8b787b6b98687b5))).map Grid.toRows)
private def box12263_13_gram37_run0 : Option (Grid 12) := box12263_13_gram37_run0Rows.map Grid.ofRows
private theorem box12263_13_gram37_run0_eq : (box12263_13_gram36_left.bind (run row12263Orientation.signs 11 0x82b5b296928682b5b296928682b5a8b787b6b98687b5)) = box12263_13_gram37_run0 := by decide +kernel

private theorem box12263_13_gram37_run : box12263_13_gram36_left.bind (run row12263Orientation.signs 11 0x82b5b296928682b5b296928682b5a8b787b6b98687b5) = box12263_13_gram37_run0 :=
  box12263_13_gram37_run0_eq

private def box12263_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram37_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram37_left : Option (Grid 12) := box12263_13_gram37_leftRows.map Grid.ofRows
private theorem box12263_13_gram37_left_eq : splitChild? row12263Orientation.signs box12263_13_gram37_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram37_left := by decide +kernel

private def box12263_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram37_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram37_right : Option (Grid 12) := box12263_13_gram37_rightRows.map Grid.ofRows
private theorem box12263_13_gram37_right_eq : splitChild? row12263Orientation.signs box12263_13_gram37_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram37_right := by decide +kernel

private def box12263_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram37_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b682b6))).map Grid.toRows)
private def box12263_13_gram38_run0 : Option (Grid 12) := box12263_13_gram38_run0Rows.map Grid.ofRows
private theorem box12263_13_gram38_run0_eq : (box12263_13_gram37_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b682b6)) = box12263_13_gram38_run0 := by decide +kernel

private theorem box12263_13_gram38_run : box12263_13_gram37_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b682b6) = box12263_13_gram38_run0 :=
  box12263_13_gram38_run0_eq

def box12263_13_gram38 : Tree 12 := .close 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b682b6
private theorem box12263_13_gram38_checked : box12263_13_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram38_run (by decide +kernel)

private def box12263_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram37_right.bind (run row12263Orientation.signs 19 0x9174917292712130321032a872969286826591a4a1838173213065b832a8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram39_run0 : Option (Grid 12) := box12263_13_gram39_run0Rows.map Grid.ofRows
private theorem box12263_13_gram39_run0_eq : (box12263_13_gram37_right.bind (run row12263Orientation.signs 19 0x9174917292712130321032a872969286826591a4a1838173213065b832a8a3b7b387a8b687b6)) = box12263_13_gram39_run0 := by decide +kernel

private theorem box12263_13_gram39_run : box12263_13_gram37_right.bind (run row12263Orientation.signs 19 0x9174917292712130321032a872969286826591a4a1838173213065b832a8a3b7b387a8b687b6) = box12263_13_gram39_run0 :=
  box12263_13_gram39_run0_eq

def box12263_13_gram39 : Tree 12 := .close 19 0x9174917292712130321032a872969286826591a4a1838173213065b832a8a3b7b387a8b687b6
private theorem box12263_13_gram39_checked : box12263_13_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram39_run (by decide +kernel)

def box12263_13_gram37 : Tree 12 := .split 11 0x82b5b296928682b5b296928682b5a8b787b6b98687b5 8 11 (-197630129977246) box12263_13_gram38 box12263_13_gram39
private theorem box12263_13_gram37_checked : box12263_13_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram37_run box12263_13_gram37_left_eq box12263_13_gram37_right_eq box12263_13_gram38_checked box12263_13_gram39_checked

private def box12263_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram36_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5))).map Grid.toRows)
private def box12263_13_gram40_run0 : Option (Grid 12) := box12263_13_gram40_run0Rows.map Grid.ofRows
private theorem box12263_13_gram40_run0_eq : (box12263_13_gram36_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5)) = box12263_13_gram40_run0 := by decide +kernel

private theorem box12263_13_gram40_run : box12263_13_gram36_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5) = box12263_13_gram40_run0 :=
  box12263_13_gram40_run0_eq

private def box12263_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram40_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram40_left : Option (Grid 12) := box12263_13_gram40_leftRows.map Grid.ofRows
private theorem box12263_13_gram40_left_eq : splitChild? row12263Orientation.signs box12263_13_gram40_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram40_left := by decide +kernel

private def box12263_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram40_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram40_right : Option (Grid 12) := box12263_13_gram40_rightRows.map Grid.ofRows
private theorem box12263_13_gram40_right_eq : splitChild? row12263Orientation.signs box12263_13_gram40_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram40_right := by decide +kernel

private def box12263_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram40_left.bind (run row12263Orientation.signs 15 0x321021979174213032a89286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram41_run0 : Option (Grid 12) := box12263_13_gram41_run0Rows.map Grid.ofRows
private theorem box12263_13_gram41_run0_eq : (box12263_13_gram40_left.bind (run row12263Orientation.signs 15 0x321021979174213032a89286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_13_gram41_run0 := by decide +kernel

private theorem box12263_13_gram41_run : box12263_13_gram40_left.bind (run row12263Orientation.signs 15 0x321021979174213032a89286826591a4a183817365b8a3b7b387a8b687b6) = box12263_13_gram41_run0 :=
  box12263_13_gram41_run0_eq

def box12263_13_gram41 : Tree 12 := .close 15 0x321021979174213032a89286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_13_gram41_checked : box12263_13_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram41_run (by decide +kernel)

private def box12263_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram40_right.bind (run row12263Orientation.signs 15 0x91749172213032a872969286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram42_run0 : Option (Grid 12) := box12263_13_gram42_run0Rows.map Grid.ofRows
private theorem box12263_13_gram42_run0_eq : (box12263_13_gram40_right.bind (run row12263Orientation.signs 15 0x91749172213032a872969286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_13_gram42_run0 := by decide +kernel

private theorem box12263_13_gram42_run : box12263_13_gram40_right.bind (run row12263Orientation.signs 15 0x91749172213032a872969286826591a4a183817365b8a3b7b387a8b687b6) = box12263_13_gram42_run0 :=
  box12263_13_gram42_run0_eq

def box12263_13_gram42 : Tree 12 := .close 15 0x91749172213032a872969286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_13_gram42_checked : box12263_13_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram42_run (by decide +kernel)

def box12263_13_gram40 : Tree 12 := .split 3 0xa8b787b687b5 8 11 (-197630129977246) box12263_13_gram41 box12263_13_gram42
private theorem box12263_13_gram40_checked : box12263_13_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram40_run box12263_13_gram40_left_eq box12263_13_gram40_right_eq box12263_13_gram41_checked box12263_13_gram42_checked

def box12263_13_gram36 : Tree 12 := .split 4 0x75b887b575b887b6 6 8 (-84331571393968) box12263_13_gram37 box12263_13_gram40
private theorem box12263_13_gram36_checked : box12263_13_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram36_run box12263_13_gram36_left_eq box12263_13_gram36_right_eq box12263_13_gram37_checked box12263_13_gram40_checked

private def box12263_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram35_right.bind (run row12263Orientation.signs 4 0x65a775b865b887b6))).map Grid.toRows)
private def box12263_13_gram43_run0 : Option (Grid 12) := box12263_13_gram43_run0Rows.map Grid.ofRows
private theorem box12263_13_gram43_run0_eq : (box12263_13_gram35_right.bind (run row12263Orientation.signs 4 0x65a775b865b887b6)) = box12263_13_gram43_run0 := by decide +kernel

private theorem box12263_13_gram43_run : box12263_13_gram35_right.bind (run row12263Orientation.signs 4 0x65a775b865b887b6) = box12263_13_gram43_run0 :=
  box12263_13_gram43_run0_eq

private def box12263_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram43_run0 0 0 6 8 (-84331571393968) false).map Grid.toRows)
private def box12263_13_gram43_left : Option (Grid 12) := box12263_13_gram43_leftRows.map Grid.ofRows
private theorem box12263_13_gram43_left_eq : splitChild? row12263Orientation.signs box12263_13_gram43_run0 0 0 6 8 (-84331571393968) false = box12263_13_gram43_left := by decide +kernel

private def box12263_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram43_run0 0 0 6 8 (-84331571393968) true).map Grid.toRows)
private def box12263_13_gram43_right : Option (Grid 12) := box12263_13_gram43_rightRows.map Grid.ofRows
private theorem box12263_13_gram43_right_eq : splitChild? row12263Orientation.signs box12263_13_gram43_run0 0 0 6 8 (-84331571393968) true = box12263_13_gram43_right := by decide +kernel

private def box12263_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram43_left.bind (run row12263Orientation.signs 16 0x31202197917491a4a9b797b67296b986928682b5b985b2969586928682b565b8))).map Grid.toRows)
private def box12263_13_gram44_run0 : Option (Grid 12) := box12263_13_gram44_run0Rows.map Grid.ofRows
private theorem box12263_13_gram44_run0_eq : (box12263_13_gram43_left.bind (run row12263Orientation.signs 16 0x31202197917491a4a9b797b67296b986928682b5b985b2969586928682b565b8)) = box12263_13_gram44_run0 := by decide +kernel

private theorem box12263_13_gram44_run : box12263_13_gram43_left.bind (run row12263Orientation.signs 16 0x31202197917491a4a9b797b67296b986928682b5b985b2969586928682b565b8) = box12263_13_gram44_run0 :=
  box12263_13_gram44_run0_eq

def box12263_13_gram44 : Tree 12 := .close 16 0x31202197917491a4a9b797b67296b986928682b5b985b2969586928682b565b8
private theorem box12263_13_gram44_checked : box12263_13_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram44_run (by decide +kernel)

private def box12263_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram43_right.bind (run row12263Orientation.signs 13 0x972121303210219791749286826591a4a9b7b986b98565b89586))).map Grid.toRows)
private def box12263_13_gram45_run0 : Option (Grid 12) := box12263_13_gram45_run0Rows.map Grid.ofRows
private theorem box12263_13_gram45_run0_eq : (box12263_13_gram43_right.bind (run row12263Orientation.signs 13 0x972121303210219791749286826591a4a9b7b986b98565b89586)) = box12263_13_gram45_run0 := by decide +kernel

private theorem box12263_13_gram45_run : box12263_13_gram43_right.bind (run row12263Orientation.signs 13 0x972121303210219791749286826591a4a9b7b986b98565b89586) = box12263_13_gram45_run0 :=
  box12263_13_gram45_run0_eq

def box12263_13_gram45 : Tree 12 := .close 13 0x972121303210219791749286826591a4a9b7b986b98565b89586
private theorem box12263_13_gram45_checked : box12263_13_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram45_run (by decide +kernel)

def box12263_13_gram43 : Tree 12 := .split 4 0x65a775b865b887b6 6 8 (-84331571393968) box12263_13_gram44 box12263_13_gram45
private theorem box12263_13_gram43_checked : box12263_13_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram43_run box12263_13_gram43_left_eq box12263_13_gram43_right_eq box12263_13_gram44_checked box12263_13_gram45_checked

def box12263_13_gram35 : Tree 12 := .split 0 0x0 8 11 (-186300274118918) box12263_13_gram36 box12263_13_gram43
private theorem box12263_13_gram35_checked : box12263_13_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram35_run box12263_13_gram35_left_eq box12263_13_gram35_right_eq box12263_13_gram36_checked box12263_13_gram43_checked

def box12263_13_gram23 : Tree 12 := .split 0 0x0 6 8 (-95661427252296) box12263_13_gram24 box12263_13_gram35
private theorem box12263_13_gram23_checked : box12263_13_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram23_run box12263_13_gram23_left_eq box12263_13_gram23_right_eq box12263_13_gram24_checked box12263_13_gram35_checked

private theorem box12263_13_gram46_run : box12263_13_gram22_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram22_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram22_right

private def box12263_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram22_right 0 0 6 8 (-95661427252296) false).map Grid.toRows)
private def box12263_13_gram46_left : Option (Grid 12) := box12263_13_gram46_leftRows.map Grid.ofRows
private theorem box12263_13_gram46_left_eq : splitChild? row12263Orientation.signs box12263_13_gram22_right 0 0 6 8 (-95661427252296) false = box12263_13_gram46_left := by decide +kernel

private def box12263_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram22_right 0 0 6 8 (-95661427252296) true).map Grid.toRows)
private def box12263_13_gram46_right : Option (Grid 12) := box12263_13_gram46_rightRows.map Grid.ofRows
private theorem box12263_13_gram46_right_eq : splitChild? row12263Orientation.signs box12263_13_gram22_right 0 0 6 8 (-95661427252296) true = box12263_13_gram46_right := by decide +kernel

private theorem box12263_13_gram47_run : box12263_13_gram46_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram46_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram46_left

private def box12263_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram46_left 0 0 8 11 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram47_left : Option (Grid 12) := box12263_13_gram47_leftRows.map Grid.ofRows
private theorem box12263_13_gram47_left_eq : splitChild? row12263Orientation.signs box12263_13_gram46_left 0 0 8 11 (-140980850685607) false = box12263_13_gram47_left := by decide +kernel

private def box12263_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram46_left 0 0 8 11 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram47_right : Option (Grid 12) := box12263_13_gram47_rightRows.map Grid.ofRows
private theorem box12263_13_gram47_right_eq : splitChild? row12263Orientation.signs box12263_13_gram46_left 0 0 8 11 (-140980850685607) true = box12263_13_gram47_right := by decide +kernel

private def box12263_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram47_left.bind (run row12263Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box12263_13_gram48_run0 : Option (Grid 12) := box12263_13_gram48_run0Rows.map Grid.ofRows
private theorem box12263_13_gram48_run0_eq : (box12263_13_gram47_left.bind (run row12263Orientation.signs 1 0x65b8)) = box12263_13_gram48_run0 := by decide +kernel

private theorem box12263_13_gram48_run : box12263_13_gram47_left.bind (run row12263Orientation.signs 1 0x65b8) = box12263_13_gram48_run0 :=
  box12263_13_gram48_run0_eq

private def box12263_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram48_run0 0 0 6 8 (-106991283110624) false).map Grid.toRows)
private def box12263_13_gram48_left : Option (Grid 12) := box12263_13_gram48_leftRows.map Grid.ofRows
private theorem box12263_13_gram48_left_eq : splitChild? row12263Orientation.signs box12263_13_gram48_run0 0 0 6 8 (-106991283110624) false = box12263_13_gram48_left := by decide +kernel

private def box12263_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram48_run0 0 0 6 8 (-106991283110624) true).map Grid.toRows)
private def box12263_13_gram48_right : Option (Grid 12) := box12263_13_gram48_rightRows.map Grid.ofRows
private theorem box12263_13_gram48_right_eq : splitChild? row12263Orientation.signs box12263_13_gram48_run0 0 0 6 8 (-106991283110624) true = box12263_13_gram48_right := by decide +kernel

private def box12263_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram48_left.bind (run row12263Orientation.signs 12 0x91749183817374a9a9b793b7b38797b687b6b986b9859586))).map Grid.toRows)
private def box12263_13_gram49_run0 : Option (Grid 12) := box12263_13_gram49_run0Rows.map Grid.ofRows
private theorem box12263_13_gram49_run0_eq : (box12263_13_gram48_left.bind (run row12263Orientation.signs 12 0x91749183817374a9a9b793b7b38797b687b6b986b9859586)) = box12263_13_gram49_run0 := by decide +kernel

private theorem box12263_13_gram49_run : box12263_13_gram48_left.bind (run row12263Orientation.signs 12 0x91749183817374a9a9b793b7b38797b687b6b986b9859586) = box12263_13_gram49_run0 :=
  box12263_13_gram49_run0_eq

def box12263_13_gram49 : Tree 12 := .close 12 0x91749183817374a9a9b793b7b38797b687b6b986b9859586
private theorem box12263_13_gram49_checked : box12263_13_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram49_run (by decide +kernel)

private def box12263_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram48_right.bind (run row12263Orientation.signs 14 0x719491749183817374ba93b7b497b38797b687b6b896b986b9859586))).map Grid.toRows)
private def box12263_13_gram50_run0 : Option (Grid 12) := box12263_13_gram50_run0Rows.map Grid.ofRows
private theorem box12263_13_gram50_run0_eq : (box12263_13_gram48_right.bind (run row12263Orientation.signs 14 0x719491749183817374ba93b7b497b38797b687b6b896b986b9859586)) = box12263_13_gram50_run0 := by decide +kernel

private theorem box12263_13_gram50_run : box12263_13_gram48_right.bind (run row12263Orientation.signs 14 0x719491749183817374ba93b7b497b38797b687b6b896b986b9859586) = box12263_13_gram50_run0 :=
  box12263_13_gram50_run0_eq

def box12263_13_gram50 : Tree 12 := .close 14 0x719491749183817374ba93b7b497b38797b687b6b896b986b9859586
private theorem box12263_13_gram50_checked : box12263_13_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram50_run (by decide +kernel)

def box12263_13_gram48 : Tree 12 := .split 1 0x65b8 6 8 (-106991283110624) box12263_13_gram49 box12263_13_gram50
private theorem box12263_13_gram48_checked : box12263_13_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram48_run box12263_13_gram48_left_eq box12263_13_gram48_right_eq box12263_13_gram49_checked box12263_13_gram50_checked

private def box12263_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram47_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8))).map Grid.toRows)
private def box12263_13_gram51_run0 : Option (Grid 12) := box12263_13_gram51_run0Rows.map Grid.ofRows
private theorem box12263_13_gram51_run0_eq : (box12263_13_gram47_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8)) = box12263_13_gram51_run0 := by decide +kernel

private theorem box12263_13_gram51_run : box12263_13_gram47_right.bind (run row12263Orientation.signs 5 0xb896b986b985958665b8) = box12263_13_gram51_run0 :=
  box12263_13_gram51_run0_eq

def box12263_13_gram51 : Tree 12 := .close 5 0xb896b986b985958665b8
private theorem box12263_13_gram51_checked : box12263_13_gram51.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram51_run (by decide +kernel)

def box12263_13_gram47 : Tree 12 := .split 0 0x0 8 11 (-140980850685607) box12263_13_gram48 box12263_13_gram51
private theorem box12263_13_gram47_checked : box12263_13_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram47_run box12263_13_gram47_left_eq box12263_13_gram47_right_eq box12263_13_gram48_checked box12263_13_gram51_checked

private theorem box12263_13_gram52_run : box12263_13_gram46_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram46_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram46_right

private def box12263_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram46_right 0 0 8 11 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram52_left : Option (Grid 12) := box12263_13_gram52_leftRows.map Grid.ofRows
private theorem box12263_13_gram52_left_eq : splitChild? row12263Orientation.signs box12263_13_gram46_right 0 0 8 11 (-140980850685607) false = box12263_13_gram52_left := by decide +kernel

private def box12263_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram46_right 0 0 8 11 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram52_right : Option (Grid 12) := box12263_13_gram52_rightRows.map Grid.ofRows
private theorem box12263_13_gram52_right_eq : splitChild? row12263Orientation.signs box12263_13_gram46_right 0 0 8 11 (-140980850685607) true = box12263_13_gram52_right := by decide +kernel

private def box12263_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram52_left.bind (run row12263Orientation.signs 22 0x7162729192712130321021976194917474ba64bab497619797b6b986b985958665a775b865b887b6928682b5))).map Grid.toRows)
private def box12263_13_gram53_run0 : Option (Grid 12) := box12263_13_gram53_run0Rows.map Grid.ofRows
private theorem box12263_13_gram53_run0_eq : (box12263_13_gram52_left.bind (run row12263Orientation.signs 22 0x7162729192712130321021976194917474ba64bab497619797b6b986b985958665a775b865b887b6928682b5)) = box12263_13_gram53_run0 := by decide +kernel

private theorem box12263_13_gram53_run : box12263_13_gram52_left.bind (run row12263Orientation.signs 22 0x7162729192712130321021976194917474ba64bab497619797b6b986b985958665a775b865b887b6928682b5) = box12263_13_gram53_run0 :=
  box12263_13_gram53_run0_eq

def box12263_13_gram53 : Tree 12 := .close 22 0x7162729192712130321021976194917474ba64bab497619797b6b986b985958665a775b865b887b6928682b5
private theorem box12263_13_gram53_checked : box12263_13_gram53.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram53_run (by decide +kernel)

private def box12263_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram52_right.bind (run row12263Orientation.signs 20 0x219797b672b6b986b286928672868265917487b986b974a965b8a9b797b6b896b986b985958665b8))).map Grid.toRows)
private def box12263_13_gram54_run0 : Option (Grid 12) := box12263_13_gram54_run0Rows.map Grid.ofRows
private theorem box12263_13_gram54_run0_eq : (box12263_13_gram52_right.bind (run row12263Orientation.signs 20 0x219797b672b6b986b286928672868265917487b986b974a965b8a9b797b6b896b986b985958665b8)) = box12263_13_gram54_run0 := by decide +kernel

private theorem box12263_13_gram54_run : box12263_13_gram52_right.bind (run row12263Orientation.signs 20 0x219797b672b6b986b286928672868265917487b986b974a965b8a9b797b6b896b986b985958665b8) = box12263_13_gram54_run0 :=
  box12263_13_gram54_run0_eq

def box12263_13_gram54 : Tree 12 := .close 20 0x219797b672b6b986b286928672868265917487b986b974a965b8a9b797b6b896b986b985958665b8
private theorem box12263_13_gram54_checked : box12263_13_gram54.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram54_run (by decide +kernel)

def box12263_13_gram52 : Tree 12 := .split 0 0x0 8 11 (-140980850685607) box12263_13_gram53 box12263_13_gram54
private theorem box12263_13_gram52_checked : box12263_13_gram52.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram52_run box12263_13_gram52_left_eq box12263_13_gram52_right_eq box12263_13_gram53_checked box12263_13_gram54_checked

def box12263_13_gram46 : Tree 12 := .split 0 0x0 6 8 (-95661427252296) box12263_13_gram47 box12263_13_gram52
private theorem box12263_13_gram46_checked : box12263_13_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram46_run box12263_13_gram46_left_eq box12263_13_gram46_right_eq box12263_13_gram47_checked box12263_13_gram52_checked

def box12263_13_gram22 : Tree 12 := .split 0 0x0 8 11 (-163640562402262) box12263_13_gram23 box12263_13_gram46
private theorem box12263_13_gram22_checked : box12263_13_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram22_run box12263_13_gram22_left_eq box12263_13_gram22_right_eq box12263_13_gram23_checked box12263_13_gram46_checked

private theorem box12263_13_gram55_run : box12263_13_gram21_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram21_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram21_right

private def box12263_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram21_right 0 0 8 11 (-163640562402262) false).map Grid.toRows)
private def box12263_13_gram55_left : Option (Grid 12) := box12263_13_gram55_leftRows.map Grid.ofRows
private theorem box12263_13_gram55_left_eq : splitChild? row12263Orientation.signs box12263_13_gram21_right 0 0 8 11 (-163640562402262) false = box12263_13_gram55_left := by decide +kernel

private def box12263_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram21_right 0 0 8 11 (-163640562402262) true).map Grid.toRows)
private def box12263_13_gram55_right : Option (Grid 12) := box12263_13_gram55_rightRows.map Grid.ofRows
private theorem box12263_13_gram55_right_eq : splitChild? row12263Orientation.signs box12263_13_gram21_right 0 0 8 11 (-163640562402262) true = box12263_13_gram55_right := by decide +kernel

private theorem box12263_13_gram56_run : box12263_13_gram55_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram55_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram55_left

private def box12263_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram55_left 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box12263_13_gram56_left : Option (Grid 12) := box12263_13_gram56_leftRows.map Grid.ofRows
private theorem box12263_13_gram56_left_eq : splitChild? row12263Orientation.signs box12263_13_gram55_left 0 0 6 8 (-50342003818984) false = box12263_13_gram56_left := by decide +kernel

private def box12263_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram55_left 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box12263_13_gram56_right : Option (Grid 12) := box12263_13_gram56_rightRows.map Grid.ofRows
private theorem box12263_13_gram56_right_eq : splitChild? row12263Orientation.signs box12263_13_gram55_left 0 0 6 8 (-50342003818984) true = box12263_13_gram56_right := by decide +kernel

private theorem box12263_13_gram57_run : box12263_13_gram56_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram56_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram56_left

private def box12263_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram56_left 0 0 8 11 (-186300274118918) false).map Grid.toRows)
private def box12263_13_gram57_left : Option (Grid 12) := box12263_13_gram57_leftRows.map Grid.ofRows
private theorem box12263_13_gram57_left_eq : splitChild? row12263Orientation.signs box12263_13_gram56_left 0 0 8 11 (-186300274118918) false = box12263_13_gram57_left := by decide +kernel

private def box12263_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram56_left 0 0 8 11 (-186300274118918) true).map Grid.toRows)
private def box12263_13_gram57_right : Option (Grid 12) := box12263_13_gram57_rightRows.map Grid.ofRows
private theorem box12263_13_gram57_right_eq : splitChild? row12263Orientation.signs box12263_13_gram56_left 0 0 8 11 (-186300274118918) true = box12263_13_gram57_right := by decide +kernel

private def box12263_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram57_left.bind (run row12263Orientation.signs 3 0x87b575b665b8))).map Grid.toRows)
private def box12263_13_gram58_run0 : Option (Grid 12) := box12263_13_gram58_run0Rows.map Grid.ofRows
private theorem box12263_13_gram58_run0_eq : (box12263_13_gram57_left.bind (run row12263Orientation.signs 3 0x87b575b665b8)) = box12263_13_gram58_run0 := by decide +kernel

private theorem box12263_13_gram58_run : box12263_13_gram57_left.bind (run row12263Orientation.signs 3 0x87b575b665b8) = box12263_13_gram58_run0 :=
  box12263_13_gram58_run0_eq

private def box12263_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram58_run0 0 0 6 8 (-61671859677312) false).map Grid.toRows)
private def box12263_13_gram58_left : Option (Grid 12) := box12263_13_gram58_leftRows.map Grid.ofRows
private theorem box12263_13_gram58_left_eq : splitChild? row12263Orientation.signs box12263_13_gram58_run0 0 0 6 8 (-61671859677312) false = box12263_13_gram58_left := by decide +kernel

private def box12263_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram58_run0 0 0 6 8 (-61671859677312) true).map Grid.toRows)
private def box12263_13_gram58_right : Option (Grid 12) := box12263_13_gram58_rightRows.map Grid.ofRows
private theorem box12263_13_gram58_right_eq : splitChild? row12263Orientation.signs box12263_13_gram58_run0 0 0 6 8 (-61671859677312) true = box12263_13_gram58_right := by decide +kernel

private def box12263_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram58_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_13_gram59_run0 : Option (Grid 12) := box12263_13_gram59_run0Rows.map Grid.ofRows
private theorem box12263_13_gram59_run0_eq : (box12263_13_gram58_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_13_gram59_run0 := by decide +kernel

private theorem box12263_13_gram59_run : box12263_13_gram58_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_13_gram59_run0 :=
  box12263_13_gram59_run0_eq

private def box12263_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram59_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram59_left : Option (Grid 12) := box12263_13_gram59_leftRows.map Grid.ofRows
private theorem box12263_13_gram59_left_eq : splitChild? row12263Orientation.signs box12263_13_gram59_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram59_left := by decide +kernel

private def box12263_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram59_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram59_right : Option (Grid 12) := box12263_13_gram59_rightRows.map Grid.ofRows
private theorem box12263_13_gram59_right_eq : splitChild? row12263Orientation.signs box12263_13_gram59_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram59_right := by decide +kernel

private def box12263_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram59_left.bind (run row12263Orientation.signs 17 0x2197719491749172213072a832a89286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram60_run0 : Option (Grid 12) := box12263_13_gram60_run0Rows.map Grid.ofRows
private theorem box12263_13_gram60_run0_eq : (box12263_13_gram59_left.bind (run row12263Orientation.signs 17 0x2197719491749172213072a832a89286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_13_gram60_run0 := by decide +kernel

private theorem box12263_13_gram60_run : box12263_13_gram59_left.bind (run row12263Orientation.signs 17 0x2197719491749172213072a832a89286826591a4a183817365b8a3b7b387a8b687b6) = box12263_13_gram60_run0 :=
  box12263_13_gram60_run0_eq

def box12263_13_gram60 : Tree 12 := .close 17 0x2197719491749172213072a832a89286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_13_gram60_checked : box12263_13_gram60.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram60_run (by decide +kernel)

private def box12263_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram59_right.bind (run row12263Orientation.signs 14 0x719491749172213032a87296a2869286826565b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram61_run0 : Option (Grid 12) := box12263_13_gram61_run0Rows.map Grid.ofRows
private theorem box12263_13_gram61_run0_eq : (box12263_13_gram59_right.bind (run row12263Orientation.signs 14 0x719491749172213032a87296a2869286826565b8a3b7b387a8b687b6)) = box12263_13_gram61_run0 := by decide +kernel

private theorem box12263_13_gram61_run : box12263_13_gram59_right.bind (run row12263Orientation.signs 14 0x719491749172213032a87296a2869286826565b8a3b7b387a8b687b6) = box12263_13_gram61_run0 :=
  box12263_13_gram61_run0_eq

def box12263_13_gram61 : Tree 12 := .close 14 0x719491749172213032a87296a2869286826565b8a3b7b387a8b687b6
private theorem box12263_13_gram61_checked : box12263_13_gram61.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram61_run (by decide +kernel)

def box12263_13_gram59 : Tree 12 := .split 2 0xa8b787b6 8 11 (-197630129977246) box12263_13_gram60 box12263_13_gram61
private theorem box12263_13_gram59_checked : box12263_13_gram59.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram59_run box12263_13_gram59_left_eq box12263_13_gram59_right_eq box12263_13_gram60_checked box12263_13_gram61_checked

private def box12263_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram58_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8))).map Grid.toRows)
private def box12263_13_gram62_run0 : Option (Grid 12) := box12263_13_gram62_run0Rows.map Grid.ofRows
private theorem box12263_13_gram62_run0_eq : (box12263_13_gram58_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8)) = box12263_13_gram62_run0 := by decide +kernel

private theorem box12263_13_gram62_run : box12263_13_gram58_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8) = box12263_13_gram62_run0 :=
  box12263_13_gram62_run0_eq

private def box12263_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram62_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram62_left : Option (Grid 12) := box12263_13_gram62_leftRows.map Grid.ofRows
private theorem box12263_13_gram62_left_eq : splitChild? row12263Orientation.signs box12263_13_gram62_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram62_left := by decide +kernel

private def box12263_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram62_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram62_right : Option (Grid 12) := box12263_13_gram62_rightRows.map Grid.ofRows
private theorem box12263_13_gram62_right_eq : splitChild? row12263Orientation.signs box12263_13_gram62_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram62_right := by decide +kernel

private def box12263_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram62_left.bind (run row12263Orientation.signs 32 0x71949174718381a2917221303210a286a194719482a391723241213072a832a8429772964296a2869286826565b842a8a3b743b7b4978497b387a8b687b6b986))).map Grid.toRows)
private def box12263_13_gram63_run0 : Option (Grid 12) := box12263_13_gram63_run0Rows.map Grid.ofRows
private theorem box12263_13_gram63_run0_eq : (box12263_13_gram62_left.bind (run row12263Orientation.signs 32 0x71949174718381a2917221303210a286a194719482a391723241213072a832a8429772964296a2869286826565b842a8a3b743b7b4978497b387a8b687b6b986)) = box12263_13_gram63_run0 := by decide +kernel

private theorem box12263_13_gram63_run : box12263_13_gram62_left.bind (run row12263Orientation.signs 32 0x71949174718381a2917221303210a286a194719482a391723241213072a832a8429772964296a2869286826565b842a8a3b743b7b4978497b387a8b687b6b986) = box12263_13_gram63_run0 :=
  box12263_13_gram63_run0_eq

def box12263_13_gram63 : Tree 12 := .close 32 0x71949174718381a2917221303210a286a194719482a391723241213072a832a8429772964296a2869286826565b842a8a3b743b7b4978497b387a8b687b6b986
private theorem box12263_13_gram63_checked : box12263_13_gram63.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram63_run (by decide +kernel)

private def box12263_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram62_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985))).map Grid.toRows)
private def box12263_13_gram64_run0 : Option (Grid 12) := box12263_13_gram64_run0Rows.map Grid.ofRows
private theorem box12263_13_gram64_run0_eq : (box12263_13_gram62_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985)) = box12263_13_gram64_run0 := by decide +kernel

private theorem box12263_13_gram64_run : box12263_13_gram62_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985) = box12263_13_gram64_run0 :=
  box12263_13_gram64_run0_eq

def box12263_13_gram64 : Tree 12 := .close 11 0x321032a8219792868265917465b8a8b697b6b986b985
private theorem box12263_13_gram64_checked : box12263_13_gram64.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram64_run (by decide +kernel)

def box12263_13_gram62 : Tree 12 := .split 6 0xa8b787b687b575b6958665b8 8 11 (-197630129977246) box12263_13_gram63 box12263_13_gram64
private theorem box12263_13_gram62_checked : box12263_13_gram62.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram62_run box12263_13_gram62_left_eq box12263_13_gram62_right_eq box12263_13_gram63_checked box12263_13_gram64_checked

def box12263_13_gram58 : Tree 12 := .split 3 0x87b575b665b8 6 8 (-61671859677312) box12263_13_gram59 box12263_13_gram62
private theorem box12263_13_gram58_checked : box12263_13_gram58.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram58_run box12263_13_gram58_left_eq box12263_13_gram58_right_eq box12263_13_gram59_checked box12263_13_gram62_checked

private def box12263_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram57_right.bind (run row12263Orientation.signs 5 0xb985958665b8a8b787b6))).map Grid.toRows)
private def box12263_13_gram65_run0 : Option (Grid 12) := box12263_13_gram65_run0Rows.map Grid.ofRows
private theorem box12263_13_gram65_run0_eq : (box12263_13_gram57_right.bind (run row12263Orientation.signs 5 0xb985958665b8a8b787b6)) = box12263_13_gram65_run0 := by decide +kernel

private theorem box12263_13_gram65_run : box12263_13_gram57_right.bind (run row12263Orientation.signs 5 0xb985958665b8a8b787b6) = box12263_13_gram65_run0 :=
  box12263_13_gram65_run0_eq

private def box12263_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram65_run0 0 0 6 8 (-61671859677312) false).map Grid.toRows)
private def box12263_13_gram65_left : Option (Grid 12) := box12263_13_gram65_leftRows.map Grid.ofRows
private theorem box12263_13_gram65_left_eq : splitChild? row12263Orientation.signs box12263_13_gram65_run0 0 0 6 8 (-61671859677312) false = box12263_13_gram65_left := by decide +kernel

private def box12263_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram65_run0 0 0 6 8 (-61671859677312) true).map Grid.toRows)
private def box12263_13_gram65_right : Option (Grid 12) := box12263_13_gram65_rightRows.map Grid.ofRows
private theorem box12263_13_gram65_right_eq : splitChild? row12263Orientation.signs box12263_13_gram65_run0 0 0 6 8 (-61671859677312) true = box12263_13_gram65_right := by decide +kernel

private def box12263_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram65_left.bind (run row12263Orientation.signs 16 0x3120219797a67296917432a8a9b697a69286826591a465b865a8a9b7a8b6b986))).map Grid.toRows)
private def box12263_13_gram66_run0 : Option (Grid 12) := box12263_13_gram66_run0Rows.map Grid.ofRows
private theorem box12263_13_gram66_run0_eq : (box12263_13_gram65_left.bind (run row12263Orientation.signs 16 0x3120219797a67296917432a8a9b697a69286826591a465b865a8a9b7a8b6b986)) = box12263_13_gram66_run0 := by decide +kernel

private theorem box12263_13_gram66_run : box12263_13_gram65_left.bind (run row12263Orientation.signs 16 0x3120219797a67296917432a8a9b697a69286826591a465b865a8a9b7a8b6b986) = box12263_13_gram66_run0 :=
  box12263_13_gram66_run0_eq

def box12263_13_gram66 : Tree 12 := .close 16 0x3120219797a67296917432a8a9b697a69286826591a465b865a8a9b7a8b6b986
private theorem box12263_13_gram66_checked : box12263_13_gram66.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram66_run (by decide +kernel)

private def box12263_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram65_right.bind (run row12263Orientation.signs 27 0x71949174718391a281a2a13221303210a9b697a6a986a1949172213032a8a9b797b6b986a2869286b985826565b865a8a8b687b69586))).map Grid.toRows)
private def box12263_13_gram67_run0 : Option (Grid 12) := box12263_13_gram67_run0Rows.map Grid.ofRows
private theorem box12263_13_gram67_run0_eq : (box12263_13_gram65_right.bind (run row12263Orientation.signs 27 0x71949174718391a281a2a13221303210a9b697a6a986a1949172213032a8a9b797b6b986a2869286b985826565b865a8a8b687b69586)) = box12263_13_gram67_run0 := by decide +kernel

private theorem box12263_13_gram67_run : box12263_13_gram65_right.bind (run row12263Orientation.signs 27 0x71949174718391a281a2a13221303210a9b697a6a986a1949172213032a8a9b797b6b986a2869286b985826565b865a8a8b687b69586) = box12263_13_gram67_run0 :=
  box12263_13_gram67_run0_eq

def box12263_13_gram67 : Tree 12 := .close 27 0x71949174718391a281a2a13221303210a9b697a6a986a1949172213032a8a9b797b6b986a2869286b985826565b865a8a8b687b69586
private theorem box12263_13_gram67_checked : box12263_13_gram67.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram67_run (by decide +kernel)

def box12263_13_gram65 : Tree 12 := .split 5 0xb985958665b8a8b787b6 6 8 (-61671859677312) box12263_13_gram66 box12263_13_gram67
private theorem box12263_13_gram65_checked : box12263_13_gram65.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram65_run box12263_13_gram65_left_eq box12263_13_gram65_right_eq box12263_13_gram66_checked box12263_13_gram67_checked

def box12263_13_gram57 : Tree 12 := .split 0 0x0 8 11 (-186300274118918) box12263_13_gram58 box12263_13_gram65
private theorem box12263_13_gram57_checked : box12263_13_gram57.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram57_run box12263_13_gram57_left_eq box12263_13_gram57_right_eq box12263_13_gram58_checked box12263_13_gram65_checked

private theorem box12263_13_gram68_run : box12263_13_gram56_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram56_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram56_right

private def box12263_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram56_right 0 0 8 11 (-186300274118918) false).map Grid.toRows)
private def box12263_13_gram68_left : Option (Grid 12) := box12263_13_gram68_leftRows.map Grid.ofRows
private theorem box12263_13_gram68_left_eq : splitChild? row12263Orientation.signs box12263_13_gram56_right 0 0 8 11 (-186300274118918) false = box12263_13_gram68_left := by decide +kernel

private def box12263_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram56_right 0 0 8 11 (-186300274118918) true).map Grid.toRows)
private def box12263_13_gram68_right : Option (Grid 12) := box12263_13_gram68_rightRows.map Grid.ofRows
private theorem box12263_13_gram68_right_eq : splitChild? row12263Orientation.signs box12263_13_gram56_right 0 0 8 11 (-186300274118918) true = box12263_13_gram68_right := by decide +kernel

private theorem box12263_13_gram69_run : box12263_13_gram68_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram68_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram68_left

private def box12263_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram68_left 0 0 6 8 (-39012147960656) false).map Grid.toRows)
private def box12263_13_gram69_left : Option (Grid 12) := box12263_13_gram69_leftRows.map Grid.ofRows
private theorem box12263_13_gram69_left_eq : splitChild? row12263Orientation.signs box12263_13_gram68_left 0 0 6 8 (-39012147960656) false = box12263_13_gram69_left := by decide +kernel

private def box12263_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram68_left 0 0 6 8 (-39012147960656) true).map Grid.toRows)
private def box12263_13_gram69_right : Option (Grid 12) := box12263_13_gram69_rightRows.map Grid.ofRows
private theorem box12263_13_gram69_right_eq : splitChild? row12263Orientation.signs box12263_13_gram68_left 0 0 6 8 (-39012147960656) true = box12263_13_gram69_right := by decide +kernel

private def box12263_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram69_left.bind (run row12263Orientation.signs 4 0x75b6958665b8a8b6))).map Grid.toRows)
private def box12263_13_gram70_run0 : Option (Grid 12) := box12263_13_gram70_run0Rows.map Grid.ofRows
private theorem box12263_13_gram70_run0_eq : (box12263_13_gram69_left.bind (run row12263Orientation.signs 4 0x75b6958665b8a8b6)) = box12263_13_gram70_run0 := by decide +kernel

private theorem box12263_13_gram70_run : box12263_13_gram69_left.bind (run row12263Orientation.signs 4 0x75b6958665b8a8b6) = box12263_13_gram70_run0 :=
  box12263_13_gram70_run0_eq

private def box12263_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram70_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram70_left : Option (Grid 12) := box12263_13_gram70_leftRows.map Grid.ofRows
private theorem box12263_13_gram70_left_eq : splitChild? row12263Orientation.signs box12263_13_gram70_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram70_left := by decide +kernel

private def box12263_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram70_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram70_right : Option (Grid 12) := box12263_13_gram70_rightRows.map Grid.ofRows
private theorem box12263_13_gram70_right_eq : splitChild? row12263Orientation.signs box12263_13_gram70_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram70_right := by decide +kernel

private def box12263_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram70_left.bind (run row12263Orientation.signs 25 0x219792b672b6b2869286b285917482a32130321097b6a286b985213072a832a8a8b69586a286826565b8a8b787b6b98687b5))).map Grid.toRows)
private def box12263_13_gram71_run0 : Option (Grid 12) := box12263_13_gram71_run0Rows.map Grid.ofRows
private theorem box12263_13_gram71_run0_eq : (box12263_13_gram70_left.bind (run row12263Orientation.signs 25 0x219792b672b6b2869286b285917482a32130321097b6a286b985213072a832a8a8b69586a286826565b8a8b787b6b98687b5)) = box12263_13_gram71_run0 := by decide +kernel

private theorem box12263_13_gram71_run : box12263_13_gram70_left.bind (run row12263Orientation.signs 25 0x219792b672b6b2869286b285917482a32130321097b6a286b985213072a832a8a8b69586a286826565b8a8b787b6b98687b5) = box12263_13_gram71_run0 :=
  box12263_13_gram71_run0_eq

def box12263_13_gram71 : Tree 12 := .close 25 0x219792b672b6b2869286b285917482a32130321097b6a286b985213072a832a8a8b69586a286826565b8a8b787b6b98687b5
private theorem box12263_13_gram71_checked : box12263_13_gram71.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram71_run (by decide +kernel)

private def box12263_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram70_right.bind (run row12263Orientation.signs 19 0x321032a82197a8b672b697a67296a986b28692868265917465b8a9b7a8b797b687b6b986b985))).map Grid.toRows)
private def box12263_13_gram72_run0 : Option (Grid 12) := box12263_13_gram72_run0Rows.map Grid.ofRows
private theorem box12263_13_gram72_run0_eq : (box12263_13_gram70_right.bind (run row12263Orientation.signs 19 0x321032a82197a8b672b697a67296a986b28692868265917465b8a9b7a8b797b687b6b986b985)) = box12263_13_gram72_run0 := by decide +kernel

private theorem box12263_13_gram72_run : box12263_13_gram70_right.bind (run row12263Orientation.signs 19 0x321032a82197a8b672b697a67296a986b28692868265917465b8a9b7a8b797b687b6b986b985) = box12263_13_gram72_run0 :=
  box12263_13_gram72_run0_eq

def box12263_13_gram72 : Tree 12 := .close 19 0x321032a82197a8b672b697a67296a986b28692868265917465b8a9b7a8b797b687b6b986b985
private theorem box12263_13_gram72_checked : box12263_13_gram72.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram72_run (by decide +kernel)

def box12263_13_gram70 : Tree 12 := .split 4 0x75b6958665b8a8b6 8 11 (-197630129977246) box12263_13_gram71 box12263_13_gram72
private theorem box12263_13_gram70_checked : box12263_13_gram70.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram70_run box12263_13_gram70_left_eq box12263_13_gram70_right_eq box12263_13_gram71_checked box12263_13_gram72_checked

private def box12263_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram69_right.bind (run row12263Orientation.signs 12 0xa986a8b6a8b787b6879697b6b9859586826565b86598b986))).map Grid.toRows)
private def box12263_13_gram73_run0 : Option (Grid 12) := box12263_13_gram73_run0Rows.map Grid.ofRows
private theorem box12263_13_gram73_run0_eq : (box12263_13_gram69_right.bind (run row12263Orientation.signs 12 0xa986a8b6a8b787b6879697b6b9859586826565b86598b986)) = box12263_13_gram73_run0 := by decide +kernel

private theorem box12263_13_gram73_run : box12263_13_gram69_right.bind (run row12263Orientation.signs 12 0xa986a8b6a8b787b6879697b6b9859586826565b86598b986) = box12263_13_gram73_run0 :=
  box12263_13_gram73_run0_eq

private def box12263_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram73_run0 0 0 8 11 (-197630129977246) false).map Grid.toRows)
private def box12263_13_gram73_left : Option (Grid 12) := box12263_13_gram73_leftRows.map Grid.ofRows
private theorem box12263_13_gram73_left_eq : splitChild? row12263Orientation.signs box12263_13_gram73_run0 0 0 8 11 (-197630129977246) false = box12263_13_gram73_left := by decide +kernel

private def box12263_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram73_run0 0 0 8 11 (-197630129977246) true).map Grid.toRows)
private def box12263_13_gram73_right : Option (Grid 12) := box12263_13_gram73_rightRows.map Grid.ofRows
private theorem box12263_13_gram73_right_eq : splitChild? row12263Orientation.signs box12263_13_gram73_run0 0 0 8 11 (-197630129977246) true = box12263_13_gram73_right := by decide +kernel

private def box12263_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram73_left.bind (run row12263Orientation.signs 22 0x71927291927197212130321032a8a3b772b6b386b286a28682659174213065b863a832a8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_13_gram74_run0 : Option (Grid 12) := box12263_13_gram74_run0Rows.map Grid.ofRows
private theorem box12263_13_gram74_run0_eq : (box12263_13_gram73_left.bind (run row12263Orientation.signs 22 0x71927291927197212130321032a8a3b772b6b386b286a28682659174213065b863a832a8a3b7b387a8b687b6)) = box12263_13_gram74_run0 := by decide +kernel

private theorem box12263_13_gram74_run : box12263_13_gram73_left.bind (run row12263Orientation.signs 22 0x71927291927197212130321032a8a3b772b6b386b286a28682659174213065b863a832a8a3b7b387a8b687b6) = box12263_13_gram74_run0 :=
  box12263_13_gram74_run0_eq

def box12263_13_gram74 : Tree 12 := .close 22 0x71927291927197212130321032a8a3b772b6b386b286a28682659174213065b863a832a8a3b7b387a8b687b6
private theorem box12263_13_gram74_checked : box12263_13_gram74.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram74_run (by decide +kernel)

private def box12263_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram73_right.bind (run row12263Orientation.signs 14 0x312032a8219772b697a6b286a2868265917465b8a9b6a8b69286b985))).map Grid.toRows)
private def box12263_13_gram75_run0 : Option (Grid 12) := box12263_13_gram75_run0Rows.map Grid.ofRows
private theorem box12263_13_gram75_run0_eq : (box12263_13_gram73_right.bind (run row12263Orientation.signs 14 0x312032a8219772b697a6b286a2868265917465b8a9b6a8b69286b985)) = box12263_13_gram75_run0 := by decide +kernel

private theorem box12263_13_gram75_run : box12263_13_gram73_right.bind (run row12263Orientation.signs 14 0x312032a8219772b697a6b286a2868265917465b8a9b6a8b69286b985) = box12263_13_gram75_run0 :=
  box12263_13_gram75_run0_eq

def box12263_13_gram75 : Tree 12 := .close 14 0x312032a8219772b697a6b286a2868265917465b8a9b6a8b69286b985
private theorem box12263_13_gram75_checked : box12263_13_gram75.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram75_run (by decide +kernel)

def box12263_13_gram73 : Tree 12 := .split 12 0xa986a8b6a8b787b6879697b6b9859586826565b86598b986 8 11 (-197630129977246) box12263_13_gram74 box12263_13_gram75
private theorem box12263_13_gram73_checked : box12263_13_gram73.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram73_run box12263_13_gram73_left_eq box12263_13_gram73_right_eq box12263_13_gram74_checked box12263_13_gram75_checked

def box12263_13_gram69 : Tree 12 := .split 0 0x0 6 8 (-39012147960656) box12263_13_gram70 box12263_13_gram73
private theorem box12263_13_gram69_checked : box12263_13_gram69.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram69_run box12263_13_gram69_left_eq box12263_13_gram69_right_eq box12263_13_gram70_checked box12263_13_gram73_checked

private def box12263_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram68_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6))).map Grid.toRows)
private def box12263_13_gram76_run0 : Option (Grid 12) := box12263_13_gram76_run0Rows.map Grid.ofRows
private theorem box12263_13_gram76_run0_eq : (box12263_13_gram68_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6)) = box12263_13_gram76_run0 := by decide +kernel

private theorem box12263_13_gram76_run : box12263_13_gram68_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6) = box12263_13_gram76_run0 :=
  box12263_13_gram76_run0_eq

private def box12263_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram76_run0 0 0 6 8 (-39012147960656) false).map Grid.toRows)
private def box12263_13_gram76_left : Option (Grid 12) := box12263_13_gram76_leftRows.map Grid.ofRows
private theorem box12263_13_gram76_left_eq : splitChild? row12263Orientation.signs box12263_13_gram76_run0 0 0 6 8 (-39012147960656) false = box12263_13_gram76_left := by decide +kernel

private def box12263_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram76_run0 0 0 6 8 (-39012147960656) true).map Grid.toRows)
private def box12263_13_gram76_right : Option (Grid 12) := box12263_13_gram76_rightRows.map Grid.ofRows
private theorem box12263_13_gram76_right_eq : splitChild? row12263Orientation.signs box12263_13_gram76_run0 0 0 6 8 (-39012147960656) true = box12263_13_gram76_right := by decide +kernel

private def box12263_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram76_left.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28692868265917465b865a8a8b697b6b986))).map Grid.toRows)
private def box12263_13_gram77_run0 : Option (Grid 12) := box12263_13_gram77_run0Rows.map Grid.ofRows
private theorem box12263_13_gram77_run0_eq : (box12263_13_gram76_left.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28692868265917465b865a8a8b697b6b986)) = box12263_13_gram77_run0 := by decide +kernel

private theorem box12263_13_gram77_run : box12263_13_gram76_left.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28692868265917465b865a8a8b697b6b986) = box12263_13_gram77_run0 :=
  box12263_13_gram77_run0_eq

def box12263_13_gram77 : Tree 12 := .close 13 0x312032a8219772b6b28692868265917465b865a8a8b697b6b986
private theorem box12263_13_gram77_checked : box12263_13_gram77.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram77_run (by decide +kernel)

private def box12263_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram76_right.bind (run row12263Orientation.signs 18 0x97212130321032a8219772b697a6b286a2868265917465b865a8a9b6a8b697b6b9869286))).map Grid.toRows)
private def box12263_13_gram78_run0 : Option (Grid 12) := box12263_13_gram78_run0Rows.map Grid.ofRows
private theorem box12263_13_gram78_run0_eq : (box12263_13_gram76_right.bind (run row12263Orientation.signs 18 0x97212130321032a8219772b697a6b286a2868265917465b865a8a9b6a8b697b6b9869286)) = box12263_13_gram78_run0 := by decide +kernel

private theorem box12263_13_gram78_run : box12263_13_gram76_right.bind (run row12263Orientation.signs 18 0x97212130321032a8219772b697a6b286a2868265917465b865a8a9b6a8b697b6b9869286) = box12263_13_gram78_run0 :=
  box12263_13_gram78_run0_eq

def box12263_13_gram78 : Tree 12 := .close 18 0x97212130321032a8219772b697a6b286a2868265917465b865a8a9b6a8b697b6b9869286
private theorem box12263_13_gram78_checked : box12263_13_gram78.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram78_run (by decide +kernel)

def box12263_13_gram76 : Tree 12 := .split 6 0xa9b7b985958665b8a8b787b6 6 8 (-39012147960656) box12263_13_gram77 box12263_13_gram78
private theorem box12263_13_gram76_checked : box12263_13_gram76.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram76_run box12263_13_gram76_left_eq box12263_13_gram76_right_eq box12263_13_gram77_checked box12263_13_gram78_checked

def box12263_13_gram68 : Tree 12 := .split 0 0x0 8 11 (-186300274118918) box12263_13_gram69 box12263_13_gram76
private theorem box12263_13_gram68_checked : box12263_13_gram68.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram68_run box12263_13_gram68_left_eq box12263_13_gram68_right_eq box12263_13_gram69_checked box12263_13_gram76_checked

def box12263_13_gram56 : Tree 12 := .split 0 0x0 6 8 (-50342003818984) box12263_13_gram57 box12263_13_gram68
private theorem box12263_13_gram56_checked : box12263_13_gram56.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram56_run box12263_13_gram56_left_eq box12263_13_gram56_right_eq box12263_13_gram57_checked box12263_13_gram68_checked

private def box12263_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram55_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_13_gram79_run0 : Option (Grid 12) := box12263_13_gram79_run0Rows.map Grid.ofRows
private theorem box12263_13_gram79_run0_eq : (box12263_13_gram55_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_13_gram79_run0 := by decide +kernel

private theorem box12263_13_gram79_run : box12263_13_gram55_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_13_gram79_run0 :=
  box12263_13_gram79_run0_eq

private def box12263_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram79_run0 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box12263_13_gram79_left : Option (Grid 12) := box12263_13_gram79_leftRows.map Grid.ofRows
private theorem box12263_13_gram79_left_eq : splitChild? row12263Orientation.signs box12263_13_gram79_run0 0 0 6 8 (-50342003818984) false = box12263_13_gram79_left := by decide +kernel

private def box12263_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram79_run0 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box12263_13_gram79_right : Option (Grid 12) := box12263_13_gram79_rightRows.map Grid.ofRows
private theorem box12263_13_gram79_right_eq : splitChild? row12263Orientation.signs box12263_13_gram79_run0 0 0 6 8 (-50342003818984) true = box12263_13_gram79_right := by decide +kernel

private theorem box12263_13_gram80_run : box12263_13_gram79_left.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram79_left :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram79_left

private def box12263_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram79_left 0 0 8 11 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram80_left : Option (Grid 12) := box12263_13_gram80_leftRows.map Grid.ofRows
private theorem box12263_13_gram80_left_eq : splitChild? row12263Orientation.signs box12263_13_gram79_left 0 0 8 11 (-140980850685607) false = box12263_13_gram80_left := by decide +kernel

private def box12263_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram79_left 0 0 8 11 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram80_right : Option (Grid 12) := box12263_13_gram80_rightRows.map Grid.ofRows
private theorem box12263_13_gram80_right_eq : splitChild? row12263Orientation.signs box12263_13_gram79_left 0 0 8 11 (-140980850685607) true = box12263_13_gram80_right := by decide +kernel

private def box12263_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram80_left.bind (run row12263Orientation.signs 28 0x972121303210219792b672b6b296b28582a3927121303210219797a69174a9b691a4a9b797b6b986b9859586a2869286826565b865a8a8b6))).map Grid.toRows)
private def box12263_13_gram81_run0 : Option (Grid 12) := box12263_13_gram81_run0Rows.map Grid.ofRows
private theorem box12263_13_gram81_run0_eq : (box12263_13_gram80_left.bind (run row12263Orientation.signs 28 0x972121303210219792b672b6b296b28582a3927121303210219797a69174a9b691a4a9b797b6b986b9859586a2869286826565b865a8a8b6)) = box12263_13_gram81_run0 := by decide +kernel

private theorem box12263_13_gram81_run : box12263_13_gram80_left.bind (run row12263Orientation.signs 28 0x972121303210219792b672b6b296b28582a3927121303210219797a69174a9b691a4a9b797b6b986b9859586a2869286826565b865a8a8b6) = box12263_13_gram81_run0 :=
  box12263_13_gram81_run0_eq

def box12263_13_gram81 : Tree 12 := .close 28 0x972121303210219792b672b6b296b28582a3927121303210219797a69174a9b691a4a9b797b6b986b9859586a2869286826565b865a8a8b6
private theorem box12263_13_gram81_checked : box12263_13_gram81.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram81_run (by decide +kernel)

private def box12263_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram80_right.bind (run row12263Orientation.signs 25 0x312032a8219772b67296b286a286928682b5917474bab49797b6b986b28682b5b2a5b985a5869586b286826565b865a8a8b6))).map Grid.toRows)
private def box12263_13_gram82_run0 : Option (Grid 12) := box12263_13_gram82_run0Rows.map Grid.ofRows
private theorem box12263_13_gram82_run0_eq : (box12263_13_gram80_right.bind (run row12263Orientation.signs 25 0x312032a8219772b67296b286a286928682b5917474bab49797b6b986b28682b5b2a5b985a5869586b286826565b865a8a8b6)) = box12263_13_gram82_run0 := by decide +kernel

private theorem box12263_13_gram82_run : box12263_13_gram80_right.bind (run row12263Orientation.signs 25 0x312032a8219772b67296b286a286928682b5917474bab49797b6b986b28682b5b2a5b985a5869586b286826565b865a8a8b6) = box12263_13_gram82_run0 :=
  box12263_13_gram82_run0_eq

def box12263_13_gram82 : Tree 12 := .close 25 0x312032a8219772b67296b286a286928682b5917474bab49797b6b986b28682b5b2a5b985a5869586b286826565b865a8a8b6
private theorem box12263_13_gram82_checked : box12263_13_gram82.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram82_run (by decide +kernel)

def box12263_13_gram80 : Tree 12 := .split 0 0x0 8 11 (-140980850685607) box12263_13_gram81 box12263_13_gram82
private theorem box12263_13_gram80_checked : box12263_13_gram80.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram80_run box12263_13_gram80_left_eq box12263_13_gram80_right_eq box12263_13_gram81_checked box12263_13_gram82_checked

private def box12263_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram79_right.bind (run row12263Orientation.signs 8 0x917491a4a9b6a9b7b985a586958665b8))).map Grid.toRows)
private def box12263_13_gram83_run0 : Option (Grid 12) := box12263_13_gram83_run0Rows.map Grid.ofRows
private theorem box12263_13_gram83_run0_eq : (box12263_13_gram79_right.bind (run row12263Orientation.signs 8 0x917491a4a9b6a9b7b985a586958665b8)) = box12263_13_gram83_run0 := by decide +kernel

private theorem box12263_13_gram83_run : box12263_13_gram79_right.bind (run row12263Orientation.signs 8 0x917491a4a9b6a9b7b985a586958665b8) = box12263_13_gram83_run0 :=
  box12263_13_gram83_run0_eq

private def box12263_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram83_run0 0 0 8 11 (-140980850685607) false).map Grid.toRows)
private def box12263_13_gram83_left : Option (Grid 12) := box12263_13_gram83_leftRows.map Grid.ofRows
private theorem box12263_13_gram83_left_eq : splitChild? row12263Orientation.signs box12263_13_gram83_run0 0 0 8 11 (-140980850685607) false = box12263_13_gram83_left := by decide +kernel

private def box12263_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram83_run0 0 0 8 11 (-140980850685607) true).map Grid.toRows)
private def box12263_13_gram83_right : Option (Grid 12) := box12263_13_gram83_rightRows.map Grid.ofRows
private theorem box12263_13_gram83_right_eq : splitChild? row12263Orientation.signs box12263_13_gram83_run0 0 0 8 11 (-140980850685607) true = box12263_13_gram83_right := by decide +kernel

private def box12263_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram83_left.bind (run row12263Orientation.signs 20 0x97212130321032a8a28682b591749271213032a872b697a6b286a286826565b865a8a9b6a8b6b985))).map Grid.toRows)
private def box12263_13_gram84_run0 : Option (Grid 12) := box12263_13_gram84_run0Rows.map Grid.ofRows
private theorem box12263_13_gram84_run0_eq : (box12263_13_gram83_left.bind (run row12263Orientation.signs 20 0x97212130321032a8a28682b591749271213032a872b697a6b286a286826565b865a8a9b6a8b6b985)) = box12263_13_gram84_run0 := by decide +kernel

private theorem box12263_13_gram84_run : box12263_13_gram83_left.bind (run row12263Orientation.signs 20 0x97212130321032a8a28682b591749271213032a872b697a6b286a286826565b865a8a9b6a8b6b985) = box12263_13_gram84_run0 :=
  box12263_13_gram84_run0_eq

def box12263_13_gram84 : Tree 12 := .close 20 0x97212130321032a8a28682b591749271213032a872b697a6b286a286826565b865a8a9b6a8b6b985
private theorem box12263_13_gram84_checked : box12263_13_gram84.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram84_run (by decide +kernel)

private def box12263_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram83_right.bind (run row12263Orientation.signs 28 0x312032a8219772b6b286a28682b59174927121303210219772b697a6b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_13_gram85_run0 : Option (Grid 12) := box12263_13_gram85_run0Rows.map Grid.ofRows
private theorem box12263_13_gram85_run0_eq : (box12263_13_gram83_right.bind (run row12263Orientation.signs 28 0x312032a8219772b6b286a28682b59174927121303210219772b697a6b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985)) = box12263_13_gram85_run0 := by decide +kernel

private theorem box12263_13_gram85_run : box12263_13_gram83_right.bind (run row12263Orientation.signs 28 0x312032a8219772b6b286a28682b59174927121303210219772b697a6b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985) = box12263_13_gram85_run0 :=
  box12263_13_gram85_run0_eq

def box12263_13_gram85 : Tree 12 := .close 28 0x312032a8219772b6b286a28682b59174927121303210219772b697a6b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985
private theorem box12263_13_gram85_checked : box12263_13_gram85.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram85_run (by decide +kernel)

def box12263_13_gram83 : Tree 12 := .split 8 0x917491a4a9b6a9b7b985a586958665b8 8 11 (-140980850685607) box12263_13_gram84 box12263_13_gram85
private theorem box12263_13_gram83_checked : box12263_13_gram83.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram83_run box12263_13_gram83_left_eq box12263_13_gram83_right_eq box12263_13_gram84_checked box12263_13_gram85_checked

def box12263_13_gram79 : Tree 12 := .split 2 0xa8b787b6 6 8 (-50342003818984) box12263_13_gram80 box12263_13_gram83
private theorem box12263_13_gram79_checked : box12263_13_gram79.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram79_run box12263_13_gram79_left_eq box12263_13_gram79_right_eq box12263_13_gram80_checked box12263_13_gram83_checked

def box12263_13_gram55 : Tree 12 := .split 0 0x0 8 11 (-163640562402262) box12263_13_gram56 box12263_13_gram79
private theorem box12263_13_gram55_checked : box12263_13_gram55.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram55_run box12263_13_gram55_left_eq box12263_13_gram55_right_eq box12263_13_gram56_checked box12263_13_gram79_checked

def box12263_13_gram21 : Tree 12 := .split 0 0x0 6 8 (-73001715535640) box12263_13_gram22 box12263_13_gram55
theorem box12263_13_gram21_checked : box12263_13_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram21_run box12263_13_gram21_left_eq box12263_13_gram21_right_eq box12263_13_gram22_checked box12263_13_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
