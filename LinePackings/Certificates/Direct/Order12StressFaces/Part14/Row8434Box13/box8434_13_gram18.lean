module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.Bounds

/-! # Gram checks for row 8434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram0_right.bind (run row8434Orientation.signs 1 0xb184))).map Grid.toRows)
private def box8434_13_gram18_run0 : Option (Grid 12) := box8434_13_gram18_run0Rows.map Grid.ofRows
private theorem box8434_13_gram18_run0_eq : (box8434_13_gram0_right.bind (run row8434Orientation.signs 1 0xb184)) = box8434_13_gram18_run0 := by decide +kernel

private theorem box8434_13_gram18_run : box8434_13_gram0_right.bind (run row8434Orientation.signs 1 0xb184) = box8434_13_gram18_run0 :=
  box8434_13_gram18_run0_eq

private def box8434_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram18_run0 0 0 1 7 (70338764446860) false).map Grid.toRows)
private def box8434_13_gram18_left : Option (Grid 12) := box8434_13_gram18_leftRows.map Grid.ofRows
private theorem box8434_13_gram18_left_eq : splitChild? row8434Orientation.signs box8434_13_gram18_run0 0 0 1 7 (70338764446860) false = box8434_13_gram18_left := by decide +kernel

private def box8434_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram18_run0 0 0 1 7 (70338764446860) true).map Grid.toRows)
private def box8434_13_gram18_right : Option (Grid 12) := box8434_13_gram18_rightRows.map Grid.ofRows
private theorem box8434_13_gram18_right_eq : splitChild? row8434Orientation.signs box8434_13_gram18_run0 0 0 1 7 (70338764446860) true = box8434_13_gram18_right := by decide +kernel

private def box8434_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram18_left.bind (run row8434Orientation.signs 8 0xa041904151a4a174a197648740717031))).map Grid.toRows)
private def box8434_13_gram19_run0 : Option (Grid 12) := box8434_13_gram19_run0Rows.map Grid.ofRows
private theorem box8434_13_gram19_run0_eq : (box8434_13_gram18_left.bind (run row8434Orientation.signs 8 0xa041904151a4a174a197648740717031)) = box8434_13_gram19_run0 := by decide +kernel

private theorem box8434_13_gram19_run : box8434_13_gram18_left.bind (run row8434Orientation.signs 8 0xa041904151a4a174a197648740717031) = box8434_13_gram19_run0 :=
  box8434_13_gram19_run0_eq

private def box8434_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram19_run0 0 0 1 8 (176509964582190) false).map Grid.toRows)
private def box8434_13_gram19_left : Option (Grid 12) := box8434_13_gram19_leftRows.map Grid.ofRows
private theorem box8434_13_gram19_left_eq : splitChild? row8434Orientation.signs box8434_13_gram19_run0 0 0 1 8 (176509964582190) false = box8434_13_gram19_left := by decide +kernel

private def box8434_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram19_run0 0 0 1 8 (176509964582190) true).map Grid.toRows)
private def box8434_13_gram19_right : Option (Grid 12) := box8434_13_gram19_rightRows.map Grid.ofRows
private theorem box8434_13_gram19_right_eq : splitChild? row8434Orientation.signs box8434_13_gram19_run0 0 0 1 8 (176509964582190) true = box8434_13_gram19_right := by decide +kernel

private def box8434_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram19_left.bind (run row8434Orientation.signs 1 0x6184))).map Grid.toRows)
private def box8434_13_gram20_run0 : Option (Grid 12) := box8434_13_gram20_run0Rows.map Grid.ofRows
private theorem box8434_13_gram20_run0_eq : (box8434_13_gram19_left.bind (run row8434Orientation.signs 1 0x6184)) = box8434_13_gram20_run0 := by decide +kernel

private theorem box8434_13_gram20_run : box8434_13_gram19_left.bind (run row8434Orientation.signs 1 0x6184) = box8434_13_gram20_run0 :=
  box8434_13_gram20_run0_eq

private def box8434_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram20_run0 0 0 1 7 (49010528274594) false).map Grid.toRows)
private def box8434_13_gram20_left : Option (Grid 12) := box8434_13_gram20_leftRows.map Grid.ofRows
private theorem box8434_13_gram20_left_eq : splitChild? row8434Orientation.signs box8434_13_gram20_run0 0 0 1 7 (49010528274594) false = box8434_13_gram20_left := by decide +kernel

private def box8434_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram20_run0 0 0 1 7 (49010528274594) true).map Grid.toRows)
private def box8434_13_gram20_right : Option (Grid 12) := box8434_13_gram20_rightRows.map Grid.ofRows
private theorem box8434_13_gram20_right_eq : splitChild? row8434Orientation.signs box8434_13_gram20_run0 0 0 1 7 (49010528274594) true = box8434_13_gram20_right := by decide +kernel

private def box8434_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram20_left.bind (run row8434Orientation.signs 9 0x91a49874a174a074b0734371407187417031))).map Grid.toRows)
private def box8434_13_gram21_run0 : Option (Grid 12) := box8434_13_gram21_run0Rows.map Grid.ofRows
private theorem box8434_13_gram21_run0_eq : (box8434_13_gram20_left.bind (run row8434Orientation.signs 9 0x91a49874a174a074b0734371407187417031)) = box8434_13_gram21_run0 := by decide +kernel

private theorem box8434_13_gram21_run : box8434_13_gram20_left.bind (run row8434Orientation.signs 9 0x91a49874a174a074b0734371407187417031) = box8434_13_gram21_run0 :=
  box8434_13_gram21_run0_eq

private def box8434_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram21_run0 0 0 1 8 (160284953955498) false).map Grid.toRows)
private def box8434_13_gram21_left : Option (Grid 12) := box8434_13_gram21_leftRows.map Grid.ofRows
private theorem box8434_13_gram21_left_eq : splitChild? row8434Orientation.signs box8434_13_gram21_run0 0 0 1 8 (160284953955498) false = box8434_13_gram21_left := by decide +kernel

private def box8434_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram21_run0 0 0 1 8 (160284953955498) true).map Grid.toRows)
private def box8434_13_gram21_right : Option (Grid 12) := box8434_13_gram21_rightRows.map Grid.ofRows
private theorem box8434_13_gram21_right_eq : splitChild? row8434Orientation.signs box8434_13_gram21_run0 0 0 1 8 (160284953955498) true = box8434_13_gram21_right := by decide +kernel

private def box8434_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram21_left.bind (run row8434Orientation.signs 17 0x53405310506250a1659175b951b9b9716071b187b174b043769161a8b487a8418741))).map Grid.toRows)
private def box8434_13_gram22_run0 : Option (Grid 12) := box8434_13_gram22_run0Rows.map Grid.ofRows
private theorem box8434_13_gram22_run0_eq : (box8434_13_gram21_left.bind (run row8434Orientation.signs 17 0x53405310506250a1659175b951b9b9716071b187b174b043769161a8b487a8418741)) = box8434_13_gram22_run0 := by decide +kernel

private theorem box8434_13_gram22_run : box8434_13_gram21_left.bind (run row8434Orientation.signs 17 0x53405310506250a1659175b951b9b9716071b187b174b043769161a8b487a8418741) = box8434_13_gram22_run0 :=
  box8434_13_gram22_run0_eq

private def box8434_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram22_run0 0 0 1 7 (38346410188461) false).map Grid.toRows)
private def box8434_13_gram22_left : Option (Grid 12) := box8434_13_gram22_leftRows.map Grid.ofRows
private theorem box8434_13_gram22_left_eq : splitChild? row8434Orientation.signs box8434_13_gram22_run0 0 0 1 7 (38346410188461) false = box8434_13_gram22_left := by decide +kernel

private def box8434_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram22_run0 0 0 1 7 (38346410188461) true).map Grid.toRows)
private def box8434_13_gram22_right : Option (Grid 12) := box8434_13_gram22_rightRows.map Grid.ofRows
private theorem box8434_13_gram22_right_eq : splitChild? row8434Orientation.signs box8434_13_gram22_run0 0 0 1 7 (38346410188461) true = box8434_13_gram22_right := by decide +kernel

private def box8434_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram22_left.bind (run row8434Orientation.signs 22 0xa0855062605250a165916071a84185b951b961a8b18791a49874a174a0748591b97198718071407187417031))).map Grid.toRows)
private def box8434_13_gram23_run0 : Option (Grid 12) := box8434_13_gram23_run0Rows.map Grid.ofRows
private theorem box8434_13_gram23_run0_eq : (box8434_13_gram22_left.bind (run row8434Orientation.signs 22 0xa0855062605250a165916071a84185b951b961a8b18791a49874a174a0748591b97198718071407187417031)) = box8434_13_gram23_run0 := by decide +kernel

private theorem box8434_13_gram23_run : box8434_13_gram22_left.bind (run row8434Orientation.signs 22 0xa0855062605250a165916071a84185b951b961a8b18791a49874a174a0748591b97198718071407187417031) = box8434_13_gram23_run0 :=
  box8434_13_gram23_run0_eq

def box8434_13_gram23 : Tree 12 := .close 22 0xa0855062605250a165916071a84185b951b961a8b18791a49874a174a0748591b97198718071407187417031
private theorem box8434_13_gram23_checked : box8434_13_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram23_run (by decide +kernel)

private def box8434_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram22_right.bind (run row8434Orientation.signs 17 0xb087b0a5a074507454a35062ba917591b971a3714371b07180716071407187417031))).map Grid.toRows)
private def box8434_13_gram24_run0 : Option (Grid 12) := box8434_13_gram24_run0Rows.map Grid.ofRows
private theorem box8434_13_gram24_run0_eq : (box8434_13_gram22_right.bind (run row8434Orientation.signs 17 0xb087b0a5a074507454a35062ba917591b971a3714371b07180716071407187417031)) = box8434_13_gram24_run0 := by decide +kernel

private theorem box8434_13_gram24_run : box8434_13_gram22_right.bind (run row8434Orientation.signs 17 0xb087b0a5a074507454a35062ba917591b971a3714371b07180716071407187417031) = box8434_13_gram24_run0 :=
  box8434_13_gram24_run0_eq

def box8434_13_gram24 : Tree 12 := .close 17 0xb087b0a5a074507454a35062ba917591b971a3714371b07180716071407187417031
private theorem box8434_13_gram24_checked : box8434_13_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram24_run (by decide +kernel)

def box8434_13_gram22 : Tree 12 := .split 17 0x53405310506250a1659175b951b9b9716071b187b174b043769161a8b487a8418741 1 7 (38346410188461) box8434_13_gram23 box8434_13_gram24
private theorem box8434_13_gram22_checked : box8434_13_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram22_run box8434_13_gram22_left_eq box8434_13_gram22_right_eq box8434_13_gram23_checked box8434_13_gram24_checked

private def box8434_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram21_right.bind (run row8434Orientation.signs 9 0x74b8b471b187b198b184b174b48798418741))).map Grid.toRows)
private def box8434_13_gram25_run0 : Option (Grid 12) := box8434_13_gram25_run0Rows.map Grid.ofRows
private theorem box8434_13_gram25_run0_eq : (box8434_13_gram21_right.bind (run row8434Orientation.signs 9 0x74b8b471b187b198b184b174b48798418741)) = box8434_13_gram25_run0 := by decide +kernel

private theorem box8434_13_gram25_run : box8434_13_gram21_right.bind (run row8434Orientation.signs 9 0x74b8b471b187b198b184b174b48798418741) = box8434_13_gram25_run0 :=
  box8434_13_gram25_run0_eq

def box8434_13_gram25 : Tree 12 := .close 9 0x74b8b471b187b198b184b174b48798418741
private theorem box8434_13_gram25_checked : box8434_13_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram25_run (by decide +kernel)

def box8434_13_gram21 : Tree 12 := .split 9 0x91a49874a174a074b0734371407187417031 1 8 (160284953955498) box8434_13_gram22 box8434_13_gram25
private theorem box8434_13_gram21_checked : box8434_13_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram21_run box8434_13_gram21_left_eq box8434_13_gram21_right_eq box8434_13_gram22_checked box8434_13_gram25_checked

private def box8434_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram20_right.bind (run row8434Orientation.signs 17 0x769153a961a8a3979374a84193a491a4a174a07490745074b0734371907140717031))).map Grid.toRows)
private def box8434_13_gram26_run0 : Option (Grid 12) := box8434_13_gram26_run0Rows.map Grid.ofRows
private theorem box8434_13_gram26_run0_eq : (box8434_13_gram20_right.bind (run row8434Orientation.signs 17 0x769153a961a8a3979374a84193a491a4a174a07490745074b0734371907140717031)) = box8434_13_gram26_run0 := by decide +kernel

private theorem box8434_13_gram26_run : box8434_13_gram20_right.bind (run row8434Orientation.signs 17 0x769153a961a8a3979374a84193a491a4a174a07490745074b0734371907140717031) = box8434_13_gram26_run0 :=
  box8434_13_gram26_run0_eq

private def box8434_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram26_run0 0 0 1 8 (160284953955498) false).map Grid.toRows)
private def box8434_13_gram26_left : Option (Grid 12) := box8434_13_gram26_leftRows.map Grid.ofRows
private theorem box8434_13_gram26_left_eq : splitChild? row8434Orientation.signs box8434_13_gram26_run0 0 0 1 8 (160284953955498) false = box8434_13_gram26_left := by decide +kernel

private def box8434_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram26_run0 0 0 1 8 (160284953955498) true).map Grid.toRows)
private def box8434_13_gram26_right : Option (Grid 12) := box8434_13_gram26_rightRows.map Grid.ofRows
private theorem box8434_13_gram26_right_eq : splitChild? row8434Orientation.signs box8434_13_gram26_run0 0 0 1 8 (160284953955498) true = box8434_13_gram26_right := by decide +kernel

private def box8434_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram26_left.bind (run row8434Orientation.signs 16 0xb095506260526591607151a050b9b074b04350627691607161a8b487a8418741))).map Grid.toRows)
private def box8434_13_gram27_run0 : Option (Grid 12) := box8434_13_gram27_run0Rows.map Grid.ofRows
private theorem box8434_13_gram27_run0_eq : (box8434_13_gram26_left.bind (run row8434Orientation.signs 16 0xb095506260526591607151a050b9b074b04350627691607161a8b487a8418741)) = box8434_13_gram27_run0 := by decide +kernel

private theorem box8434_13_gram27_run : box8434_13_gram26_left.bind (run row8434Orientation.signs 16 0xb095506260526591607151a050b9b074b04350627691607161a8b487a8418741) = box8434_13_gram27_run0 :=
  box8434_13_gram27_run0_eq

def box8434_13_gram27 : Tree 12 := .close 16 0xb095506260526591607151a050b9b074b04350627691607161a8b487a8418741
private theorem box8434_13_gram27_checked : box8434_13_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram27_run (by decide +kernel)

private def box8434_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram26_right.bind (run row8434Orientation.signs 22 0x705454a350626052659151a07540534053105062659151a050626591607151b9b184769161a8b487a8418741))).map Grid.toRows)
private def box8434_13_gram28_run0 : Option (Grid 12) := box8434_13_gram28_run0Rows.map Grid.ofRows
private theorem box8434_13_gram28_run0_eq : (box8434_13_gram26_right.bind (run row8434Orientation.signs 22 0x705454a350626052659151a07540534053105062659151a050626591607151b9b184769161a8b487a8418741)) = box8434_13_gram28_run0 := by decide +kernel

private theorem box8434_13_gram28_run : box8434_13_gram26_right.bind (run row8434Orientation.signs 22 0x705454a350626052659151a07540534053105062659151a050626591607151b9b184769161a8b487a8418741) = box8434_13_gram28_run0 :=
  box8434_13_gram28_run0_eq

def box8434_13_gram28 : Tree 12 := .close 22 0x705454a350626052659151a07540534053105062659151a050626591607151b9b184769161a8b487a8418741
private theorem box8434_13_gram28_checked : box8434_13_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram28_run (by decide +kernel)

def box8434_13_gram26 : Tree 12 := .split 17 0x769153a961a8a3979374a84193a491a4a174a07490745074b0734371907140717031 1 8 (160284953955498) box8434_13_gram27 box8434_13_gram28
private theorem box8434_13_gram26_checked : box8434_13_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram26_run box8434_13_gram26_left_eq box8434_13_gram26_right_eq box8434_13_gram27_checked box8434_13_gram28_checked

def box8434_13_gram20 : Tree 12 := .split 1 0x6184 1 7 (49010528274594) box8434_13_gram21 box8434_13_gram26
private theorem box8434_13_gram20_checked : box8434_13_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram20_run box8434_13_gram20_left_eq box8434_13_gram20_right_eq box8434_13_gram21_checked box8434_13_gram26_checked

private def box8434_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram19_right.bind (run row8434Orientation.signs 1 0x6184))).map Grid.toRows)
private def box8434_13_gram29_run0 : Option (Grid 12) := box8434_13_gram29_run0Rows.map Grid.ofRows
private theorem box8434_13_gram29_run0_eq : (box8434_13_gram19_right.bind (run row8434Orientation.signs 1 0x6184)) = box8434_13_gram29_run0 := by decide +kernel

private theorem box8434_13_gram29_run : box8434_13_gram19_right.bind (run row8434Orientation.signs 1 0x6184) = box8434_13_gram29_run0 :=
  box8434_13_gram29_run0_eq

private def box8434_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram29_run0 0 0 1 7 (49010528274594) false).map Grid.toRows)
private def box8434_13_gram29_left : Option (Grid 12) := box8434_13_gram29_leftRows.map Grid.ofRows
private theorem box8434_13_gram29_left_eq : splitChild? row8434Orientation.signs box8434_13_gram29_run0 0 0 1 7 (49010528274594) false = box8434_13_gram29_left := by decide +kernel

private def box8434_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram29_run0 0 0 1 7 (49010528274594) true).map Grid.toRows)
private def box8434_13_gram29_right : Option (Grid 12) := box8434_13_gram29_rightRows.map Grid.ofRows
private theorem box8434_13_gram29_right_eq : splitChild? row8434Orientation.signs box8434_13_gram29_run0 0 0 1 7 (49010528274594) true = box8434_13_gram29_right := by decide +kernel

private def box8434_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram29_left.bind (run row8434Orientation.signs 19 0x41b881b787b4b184b471b18787b4b184b471b198b971b184b1749841b48791a49874a1748741))).map Grid.toRows)
private def box8434_13_gram30_run0 : Option (Grid 12) := box8434_13_gram30_run0Rows.map Grid.ofRows
private theorem box8434_13_gram30_run0_eq : (box8434_13_gram29_left.bind (run row8434Orientation.signs 19 0x41b881b787b4b184b471b18787b4b184b471b198b971b184b1749841b48791a49874a1748741)) = box8434_13_gram30_run0 := by decide +kernel

private theorem box8434_13_gram30_run : box8434_13_gram29_left.bind (run row8434Orientation.signs 19 0x41b881b787b4b184b471b18787b4b184b471b198b971b184b1749841b48791a49874a1748741) = box8434_13_gram30_run0 :=
  box8434_13_gram30_run0_eq

def box8434_13_gram30 : Tree 12 := .close 19 0x41b881b787b4b184b471b18787b4b184b471b198b971b184b1749841b48791a49874a1748741
private theorem box8434_13_gram30_checked : box8434_13_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram30_run (by decide +kernel)

private def box8434_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram29_right.bind (run row8434Orientation.signs 20 0x61746074769161a861747691a84161a8b487648791a4a174a0749074b07343719071407187417031))).map Grid.toRows)
private def box8434_13_gram31_run0 : Option (Grid 12) := box8434_13_gram31_run0Rows.map Grid.ofRows
private theorem box8434_13_gram31_run0_eq : (box8434_13_gram29_right.bind (run row8434Orientation.signs 20 0x61746074769161a861747691a84161a8b487648791a4a174a0749074b07343719071407187417031)) = box8434_13_gram31_run0 := by decide +kernel

private theorem box8434_13_gram31_run : box8434_13_gram29_right.bind (run row8434Orientation.signs 20 0x61746074769161a861747691a84161a8b487648791a4a174a0749074b07343719071407187417031) = box8434_13_gram31_run0 :=
  box8434_13_gram31_run0_eq

private def box8434_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram31_run0 0 0 1 8 (192734975208881) false).map Grid.toRows)
private def box8434_13_gram31_left : Option (Grid 12) := box8434_13_gram31_leftRows.map Grid.ofRows
private theorem box8434_13_gram31_left_eq : splitChild? row8434Orientation.signs box8434_13_gram31_run0 0 0 1 8 (192734975208881) false = box8434_13_gram31_left := by decide +kernel

private def box8434_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram31_run0 0 0 1 8 (192734975208881) true).map Grid.toRows)
private def box8434_13_gram31_right : Option (Grid 12) := box8434_13_gram31_rightRows.map Grid.ofRows
private theorem box8434_13_gram31_right_eq : splitChild? row8434Orientation.signs box8434_13_gram31_run0 0 0 1 8 (192734975208881) true = box8434_13_gram31_right := by decide +kernel

private def box8434_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram31_left.bind (run row8434Orientation.signs 7 0xb184b043769161a8b487a8418741))).map Grid.toRows)
private def box8434_13_gram32_run0 : Option (Grid 12) := box8434_13_gram32_run0Rows.map Grid.ofRows
private theorem box8434_13_gram32_run0_eq : (box8434_13_gram31_left.bind (run row8434Orientation.signs 7 0xb184b043769161a8b487a8418741)) = box8434_13_gram32_run0 := by decide +kernel

private theorem box8434_13_gram32_run : box8434_13_gram31_left.bind (run row8434Orientation.signs 7 0xb184b043769161a8b487a8418741) = box8434_13_gram32_run0 :=
  box8434_13_gram32_run0_eq

private def box8434_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram32_run0 0 0 1 7 (59674646360727) false).map Grid.toRows)
private def box8434_13_gram32_left : Option (Grid 12) := box8434_13_gram32_leftRows.map Grid.ofRows
private theorem box8434_13_gram32_left_eq : splitChild? row8434Orientation.signs box8434_13_gram32_run0 0 0 1 7 (59674646360727) false = box8434_13_gram32_left := by decide +kernel

private def box8434_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram32_run0 0 0 1 7 (59674646360727) true).map Grid.toRows)
private def box8434_13_gram32_right : Option (Grid 12) := box8434_13_gram32_rightRows.map Grid.ofRows
private theorem box8434_13_gram32_right_eq : splitChild? row8434Orientation.signs box8434_13_gram32_run0 0 0 1 7 (59674646360727) true = box8434_13_gram32_right := by decide +kernel

private def box8434_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram32_left.bind (run row8434Orientation.signs 21 0x605250a1659151a051b950b9b187b174a17491746174b074a07490746074506276916071407187417031))).map Grid.toRows)
private def box8434_13_gram33_run0 : Option (Grid 12) := box8434_13_gram33_run0Rows.map Grid.ofRows
private theorem box8434_13_gram33_run0_eq : (box8434_13_gram32_left.bind (run row8434Orientation.signs 21 0x605250a1659151a051b950b9b187b174a17491746174b074a07490746074506276916071407187417031)) = box8434_13_gram33_run0 := by decide +kernel

private theorem box8434_13_gram33_run : box8434_13_gram32_left.bind (run row8434Orientation.signs 21 0x605250a1659151a051b950b9b187b174a17491746174b074a07490746074506276916071407187417031) = box8434_13_gram33_run0 :=
  box8434_13_gram33_run0_eq

def box8434_13_gram33 : Tree 12 := .close 21 0x605250a1659151a051b950b9b187b174a17491746174b074a07490746074506276916071407187417031
private theorem box8434_13_gram33_checked : box8434_13_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram33_run (by decide +kernel)

private def box8434_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram32_right.bind (run row8434Orientation.signs 19 0x60526591607151a050b961a8b08791a4a174b074a07490745062b07180716071407187417031))).map Grid.toRows)
private def box8434_13_gram34_run0 : Option (Grid 12) := box8434_13_gram34_run0Rows.map Grid.ofRows
private theorem box8434_13_gram34_run0_eq : (box8434_13_gram32_right.bind (run row8434Orientation.signs 19 0x60526591607151a050b961a8b08791a4a174b074a07490745062b07180716071407187417031)) = box8434_13_gram34_run0 := by decide +kernel

private theorem box8434_13_gram34_run : box8434_13_gram32_right.bind (run row8434Orientation.signs 19 0x60526591607151a050b961a8b08791a4a174b074a07490745062b07180716071407187417031) = box8434_13_gram34_run0 :=
  box8434_13_gram34_run0_eq

def box8434_13_gram34 : Tree 12 := .close 19 0x60526591607151a050b961a8b08791a4a174b074a07490745062b07180716071407187417031
private theorem box8434_13_gram34_checked : box8434_13_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram34_run (by decide +kernel)

def box8434_13_gram32 : Tree 12 := .split 7 0xb184b043769161a8b487a8418741 1 7 (59674646360727) box8434_13_gram33 box8434_13_gram34
private theorem box8434_13_gram32_checked : box8434_13_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram32_run box8434_13_gram32_left_eq box8434_13_gram32_right_eq box8434_13_gram33_checked box8434_13_gram34_checked

private def box8434_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram31_right.bind (run row8434Orientation.signs 26 0x87b0874070b880b7b0955062659151a050b9b0876174b0746074b043506276916591b07151b961a8b4876487b1848071a8418741))).map Grid.toRows)
private def box8434_13_gram35_run0 : Option (Grid 12) := box8434_13_gram35_run0Rows.map Grid.ofRows
private theorem box8434_13_gram35_run0_eq : (box8434_13_gram31_right.bind (run row8434Orientation.signs 26 0x87b0874070b880b7b0955062659151a050b9b0876174b0746074b043506276916591b07151b961a8b4876487b1848071a8418741)) = box8434_13_gram35_run0 := by decide +kernel

private theorem box8434_13_gram35_run : box8434_13_gram31_right.bind (run row8434Orientation.signs 26 0x87b0874070b880b7b0955062659151a050b9b0876174b0746074b043506276916591b07151b961a8b4876487b1848071a8418741) = box8434_13_gram35_run0 :=
  box8434_13_gram35_run0_eq

def box8434_13_gram35 : Tree 12 := .close 26 0x87b0874070b880b7b0955062659151a050b9b0876174b0746074b043506276916591b07151b961a8b4876487b1848071a8418741
private theorem box8434_13_gram35_checked : box8434_13_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram35_run (by decide +kernel)

def box8434_13_gram31 : Tree 12 := .split 20 0x61746074769161a861747691a84161a8b487648791a4a174a0749074b07343719071407187417031 1 8 (192734975208881) box8434_13_gram32 box8434_13_gram35
private theorem box8434_13_gram31_checked : box8434_13_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram31_run box8434_13_gram31_left_eq box8434_13_gram31_right_eq box8434_13_gram32_checked box8434_13_gram35_checked

def box8434_13_gram29 : Tree 12 := .split 1 0x6184 1 7 (49010528274594) box8434_13_gram30 box8434_13_gram31
private theorem box8434_13_gram29_checked : box8434_13_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram29_run box8434_13_gram29_left_eq box8434_13_gram29_right_eq box8434_13_gram30_checked box8434_13_gram31_checked

def box8434_13_gram19 : Tree 12 := .split 8 0xa041904151a4a174a197648740717031 1 8 (176509964582190) box8434_13_gram20 box8434_13_gram29
private theorem box8434_13_gram19_checked : box8434_13_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram19_run box8434_13_gram19_left_eq box8434_13_gram19_right_eq box8434_13_gram20_checked box8434_13_gram29_checked

private def box8434_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram18_right.bind (run row8434Orientation.signs 24 0xa174b0737143437151b991a451a4a174714343717143437171434371904170314031a19793a4a374b174917471434371))).map Grid.toRows)
private def box8434_13_gram36_run0 : Option (Grid 12) := box8434_13_gram36_run0Rows.map Grid.ofRows
private theorem box8434_13_gram36_run0_eq : (box8434_13_gram18_right.bind (run row8434Orientation.signs 24 0xa174b0737143437151b991a451a4a174714343717143437171434371904170314031a19793a4a374b174917471434371)) = box8434_13_gram36_run0 := by decide +kernel

private theorem box8434_13_gram36_run : box8434_13_gram18_right.bind (run row8434Orientation.signs 24 0xa174b0737143437151b991a451a4a174714343717143437171434371904170314031a19793a4a374b174917471434371) = box8434_13_gram36_run0 :=
  box8434_13_gram36_run0_eq

private def box8434_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram36_run0 0 0 1 8 (176509964582190) false).map Grid.toRows)
private def box8434_13_gram36_left : Option (Grid 12) := box8434_13_gram36_leftRows.map Grid.ofRows
private theorem box8434_13_gram36_left_eq : splitChild? row8434Orientation.signs box8434_13_gram36_run0 0 0 1 8 (176509964582190) false = box8434_13_gram36_left := by decide +kernel

private def box8434_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram36_run0 0 0 1 8 (176509964582190) true).map Grid.toRows)
private def box8434_13_gram36_right : Option (Grid 12) := box8434_13_gram36_rightRows.map Grid.ofRows
private theorem box8434_13_gram36_right_eq : splitChild? row8434Orientation.signs box8434_13_gram36_run0 0 0 1 8 (176509964582190) true = box8434_13_gram36_right := by decide +kernel

private def box8434_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram36_left.bind (run row8434Orientation.signs 12 0xa03153a9a397a09793749074507443719071407170314031))).map Grid.toRows)
private def box8434_13_gram37_run0 : Option (Grid 12) := box8434_13_gram37_run0Rows.map Grid.ofRows
private theorem box8434_13_gram37_run0_eq : (box8434_13_gram36_left.bind (run row8434Orientation.signs 12 0xa03153a9a397a09793749074507443719071407170314031)) = box8434_13_gram37_run0 := by decide +kernel

private theorem box8434_13_gram37_run : box8434_13_gram36_left.bind (run row8434Orientation.signs 12 0xa03153a9a397a09793749074507443719071407170314031) = box8434_13_gram37_run0 :=
  box8434_13_gram37_run0_eq

private def box8434_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram37_run0 0 0 1 8 (160284953955498) false).map Grid.toRows)
private def box8434_13_gram37_left : Option (Grid 12) := box8434_13_gram37_leftRows.map Grid.ofRows
private theorem box8434_13_gram37_left_eq : splitChild? row8434Orientation.signs box8434_13_gram37_run0 0 0 1 8 (160284953955498) false = box8434_13_gram37_left := by decide +kernel

private def box8434_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram37_run0 0 0 1 8 (160284953955498) true).map Grid.toRows)
private def box8434_13_gram37_right : Option (Grid 12) := box8434_13_gram37_rightRows.map Grid.ofRows
private theorem box8434_13_gram37_right_eq : splitChild? row8434Orientation.signs box8434_13_gram37_run0 0 0 1 8 (160284953955498) true = box8434_13_gram37_right := by decide +kernel

private def box8434_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram37_left.bind (run row8434Orientation.signs 24 0x507454a35062659151907540534053105074506260526591607151a0754050627691659161a860a8a89498a180718741))).map Grid.toRows)
private def box8434_13_gram38_run0 : Option (Grid 12) := box8434_13_gram38_run0Rows.map Grid.ofRows
private theorem box8434_13_gram38_run0_eq : (box8434_13_gram37_left.bind (run row8434Orientation.signs 24 0x507454a35062659151907540534053105074506260526591607151a0754050627691659161a860a8a89498a180718741)) = box8434_13_gram38_run0 := by decide +kernel

private theorem box8434_13_gram38_run : box8434_13_gram37_left.bind (run row8434Orientation.signs 24 0x507454a35062659151907540534053105074506260526591607151a0754050627691659161a860a8a89498a180718741) = box8434_13_gram38_run0 :=
  box8434_13_gram38_run0_eq

def box8434_13_gram38 : Tree 12 := .close 24 0x507454a35062659151907540534053105074506260526591607151a0754050627691659161a860a8a89498a180718741
private theorem box8434_13_gram38_checked : box8434_13_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram38_run (by decide +kernel)

private def box8434_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram37_right.bind (run row8434Orientation.signs 5 0x7691659161a8a89498a1))).map Grid.toRows)
private def box8434_13_gram39_run0 : Option (Grid 12) := box8434_13_gram39_run0Rows.map Grid.ofRows
private theorem box8434_13_gram39_run0_eq : (box8434_13_gram37_right.bind (run row8434Orientation.signs 5 0x7691659161a8a89498a1)) = box8434_13_gram39_run0 := by decide +kernel

private theorem box8434_13_gram39_run : box8434_13_gram37_right.bind (run row8434Orientation.signs 5 0x7691659161a8a89498a1) = box8434_13_gram39_run0 :=
  box8434_13_gram39_run0_eq

private def box8434_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram39_run0 0 0 1 7 (85360745839256) false).map Grid.toRows)
private def box8434_13_gram39_left : Option (Grid 12) := box8434_13_gram39_leftRows.map Grid.ofRows
private theorem box8434_13_gram39_left_eq : splitChild? row8434Orientation.signs box8434_13_gram39_run0 0 0 1 7 (85360745839256) false = box8434_13_gram39_left := by decide +kernel

private def box8434_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram39_run0 0 0 1 7 (85360745839256) true).map Grid.toRows)
private def box8434_13_gram39_right : Option (Grid 12) := box8434_13_gram39_rightRows.map Grid.ofRows
private theorem box8434_13_gram39_right_eq : splitChild? row8434Orientation.signs box8434_13_gram39_run0 0 0 1 7 (85360745839256) true = box8434_13_gram39_right := by decide +kernel

private def box8434_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram39_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07450745062769190716071407187417031))).map Grid.toRows)
private def box8434_13_gram40_run0 : Option (Grid 12) := box8434_13_gram40_run0Rows.map Grid.ofRows
private theorem box8434_13_gram40_run0_eq : (box8434_13_gram39_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07450745062769190716071407187417031)) = box8434_13_gram40_run0 := by decide +kernel

private theorem box8434_13_gram40_run : box8434_13_gram39_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07450745062769190716071407187417031) = box8434_13_gram40_run0 :=
  box8434_13_gram40_run0_eq

def box8434_13_gram40 : Tree 12 := .close 20 0x605265915091607151a061a891a451a4a8949874a174a07450745062769190716071407187417031
private theorem box8434_13_gram40_checked : box8434_13_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram40_run (by decide +kernel)

private def box8434_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram39_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031))).map Grid.toRows)
private def box8434_13_gram41_run0 : Option (Grid 12) := box8434_13_gram41_run0Rows.map Grid.ofRows
private theorem box8434_13_gram41_run0_eq : (box8434_13_gram39_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031)) = box8434_13_gram41_run0 := by decide +kernel

private theorem box8434_13_gram41_run : box8434_13_gram39_right.bind (run row8434Orientation.signs 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031) = box8434_13_gram41_run0 :=
  box8434_13_gram41_run0_eq

def box8434_13_gram41 : Tree 12 := .close 17 0x6052659160915091907151a061a8a09791a451a4a174714350624371907160717031
private theorem box8434_13_gram41_checked : box8434_13_gram41.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram41_run (by decide +kernel)

def box8434_13_gram39 : Tree 12 := .split 5 0x7691659161a8a89498a1 1 7 (85360745839256) box8434_13_gram40 box8434_13_gram41
private theorem box8434_13_gram39_checked : box8434_13_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram39_run box8434_13_gram39_left_eq box8434_13_gram39_right_eq box8434_13_gram40_checked box8434_13_gram41_checked

def box8434_13_gram37 : Tree 12 := .split 12 0xa03153a9a397a09793749074507443719071407170314031 1 8 (160284953955498) box8434_13_gram38 box8434_13_gram39
private theorem box8434_13_gram37_checked : box8434_13_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram37_run box8434_13_gram37_left_eq box8434_13_gram37_right_eq box8434_13_gram38_checked box8434_13_gram39_checked

private def box8434_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram36_right.bind (run row8434Orientation.signs 5 0xa3976397a09793749074))).map Grid.toRows)
private def box8434_13_gram42_run0 : Option (Grid 12) := box8434_13_gram42_run0Rows.map Grid.ofRows
private theorem box8434_13_gram42_run0_eq : (box8434_13_gram36_right.bind (run row8434Orientation.signs 5 0xa3976397a09793749074)) = box8434_13_gram42_run0 := by decide +kernel

private theorem box8434_13_gram42_run : box8434_13_gram36_right.bind (run row8434Orientation.signs 5 0xa3976397a09793749074) = box8434_13_gram42_run0 :=
  box8434_13_gram42_run0_eq

private def box8434_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram42_run0 0 0 1 8 (192734975208881) false).map Grid.toRows)
private def box8434_13_gram42_left : Option (Grid 12) := box8434_13_gram42_leftRows.map Grid.ofRows
private theorem box8434_13_gram42_left_eq : splitChild? row8434Orientation.signs box8434_13_gram42_run0 0 0 1 8 (192734975208881) false = box8434_13_gram42_left := by decide +kernel

private def box8434_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram42_run0 0 0 1 8 (192734975208881) true).map Grid.toRows)
private def box8434_13_gram42_right : Option (Grid 12) := box8434_13_gram42_rightRows.map Grid.ofRows
private theorem box8434_13_gram42_right_eq : splitChild? row8434Orientation.signs box8434_13_gram42_run0 0 0 1 8 (192734975208881) true = box8434_13_gram42_right := by decide +kernel

private def box8434_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram42_left.bind (run row8434Orientation.signs 1 0x8341))).map Grid.toRows)
private def box8434_13_gram43_run0 : Option (Grid 12) := box8434_13_gram43_run0Rows.map Grid.ofRows
private theorem box8434_13_gram43_run0_eq : (box8434_13_gram42_left.bind (run row8434Orientation.signs 1 0x8341)) = box8434_13_gram43_run0 := by decide +kernel

private theorem box8434_13_gram43_run : box8434_13_gram42_left.bind (run row8434Orientation.signs 1 0x8341) = box8434_13_gram43_run0 :=
  box8434_13_gram43_run0_eq

private def box8434_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram43_run0 0 0 1 7 (85360745839256) false).map Grid.toRows)
private def box8434_13_gram43_left : Option (Grid 12) := box8434_13_gram43_leftRows.map Grid.ofRows
private theorem box8434_13_gram43_left_eq : splitChild? row8434Orientation.signs box8434_13_gram43_run0 0 0 1 7 (85360745839256) false = box8434_13_gram43_left := by decide +kernel

private def box8434_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram43_run0 0 0 1 7 (85360745839256) true).map Grid.toRows)
private def box8434_13_gram43_right : Option (Grid 12) := box8434_13_gram43_rightRows.map Grid.ofRows
private theorem box8434_13_gram43_right_eq : splitChild? row8434Orientation.signs box8434_13_gram43_run0 0 0 1 7 (85360745839256) true = box8434_13_gram43_right := by decide +kernel

private def box8434_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram43_left.bind (run row8434Orientation.signs 23 0xb087b095b0435062659151a061a860a8b487b38791a451a4a174a07490745074a843837143718071407187417031))).map Grid.toRows)
private def box8434_13_gram44_run0 : Option (Grid 12) := box8434_13_gram44_run0Rows.map Grid.ofRows
private theorem box8434_13_gram44_run0_eq : (box8434_13_gram43_left.bind (run row8434Orientation.signs 23 0xb087b095b0435062659151a061a860a8b487b38791a451a4a174a07490745074a843837143718071407187417031)) = box8434_13_gram44_run0 := by decide +kernel

private theorem box8434_13_gram44_run : box8434_13_gram43_left.bind (run row8434Orientation.signs 23 0xb087b095b0435062659151a061a860a8b487b38791a451a4a174a07490745074a843837143718071407187417031) = box8434_13_gram44_run0 :=
  box8434_13_gram44_run0_eq

def box8434_13_gram44 : Tree 12 := .close 23 0xb087b095b0435062659151a061a860a8b487b38791a451a4a174a07490745074a843837143718071407187417031
private theorem box8434_13_gram44_checked : box8434_13_gram44.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram44_run (by decide +kernel)

private def box8434_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram43_right.bind (run row8434Orientation.signs 28 0x507454a353625062759165916091437190717031403151a053a963a861a8a097a174917490745074a8437143837143719071407187417031))).map Grid.toRows)
private def box8434_13_gram45_run0 : Option (Grid 12) := box8434_13_gram45_run0Rows.map Grid.ofRows
private theorem box8434_13_gram45_run0_eq : (box8434_13_gram43_right.bind (run row8434Orientation.signs 28 0x507454a353625062759165916091437190717031403151a053a963a861a8a097a174917490745074a8437143837143719071407187417031)) = box8434_13_gram45_run0 := by decide +kernel

private theorem box8434_13_gram45_run : box8434_13_gram43_right.bind (run row8434Orientation.signs 28 0x507454a353625062759165916091437190717031403151a053a963a861a8a097a174917490745074a8437143837143719071407187417031) = box8434_13_gram45_run0 :=
  box8434_13_gram45_run0_eq

def box8434_13_gram45 : Tree 12 := .close 28 0x507454a353625062759165916091437190717031403151a053a963a861a8a097a174917490745074a8437143837143719071407187417031
private theorem box8434_13_gram45_checked : box8434_13_gram45.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram45_run (by decide +kernel)

def box8434_13_gram43 : Tree 12 := .split 1 0x8341 1 7 (85360745839256) box8434_13_gram44 box8434_13_gram45
private theorem box8434_13_gram43_checked : box8434_13_gram43.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box8434_13_gram43_run box8434_13_gram43_left_eq box8434_13_gram43_right_eq box8434_13_gram44_checked box8434_13_gram45_checked

private def box8434_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram42_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341))).map Grid.toRows)
private def box8434_13_gram46_run0 : Option (Grid 12) := box8434_13_gram46_run0Rows.map Grid.ofRows
private theorem box8434_13_gram46_run0_eq : (box8434_13_gram42_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341)) = box8434_13_gram46_run0 := by decide +kernel

private theorem box8434_13_gram46_run : box8434_13_gram42_right.bind (run row8434Orientation.signs 6 0x83a661a86487a84187418341) = box8434_13_gram46_run0 :=
  box8434_13_gram46_run0_eq

private def box8434_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram46_run0 0 0 1 7 (85360745839256) false).map Grid.toRows)
private def box8434_13_gram46_left : Option (Grid 12) := box8434_13_gram46_leftRows.map Grid.ofRows
private theorem box8434_13_gram46_left_eq : splitChild? row8434Orientation.signs box8434_13_gram46_run0 0 0 1 7 (85360745839256) false = box8434_13_gram46_left := by decide +kernel

private def box8434_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram46_run0 0 0 1 7 (85360745839256) true).map Grid.toRows)
private def box8434_13_gram46_right : Option (Grid 12) := box8434_13_gram46_rightRows.map Grid.ofRows
private theorem box8434_13_gram46_right_eq : splitChild? row8434Orientation.signs box8434_13_gram46_run0 0 0 1 7 (85360745839256) true = box8434_13_gram46_right := by decide +kernel

private def box8434_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram46_left.bind (run row8434Orientation.signs 30 0xb0955062659151a050b961a8b087b0746074b043506276916591a84151a061a8b487648791a451a4a174a07490746074507476918071407187417031))).map Grid.toRows)
private def box8434_13_gram47_run0 : Option (Grid 12) := box8434_13_gram47_run0Rows.map Grid.ofRows
private theorem box8434_13_gram47_run0_eq : (box8434_13_gram46_left.bind (run row8434Orientation.signs 30 0xb0955062659151a050b961a8b087b0746074b043506276916591a84151a061a8b487648791a451a4a174a07490746074507476918071407187417031)) = box8434_13_gram47_run0 := by decide +kernel

private theorem box8434_13_gram47_run : box8434_13_gram46_left.bind (run row8434Orientation.signs 30 0xb0955062659151a050b961a8b087b0746074b043506276916591a84151a061a8b487648791a451a4a174a07490746074507476918071407187417031) = box8434_13_gram47_run0 :=
  box8434_13_gram47_run0_eq

def box8434_13_gram47 : Tree 12 := .close 30 0xb0955062659151a050b961a8b087b0746074b043506276916591a84151a061a8b487648791a451a4a174a07490746074507476918071407187417031
private theorem box8434_13_gram47_checked : box8434_13_gram47.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box8434_13_gram47_run (by decide +kernel)

private def box8434_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_gram46_right.bind (run row8434Orientation.signs 29 0xb087b095b0745074b483b043506283a16591609143719071807187417031403151a061a8a097b487b387a1749174714383714371907187417031))).map Grid.toRows)
private def box8434_13_gram48_run0 : Option (Grid 12) := box8434_13_gram48_run0Rows.map Grid.ofRows
private theorem box8434_13_gram48_run0_eq : (box8434_13_gram46_right.bind (run row8434Orientation.signs 29 0xb087b095b0745074b483b043506283a16591609143719071807187417031403151a061a8a097b487b387a1749174714383714371907187417031)) = box8434_13_gram48_run0 := by decide +kernel

private theorem box8434_13_gram48_run : box8434_13_gram46_right.bind (run row8434Orientation.signs 29 0xb087b095b0745074b483b043506283a16591609143719071807187417031403151a061a8a097b487b387a1749174714383714371907187417031) = box8434_13_gram48_run0 :=
  box8434_13_gram48_run0_eq

def box8434_13_gram48 : Tree 12 := .close 29 0xb087b095b0745074b483b043506283a16591609143719071807187417031403151a061a8a097b487b387a1749174714383714371907187417031
private theorem box8434_13_gram48_checked : box8434_13_gram48.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box8434_13_gram48_run (by decide +kernel)

def box8434_13_gram46 : Tree 12 := .split 6 0x83a661a86487a84187418341 1 7 (85360745839256) box8434_13_gram47 box8434_13_gram48
private theorem box8434_13_gram46_checked : box8434_13_gram46.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram46_run box8434_13_gram46_left_eq box8434_13_gram46_right_eq box8434_13_gram47_checked box8434_13_gram48_checked

def box8434_13_gram42 : Tree 12 := .split 5 0xa3976397a09793749074 1 8 (192734975208881) box8434_13_gram43 box8434_13_gram46
private theorem box8434_13_gram42_checked : box8434_13_gram42.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram42_run box8434_13_gram42_left_eq box8434_13_gram42_right_eq box8434_13_gram43_checked box8434_13_gram46_checked

def box8434_13_gram36 : Tree 12 := .split 24 0xa174b0737143437151b991a451a4a174714343717143437171434371904170314031a19793a4a374b174917471434371 1 8 (176509964582190) box8434_13_gram37 box8434_13_gram42
private theorem box8434_13_gram36_checked : box8434_13_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram36_run box8434_13_gram36_left_eq box8434_13_gram36_right_eq box8434_13_gram37_checked box8434_13_gram42_checked

def box8434_13_gram18 : Tree 12 := .split 1 0xb184 1 7 (70338764446860) box8434_13_gram19 box8434_13_gram36
theorem box8434_13_gram18_checked : box8434_13_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_13_gram18_run box8434_13_gram18_left_eq box8434_13_gram18_right_eq box8434_13_gram19_checked box8434_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
