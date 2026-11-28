module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram17_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_11_gram18_run0 : Option (Grid 12) := box27029_11_gram18_run0Rows.map Grid.ofRows
private theorem box27029_11_gram18_run0_eq : (box27029_11_gram17_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_11_gram18_run0 := by decide +kernel

private theorem box27029_11_gram18_run : box27029_11_gram17_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_11_gram18_run0 :=
  box27029_11_gram18_run0_eq

private def box27029_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram18_run0 0 0 1 11 (102814389757871) false).map Grid.toRows)
private def box27029_11_gram18_left : Option (Grid 12) := box27029_11_gram18_leftRows.map Grid.ofRows
private theorem box27029_11_gram18_left_eq : splitChild? row27029Orientation.signs box27029_11_gram18_run0 0 0 1 11 (102814389757871) false = box27029_11_gram18_left := by decide +kernel

private def box27029_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram18_run0 0 0 1 11 (102814389757871) true).map Grid.toRows)
private def box27029_11_gram18_right : Option (Grid 12) := box27029_11_gram18_rightRows.map Grid.ofRows
private theorem box27029_11_gram18_right_eq : splitChild? row27029Orientation.signs box27029_11_gram18_run0 0 0 1 11 (102814389757871) true = box27029_11_gram18_right := by decide +kernel

private def box27029_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram18_left.bind (run row27029Orientation.signs 3 0xa0514210a1b5))).map Grid.toRows)
private def box27029_11_gram19_run0 : Option (Grid 12) := box27029_11_gram19_run0Rows.map Grid.ofRows
private theorem box27029_11_gram19_run0_eq : (box27029_11_gram18_left.bind (run row27029Orientation.signs 3 0xa0514210a1b5)) = box27029_11_gram19_run0 := by decide +kernel

private theorem box27029_11_gram19_run : box27029_11_gram18_left.bind (run row27029Orientation.signs 3 0xa0514210a1b5) = box27029_11_gram19_run0 :=
  box27029_11_gram19_run0_eq

private def box27029_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram19_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27029_11_gram19_left : Option (Grid 12) := box27029_11_gram19_leftRows.map Grid.ofRows
private theorem box27029_11_gram19_left_eq : splitChild? row27029Orientation.signs box27029_11_gram19_run0 0 0 3 11 (-79587028225077) false = box27029_11_gram19_left := by decide +kernel

private def box27029_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram19_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27029_11_gram19_right : Option (Grid 12) := box27029_11_gram19_rightRows.map Grid.ofRows
private theorem box27029_11_gram19_right_eq : splitChild? row27029Orientation.signs box27029_11_gram19_run0 0 0 3 11 (-79587028225077) true = box27029_11_gram19_right := by decide +kernel

private def box27029_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram19_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483))).map Grid.toRows)
private def box27029_11_gram20_run0 : Option (Grid 12) := box27029_11_gram20_run0Rows.map Grid.ofRows
private theorem box27029_11_gram20_run0_eq : (box27029_11_gram19_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483)) = box27029_11_gram20_run0 := by decide +kernel

private theorem box27029_11_gram20_run : box27029_11_gram19_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483) = box27029_11_gram20_run0 :=
  box27029_11_gram20_run0_eq

private def box27029_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram20_run0 0 0 1 11 (92273717331487) false).map Grid.toRows)
private def box27029_11_gram20_left : Option (Grid 12) := box27029_11_gram20_leftRows.map Grid.ofRows
private theorem box27029_11_gram20_left_eq : splitChild? row27029Orientation.signs box27029_11_gram20_run0 0 0 1 11 (92273717331487) false = box27029_11_gram20_left := by decide +kernel

private def box27029_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram20_run0 0 0 1 11 (92273717331487) true).map Grid.toRows)
private def box27029_11_gram20_right : Option (Grid 12) := box27029_11_gram20_rightRows.map Grid.ofRows
private theorem box27029_11_gram20_right_eq : splitChild? row27029Orientation.signs box27029_11_gram20_run0 0 0 1 11 (92273717331487) true = box27029_11_gram20_right := by decide +kernel

private def box27029_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram20_left.bind (run row27029Orientation.signs 26 0xb3a7a3b4b3a4b4a3a341a431a3b873b8ba75b781b751a341b431a4b0b4a0a1b871b5ba7581b3a05353b1a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_11_gram21_run0 : Option (Grid 12) := box27029_11_gram21_run0Rows.map Grid.ofRows
private theorem box27029_11_gram21_run0_eq : (box27029_11_gram20_left.bind (run row27029Orientation.signs 26 0xb3a7a3b4b3a4b4a3a341a431a3b873b8ba75b781b751a341b431a4b0b4a0a1b871b5ba7581b3a05353b1a0b1b781b751b431b031)) = box27029_11_gram21_run0 := by decide +kernel

private theorem box27029_11_gram21_run : box27029_11_gram20_left.bind (run row27029Orientation.signs 26 0xb3a7a3b4b3a4b4a3a341a431a3b873b8ba75b781b751a341b431a4b0b4a0a1b871b5ba7581b3a05353b1a0b1b781b751b431b031) = box27029_11_gram21_run0 :=
  box27029_11_gram21_run0_eq

def box27029_11_gram21 : Tree 12 := .close 26 0xb3a7a3b4b3a4b4a3a341a431a3b873b8ba75b781b751a341b431a4b0b4a0a1b871b5ba7581b3a05353b1a0b1b781b751b431b031
private theorem box27029_11_gram21_checked : box27029_11_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram21_run (by decide +kernel)

private def box27029_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram20_right.bind (run row27029Orientation.signs 3 0xa0b1b051b031))).map Grid.toRows)
private def box27029_11_gram22_run0 : Option (Grid 12) := box27029_11_gram22_run0Rows.map Grid.ofRows
private theorem box27029_11_gram22_run0_eq : (box27029_11_gram20_right.bind (run row27029Orientation.signs 3 0xa0b1b051b031)) = box27029_11_gram22_run0 := by decide +kernel

private theorem box27029_11_gram22_run : box27029_11_gram20_right.bind (run row27029Orientation.signs 3 0xa0b1b051b031) = box27029_11_gram22_run0 :=
  box27029_11_gram22_run0_eq

private def box27029_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram22_run0 0 0 3 11 (-88602204528407) false).map Grid.toRows)
private def box27029_11_gram22_left : Option (Grid 12) := box27029_11_gram22_leftRows.map Grid.ofRows
private theorem box27029_11_gram22_left_eq : splitChild? row27029Orientation.signs box27029_11_gram22_run0 0 0 3 11 (-88602204528407) false = box27029_11_gram22_left := by decide +kernel

private def box27029_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram22_run0 0 0 3 11 (-88602204528407) true).map Grid.toRows)
private def box27029_11_gram22_right : Option (Grid 12) := box27029_11_gram22_rightRows.map Grid.ofRows
private theorem box27029_11_gram22_right_eq : splitChild? row27029Orientation.signs box27029_11_gram22_run0 0 0 3 11 (-88602204528407) true = box27029_11_gram22_right := by decide +kernel

private def box27029_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram22_left.bind (run row27029Orientation.signs 15 0xa3b4a4b3ba43a341b431b4a0a4b3a053a341a4b0b4a0a3b8b483b043b431))).map Grid.toRows)
private def box27029_11_gram23_run0 : Option (Grid 12) := box27029_11_gram23_run0Rows.map Grid.ofRows
private theorem box27029_11_gram23_run0_eq : (box27029_11_gram22_left.bind (run row27029Orientation.signs 15 0xa3b4a4b3ba43a341b431b4a0a4b3a053a341a4b0b4a0a3b8b483b043b431)) = box27029_11_gram23_run0 := by decide +kernel

private theorem box27029_11_gram23_run : box27029_11_gram22_left.bind (run row27029Orientation.signs 15 0xa3b4a4b3ba43a341b431b4a0a4b3a053a341a4b0b4a0a3b8b483b043b431) = box27029_11_gram23_run0 :=
  box27029_11_gram23_run0_eq

def box27029_11_gram23 : Tree 12 := .close 15 0xa3b4a4b3ba43a341b431b4a0a4b3a053a341a4b0b4a0a3b8b483b043b431
private theorem box27029_11_gram23_checked : box27029_11_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram23_run (by decide +kernel)

private def box27029_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram22_right.bind (run row27029Orientation.signs 13 0xb3a4a4b3ba53a341b431a431a4b0b4a0a1b881b3a05353b1b431))).map Grid.toRows)
private def box27029_11_gram24_run0 : Option (Grid 12) := box27029_11_gram24_run0Rows.map Grid.ofRows
private theorem box27029_11_gram24_run0_eq : (box27029_11_gram22_right.bind (run row27029Orientation.signs 13 0xb3a4a4b3ba53a341b431a431a4b0b4a0a1b881b3a05353b1b431)) = box27029_11_gram24_run0 := by decide +kernel

private theorem box27029_11_gram24_run : box27029_11_gram22_right.bind (run row27029Orientation.signs 13 0xb3a4a4b3ba53a341b431a431a4b0b4a0a1b881b3a05353b1b431) = box27029_11_gram24_run0 :=
  box27029_11_gram24_run0_eq

def box27029_11_gram24 : Tree 12 := .close 13 0xb3a4a4b3ba53a341b431a431a4b0b4a0a1b881b3a05353b1b431
private theorem box27029_11_gram24_checked : box27029_11_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram24_run (by decide +kernel)

def box27029_11_gram22 : Tree 12 := .split 3 0xa0b1b051b031 3 11 (-88602204528407) box27029_11_gram23 box27029_11_gram24
private theorem box27029_11_gram22_checked : box27029_11_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram22_run box27029_11_gram22_left_eq box27029_11_gram22_right_eq box27029_11_gram23_checked box27029_11_gram24_checked

def box27029_11_gram20 : Tree 12 := .split 3 0xa053a3b8b483 1 11 (92273717331487) box27029_11_gram21 box27029_11_gram22
private theorem box27029_11_gram20_checked : box27029_11_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram20_run box27029_11_gram20_left_eq box27029_11_gram20_right_eq box27029_11_gram21_checked box27029_11_gram22_checked

private def box27029_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram19_right.bind (run row27029Orientation.signs 14 0xa341b031b043b4a1a451a17571b5b781b451543181b3b25353b1b431))).map Grid.toRows)
private def box27029_11_gram25_run0 : Option (Grid 12) := box27029_11_gram25_run0Rows.map Grid.ofRows
private theorem box27029_11_gram25_run0_eq : (box27029_11_gram19_right.bind (run row27029Orientation.signs 14 0xa341b031b043b4a1a451a17571b5b781b451543181b3b25353b1b431)) = box27029_11_gram25_run0 := by decide +kernel

private theorem box27029_11_gram25_run : box27029_11_gram19_right.bind (run row27029Orientation.signs 14 0xa341b031b043b4a1a451a17571b5b781b451543181b3b25353b1b431) = box27029_11_gram25_run0 :=
  box27029_11_gram25_run0_eq

private def box27029_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram25_run0 0 0 1 11 (92273717331487) false).map Grid.toRows)
private def box27029_11_gram25_left : Option (Grid 12) := box27029_11_gram25_leftRows.map Grid.ofRows
private theorem box27029_11_gram25_left_eq : splitChild? row27029Orientation.signs box27029_11_gram25_run0 0 0 1 11 (92273717331487) false = box27029_11_gram25_left := by decide +kernel

private def box27029_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram25_run0 0 0 1 11 (92273717331487) true).map Grid.toRows)
private def box27029_11_gram25_right : Option (Grid 12) := box27029_11_gram25_rightRows.map Grid.ofRows
private theorem box27029_11_gram25_right_eq : splitChild? row27029Orientation.signs box27029_11_gram25_run0 0 0 1 11 (92273717331487) true = box27029_11_gram25_right := by decide +kernel

private def box27029_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram25_left.bind (run row27029Orientation.signs 32 0x50945493954390629352321092b6935492549054b9a395a3925390434231502121b05410b210321095baa3b8ba7593b46052a3b153b150b1b781b751b251b431b031502121b0))).map Grid.toRows)
private def box27029_11_gram26_run0 : Option (Grid 12) := box27029_11_gram26_run0Rows.map Grid.ofRows
private theorem box27029_11_gram26_run0_eq : (box27029_11_gram25_left.bind (run row27029Orientation.signs 32 0x50945493954390629352321092b6935492549054b9a395a3925390434231502121b05410b210321095baa3b8ba7593b46052a3b153b150b1b781b751b251b431b031502121b0)) = box27029_11_gram26_run0 := by decide +kernel

private def box27029_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram26_run0.bind (run row27029Orientation.signs 3 0x509454939543))).map Grid.toRows)
private def box27029_11_gram26_run32 : Option (Grid 12) := box27029_11_gram26_run32Rows.map Grid.ofRows
private theorem box27029_11_gram26_run32_eq : (box27029_11_gram26_run0.bind (run row27029Orientation.signs 3 0x509454939543)) = box27029_11_gram26_run32 := by decide +kernel

private theorem box27029_11_gram26_run : box27029_11_gram25_left.bind (run row27029Orientation.signs 35 0x50945493954390629352321092b6935492549054b9a395a3925390434231502121b05410b210321095baa3b8ba7593b46052a3b153b150b1b781b751b251b431b031502121b0) = box27029_11_gram26_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0x50945493954390629352321092b6935492549054b9a395a3925390434231502121b05410b210321095baa3b8ba7593b46052a3b153b150b1b781b751b251b431b031502121b0 box27029_11_gram26_run0_eq (box27029_11_gram26_run32_eq)

def box27029_11_gram26 : Tree 12 := .close 35 0x50945493954390629352321092b6935492549054b9a395a3925390434231502121b05410b210321095baa3b8ba7593b46052a3b153b150b1b781b751b251b431b031502121b0
private theorem box27029_11_gram26_checked : box27029_11_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram26_run (by decide +kernel)

private def box27029_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram25_right.bind (run row27029Orientation.signs 32 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b463b493a491a49354a4b395a3b753321095ba64a9a3b873a5ba75a3b4b9a3b78121b0ba75a3b493b4a4b354b381b3b253605254b1a3b153b150b1b751b431b031))).map Grid.toRows)
private def box27029_11_gram27_run0 : Option (Grid 12) := box27029_11_gram27_run0Rows.map Grid.ofRows
private theorem box27029_11_gram27_run0_eq : (box27029_11_gram25_right.bind (run row27029Orientation.signs 32 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b463b493a491a49354a4b395a3b753321095ba64a9a3b873a5ba75a3b4b9a3b78121b0ba75a3b493b4a4b354b381b3b253605254b1a3b153b150b1b751b431b031)) = box27029_11_gram27_run0 := by decide +kernel

private def box27029_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram27_run0.bind (run row27029Orientation.signs 32 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b4))).map Grid.toRows)
private def box27029_11_gram27_run32 : Option (Grid 12) := box27029_11_gram27_run32Rows.map Grid.ofRows
private theorem box27029_11_gram27_run32_eq : (box27029_11_gram27_run0.bind (run row27029Orientation.signs 32 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b4)) = box27029_11_gram27_run32 := by decide +kernel

private def box27029_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram27_run32.bind (run row27029Orientation.signs 3 0x9540541090b6))).map Grid.toRows)
private def box27029_11_gram27_run64 : Option (Grid 12) := box27029_11_gram27_run64Rows.map Grid.ofRows
private theorem box27029_11_gram27_run64_eq : (box27029_11_gram27_run32.bind (run row27029Orientation.signs 3 0x9540541090b6)) = box27029_11_gram27_run64 := by decide +kernel

private theorem box27029_11_gram27_run : box27029_11_gram25_right.bind (run row27029Orientation.signs 67 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b463b493a491a49354a4b395a3b753321095ba64a9a3b873a5ba75a3b4b9a3b78121b0ba75a3b493b4a4b354b381b3b253605254b1a3b153b150b1b751b431b031) = box27029_11_gram27_run64 :=
  run_from_eq row27029Orientation.signs 32 35 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b463b493a491a49354a4b395a3b753321095ba64a9a3b873a5ba75a3b4b9a3b78121b0ba75a3b493b4a4b354b381b3b253605254b1a3b153b150b1b751b431b031 box27029_11_gram27_run0_eq (run_from_eq row27029Orientation.signs 32 3 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b4 box27029_11_gram27_run32_eq (box27029_11_gram27_run64_eq))

def box27029_11_gram27 : Tree 12 := .close 67 0x9540541090b65094b9a395a390629352321060b493a4a3949054a4b395a39253935221b064a9a3b8b296ba75a3b493a4a6b3a4b3b9a395a3b953b7539253905173a5ba75a3b463b493a491a49354a4b395a3b753321095ba64a9a3b873a5ba75a3b4b9a3b78121b0ba75a3b493b4a4b354b381b3b253605254b1a3b153b150b1b751b431b031
private theorem box27029_11_gram27_checked : box27029_11_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram27_run (by decide +kernel)

def box27029_11_gram25 : Tree 12 := .split 14 0xa341b031b043b4a1a451a17571b5b781b451543181b3b25353b1b431 1 11 (92273717331487) box27029_11_gram26 box27029_11_gram27
private theorem box27029_11_gram25_checked : box27029_11_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram25_run box27029_11_gram25_left_eq box27029_11_gram25_right_eq box27029_11_gram26_checked box27029_11_gram27_checked

def box27029_11_gram19 : Tree 12 := .split 3 0xa0514210a1b5 3 11 (-79587028225077) box27029_11_gram20 box27029_11_gram25
private theorem box27029_11_gram19_checked : box27029_11_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram19_run box27029_11_gram19_left_eq box27029_11_gram19_right_eq box27029_11_gram20_checked box27029_11_gram25_checked

private def box27029_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram18_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_11_gram28_run0 : Option (Grid 12) := box27029_11_gram28_run0Rows.map Grid.ofRows
private theorem box27029_11_gram28_run0_eq : (box27029_11_gram18_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_11_gram28_run0 := by decide +kernel

private theorem box27029_11_gram28_run : box27029_11_gram18_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_11_gram28_run0 :=
  box27029_11_gram28_run0_eq

private def box27029_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram28_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27029_11_gram28_left : Option (Grid 12) := box27029_11_gram28_leftRows.map Grid.ofRows
private theorem box27029_11_gram28_left_eq : splitChild? row27029Orientation.signs box27029_11_gram28_run0 0 0 3 11 (-79587028225077) false = box27029_11_gram28_left := by decide +kernel

private def box27029_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram28_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27029_11_gram28_right : Option (Grid 12) := box27029_11_gram28_rightRows.map Grid.ofRows
private theorem box27029_11_gram28_right_eq : splitChild? row27029Orientation.signs box27029_11_gram28_run0 0 0 3 11 (-79587028225077) true = box27029_11_gram28_right := by decide +kernel

private def box27029_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram28_left.bind (run row27029Orientation.signs 9 0xa051a4b05410a05350b1a051a3b8b043b431))).map Grid.toRows)
private def box27029_11_gram29_run0 : Option (Grid 12) := box27029_11_gram29_run0Rows.map Grid.ofRows
private theorem box27029_11_gram29_run0_eq : (box27029_11_gram28_left.bind (run row27029Orientation.signs 9 0xa051a4b05410a05350b1a051a3b8b043b431)) = box27029_11_gram29_run0 := by decide +kernel

private theorem box27029_11_gram29_run : box27029_11_gram28_left.bind (run row27029Orientation.signs 9 0xa051a4b05410a05350b1a051a3b8b043b431) = box27029_11_gram29_run0 :=
  box27029_11_gram29_run0_eq

private def box27029_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram29_run0 0 0 1 11 (113355062184254) false).map Grid.toRows)
private def box27029_11_gram29_left : Option (Grid 12) := box27029_11_gram29_leftRows.map Grid.ofRows
private theorem box27029_11_gram29_left_eq : splitChild? row27029Orientation.signs box27029_11_gram29_run0 0 0 1 11 (113355062184254) false = box27029_11_gram29_left := by decide +kernel

private def box27029_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram29_run0 0 0 1 11 (113355062184254) true).map Grid.toRows)
private def box27029_11_gram29_right : Option (Grid 12) := box27029_11_gram29_rightRows.map Grid.ofRows
private theorem box27029_11_gram29_right_eq : splitChild? row27029Orientation.signs box27029_11_gram29_run0 0 0 1 11 (113355062184254) true = box27029_11_gram29_right := by decide +kernel

private def box27029_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram29_left.bind (run row27029Orientation.signs 23 0xa143a341a431a1b5ba43a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031))).map Grid.toRows)
private def box27029_11_gram30_run0 : Option (Grid 12) := box27029_11_gram30_run0Rows.map Grid.ofRows
private theorem box27029_11_gram30_run0_eq : (box27029_11_gram29_left.bind (run row27029Orientation.signs 23 0xa143a341a431a1b5ba43a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031)) = box27029_11_gram30_run0 := by decide +kernel

private theorem box27029_11_gram30_run : box27029_11_gram29_left.bind (run row27029Orientation.signs 23 0xa143a341a431a1b5ba43a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031) = box27029_11_gram30_run0 :=
  box27029_11_gram30_run0_eq

def box27029_11_gram30 : Tree 12 := .close 23 0xa143a341a431a1b5ba43a341a3b8a4b3ba43a341a4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b1b451b431b031
private theorem box27029_11_gram30_checked : box27029_11_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram30_run (by decide +kernel)

private def box27029_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram29_right.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a0b4b451b431b031))).map Grid.toRows)
private def box27029_11_gram31_run0 : Option (Grid 12) := box27029_11_gram31_run0Rows.map Grid.ofRows
private theorem box27029_11_gram31_run0_eq : (box27029_11_gram29_right.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a0b4b451b431b031)) = box27029_11_gram31_run0 := by decide +kernel

private theorem box27029_11_gram31_run : box27029_11_gram29_right.bind (run row27029Orientation.signs 9 0xba43a341a4b0b4a0a140a0b4b451b431b031) = box27029_11_gram31_run0 :=
  box27029_11_gram31_run0_eq

def box27029_11_gram31 : Tree 12 := .close 9 0xba43a341a4b0b4a0a140a0b4b451b431b031
private theorem box27029_11_gram31_checked : box27029_11_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram31_run (by decide +kernel)

def box27029_11_gram29 : Tree 12 := .split 9 0xa051a4b05410a05350b1a051a3b8b043b431 1 11 (113355062184254) box27029_11_gram30 box27029_11_gram31
private theorem box27029_11_gram29_checked : box27029_11_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram29_run box27029_11_gram29_left_eq box27029_11_gram29_right_eq box27029_11_gram30_checked box27029_11_gram31_checked

private def box27029_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram28_right.bind (run row27029Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27029_11_gram32_run0 : Option (Grid 12) := box27029_11_gram32_run0Rows.map Grid.ofRows
private theorem box27029_11_gram32_run0_eq : (box27029_11_gram28_right.bind (run row27029Orientation.signs 1 0xa051)) = box27029_11_gram32_run0 := by decide +kernel

private theorem box27029_11_gram32_run : box27029_11_gram28_right.bind (run row27029Orientation.signs 1 0xa051) = box27029_11_gram32_run0 :=
  box27029_11_gram32_run0_eq

private def box27029_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram32_run0 0 0 1 11 (113355062184254) false).map Grid.toRows)
private def box27029_11_gram32_left : Option (Grid 12) := box27029_11_gram32_leftRows.map Grid.ofRows
private theorem box27029_11_gram32_left_eq : splitChild? row27029Orientation.signs box27029_11_gram32_run0 0 0 1 11 (113355062184254) false = box27029_11_gram32_left := by decide +kernel

private def box27029_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram32_run0 0 0 1 11 (113355062184254) true).map Grid.toRows)
private def box27029_11_gram32_right : Option (Grid 12) := box27029_11_gram32_rightRows.map Grid.ofRows
private theorem box27029_11_gram32_right_eq : splitChild? row27029Orientation.signs box27029_11_gram32_run0 0 0 1 11 (113355062184254) true = box27029_11_gram32_right := by decide +kernel

private def box27029_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram32_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031))).map Grid.toRows)
private def box27029_11_gram33_run0 : Option (Grid 12) := box27029_11_gram33_run0Rows.map Grid.ofRows
private theorem box27029_11_gram33_run0_eq : (box27029_11_gram32_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031)) = box27029_11_gram33_run0 := by decide +kernel

private theorem box27029_11_gram33_run : box27029_11_gram32_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031) = box27029_11_gram33_run0 :=
  box27029_11_gram33_run0_eq

private def box27029_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram33_run0 0 0 3 11 (-70571851921747) false).map Grid.toRows)
private def box27029_11_gram33_left : Option (Grid 12) := box27029_11_gram33_leftRows.map Grid.ofRows
private theorem box27029_11_gram33_left_eq : splitChild? row27029Orientation.signs box27029_11_gram33_run0 0 0 3 11 (-70571851921747) false = box27029_11_gram33_left := by decide +kernel

private def box27029_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram33_run0 0 0 3 11 (-70571851921747) true).map Grid.toRows)
private def box27029_11_gram33_right : Option (Grid 12) := box27029_11_gram33_rightRows.map Grid.ofRows
private theorem box27029_11_gram33_right_eq : splitChild? row27029Orientation.signs box27029_11_gram33_run0 0 0 3 11 (-70571851921747) true = box27029_11_gram33_right := by decide +kernel

private def box27029_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram33_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431))).map Grid.toRows)
private def box27029_11_gram34_run0 : Option (Grid 12) := box27029_11_gram34_run0Rows.map Grid.ofRows
private theorem box27029_11_gram34_run0_eq : (box27029_11_gram33_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431)) = box27029_11_gram34_run0 := by decide +kernel

private theorem box27029_11_gram34_run : box27029_11_gram33_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431) = box27029_11_gram34_run0 :=
  box27029_11_gram34_run0_eq

def box27029_11_gram34 : Tree 12 := .close 5 0xba83ba43a3b8a3b4b431
private theorem box27029_11_gram34_checked : box27029_11_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram34_run (by decide +kernel)

private def box27029_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram33_right.bind (run row27029Orientation.signs 32 0xa084a8b38473a053a0438043a07270b1847174baa4b874b8a3b873b871b573a5ba75a875a3b485b3b783ba53b753a253853173a5a3b484b381b353b1b431b031))).map Grid.toRows)
private def box27029_11_gram35_run0 : Option (Grid 12) := box27029_11_gram35_run0Rows.map Grid.ofRows
private theorem box27029_11_gram35_run0_eq : (box27029_11_gram33_right.bind (run row27029Orientation.signs 32 0xa084a8b38473a053a0438043a07270b1847174baa4b874b8a3b873b871b573a5ba75a875a3b485b3b783ba53b753a253853173a5a3b484b381b353b1b431b031)) = box27029_11_gram35_run0 := by decide +kernel

private theorem box27029_11_gram35_run : box27029_11_gram33_right.bind (run row27029Orientation.signs 32 0xa084a8b38473a053a0438043a07270b1847174baa4b874b8a3b873b871b573a5ba75a875a3b485b3b783ba53b753a253853173a5a3b484b381b353b1b431b031) = box27029_11_gram35_run0 :=
  box27029_11_gram35_run0_eq

def box27029_11_gram35 : Tree 12 := .close 32 0xa084a8b38473a053a0438043a07270b1847174baa4b874b8a3b873b871b573a5ba75a875a3b485b3b783ba53b753a253853173a5a3b484b381b353b1b431b031
private theorem box27029_11_gram35_checked : box27029_11_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram35_run (by decide +kernel)

def box27029_11_gram33 : Tree 12 := .split 10 0xa341a4b884b3b431b410b05353b150b1b451b031 3 11 (-70571851921747) box27029_11_gram34 box27029_11_gram35
private theorem box27029_11_gram33_checked : box27029_11_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram33_run box27029_11_gram33_left_eq box27029_11_gram33_right_eq box27029_11_gram34_checked box27029_11_gram35_checked

private def box27029_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram32_right.bind (run row27029Orientation.signs 7 0xa0b1b4515410b05350b1b781b031))).map Grid.toRows)
private def box27029_11_gram36_run0 : Option (Grid 12) := box27029_11_gram36_run0Rows.map Grid.ofRows
private theorem box27029_11_gram36_run0_eq : (box27029_11_gram32_right.bind (run row27029Orientation.signs 7 0xa0b1b4515410b05350b1b781b031)) = box27029_11_gram36_run0 := by decide +kernel

private theorem box27029_11_gram36_run : box27029_11_gram32_right.bind (run row27029Orientation.signs 7 0xa0b1b4515410b05350b1b781b031) = box27029_11_gram36_run0 :=
  box27029_11_gram36_run0_eq

private def box27029_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram36_run0 0 0 3 11 (-70571851921747) false).map Grid.toRows)
private def box27029_11_gram36_left : Option (Grid 12) := box27029_11_gram36_leftRows.map Grid.ofRows
private theorem box27029_11_gram36_left_eq : splitChild? row27029Orientation.signs box27029_11_gram36_run0 0 0 3 11 (-70571851921747) false = box27029_11_gram36_left := by decide +kernel

private def box27029_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram36_run0 0 0 3 11 (-70571851921747) true).map Grid.toRows)
private def box27029_11_gram36_right : Option (Grid 12) := box27029_11_gram36_rightRows.map Grid.ofRows
private theorem box27029_11_gram36_right_eq : splitChild? row27029Orientation.signs box27029_11_gram36_run0 0 0 3 11 (-70571851921747) true = box27029_11_gram36_right := by decide +kernel

private def box27029_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram36_left.bind (run row27029Orientation.signs 25 0xa043a072a471a341a43174317031a3b873b8a2b773b5a1b571b5b7a574a5ba43b451a4b05410a3b8a0b4b04350b1b431b031))).map Grid.toRows)
private def box27029_11_gram37_run0 : Option (Grid 12) := box27029_11_gram37_run0Rows.map Grid.ofRows
private theorem box27029_11_gram37_run0_eq : (box27029_11_gram36_left.bind (run row27029Orientation.signs 25 0xa043a072a471a341a43174317031a3b873b8a2b773b5a1b571b5b7a574a5ba43b451a4b05410a3b8a0b4b04350b1b431b031)) = box27029_11_gram37_run0 := by decide +kernel

private theorem box27029_11_gram37_run : box27029_11_gram36_left.bind (run row27029Orientation.signs 25 0xa043a072a471a341a43174317031a3b873b8a2b773b5a1b571b5b7a574a5ba43b451a4b05410a3b8a0b4b04350b1b431b031) = box27029_11_gram37_run0 :=
  box27029_11_gram37_run0_eq

def box27029_11_gram37 : Tree 12 := .close 25 0xa043a072a471a341a43174317031a3b873b8a2b773b5a1b571b5b7a574a5ba43b451a4b05410a3b8a0b4b04350b1b431b031
private theorem box27029_11_gram37_checked : box27029_11_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram37_run (by decide +kernel)

private def box27029_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram36_right.bind (run row27029Orientation.signs 18 0x10a4a184a084a8b3a4b384b3b4a3ba83a143a3b481b381438043a341a4b8a0b484b3b431))).map Grid.toRows)
private def box27029_11_gram38_run0 : Option (Grid 12) := box27029_11_gram38_run0Rows.map Grid.ofRows
private theorem box27029_11_gram38_run0_eq : (box27029_11_gram36_right.bind (run row27029Orientation.signs 18 0x10a4a184a084a8b3a4b384b3b4a3ba83a143a3b481b381438043a341a4b8a0b484b3b431)) = box27029_11_gram38_run0 := by decide +kernel

private theorem box27029_11_gram38_run : box27029_11_gram36_right.bind (run row27029Orientation.signs 18 0x10a4a184a084a8b3a4b384b3b4a3ba83a143a3b481b381438043a341a4b8a0b484b3b431) = box27029_11_gram38_run0 :=
  box27029_11_gram38_run0_eq

def box27029_11_gram38 : Tree 12 := .close 18 0x10a4a184a084a8b3a4b384b3b4a3ba83a143a3b481b381438043a341a4b8a0b484b3b431
private theorem box27029_11_gram38_checked : box27029_11_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram38_run (by decide +kernel)

def box27029_11_gram36 : Tree 12 := .split 7 0xa0b1b4515410b05350b1b781b031 3 11 (-70571851921747) box27029_11_gram37 box27029_11_gram38
private theorem box27029_11_gram36_checked : box27029_11_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram36_run box27029_11_gram36_left_eq box27029_11_gram36_right_eq box27029_11_gram37_checked box27029_11_gram38_checked

def box27029_11_gram32 : Tree 12 := .split 1 0xa051 1 11 (113355062184254) box27029_11_gram33 box27029_11_gram36
private theorem box27029_11_gram32_checked : box27029_11_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram32_run box27029_11_gram32_left_eq box27029_11_gram32_right_eq box27029_11_gram33_checked box27029_11_gram36_checked

def box27029_11_gram28 : Tree 12 := .split 1 0xb051 3 11 (-79587028225077) box27029_11_gram29 box27029_11_gram32
private theorem box27029_11_gram28_checked : box27029_11_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram28_run box27029_11_gram28_left_eq box27029_11_gram28_right_eq box27029_11_gram29_checked box27029_11_gram32_checked

def box27029_11_gram18 : Tree 12 := .split 2 0xa053a3b8 1 11 (102814389757871) box27029_11_gram19 box27029_11_gram28
theorem box27029_11_gram18_checked : box27029_11_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram18_run box27029_11_gram18_left_eq box27029_11_gram18_right_eq box27029_11_gram19_checked box27029_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
