module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02.Bounds

/-! # Gram checks for row 27773 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_2_gram18_run : box27773_2_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_2_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_2_gram0_right

private def box27773_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram0_right 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box27773_2_gram18_left : Option (Grid 12) := box27773_2_gram18_leftRows.map Grid.ofRows
private theorem box27773_2_gram18_left_eq : splitChild? row27773Orientation.signs box27773_2_gram0_right 0 0 1 2 (82651442371114) false = box27773_2_gram18_left := by decide +kernel

private def box27773_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram0_right 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box27773_2_gram18_right : Option (Grid 12) := box27773_2_gram18_rightRows.map Grid.ofRows
private theorem box27773_2_gram18_right_eq : splitChild? row27773Orientation.signs box27773_2_gram0_right 0 0 1 2 (82651442371114) true = box27773_2_gram18_right := by decide +kernel

private def box27773_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_2_gram19_run0 : Option (Grid 12) := box27773_2_gram19_run0Rows.map Grid.ofRows
private theorem box27773_2_gram19_run0_eq : (box27773_2_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_2_gram19_run0 := by decide +kernel

private theorem box27773_2_gram19_run : box27773_2_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_2_gram19_run0 :=
  box27773_2_gram19_run0_eq

private def box27773_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram19_run0 0 0 0 5 (158793572483719) false).map Grid.toRows)
private def box27773_2_gram19_left : Option (Grid 12) := box27773_2_gram19_leftRows.map Grid.ofRows
private theorem box27773_2_gram19_left_eq : splitChild? row27773Orientation.signs box27773_2_gram19_run0 0 0 0 5 (158793572483719) false = box27773_2_gram19_left := by decide +kernel

private def box27773_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram19_run0 0 0 0 5 (158793572483719) true).map Grid.toRows)
private def box27773_2_gram19_right : Option (Grid 12) := box27773_2_gram19_rightRows.map Grid.ofRows
private theorem box27773_2_gram19_right_eq : splitChild? row27773Orientation.signs box27773_2_gram19_run0 0 0 0 5 (158793572483719) true = box27773_2_gram19_right := by decide +kernel

private def box27773_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram19_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_2_gram20_run0 : Option (Grid 12) := box27773_2_gram20_run0Rows.map Grid.ofRows
private theorem box27773_2_gram20_run0_eq : (box27773_2_gram19_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_2_gram20_run0 := by decide +kernel

private theorem box27773_2_gram20_run : box27773_2_gram19_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_2_gram20_run0 :=
  box27773_2_gram20_run0_eq

private def box27773_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram20_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27773_2_gram20_left : Option (Grid 12) := box27773_2_gram20_leftRows.map Grid.ofRows
private theorem box27773_2_gram20_left_eq : splitChild? row27773Orientation.signs box27773_2_gram20_run0 0 0 1 2 (49202486147500) false = box27773_2_gram20_left := by decide +kernel

private def box27773_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram20_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27773_2_gram20_right : Option (Grid 12) := box27773_2_gram20_rightRows.map Grid.ofRows
private theorem box27773_2_gram20_right_eq : splitChild? row27773Orientation.signs box27773_2_gram20_run0 0 0 1 2 (49202486147500) true = box27773_2_gram20_right := by decide +kernel

private def box27773_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram20_left.bind (run row27773Orientation.signs 6 0xa0217642a281827142516021))).map Grid.toRows)
private def box27773_2_gram21_run0 : Option (Grid 12) := box27773_2_gram21_run0Rows.map Grid.ofRows
private theorem box27773_2_gram21_run0_eq : (box27773_2_gram20_left.bind (run row27773Orientation.signs 6 0xa0217642a281827142516021)) = box27773_2_gram21_run0 := by decide +kernel

private theorem box27773_2_gram21_run : box27773_2_gram20_left.bind (run row27773Orientation.signs 6 0xa0217642a281827142516021) = box27773_2_gram21_run0 :=
  box27773_2_gram21_run0_eq

private def box27773_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram21_run0 0 0 0 5 (135742263295922) false).map Grid.toRows)
private def box27773_2_gram21_left : Option (Grid 12) := box27773_2_gram21_leftRows.map Grid.ofRows
private theorem box27773_2_gram21_left_eq : splitChild? row27773Orientation.signs box27773_2_gram21_run0 0 0 0 5 (135742263295922) false = box27773_2_gram21_left := by decide +kernel

private def box27773_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram21_run0 0 0 0 5 (135742263295922) true).map Grid.toRows)
private def box27773_2_gram21_right : Option (Grid 12) := box27773_2_gram21_rightRows.map Grid.ofRows
private theorem box27773_2_gram21_right_eq : splitChild? row27773Orientation.signs box27773_2_gram21_run0 0 0 0 5 (135742263295922) true = box27773_2_gram21_right := by decide +kernel

private def box27773_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram21_left.bind (run row27773Orientation.signs 15 0xa640a2b6a065a640a065b264a671a4216150421076424251405132505210))).map Grid.toRows)
private def box27773_2_gram22_run0 : Option (Grid 12) := box27773_2_gram22_run0Rows.map Grid.ofRows
private theorem box27773_2_gram22_run0_eq : (box27773_2_gram21_left.bind (run row27773Orientation.signs 15 0xa640a2b6a065a640a065b264a671a4216150421076424251405132505210)) = box27773_2_gram22_run0 := by decide +kernel

private theorem box27773_2_gram22_run : box27773_2_gram21_left.bind (run row27773Orientation.signs 15 0xa640a2b6a065a640a065b264a671a4216150421076424251405132505210) = box27773_2_gram22_run0 :=
  box27773_2_gram22_run0_eq

private def box27773_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram22_run0 0 0 1 2 (32478008035693) false).map Grid.toRows)
private def box27773_2_gram22_left : Option (Grid 12) := box27773_2_gram22_leftRows.map Grid.ofRows
private theorem box27773_2_gram22_left_eq : splitChild? row27773Orientation.signs box27773_2_gram22_run0 0 0 1 2 (32478008035693) false = box27773_2_gram22_left := by decide +kernel

private def box27773_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram22_run0 0 0 1 2 (32478008035693) true).map Grid.toRows)
private def box27773_2_gram22_right : Option (Grid 12) := box27773_2_gram22_rightRows.map Grid.ofRows
private theorem box27773_2_gram22_right_eq : splitChild? row27773Orientation.signs box27773_2_gram22_run0 0 0 1 2 (32478008035693) true = box27773_2_gram22_right := by decide +kernel

private def box27773_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram22_left.bind (run row27773Orientation.signs 13 0xa182a172a7818271a2b6b264813282714251a621612052103210))).map Grid.toRows)
private def box27773_2_gram23_run0 : Option (Grid 12) := box27773_2_gram23_run0Rows.map Grid.ofRows
private theorem box27773_2_gram23_run0_eq : (box27773_2_gram22_left.bind (run row27773Orientation.signs 13 0xa182a172a7818271a2b6b264813282714251a621612052103210)) = box27773_2_gram23_run0 := by decide +kernel

private theorem box27773_2_gram23_run : box27773_2_gram22_left.bind (run row27773Orientation.signs 13 0xa182a172a7818271a2b6b264813282714251a621612052103210) = box27773_2_gram23_run0 :=
  box27773_2_gram23_run0_eq

def box27773_2_gram23 : Tree 12 := .close 13 0xa182a172a7818271a2b6b264813282714251a621612052103210
private theorem box27773_2_gram23_checked : box27773_2_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram23_run (by decide +kernel)

private def box27773_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram22_right.bind (run row27773Orientation.signs 11 0xa182a172813282a1a781a2818271a265813252103210))).map Grid.toRows)
private def box27773_2_gram24_run0 : Option (Grid 12) := box27773_2_gram24_run0Rows.map Grid.ofRows
private theorem box27773_2_gram24_run0_eq : (box27773_2_gram22_right.bind (run row27773Orientation.signs 11 0xa182a172813282a1a781a2818271a265813252103210)) = box27773_2_gram24_run0 := by decide +kernel

private theorem box27773_2_gram24_run : box27773_2_gram22_right.bind (run row27773Orientation.signs 11 0xa182a172813282a1a781a2818271a265813252103210) = box27773_2_gram24_run0 :=
  box27773_2_gram24_run0_eq

def box27773_2_gram24 : Tree 12 := .close 11 0xa182a172813282a1a781a2818271a265813252103210
private theorem box27773_2_gram24_checked : box27773_2_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram24_run (by decide +kernel)

def box27773_2_gram22 : Tree 12 := .split 15 0xa640a2b6a065a640a065b264a671a4216150421076424251405132505210 1 2 (32478008035693) box27773_2_gram23 box27773_2_gram24
private theorem box27773_2_gram22_checked : box27773_2_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram22_run box27773_2_gram22_left_eq box27773_2_gram22_right_eq box27773_2_gram23_checked box27773_2_gram24_checked

private def box27773_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram21_right.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b26490535341403143909540431090535341403143909540431090535043534140314390954090535341439095409043439043104210a67140517621435061505310))).map Grid.toRows)
private def box27773_2_gram25_run0 : Option (Grid 12) := box27773_2_gram25_run0Rows.map Grid.ofRows
private theorem box27773_2_gram25_run0_eq : (box27773_2_gram21_right.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b26490535341403143909540431090535341403143909540431090535043534140314390954090535341439095409043439043104210a67140517621435061505310)) = box27773_2_gram25_run0 := by decide +kernel

private def box27773_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram25_run0.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b264))).map Grid.toRows)
private def box27773_2_gram25_run32 : Option (Grid 12) := box27773_2_gram25_run32Rows.map Grid.ofRows
private theorem box27773_2_gram25_run32_eq : (box27773_2_gram25_run0.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b264)) = box27773_2_gram25_run32 := by decide +kernel

private def box27773_2_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram25_run32.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b6905350435341))).map Grid.toRows)
private def box27773_2_gram25_run64 : Option (Grid 12) := box27773_2_gram25_run64Rows.map Grid.ofRows
private theorem box27773_2_gram25_run64_eq : (box27773_2_gram25_run32.bind (run row27773Orientation.signs 32 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b6905350435341)) = box27773_2_gram25_run64 := by decide +kernel

private def box27773_2_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram25_run64.bind (run row27773Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box27773_2_gram25_run96 : Option (Grid 12) := box27773_2_gram25_run96Rows.map Grid.ofRows
private theorem box27773_2_gram25_run96_eq : (box27773_2_gram25_run64.bind (run row27773Orientation.signs 1 0xa2b6)) = box27773_2_gram25_run96 := by decide +kernel

private theorem box27773_2_gram25_run : box27773_2_gram21_right.bind (run row27773Orientation.signs 97 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b26490535341403143909540431090535341403143909540431090535043534140314390954090535341439095409043439043104210a67140517621435061505310) = box27773_2_gram25_run96 :=
  run_from_eq row27773Orientation.signs 32 65 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b26490535341403143909540431090535341403143909540431090535043534140314390954090535341439095409043439043104210a67140517621435061505310 box27773_2_gram25_run0_eq (run_from_eq row27773Orientation.signs 32 33 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b264 box27773_2_gram25_run32_eq (run_from_eq row27773Orientation.signs 32 1 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b6905350435341 box27773_2_gram25_run64_eq (box27773_2_gram25_run96_eq)))

private def box27773_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram25_run96 0 0 1 2 (32478008035693) false).map Grid.toRows)
private def box27773_2_gram25_left : Option (Grid 12) := box27773_2_gram25_leftRows.map Grid.ofRows
private theorem box27773_2_gram25_left_eq : splitChild? row27773Orientation.signs box27773_2_gram25_run96 0 0 1 2 (32478008035693) false = box27773_2_gram25_left := by decide +kernel

private def box27773_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram25_run96 0 0 1 2 (32478008035693) true).map Grid.toRows)
private def box27773_2_gram25_right : Option (Grid 12) := box27773_2_gram25_rightRows.map Grid.ofRows
private theorem box27773_2_gram25_right_eq : splitChild? row27773Orientation.signs box27773_2_gram25_run96 0 0 1 2 (32478008035693) true = box27773_2_gram25_right := by decide +kernel

private def box27773_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram25_left.bind (run row27773Orientation.signs 32 0x80438472806286a182a1a28182714231a62143906150324043104210a2b6427686a560a5a1655094b264905361a2647260728532813282a170a1a281827153414031a721a6217621a02143909540612053104310521042103210))).map Grid.toRows)
private def box27773_2_gram26_run0 : Option (Grid 12) := box27773_2_gram26_run0Rows.map Grid.ofRows
private theorem box27773_2_gram26_run0_eq : (box27773_2_gram25_left.bind (run row27773Orientation.signs 32 0x80438472806286a182a1a28182714231a62143906150324043104210a2b6427686a560a5a1655094b264905361a2647260728532813282a170a1a281827153414031a721a6217621a02143909540612053104310521042103210)) = box27773_2_gram26_run0 := by decide +kernel

private def box27773_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram26_run0.bind (run row27773Orientation.signs 13 0x80438472806286a182a1a28182714231a6214390615032404310))).map Grid.toRows)
private def box27773_2_gram26_run32 : Option (Grid 12) := box27773_2_gram26_run32Rows.map Grid.ofRows
private theorem box27773_2_gram26_run32_eq : (box27773_2_gram26_run0.bind (run row27773Orientation.signs 13 0x80438472806286a182a1a28182714231a6214390615032404310)) = box27773_2_gram26_run32 := by decide +kernel

private theorem box27773_2_gram26_run : box27773_2_gram25_left.bind (run row27773Orientation.signs 45 0x80438472806286a182a1a28182714231a62143906150324043104210a2b6427686a560a5a1655094b264905361a2647260728532813282a170a1a281827153414031a721a6217621a02143909540612053104310521042103210) = box27773_2_gram26_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0x80438472806286a182a1a28182714231a62143906150324043104210a2b6427686a560a5a1655094b264905361a2647260728532813282a170a1a281827153414031a721a6217621a02143909540612053104310521042103210 box27773_2_gram26_run0_eq (box27773_2_gram26_run32_eq)

def box27773_2_gram26 : Tree 12 := .close 45 0x80438472806286a182a1a28182714231a62143906150324043104210a2b6427686a560a5a1655094b264905361a2647260728532813282a170a1a281827153414031a721a6217621a02143909540612053104310521042103210
private theorem box27773_2_gram26_checked : box27773_2_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram26_run (by decide +kernel)

private def box27773_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram25_right.bind (run row27773Orientation.signs 9 0xa2655243a281827142314390431052103210))).map Grid.toRows)
private def box27773_2_gram27_run0 : Option (Grid 12) := box27773_2_gram27_run0Rows.map Grid.ofRows
private theorem box27773_2_gram27_run0_eq : (box27773_2_gram25_right.bind (run row27773Orientation.signs 9 0xa2655243a281827142314390431052103210)) = box27773_2_gram27_run0 := by decide +kernel

private theorem box27773_2_gram27_run : box27773_2_gram25_right.bind (run row27773Orientation.signs 9 0xa2655243a281827142314390431052103210) = box27773_2_gram27_run0 :=
  box27773_2_gram27_run0_eq

def box27773_2_gram27 : Tree 12 := .close 9 0xa2655243a281827142314390431052103210
private theorem box27773_2_gram27_checked : box27773_2_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram27_run (by decide +kernel)

def box27773_2_gram25 : Tree 12 := .split 97 0xa2b6a0655094b264905382a153414031a621439061509540531043104210a2b65094b264905353414031a6216021439061509540531043104210a2b69053504353414031a62143909540431090535341403160214390615095404310a2b69053504353414031a6216021439095404310a2b69053504353414031439095404310b26490535341403143909540431090535341403143909540431090535043534140314390954090535341439095409043439043104210a67140517621435061505310 1 2 (32478008035693) box27773_2_gram26 box27773_2_gram27
private theorem box27773_2_gram25_checked : box27773_2_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram25_run box27773_2_gram25_left_eq box27773_2_gram25_right_eq box27773_2_gram26_checked box27773_2_gram27_checked

def box27773_2_gram21 : Tree 12 := .split 6 0xa0217642a281827142516021 0 5 (135742263295922) box27773_2_gram22 box27773_2_gram25
private theorem box27773_2_gram21_checked : box27773_2_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram21_run box27773_2_gram21_left_eq box27773_2_gram21_right_eq box27773_2_gram22_checked box27773_2_gram25_checked

private def box27773_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram20_right.bind (run row27773Orientation.signs 7 0x63727642a2714251a32152103210))).map Grid.toRows)
private def box27773_2_gram28_run0 : Option (Grid 12) := box27773_2_gram28_run0Rows.map Grid.ofRows
private theorem box27773_2_gram28_run0_eq : (box27773_2_gram20_right.bind (run row27773Orientation.signs 7 0x63727642a2714251a32152103210)) = box27773_2_gram28_run0 := by decide +kernel

private theorem box27773_2_gram28_run : box27773_2_gram20_right.bind (run row27773Orientation.signs 7 0x63727642a2714251a32152103210) = box27773_2_gram28_run0 :=
  box27773_2_gram28_run0_eq

private def box27773_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram28_run0 0 0 0 5 (135742263295922) false).map Grid.toRows)
private def box27773_2_gram28_left : Option (Grid 12) := box27773_2_gram28_leftRows.map Grid.ofRows
private theorem box27773_2_gram28_left_eq : splitChild? row27773Orientation.signs box27773_2_gram28_run0 0 0 0 5 (135742263295922) false = box27773_2_gram28_left := by decide +kernel

private def box27773_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram28_run0 0 0 0 5 (135742263295922) true).map Grid.toRows)
private def box27773_2_gram28_right : Option (Grid 12) := box27773_2_gram28_rightRows.map Grid.ofRows
private theorem box27773_2_gram28_right_eq : splitChild? row27773Orientation.signs box27773_2_gram28_run0 0 0 0 5 (135742263295922) true = box27773_2_gram28_right := by decide +kernel

private def box27773_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram28_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210))).map Grid.toRows)
private def box27773_2_gram29_run0 : Option (Grid 12) := box27773_2_gram29_run0Rows.map Grid.ofRows
private theorem box27773_2_gram29_run0_eq : (box27773_2_gram28_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210)) = box27773_2_gram29_run0 := by decide +kernel

private theorem box27773_2_gram29_run : box27773_2_gram28_left.bind (run row27773Orientation.signs 7 0xa265a621a265a671615060525210) = box27773_2_gram29_run0 :=
  box27773_2_gram29_run0_eq

private def box27773_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram29_run0 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27773_2_gram29_left : Option (Grid 12) := box27773_2_gram29_leftRows.map Grid.ofRows
private theorem box27773_2_gram29_left_eq : splitChild? row27773Orientation.signs box27773_2_gram29_run0 0 0 1 2 (65926964259307) false = box27773_2_gram29_left := by decide +kernel

private def box27773_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram29_run0 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27773_2_gram29_right : Option (Grid 12) := box27773_2_gram29_rightRows.map Grid.ofRows
private theorem box27773_2_gram29_right_eq : splitChild? row27773Orientation.signs box27773_2_gram29_run0 0 0 1 2 (65926964259307) true = box27773_2_gram29_right := by decide +kernel

private def box27773_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram29_left.bind (run row27773Orientation.signs 8 0x218381a2a162615282a1a28182715210))).map Grid.toRows)
private def box27773_2_gram30_run0 : Option (Grid 12) := box27773_2_gram30_run0Rows.map Grid.ofRows
private theorem box27773_2_gram30_run0_eq : (box27773_2_gram29_left.bind (run row27773Orientation.signs 8 0x218381a2a162615282a1a28182715210)) = box27773_2_gram30_run0 := by decide +kernel

private theorem box27773_2_gram30_run : box27773_2_gram29_left.bind (run row27773Orientation.signs 8 0x218381a2a162615282a1a28182715210) = box27773_2_gram30_run0 :=
  box27773_2_gram30_run0_eq

def box27773_2_gram30 : Tree 12 := .close 8 0x218381a2a162615282a1a28182715210
private theorem box27773_2_gram30_checked : box27773_2_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram30_run (by decide +kernel)

private def box27773_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram29_right.bind (run row27773Orientation.signs 3 0x21a8a2655210))).map Grid.toRows)
private def box27773_2_gram31_run0 : Option (Grid 12) := box27773_2_gram31_run0Rows.map Grid.ofRows
private theorem box27773_2_gram31_run0_eq : (box27773_2_gram29_right.bind (run row27773Orientation.signs 3 0x21a8a2655210)) = box27773_2_gram31_run0 := by decide +kernel

private theorem box27773_2_gram31_run : box27773_2_gram29_right.bind (run row27773Orientation.signs 3 0x21a8a2655210) = box27773_2_gram31_run0 :=
  box27773_2_gram31_run0_eq

def box27773_2_gram31 : Tree 12 := .close 3 0x21a8a2655210
private theorem box27773_2_gram31_checked : box27773_2_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram31_run (by decide +kernel)

def box27773_2_gram29 : Tree 12 := .split 7 0xa265a621a265a671615060525210 1 2 (65926964259307) box27773_2_gram30 box27773_2_gram31
private theorem box27773_2_gram29_checked : box27773_2_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram29_run box27773_2_gram29_left_eq box27773_2_gram29_right_eq box27773_2_gram30_checked box27773_2_gram31_checked

private def box27773_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram28_right.bind (run row27773Orientation.signs 32 0x21a6a176a675719497537543914361a26172762173a876a56175a2657543524371a2738282a1a2714231a7217621a32143906150a26552439043604253414231a621439061504310a265a6539053635260524251605140514350954053105210))).map Grid.toRows)
private def box27773_2_gram32_run0 : Option (Grid 12) := box27773_2_gram32_run0Rows.map Grid.ofRows
private theorem box27773_2_gram32_run0_eq : (box27773_2_gram28_right.bind (run row27773Orientation.signs 32 0x21a6a176a675719497537543914361a26172762173a876a56175a2657543524371a2738282a1a2714231a7217621a32143906150a26552439043604253414231a621439061504310a265a6539053635260524251605140514350954053105210)) = box27773_2_gram32_run0 := by decide +kernel

private def box27773_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram32_run0.bind (run row27773Orientation.signs 16 0x21a6a176a675719497537543914361a26172762173a876a56175a26575435243))).map Grid.toRows)
private def box27773_2_gram32_run32 : Option (Grid 12) := box27773_2_gram32_run32Rows.map Grid.ofRows
private theorem box27773_2_gram32_run32_eq : (box27773_2_gram32_run0.bind (run row27773Orientation.signs 16 0x21a6a176a675719497537543914361a26172762173a876a56175a26575435243)) = box27773_2_gram32_run32 := by decide +kernel

private theorem box27773_2_gram32_run : box27773_2_gram28_right.bind (run row27773Orientation.signs 48 0x21a6a176a675719497537543914361a26172762173a876a56175a2657543524371a2738282a1a2714231a7217621a32143906150a26552439043604253414231a621439061504310a265a6539053635260524251605140514350954053105210) = box27773_2_gram32_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0x21a6a176a675719497537543914361a26172762173a876a56175a2657543524371a2738282a1a2714231a7217621a32143906150a26552439043604253414231a621439061504310a265a6539053635260524251605140514350954053105210 box27773_2_gram32_run0_eq (box27773_2_gram32_run32_eq)

def box27773_2_gram32 : Tree 12 := .close 48 0x21a6a176a675719497537543914361a26172762173a876a56175a2657543524371a2738282a1a2714231a7217621a32143906150a26552439043604253414231a621439061504310a265a6539053635260524251605140514350954053105210
private theorem box27773_2_gram32_checked : box27773_2_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram32_run (by decide +kernel)

def box27773_2_gram28 : Tree 12 := .split 7 0x63727642a2714251a32152103210 0 5 (135742263295922) box27773_2_gram29 box27773_2_gram32
private theorem box27773_2_gram28_checked : box27773_2_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram28_run box27773_2_gram28_left_eq box27773_2_gram28_right_eq box27773_2_gram29_checked box27773_2_gram32_checked

def box27773_2_gram20 : Tree 12 := .split 1 0x4051 1 2 (49202486147500) box27773_2_gram21 box27773_2_gram28
private theorem box27773_2_gram20_checked : box27773_2_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram20_run box27773_2_gram20_left_eq box27773_2_gram20_right_eq box27773_2_gram21_checked box27773_2_gram28_checked

private def box27773_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram19_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_2_gram33_run0 : Option (Grid 12) := box27773_2_gram33_run0Rows.map Grid.ofRows
private theorem box27773_2_gram33_run0_eq : (box27773_2_gram19_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_2_gram33_run0 := by decide +kernel

private theorem box27773_2_gram33_run : box27773_2_gram19_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_2_gram33_run0 :=
  box27773_2_gram33_run0_eq

private def box27773_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram33_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27773_2_gram33_left : Option (Grid 12) := box27773_2_gram33_leftRows.map Grid.ofRows
private theorem box27773_2_gram33_left_eq : splitChild? row27773Orientation.signs box27773_2_gram33_run0 0 0 1 2 (49202486147500) false = box27773_2_gram33_left := by decide +kernel

private def box27773_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram33_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27773_2_gram33_right : Option (Grid 12) := box27773_2_gram33_rightRows.map Grid.ofRows
private theorem box27773_2_gram33_right_eq : splitChild? row27773Orientation.signs box27773_2_gram33_run0 0 0 1 2 (49202486147500) true = box27773_2_gram33_right := by decide +kernel

private theorem box27773_2_gram34_run : box27773_2_gram33_left.bind (run row27773Orientation.signs 0 0x0) = box27773_2_gram33_left :=
  run_from_zero row27773Orientation.signs 0 box27773_2_gram33_left

private def box27773_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram33_left 0 0 0 5 (181844881671515) false).map Grid.toRows)
private def box27773_2_gram34_left : Option (Grid 12) := box27773_2_gram34_leftRows.map Grid.ofRows
private theorem box27773_2_gram34_left_eq : splitChild? row27773Orientation.signs box27773_2_gram33_left 0 0 0 5 (181844881671515) false = box27773_2_gram34_left := by decide +kernel

private def box27773_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_2_gram33_left 0 0 0 5 (181844881671515) true).map Grid.toRows)
private def box27773_2_gram34_right : Option (Grid 12) := box27773_2_gram34_rightRows.map Grid.ofRows
private theorem box27773_2_gram34_right_eq : splitChild? row27773Orientation.signs box27773_2_gram33_left 0 0 0 5 (181844881671515) true = box27773_2_gram34_right := by decide +kernel

private def box27773_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram34_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_2_gram35_run0 : Option (Grid 12) := box27773_2_gram35_run0Rows.map Grid.ofRows
private theorem box27773_2_gram35_run0_eq : (box27773_2_gram34_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_2_gram35_run0 := by decide +kernel

private theorem box27773_2_gram35_run : box27773_2_gram34_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_2_gram35_run0 :=
  box27773_2_gram35_run0_eq

def box27773_2_gram35 : Tree 12 := .close 3 0x304143505310
private theorem box27773_2_gram35_checked : box27773_2_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_2_gram35_run (by decide +kernel)

private def box27773_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram34_right.bind (run row27773Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27773_2_gram36_run0 : Option (Grid 12) := box27773_2_gram36_run0Rows.map Grid.ofRows
private theorem box27773_2_gram36_run0_eq : (box27773_2_gram34_right.bind (run row27773Orientation.signs 3 0x543143505340)) = box27773_2_gram36_run0 := by decide +kernel

private theorem box27773_2_gram36_run : box27773_2_gram34_right.bind (run row27773Orientation.signs 3 0x543143505340) = box27773_2_gram36_run0 :=
  box27773_2_gram36_run0_eq

def box27773_2_gram36 : Tree 12 := .close 3 0x543143505340
private theorem box27773_2_gram36_checked : box27773_2_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram36_run (by decide +kernel)

def box27773_2_gram34 : Tree 12 := .split 0 0x0 0 5 (181844881671515) box27773_2_gram35 box27773_2_gram36
private theorem box27773_2_gram34_checked : box27773_2_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram34_run box27773_2_gram34_left_eq box27773_2_gram34_right_eq box27773_2_gram35_checked box27773_2_gram36_checked

private def box27773_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram33_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_2_gram37_run0 : Option (Grid 12) := box27773_2_gram37_run0Rows.map Grid.ofRows
private theorem box27773_2_gram37_run0_eq : (box27773_2_gram33_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_2_gram37_run0 := by decide +kernel

private theorem box27773_2_gram37_run : box27773_2_gram33_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_2_gram37_run0 :=
  box27773_2_gram37_run0_eq

def box27773_2_gram37 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_2_gram37_checked : box27773_2_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram37_run (by decide +kernel)

def box27773_2_gram33 : Tree 12 := .split 2 0x43904051 1 2 (49202486147500) box27773_2_gram34 box27773_2_gram37
private theorem box27773_2_gram33_checked : box27773_2_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram33_run box27773_2_gram33_left_eq box27773_2_gram33_right_eq box27773_2_gram34_checked box27773_2_gram37_checked

def box27773_2_gram19 : Tree 12 := .split 2 0xa2878271 0 5 (158793572483719) box27773_2_gram20 box27773_2_gram33
private theorem box27773_2_gram19_checked : box27773_2_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27773_2_gram19_run box27773_2_gram19_left_eq box27773_2_gram19_right_eq box27773_2_gram20_checked box27773_2_gram33_checked

private def box27773_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram18_right.bind (run row27773Orientation.signs 32 0xa281a2618231321021a8a175a26561a2a16261427532813282a1a281425152418231a621213052103210a26561528132a281a6715241823176215021213052103210615276428271a25152415021213052103210))).map Grid.toRows)
private def box27773_2_gram38_run0 : Option (Grid 12) := box27773_2_gram38_run0Rows.map Grid.ofRows
private theorem box27773_2_gram38_run0_eq : (box27773_2_gram18_right.bind (run row27773Orientation.signs 32 0xa281a2618231321021a8a175a26561a2a16261427532813282a1a281425152418231a621213052103210a26561528132a281a6715241823176215021213052103210615276428271a25152415021213052103210)) = box27773_2_gram38_run0 := by decide +kernel

private def box27773_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_2_gram38_run0.bind (run row27773Orientation.signs 10 0xa281a2618231321021a8a175a26561a2a1626142))).map Grid.toRows)
private def box27773_2_gram38_run32 : Option (Grid 12) := box27773_2_gram38_run32Rows.map Grid.ofRows
private theorem box27773_2_gram38_run32_eq : (box27773_2_gram38_run0.bind (run row27773Orientation.signs 10 0xa281a2618231321021a8a175a26561a2a1626142)) = box27773_2_gram38_run32 := by decide +kernel

private theorem box27773_2_gram38_run : box27773_2_gram18_right.bind (run row27773Orientation.signs 42 0xa281a2618231321021a8a175a26561a2a16261427532813282a1a281425152418231a621213052103210a26561528132a281a6715241823176215021213052103210615276428271a25152415021213052103210) = box27773_2_gram38_run32 :=
  run_from_eq row27773Orientation.signs 32 10 0xa281a2618231321021a8a175a26561a2a16261427532813282a1a281425152418231a621213052103210a26561528132a281a6715241823176215021213052103210615276428271a25152415021213052103210 box27773_2_gram38_run0_eq (box27773_2_gram38_run32_eq)

def box27773_2_gram38 : Tree 12 := .close 42 0xa281a2618231321021a8a175a26561a2a16261427532813282a1a281425152418231a621213052103210a26561528132a281a6715241823176215021213052103210615276428271a25152415021213052103210
private theorem box27773_2_gram38_checked : box27773_2_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27773_2_gram38_run (by decide +kernel)

def box27773_2_gram18 : Tree 12 := .split 0 0x0 1 2 (82651442371114) box27773_2_gram19 box27773_2_gram38
theorem box27773_2_gram18_checked : box27773_2_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_2_gram18_run box27773_2_gram18_left_eq box27773_2_gram18_right_eq box27773_2_gram19_checked box27773_2_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
