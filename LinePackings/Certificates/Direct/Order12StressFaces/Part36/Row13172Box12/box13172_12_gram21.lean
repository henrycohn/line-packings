module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram20_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_12_gram21_run0 : Option (Grid 12) := box13172_12_gram21_run0Rows.map Grid.ofRows
private theorem box13172_12_gram21_run0_eq : (box13172_12_gram20_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_12_gram21_run0 := by decide +kernel

private theorem box13172_12_gram21_run : box13172_12_gram20_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_12_gram21_run0 :=
  box13172_12_gram21_run0_eq

private def box13172_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram21_run0 0 0 3 10 (-104426725544245) false).map Grid.toRows)
private def box13172_12_gram21_left : Option (Grid 12) := box13172_12_gram21_leftRows.map Grid.ofRows
private theorem box13172_12_gram21_left_eq : splitChild? row13172Orientation.signs box13172_12_gram21_run0 0 0 3 10 (-104426725544245) false = box13172_12_gram21_left := by decide +kernel

private def box13172_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram21_run0 0 0 3 10 (-104426725544245) true).map Grid.toRows)
private def box13172_12_gram21_right : Option (Grid 12) := box13172_12_gram21_rightRows.map Grid.ofRows
private theorem box13172_12_gram21_right_eq : splitChild? row13172Orientation.signs box13172_12_gram21_run0 0 0 3 10 (-104426725544245) true = box13172_12_gram21_right := by decide +kernel

private def box13172_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram21_left.bind (run row13172Orientation.signs 21 0xb3a853a7a574a8b35483a87384738730b3a853a7a5745483a87384737043407187307043b3a770a3a073))).map Grid.toRows)
private def box13172_12_gram22_run0 : Option (Grid 12) := box13172_12_gram22_run0Rows.map Grid.ofRows
private theorem box13172_12_gram22_run0_eq : (box13172_12_gram21_left.bind (run row13172Orientation.signs 21 0xb3a853a7a574a8b35483a87384738730b3a853a7a5745483a87384737043407187307043b3a770a3a073)) = box13172_12_gram22_run0 := by decide +kernel

private theorem box13172_12_gram22_run : box13172_12_gram21_left.bind (run row13172Orientation.signs 21 0xb3a853a7a574a8b35483a87384738730b3a853a7a5745483a87384737043407187307043b3a770a3a073) = box13172_12_gram22_run0 :=
  box13172_12_gram22_run0_eq

private def box13172_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram22_run0 0 0 3 4 (47362272768777) false).map Grid.toRows)
private def box13172_12_gram22_left : Option (Grid 12) := box13172_12_gram22_leftRows.map Grid.ofRows
private theorem box13172_12_gram22_left_eq : splitChild? row13172Orientation.signs box13172_12_gram22_run0 0 0 3 4 (47362272768777) false = box13172_12_gram22_left := by decide +kernel

private def box13172_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram22_run0 0 0 3 4 (47362272768777) true).map Grid.toRows)
private def box13172_12_gram22_right : Option (Grid 12) := box13172_12_gram22_rightRows.map Grid.ofRows
private theorem box13172_12_gram22_right_eq : splitChild? row13172Orientation.signs box13172_12_gram22_run0 0 0 3 4 (47362272768777) true = box13172_12_gram22_right := by decide +kernel

private def box13172_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram22_left.bind (run row13172Orientation.signs 5 0x43baa3b8b3a8a3b4b3a4))).map Grid.toRows)
private def box13172_12_gram23_run0 : Option (Grid 12) := box13172_12_gram23_run0Rows.map Grid.ofRows
private theorem box13172_12_gram23_run0_eq : (box13172_12_gram22_left.bind (run row13172Orientation.signs 5 0x43baa3b8b3a8a3b4b3a4)) = box13172_12_gram23_run0 := by decide +kernel

private theorem box13172_12_gram23_run : box13172_12_gram22_left.bind (run row13172Orientation.signs 5 0x43baa3b8b3a8a3b4b3a4) = box13172_12_gram23_run0 :=
  box13172_12_gram23_run0_eq

def box13172_12_gram23 : Tree 12 := .close 5 0x43baa3b8b3a8a3b4b3a4
private theorem box13172_12_gram23_checked : box13172_12_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram23_run (by decide +kernel)

private def box13172_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram22_right.bind (run row13172Orientation.signs 32 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b384b354b393b8b3a853a842b5b3a4a57453745483a873875353a8b3a7b2969286a57453748254b7835483a8738473875342703270b38553745483847370434031))).map Grid.toRows)
private def box13172_12_gram24_run0 : Option (Grid 12) := box13172_12_gram24_run0Rows.map Grid.ofRows
private theorem box13172_12_gram24_run0_eq : (box13172_12_gram22_right.bind (run row13172Orientation.signs 32 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b384b354b393b8b3a853a842b5b3a4a57453745483a873875353a8b3a7b2969286a57453748254b7835483a8738473875342703270b38553745483847370434031)) = box13172_12_gram24_run0 := by decide +kernel

private def box13172_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram24_run0.bind (run row13172Orientation.signs 32 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b3))).map Grid.toRows)
private def box13172_12_gram24_run32 : Option (Grid 12) := box13172_12_gram24_run32Rows.map Grid.ofRows
private theorem box13172_12_gram24_run32_eq : (box13172_12_gram24_run0.bind (run row13172Orientation.signs 32 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b3)) = box13172_12_gram24_run32 := by decide +kernel

private def box13172_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram24_run32.bind (run row13172Orientation.signs 25 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473))).map Grid.toRows)
private def box13172_12_gram24_run64 : Option (Grid 12) := box13172_12_gram24_run64Rows.map Grid.ofRows
private theorem box13172_12_gram24_run64_eq : (box13172_12_gram24_run32.bind (run row13172Orientation.signs 25 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473)) = box13172_12_gram24_run64 := by decide +kernel

private theorem box13172_12_gram24_run : box13172_12_gram22_right.bind (run row13172Orientation.signs 89 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b384b354b393b8b3a853a842b5b3a4a57453745483a873875353a8b3a7b2969286a57453748254b7835483a8738473875342703270b38553745483847370434031) = box13172_12_gram24_run64 :=
  run_from_eq row13172Orientation.signs 32 57 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b384b354b393b8b3a853a842b5b3a4a57453745483a873875353a8b3a7b2969286a57453748254b7835483a8738473875342703270b38553745483847370434031 box13172_12_gram24_run0_eq (run_from_eq row13172Orientation.signs 32 25 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b3 box13172_12_gram24_run32_eq (box13172_12_gram24_run64_eq))

def box13172_12_gram24 : Tree 12 := .close 89 0x8275829482545483847384534253924372434270324074ba54ba53a853a772b542b5b7a5a5b4b7a49384b25454a374838473a85384534253a5437043324074ba54ba53a853a7b29642b5b7a5a5b454a3b943a54353a8b296a5b493845374a5b354b38453b9439243324053a893845374a5b384b354b393b8b3a853a842b5b3a4a57453745483a873875353a8b3a7b2969286a57453748254b7835483a8738473875342703270b38553745483847370434031
private theorem box13172_12_gram24_checked : box13172_12_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram24_run (by decide +kernel)

def box13172_12_gram22 : Tree 12 := .split 21 0xb3a853a7a574a8b35483a87384738730b3a853a7a5745483a87384737043407187307043b3a770a3a073 3 4 (47362272768777) box13172_12_gram23 box13172_12_gram24
private theorem box13172_12_gram22_checked : box13172_12_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram22_run box13172_12_gram22_left_eq box13172_12_gram22_right_eq box13172_12_gram23_checked box13172_12_gram24_checked

private def box13172_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram21_right.bind (run row13172Orientation.signs 1 0x70a3))).map Grid.toRows)
private def box13172_12_gram25_run0 : Option (Grid 12) := box13172_12_gram25_run0Rows.map Grid.ofRows
private theorem box13172_12_gram25_run0_eq : (box13172_12_gram21_right.bind (run row13172Orientation.signs 1 0x70a3)) = box13172_12_gram25_run0 := by decide +kernel

private theorem box13172_12_gram25_run : box13172_12_gram21_right.bind (run row13172Orientation.signs 1 0x70a3) = box13172_12_gram25_run0 :=
  box13172_12_gram25_run0_eq

private def box13172_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram25_run0 0 0 3 4 (47362272768777) false).map Grid.toRows)
private def box13172_12_gram25_left : Option (Grid 12) := box13172_12_gram25_leftRows.map Grid.ofRows
private theorem box13172_12_gram25_left_eq : splitChild? row13172Orientation.signs box13172_12_gram25_run0 0 0 3 4 (47362272768777) false = box13172_12_gram25_left := by decide +kernel

private def box13172_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram25_run0 0 0 3 4 (47362272768777) true).map Grid.toRows)
private def box13172_12_gram25_right : Option (Grid 12) := box13172_12_gram25_rightRows.map Grid.ofRows
private theorem box13172_12_gram25_right_eq : splitChild? row13172Orientation.signs box13172_12_gram25_run0 0 0 3 4 (47362272768777) true = box13172_12_gram25_right := by decide +kernel

private def box13172_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram25_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031))).map Grid.toRows)
private def box13172_12_gram26_run0 : Option (Grid 12) := box13172_12_gram26_run0Rows.map Grid.ofRows
private theorem box13172_12_gram26_run0_eq : (box13172_12_gram25_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031)) = box13172_12_gram26_run0 := by decide +kernel

private theorem box13172_12_gram26_run : box13172_12_gram25_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031) = box13172_12_gram26_run0 :=
  box13172_12_gram26_run0_eq

def box13172_12_gram26 : Tree 12 := .close 6 0xa043a0714071a07370434031
private theorem box13172_12_gram26_checked : box13172_12_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram26_run (by decide +kernel)

private def box13172_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram25_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031))).map Grid.toRows)
private def box13172_12_gram27_run0 : Option (Grid 12) := box13172_12_gram27_run0Rows.map Grid.ofRows
private theorem box13172_12_gram27_run0_eq : (box13172_12_gram25_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031)) = box13172_12_gram27_run0 := by decide +kernel

private theorem box13172_12_gram27_run : box13172_12_gram25_right.bind (run row13172Orientation.signs 6 0x30a1a031a0737043a0414031) = box13172_12_gram27_run0 :=
  box13172_12_gram27_run0_eq

def box13172_12_gram27 : Tree 12 := .close 6 0x30a1a031a0737043a0414031
private theorem box13172_12_gram27_checked : box13172_12_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram27_run (by decide +kernel)

def box13172_12_gram25 : Tree 12 := .split 1 0x70a3 3 4 (47362272768777) box13172_12_gram26 box13172_12_gram27
private theorem box13172_12_gram25_checked : box13172_12_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram25_run box13172_12_gram25_left_eq box13172_12_gram25_right_eq box13172_12_gram26_checked box13172_12_gram27_checked

def box13172_12_gram21 : Tree 12 := .split 1 0x4031 3 10 (-104426725544245) box13172_12_gram22 box13172_12_gram25
theorem box13172_12_gram21_checked : box13172_12_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram21_run box13172_12_gram21_left_eq box13172_12_gram21_right_eq box13172_12_gram22_checked box13172_12_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
