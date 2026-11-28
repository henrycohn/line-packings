module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

/-! # Gram checks for row 22839 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351))).map Grid.toRows)
private def box22839_11_gram2_run0 : Option (Grid 12) := box22839_11_gram2_run0Rows.map Grid.ofRows
private theorem box22839_11_gram2_run0_eq : (box22839_11_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351)) = box22839_11_gram2_run0 := by decide +kernel

private theorem box22839_11_gram2_run : box22839_11_gram1_left.bind (run row22839Orientation.signs 3 0xa287a7434351) = box22839_11_gram2_run0 :=
  box22839_11_gram2_run0_eq

private def box22839_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram2_run0 0 0 0 5 (171973061526451) false).map Grid.toRows)
private def box22839_11_gram2_left : Option (Grid 12) := box22839_11_gram2_leftRows.map Grid.ofRows
private theorem box22839_11_gram2_left_eq : splitChild? row22839Orientation.signs box22839_11_gram2_run0 0 0 0 5 (171973061526451) false = box22839_11_gram2_left := by decide +kernel

private def box22839_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram2_run0 0 0 0 5 (171973061526451) true).map Grid.toRows)
private def box22839_11_gram2_right : Option (Grid 12) := box22839_11_gram2_rightRows.map Grid.ofRows
private theorem box22839_11_gram2_right_eq : splitChild? row22839Orientation.signs box22839_11_gram2_run0 0 0 0 5 (171973061526451) true = box22839_11_gram2_right := by decide +kernel

private def box22839_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram2_left.bind (run row22839Orientation.signs 8 0x60546490546064504065605240516540))).map Grid.toRows)
private def box22839_11_gram3_run0 : Option (Grid 12) := box22839_11_gram3_run0Rows.map Grid.ofRows
private theorem box22839_11_gram3_run0_eq : (box22839_11_gram2_left.bind (run row22839Orientation.signs 8 0x60546490546064504065605240516540)) = box22839_11_gram3_run0 := by decide +kernel

private theorem box22839_11_gram3_run : box22839_11_gram2_left.bind (run row22839Orientation.signs 8 0x60546490546064504065605240516540) = box22839_11_gram3_run0 :=
  box22839_11_gram3_run0_eq

def box22839_11_gram3 : Tree 12 := .close 8 0x60546490546064504065605240516540
private theorem box22839_11_gram3_checked : box22839_11_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram3_run (by decide +kernel)

private def box22839_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram2_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_11_gram4_run0 : Option (Grid 12) := box22839_11_gram4_run0Rows.map Grid.ofRows
private theorem box22839_11_gram4_run0_eq : (box22839_11_gram2_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_11_gram4_run0 := by decide +kernel

private theorem box22839_11_gram4_run : box22839_11_gram2_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_11_gram4_run0 :=
  box22839_11_gram4_run0_eq

private def box22839_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram4_run0 0 0 4 5 (51178638128036) false).map Grid.toRows)
private def box22839_11_gram4_left : Option (Grid 12) := box22839_11_gram4_leftRows.map Grid.ofRows
private theorem box22839_11_gram4_left_eq : splitChild? row22839Orientation.signs box22839_11_gram4_run0 0 0 4 5 (51178638128036) false = box22839_11_gram4_left := by decide +kernel

private def box22839_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram4_run0 0 0 4 5 (51178638128036) true).map Grid.toRows)
private def box22839_11_gram4_right : Option (Grid 12) := box22839_11_gram4_rightRows.map Grid.ofRows
private theorem box22839_11_gram4_right_eq : splitChild? row22839Orientation.signs box22839_11_gram4_run0 0 0 4 5 (51178638128036) true = box22839_11_gram4_right := by decide +kernel

private def box22839_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_11_gram5_run0 : Option (Grid 12) := box22839_11_gram5_run0Rows.map Grid.ofRows
private theorem box22839_11_gram5_run0_eq : (box22839_11_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_11_gram5_run0 := by decide +kernel

private theorem box22839_11_gram5_run : box22839_11_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_11_gram5_run0 :=
  box22839_11_gram5_run0_eq

def box22839_11_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_11_gram5_checked : box22839_11_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram5_run (by decide +kernel)

private def box22839_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram4_right.bind (run row22839Orientation.signs 14 0xa341a154403164904375a57475324031437573547532321073542153))).map Grid.toRows)
private def box22839_11_gram6_run0 : Option (Grid 12) := box22839_11_gram6_run0Rows.map Grid.ofRows
private theorem box22839_11_gram6_run0_eq : (box22839_11_gram4_right.bind (run row22839Orientation.signs 14 0xa341a154403164904375a57475324031437573547532321073542153)) = box22839_11_gram6_run0 := by decide +kernel

private theorem box22839_11_gram6_run : box22839_11_gram4_right.bind (run row22839Orientation.signs 14 0xa341a154403164904375a57475324031437573547532321073542153) = box22839_11_gram6_run0 :=
  box22839_11_gram6_run0_eq

private def box22839_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram6_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
private def box22839_11_gram6_left : Option (Grid 12) := box22839_11_gram6_leftRows.map Grid.ofRows
private theorem box22839_11_gram6_left_eq : splitChild? row22839Orientation.signs box22839_11_gram6_run0 0 0 0 5 (190097087774079) false = box22839_11_gram6_left := by decide +kernel

private def box22839_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram6_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
private def box22839_11_gram6_right : Option (Grid 12) := box22839_11_gram6_rightRows.map Grid.ofRows
private theorem box22839_11_gram6_right_eq : splitChild? row22839Orientation.signs box22839_11_gram6_run0 0 0 0 5 (190097087774079) true = box22839_11_gram6_right := by decide +kernel

private def box22839_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram6_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5b465a5747532a54164906540321054bab465a5747354a193914343a260527532a541a34142314031649065402130321043757354a193a273a743914360527532735143513250215065405310))).map Grid.toRows)
private def box22839_11_gram7_run0 : Option (Grid 12) := box22839_11_gram7_run0Rows.map Grid.ofRows
private theorem box22839_11_gram7_run0_eq : (box22839_11_gram6_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5b465a5747532a54164906540321054bab465a5747354a193914343a260527532a541a34142314031649065402130321043757354a193a273a743914360527532735143513250215065405310)) = box22839_11_gram7_run0 := by decide +kernel

private def box22839_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram7_run0.bind (run row22839Orientation.signs 8 0xa4b5b4a5b465a5747532a54164906540))).map Grid.toRows)
private def box22839_11_gram7_run32 : Option (Grid 12) := box22839_11_gram7_run32Rows.map Grid.ofRows
private theorem box22839_11_gram7_run32_eq : (box22839_11_gram7_run0.bind (run row22839Orientation.signs 8 0xa4b5b4a5b465a5747532a54164906540)) = box22839_11_gram7_run32 := by decide +kernel

private theorem box22839_11_gram7_run : box22839_11_gram6_left.bind (run row22839Orientation.signs 40 0xa4b5b4a5b465a5747532a54164906540321054bab465a5747354a193914343a260527532a541a34142314031649065402130321043757354a193a273a743914360527532735143513250215065405310) = box22839_11_gram7_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0xa4b5b4a5b465a5747532a54164906540321054bab465a5747354a193914343a260527532a541a34142314031649065402130321043757354a193a273a743914360527532735143513250215065405310 box22839_11_gram7_run0_eq (box22839_11_gram7_run32_eq)

def box22839_11_gram7 : Tree 12 := .close 40 0xa4b5b4a5b465a5747532a54164906540321054bab465a5747354a193914343a260527532a541a34142314031649065402130321043757354a193a273a743914360527532735143513250215065405310
private theorem box22839_11_gram7_checked : box22839_11_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram7_run (by decide +kernel)

private def box22839_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram6_right.bind (run row22839Orientation.signs 32 0x4031649043a2605265403210a574a154a2732153a24343a260527532a34142314031649065403210a5747354a154a24343a2a2732153a24343a26052753265403210a5747354a2732153a2437532423140313210215360524351215065405310))).map Grid.toRows)
private def box22839_11_gram8_run0 : Option (Grid 12) := box22839_11_gram8_run0Rows.map Grid.ofRows
private theorem box22839_11_gram8_run0_eq : (box22839_11_gram6_right.bind (run row22839Orientation.signs 32 0x4031649043a2605265403210a574a154a2732153a24343a260527532a34142314031649065403210a5747354a154a24343a2a2732153a24343a26052753265403210a5747354a2732153a2437532423140313210215360524351215065405310)) = box22839_11_gram8_run0 := by decide +kernel

private def box22839_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram8_run0.bind (run row22839Orientation.signs 16 0x4031649043a2605265403210a574a154a2732153a24343a260527532a3414231))).map Grid.toRows)
private def box22839_11_gram8_run32 : Option (Grid 12) := box22839_11_gram8_run32Rows.map Grid.ofRows
private theorem box22839_11_gram8_run32_eq : (box22839_11_gram8_run0.bind (run row22839Orientation.signs 16 0x4031649043a2605265403210a574a154a2732153a24343a260527532a3414231)) = box22839_11_gram8_run32 := by decide +kernel

private theorem box22839_11_gram8_run : box22839_11_gram6_right.bind (run row22839Orientation.signs 48 0x4031649043a2605265403210a574a154a2732153a24343a260527532a34142314031649065403210a5747354a154a24343a2a2732153a24343a26052753265403210a5747354a2732153a2437532423140313210215360524351215065405310) = box22839_11_gram8_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x4031649043a2605265403210a574a154a2732153a24343a260527532a34142314031649065403210a5747354a154a24343a2a2732153a24343a26052753265403210a5747354a2732153a2437532423140313210215360524351215065405310 box22839_11_gram8_run0_eq (box22839_11_gram8_run32_eq)

private def box22839_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram8_run32 0 0 4 5 (61955912730673) false).map Grid.toRows)
private def box22839_11_gram8_left : Option (Grid 12) := box22839_11_gram8_leftRows.map Grid.ofRows
private theorem box22839_11_gram8_left_eq : splitChild? row22839Orientation.signs box22839_11_gram8_run32 0 0 4 5 (61955912730673) false = box22839_11_gram8_left := by decide +kernel

private def box22839_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram8_run32 0 0 4 5 (61955912730673) true).map Grid.toRows)
private def box22839_11_gram8_right : Option (Grid 12) := box22839_11_gram8_rightRows.map Grid.ofRows
private theorem box22839_11_gram8_right_eq : splitChild? row22839Orientation.signs box22839_11_gram8_run32 0 0 4 5 (61955912730673) true = box22839_11_gram8_right := by decide +kernel

private def box22839_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram8_left.bind (run row22839Orientation.signs 7 0x64b5b4a5a574a541a19391434351))).map Grid.toRows)
private def box22839_11_gram9_run0 : Option (Grid 12) := box22839_11_gram9_run0Rows.map Grid.ofRows
private theorem box22839_11_gram9_run0_eq : (box22839_11_gram8_left.bind (run row22839Orientation.signs 7 0x64b5b4a5a574a541a19391434351)) = box22839_11_gram9_run0 := by decide +kernel

private theorem box22839_11_gram9_run : box22839_11_gram8_left.bind (run row22839Orientation.signs 7 0x64b5b4a5a574a541a19391434351) = box22839_11_gram9_run0 :=
  box22839_11_gram9_run0_eq

def box22839_11_gram9 : Tree 12 := .close 7 0x64b5b4a5a574a541a19391434351
private theorem box22839_11_gram9_checked : box22839_11_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram9_run (by decide +kernel)

private def box22839_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram8_right.bind (run row22839Orientation.signs 30 0xa4b5b4a5b465a57475326490654065baa5b6a6b5a574735460527532a54140316490a64065407354a054a1939143a043605243514051a34164906540))).map Grid.toRows)
private def box22839_11_gram10_run0 : Option (Grid 12) := box22839_11_gram10_run0Rows.map Grid.ofRows
private theorem box22839_11_gram10_run0_eq : (box22839_11_gram8_right.bind (run row22839Orientation.signs 30 0xa4b5b4a5b465a57475326490654065baa5b6a6b5a574735460527532a54140316490a64065407354a054a1939143a043605243514051a34164906540)) = box22839_11_gram10_run0 := by decide +kernel

private theorem box22839_11_gram10_run : box22839_11_gram8_right.bind (run row22839Orientation.signs 30 0xa4b5b4a5b465a57475326490654065baa5b6a6b5a574735460527532a54140316490a64065407354a054a1939143a043605243514051a34164906540) = box22839_11_gram10_run0 :=
  box22839_11_gram10_run0_eq

def box22839_11_gram10 : Tree 12 := .close 30 0xa4b5b4a5b465a57475326490654065baa5b6a6b5a574735460527532a54140316490a64065407354a054a1939143a043605243514051a34164906540
private theorem box22839_11_gram10_checked : box22839_11_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram10_run (by decide +kernel)

def box22839_11_gram8 : Tree 12 := .split 48 0x4031649043a2605265403210a574a154a2732153a24343a260527532a34142314031649065403210a5747354a154a24343a2a2732153a24343a26052753265403210a5747354a2732153a2437532423140313210215360524351215065405310 4 5 (61955912730673) box22839_11_gram9 box22839_11_gram10
private theorem box22839_11_gram8_checked : box22839_11_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram8_run box22839_11_gram8_left_eq box22839_11_gram8_right_eq box22839_11_gram9_checked box22839_11_gram10_checked

def box22839_11_gram6 : Tree 12 := .split 14 0xa341a154403164904375a57475324031437573547532321073542153 0 5 (190097087774079) box22839_11_gram7 box22839_11_gram8
private theorem box22839_11_gram6_checked : box22839_11_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram6_run box22839_11_gram6_left_eq box22839_11_gram6_right_eq box22839_11_gram7_checked box22839_11_gram8_checked

def box22839_11_gram4 : Tree 12 := .split 1 0x5310 4 5 (51178638128036) box22839_11_gram5 box22839_11_gram6
private theorem box22839_11_gram4_checked : box22839_11_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram4_run box22839_11_gram4_left_eq box22839_11_gram4_right_eq box22839_11_gram5_checked box22839_11_gram6_checked

def box22839_11_gram2 : Tree 12 := .split 3 0xa287a7434351 0 5 (171973061526451) box22839_11_gram3 box22839_11_gram4
theorem box22839_11_gram2_checked : box22839_11_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram2_run box22839_11_gram2_left_eq box22839_11_gram2_right_eq box22839_11_gram3_checked box22839_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
