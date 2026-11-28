module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11987_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11987_2_start : Option (Grid 12) := box11987_2_startRows.map Grid.ofRows
private theorem box11987_2_start_eq : (some (angleStart row11987Pattern row11987Cuts (204526754952379, 204896190859312))) = box11987_2_start := by decide +kernel

private def box11987_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031))).map Grid.toRows)
private def box11987_2_gram0_run0 : Option (Grid 12) := box11987_2_gram0_run0Rows.map Grid.ofRows
private theorem box11987_2_gram0_run0_eq : (box11987_2_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031)) = box11987_2_gram0_run0 := by decide +kernel

private theorem box11987_2_gram0_run : box11987_2_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031) = box11987_2_gram0_run0 :=
  box11987_2_gram0_run0_eq

private def box11987_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
private def box11987_2_gram0_left : Option (Grid 12) := box11987_2_gram0_leftRows.map Grid.ofRows
private theorem box11987_2_gram0_left_eq : splitChild? row11987Orientation.signs box11987_2_gram0_run0 0 0 0 5 (110324860391599) false = box11987_2_gram0_left := by decide +kernel

private def box11987_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
private def box11987_2_gram0_right : Option (Grid 12) := box11987_2_gram0_rightRows.map Grid.ofRows
private theorem box11987_2_gram0_right_eq : splitChild? row11987Orientation.signs box11987_2_gram0_run0 0 0 0 5 (110324860391599) true = box11987_2_gram0_right := by decide +kernel

private theorem box11987_2_gram1_run : box11987_2_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_2_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_2_gram0_left

private def box11987_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram0_left 0 0 0 7 (112690954108126) false).map Grid.toRows)
private def box11987_2_gram1_left : Option (Grid 12) := box11987_2_gram1_leftRows.map Grid.ofRows
private theorem box11987_2_gram1_left_eq : splitChild? row11987Orientation.signs box11987_2_gram0_left 0 0 0 7 (112690954108126) false = box11987_2_gram1_left := by decide +kernel

private def box11987_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram0_left 0 0 0 7 (112690954108126) true).map Grid.toRows)
private def box11987_2_gram1_right : Option (Grid 12) := box11987_2_gram1_rightRows.map Grid.ofRows
private theorem box11987_2_gram1_right_eq : splitChild? row11987Orientation.signs box11987_2_gram0_left 0 0 0 7 (112690954108126) true = box11987_2_gram1_right := by decide +kernel

private def box11987_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_2_gram2_run0 : Option (Grid 12) := box11987_2_gram2_run0Rows.map Grid.ofRows
private theorem box11987_2_gram2_run0_eq : (box11987_2_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_2_gram2_run0 := by decide +kernel

private theorem box11987_2_gram2_run : box11987_2_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_2_gram2_run0 :=
  box11987_2_gram2_run0_eq

private def box11987_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram2_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11987_2_gram2_left : Option (Grid 12) := box11987_2_gram2_leftRows.map Grid.ofRows
private theorem box11987_2_gram2_left_eq : splitChild? row11987Orientation.signs box11987_2_gram2_run0 0 0 0 5 (63039195157742) false = box11987_2_gram2_left := by decide +kernel

private def box11987_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram2_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11987_2_gram2_right : Option (Grid 12) := box11987_2_gram2_rightRows.map Grid.ofRows
private theorem box11987_2_gram2_right_eq : splitChild? row11987Orientation.signs box11987_2_gram2_run0 0 0 0 5 (63039195157742) true = box11987_2_gram2_right := by decide +kernel

private def box11987_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750))).map Grid.toRows)
private def box11987_2_gram3_run0 : Option (Grid 12) := box11987_2_gram3_run0Rows.map Grid.ofRows
private theorem box11987_2_gram3_run0_eq : (box11987_2_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750)) = box11987_2_gram3_run0 := by decide +kernel

private theorem box11987_2_gram3_run : box11987_2_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750) = box11987_2_gram3_run0 :=
  box11987_2_gram3_run0_eq

def box11987_2_gram3 : Tree 12 := .close 4 0x8054847054708750
private theorem box11987_2_gram3_checked : box11987_2_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram3_run (by decide +kernel)

private def box11987_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram2_right.bind (run row11987Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11987_2_gram4_run0 : Option (Grid 12) := box11987_2_gram4_run0Rows.map Grid.ofRows
private theorem box11987_2_gram4_run0_eq : (box11987_2_gram2_right.bind (run row11987Orientation.signs 1 0x4250)) = box11987_2_gram4_run0 := by decide +kernel

private theorem box11987_2_gram4_run : box11987_2_gram2_right.bind (run row11987Orientation.signs 1 0x4250) = box11987_2_gram4_run0 :=
  box11987_2_gram4_run0_eq

private def box11987_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram4_run0 0 0 0 7 (66588335732533) false).map Grid.toRows)
private def box11987_2_gram4_left : Option (Grid 12) := box11987_2_gram4_leftRows.map Grid.ofRows
private theorem box11987_2_gram4_left_eq : splitChild? row11987Orientation.signs box11987_2_gram4_run0 0 0 0 7 (66588335732533) false = box11987_2_gram4_left := by decide +kernel

private def box11987_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram4_run0 0 0 0 7 (66588335732533) true).map Grid.toRows)
private def box11987_2_gram4_right : Option (Grid 12) := box11987_2_gram4_rightRows.map Grid.ofRows
private theorem box11987_2_gram4_right_eq : splitChild? row11987Orientation.signs box11987_2_gram4_run0 0 0 0 7 (66588335732533) true = box11987_2_gram4_right := by decide +kernel

private def box11987_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram4_left.bind (run row11987Orientation.signs 8 0x54a34352534242715480847054702170))).map Grid.toRows)
private def box11987_2_gram5_run0 : Option (Grid 12) := box11987_2_gram5_run0Rows.map Grid.ofRows
private theorem box11987_2_gram5_run0_eq : (box11987_2_gram4_left.bind (run row11987Orientation.signs 8 0x54a34352534242715480847054702170)) = box11987_2_gram5_run0 := by decide +kernel

private theorem box11987_2_gram5_run : box11987_2_gram4_left.bind (run row11987Orientation.signs 8 0x54a34352534242715480847054702170) = box11987_2_gram5_run0 :=
  box11987_2_gram5_run0_eq

def box11987_2_gram5 : Tree 12 := .close 8 0x54a34352534242715480847054702170
private theorem box11987_2_gram5_checked : box11987_2_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram5_run (by decide +kernel)

private def box11987_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram4_right.bind (run row11987Orientation.signs 5 0x5480b072407184707130))).map Grid.toRows)
private def box11987_2_gram6_run0 : Option (Grid 12) := box11987_2_gram6_run0Rows.map Grid.ofRows
private theorem box11987_2_gram6_run0_eq : (box11987_2_gram4_right.bind (run row11987Orientation.signs 5 0x5480b072407184707130)) = box11987_2_gram6_run0 := by decide +kernel

private theorem box11987_2_gram6_run : box11987_2_gram4_right.bind (run row11987Orientation.signs 5 0x5480b072407184707130) = box11987_2_gram6_run0 :=
  box11987_2_gram6_run0_eq

private def box11987_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram6_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11987_2_gram6_left : Option (Grid 12) := box11987_2_gram6_leftRows.map Grid.ofRows
private theorem box11987_2_gram6_left_eq : splitChild? row11987Orientation.signs box11987_2_gram6_run0 0 0 0 5 (86682027774670) false = box11987_2_gram6_left := by decide +kernel

private def box11987_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram6_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11987_2_gram6_right : Option (Grid 12) := box11987_2_gram6_rightRows.map Grid.ofRows
private theorem box11987_2_gram6_right_eq : splitChild? row11987Orientation.signs box11987_2_gram6_run0 0 0 0 5 (86682027774670) true = box11987_2_gram6_right := by decide +kernel

private def box11987_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram6_left.bind (run row11987Orientation.signs 32 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450713054bab05470544071b450713054ba70544071b45054bab05470544071b450713070544071713054ba7054b45054bab054b45054bab054b45054bab054b450))).map Grid.toRows)
private def box11987_2_gram7_run0 : Option (Grid 12) := box11987_2_gram7_run0Rows.map Grid.ofRows
private theorem box11987_2_gram7_run0_eq : (box11987_2_gram6_left.bind (run row11987Orientation.signs 32 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450713054bab05470544071b450713054ba70544071b45054bab05470544071b450713070544071713054ba7054b45054bab054b45054bab054b45054bab054b450)) = box11987_2_gram7_run0 := by decide +kernel

private def box11987_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram7_run0.bind (run row11987Orientation.signs 14 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450))).map Grid.toRows)
private def box11987_2_gram7_run32 : Option (Grid 12) := box11987_2_gram7_run32Rows.map Grid.ofRows
private theorem box11987_2_gram7_run32_eq : (box11987_2_gram7_run0.bind (run row11987Orientation.signs 14 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450)) = box11987_2_gram7_run32 := by decide +kernel

private theorem box11987_2_gram7_run : box11987_2_gram6_left.bind (run row11987Orientation.signs 46 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450713054bab05470544071b450713054ba70544071b45054bab05470544071b450713070544071713054ba7054b45054bab054b45054bab054b45054bab054b450) = box11987_2_gram7_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450713054bab05470544071b450713054ba70544071b45054bab05470544071b450713070544071713054ba7054b45054bab054b45054bab054b45054bab054b450 box11987_2_gram7_run0_eq (box11987_2_gram7_run32_eq)

private def box11987_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram7_run32 0 0 0 7 (91558106756225) false).map Grid.toRows)
private def box11987_2_gram7_left : Option (Grid 12) := box11987_2_gram7_leftRows.map Grid.ofRows
private theorem box11987_2_gram7_left_eq : splitChild? row11987Orientation.signs box11987_2_gram7_run32 0 0 0 7 (91558106756225) false = box11987_2_gram7_left := by decide +kernel

private def box11987_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram7_run32 0 0 0 7 (91558106756225) true).map Grid.toRows)
private def box11987_2_gram7_right : Option (Grid 12) := box11987_2_gram7_rightRows.map Grid.ofRows
private theorem box11987_2_gram7_right_eq : splitChild? row11987Orientation.signs box11987_2_gram7_run32 0 0 0 7 (91558106756225) true = box11987_2_gram7_right := by decide +kernel

private def box11987_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_2_gram8_run0 : Option (Grid 12) := box11987_2_gram8_run0Rows.map Grid.ofRows
private theorem box11987_2_gram8_run0_eq : (box11987_2_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_2_gram8_run0 := by decide +kernel

private theorem box11987_2_gram8_run : box11987_2_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_2_gram8_run0 :=
  box11987_2_gram8_run0_eq

def box11987_2_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_2_gram8_checked : box11987_2_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram8_run (by decide +kernel)

private def box11987_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram7_right.bind (run row11987Orientation.signs 32 0x7421217072507240713042b6b276b4755074b25470544271403154704370b45074504250213064204310321054bab4a7b0a5a075427140314370b4504250215074302130431054baa0b75174b05460724031437032705170b45071304310))).map Grid.toRows)
private def box11987_2_gram9_run0 : Option (Grid 12) := box11987_2_gram9_run0Rows.map Grid.ofRows
private theorem box11987_2_gram9_run0_eq : (box11987_2_gram7_right.bind (run row11987Orientation.signs 32 0x7421217072507240713042b6b276b4755074b25470544271403154704370b45074504250213064204310321054bab4a7b0a5a075427140314370b4504250215074302130431054baa0b75174b05460724031437032705170b45071304310)) = box11987_2_gram9_run0 := by decide +kernel

private def box11987_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram9_run0.bind (run row11987Orientation.signs 15 0x7421217072507240713042b6b276b4755074b25470544271403154704370))).map Grid.toRows)
private def box11987_2_gram9_run32 : Option (Grid 12) := box11987_2_gram9_run32Rows.map Grid.ofRows
private theorem box11987_2_gram9_run32_eq : (box11987_2_gram9_run0.bind (run row11987Orientation.signs 15 0x7421217072507240713042b6b276b4755074b25470544271403154704370)) = box11987_2_gram9_run32 := by decide +kernel

private theorem box11987_2_gram9_run : box11987_2_gram7_right.bind (run row11987Orientation.signs 47 0x7421217072507240713042b6b276b4755074b25470544271403154704370b45074504250213064204310321054bab4a7b0a5a075427140314370b4504250215074302130431054baa0b75174b05460724031437032705170b45071304310) = box11987_2_gram9_run32 :=
  run_from_eq row11987Orientation.signs 32 15 0x7421217072507240713042b6b276b4755074b25470544271403154704370b45074504250213064204310321054bab4a7b0a5a075427140314370b4504250215074302130431054baa0b75174b05460724031437032705170b45071304310 box11987_2_gram9_run0_eq (box11987_2_gram9_run32_eq)

def box11987_2_gram9 : Tree 12 := .close 47 0x7421217072507240713042b6b276b4755074b25470544271403154704370b45074504250213064204310321054bab4a7b0a5a075427140314370b4504250215074302130431054baa0b75174b05460724031437032705170b45071304310
private theorem box11987_2_gram9_checked : box11987_2_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram9_run (by decide +kernel)

def box11987_2_gram7 : Tree 12 := .split 46 0x54ba4071b4507130b05470544071713054ba7054b45054ba4071b450713054bab05470544071b450713054ba70544071b45054bab05470544071b450713070544071713054ba7054b45054bab054b45054bab054b45054bab054b450 0 7 (91558106756225) box11987_2_gram8 box11987_2_gram9
private theorem box11987_2_gram7_checked : box11987_2_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram7_run box11987_2_gram7_left_eq box11987_2_gram7_right_eq box11987_2_gram8_checked box11987_2_gram9_checked

private def box11987_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram6_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_2_gram10_run0 : Option (Grid 12) := box11987_2_gram10_run0Rows.map Grid.ofRows
private theorem box11987_2_gram10_run0_eq : (box11987_2_gram6_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_2_gram10_run0 := by decide +kernel

private theorem box11987_2_gram10_run : box11987_2_gram6_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_2_gram10_run0 :=
  box11987_2_gram10_run0_eq

private def box11987_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram10_run0 0 0 0 7 (89639644920329) false).map Grid.toRows)
private def box11987_2_gram10_left : Option (Grid 12) := box11987_2_gram10_leftRows.map Grid.ofRows
private theorem box11987_2_gram10_left_eq : splitChild? row11987Orientation.signs box11987_2_gram10_run0 0 0 0 7 (89639644920329) false = box11987_2_gram10_left := by decide +kernel

private def box11987_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram10_run0 0 0 0 7 (89639644920329) true).map Grid.toRows)
private def box11987_2_gram10_right : Option (Grid 12) := box11987_2_gram10_rightRows.map Grid.ofRows
private theorem box11987_2_gram10_right_eq : splitChild? row11987Orientation.signs box11987_2_gram10_run0 0 0 0 7 (89639644920329) true = box11987_2_gram10_right := by decide +kernel

private def box11987_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram10_left.bind (run row11987Orientation.signs 27 0x409890b6b075b9a460745074b05460b2407176b08470b45084507450b250b276b0755074b054705454a0b0a5a07590a4a07440717130))).map Grid.toRows)
private def box11987_2_gram11_run0 : Option (Grid 12) := box11987_2_gram11_run0Rows.map Grid.ofRows
private theorem box11987_2_gram11_run0_eq : (box11987_2_gram10_left.bind (run row11987Orientation.signs 27 0x409890b6b075b9a460745074b05460b2407176b08470b45084507450b250b276b0755074b054705454a0b0a5a07590a4a07440717130)) = box11987_2_gram11_run0 := by decide +kernel

private theorem box11987_2_gram11_run : box11987_2_gram10_left.bind (run row11987Orientation.signs 27 0x409890b6b075b9a460745074b05460b2407176b08470b45084507450b250b276b0755074b054705454a0b0a5a07590a4a07440717130) = box11987_2_gram11_run0 :=
  box11987_2_gram11_run0_eq

def box11987_2_gram11 : Tree 12 := .close 27 0x409890b6b075b9a460745074b05460b2407176b08470b45084507450b250b276b0755074b054705454a0b0a5a07590a4a07440717130
private theorem box11987_2_gram11_checked : box11987_2_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram11_run (by decide +kernel)

private def box11987_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram10_right.bind (run row11987Orientation.signs 32 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054bab4a75374807387534031437042507430431054bab4a75374a074403154a0b470437074304310a074427140314370531043108273607240713270517087507130))).map Grid.toRows)
private def box11987_2_gram12_run0 : Option (Grid 12) := box11987_2_gram12_run0Rows.map Grid.ofRows
private theorem box11987_2_gram12_run0_eq : (box11987_2_gram10_right.bind (run row11987Orientation.signs 32 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054bab4a75374807387534031437042507430431054bab4a75374a074403154a0b470437074304310a074427140314370531043108273607240713270517087507130)) = box11987_2_gram12_run0 := by decide +kernel

private def box11987_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram12_run0.bind (run row11987Orientation.signs 32 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054ba))).map Grid.toRows)
private def box11987_2_gram12_run32 : Option (Grid 12) := box11987_2_gram12_run32Rows.map Grid.ofRows
private theorem box11987_2_gram12_run32_eq : (box11987_2_gram12_run0.bind (run row11987Orientation.signs 32 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054ba)) = box11987_2_gram12_run32 := by decide +kernel

private def box11987_2_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram12_run32.bind (run row11987Orientation.signs 22 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253))).map Grid.toRows)
private def box11987_2_gram12_run64 : Option (Grid 12) := box11987_2_gram12_run64Rows.map Grid.ofRows
private theorem box11987_2_gram12_run64_eq : (box11987_2_gram12_run32.bind (run row11987Orientation.signs 22 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253)) = box11987_2_gram12_run64 := by decide +kernel

private theorem box11987_2_gram12_run : box11987_2_gram10_right.bind (run row11987Orientation.signs 86 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054bab4a75374807387534031437042507430431054bab4a75374a074403154a0b470437074304310a074427140314370531043108273607240713270517087507130) = box11987_2_gram12_run64 :=
  run_from_eq row11987Orientation.signs 32 54 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054bab4a75374807387534031437042507430431054bab4a75374a074403154a0b470437074304310a074427140314370531043108273607240713270517087507130 box11987_2_gram12_run0_eq (run_from_eq row11987Orientation.signs 32 22 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054ba box11987_2_gram12_run32_eq (box11987_2_gram12_run64_eq))

def box11987_2_gram12 : Tree 12 := .close 86 0xb9a4a983a372b962934243704250724032405420431054bab4a7b2a742b6b276b285b875a87593848753a253924376b2403184a04370825042505340724032407430431054bab4a742b6b276b285b8759384537480738753403184a0437084508250425074306420431054bab4a75374807387534031437042507430431054bab4a75374a074403154a0b470437074304310a074427140314370531043108273607240713270517087507130
private theorem box11987_2_gram12_checked : box11987_2_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram12_run (by decide +kernel)

def box11987_2_gram10 : Tree 12 := .split 1 0xa085 0 7 (89639644920329) box11987_2_gram11 box11987_2_gram12
private theorem box11987_2_gram10_checked : box11987_2_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram10_run box11987_2_gram10_left_eq box11987_2_gram10_right_eq box11987_2_gram11_checked box11987_2_gram12_checked

def box11987_2_gram6 : Tree 12 := .split 5 0x5480b072407184707130 0 5 (86682027774670) box11987_2_gram7 box11987_2_gram10
private theorem box11987_2_gram6_checked : box11987_2_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram6_run box11987_2_gram6_left_eq box11987_2_gram6_right_eq box11987_2_gram7_checked box11987_2_gram10_checked

def box11987_2_gram4 : Tree 12 := .split 1 0x4250 0 7 (66588335732533) box11987_2_gram5 box11987_2_gram6
private theorem box11987_2_gram4_checked : box11987_2_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram4_run box11987_2_gram4_left_eq box11987_2_gram4_right_eq box11987_2_gram5_checked box11987_2_gram6_checked

def box11987_2_gram2 : Tree 12 := .split 3 0x421040712170 0 5 (63039195157742) box11987_2_gram3 box11987_2_gram4
private theorem box11987_2_gram2_checked : box11987_2_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram2_run box11987_2_gram2_left_eq box11987_2_gram2_right_eq box11987_2_gram3_checked box11987_2_gram4_checked

private def box11987_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram1_right.bind (run row11987Orientation.signs 2 0x60727230))).map Grid.toRows)
private def box11987_2_gram13_run0 : Option (Grid 12) := box11987_2_gram13_run0Rows.map Grid.ofRows
private theorem box11987_2_gram13_run0_eq : (box11987_2_gram1_right.bind (run row11987Orientation.signs 2 0x60727230)) = box11987_2_gram13_run0 := by decide +kernel

private theorem box11987_2_gram13_run : box11987_2_gram1_right.bind (run row11987Orientation.signs 2 0x60727230) = box11987_2_gram13_run0 :=
  box11987_2_gram13_run0_eq

private def box11987_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11987_2_gram13_left : Option (Grid 12) := box11987_2_gram13_leftRows.map Grid.ofRows
private theorem box11987_2_gram13_left_eq : splitChild? row11987Orientation.signs box11987_2_gram13_run0 0 0 0 5 (63039195157742) false = box11987_2_gram13_left := by decide +kernel

private def box11987_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11987_2_gram13_right : Option (Grid 12) := box11987_2_gram13_rightRows.map Grid.ofRows
private theorem box11987_2_gram13_right_eq : splitChild? row11987Orientation.signs box11987_2_gram13_run0 0 0 0 5 (63039195157742) true = box11987_2_gram13_right := by decide +kernel

private theorem box11987_2_gram14_run : box11987_2_gram13_left.bind (run row11987Orientation.signs 0 0x0) = box11987_2_gram13_left :=
  run_from_zero row11987Orientation.signs 0 box11987_2_gram13_left

private def box11987_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_left 0 0 0 7 (142902154408178) false).map Grid.toRows)
private def box11987_2_gram14_left : Option (Grid 12) := box11987_2_gram14_leftRows.map Grid.ofRows
private theorem box11987_2_gram14_left_eq : splitChild? row11987Orientation.signs box11987_2_gram13_left 0 0 0 7 (142902154408178) false = box11987_2_gram14_left := by decide +kernel

private def box11987_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_left 0 0 0 7 (142902154408178) true).map Grid.toRows)
private def box11987_2_gram14_right : Option (Grid 12) := box11987_2_gram14_rightRows.map Grid.ofRows
private theorem box11987_2_gram14_right_eq : splitChild? row11987Orientation.signs box11987_2_gram13_left 0 0 0 7 (142902154408178) true = box11987_2_gram14_right := by decide +kernel

private def box11987_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram14_left.bind (run row11987Orientation.signs 21 0x431040755074407370434372425074305420431032104271403143702130431042104071327021707130))).map Grid.toRows)
private def box11987_2_gram15_run0 : Option (Grid 12) := box11987_2_gram15_run0Rows.map Grid.ofRows
private theorem box11987_2_gram15_run0_eq : (box11987_2_gram14_left.bind (run row11987Orientation.signs 21 0x431040755074407370434372425074305420431032104271403143702130431042104071327021707130)) = box11987_2_gram15_run0 := by decide +kernel

private theorem box11987_2_gram15_run : box11987_2_gram14_left.bind (run row11987Orientation.signs 21 0x431040755074407370434372425074305420431032104271403143702130431042104071327021707130) = box11987_2_gram15_run0 :=
  box11987_2_gram15_run0_eq

def box11987_2_gram15 : Tree 12 := .close 21 0x431040755074407370434372425074305420431032104271403143702130431042104071327021707130
private theorem box11987_2_gram15_checked : box11987_2_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram15_run (by decide +kernel)

private def box11987_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram14_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_2_gram16_run0 : Option (Grid 12) := box11987_2_gram16_run0Rows.map Grid.ofRows
private theorem box11987_2_gram16_run0_eq : (box11987_2_gram14_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_2_gram16_run0 := by decide +kernel

private theorem box11987_2_gram16_run : box11987_2_gram14_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_2_gram16_run0 :=
  box11987_2_gram16_run0_eq

def box11987_2_gram16 : Tree 12 := .close 1 0x7230
private theorem box11987_2_gram16_checked : box11987_2_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram16_run (by decide +kernel)

def box11987_2_gram14 : Tree 12 := .split 0 0x0 0 7 (142902154408178) box11987_2_gram15 box11987_2_gram16
private theorem box11987_2_gram14_checked : box11987_2_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram14_run box11987_2_gram14_left_eq box11987_2_gram14_right_eq box11987_2_gram15_checked box11987_2_gram16_checked

private theorem box11987_2_gram17_run : box11987_2_gram13_right.bind (run row11987Orientation.signs 0 0x0) = box11987_2_gram13_right :=
  run_from_zero row11987Orientation.signs 0 box11987_2_gram13_right

private def box11987_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_right 0 0 0 7 (142902154408178) false).map Grid.toRows)
private def box11987_2_gram17_left : Option (Grid 12) := box11987_2_gram17_leftRows.map Grid.ofRows
private theorem box11987_2_gram17_left_eq : splitChild? row11987Orientation.signs box11987_2_gram13_right 0 0 0 7 (142902154408178) false = box11987_2_gram17_left := by decide +kernel

private def box11987_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram13_right 0 0 0 7 (142902154408178) true).map Grid.toRows)
private def box11987_2_gram17_right : Option (Grid 12) := box11987_2_gram17_rightRows.map Grid.ofRows
private theorem box11987_2_gram17_right_eq : splitChild? row11987Orientation.signs box11987_2_gram13_right 0 0 0 7 (142902154408178) true = box11987_2_gram17_right := by decide +kernel

private def box11987_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram17_left.bind (run row11987Orientation.signs 28 0x542054a742b6b276b47550744073704374306420431054a7b2a7a27440737430431054324271403143702130431042104071327021707130))).map Grid.toRows)
private def box11987_2_gram18_run0 : Option (Grid 12) := box11987_2_gram18_run0Rows.map Grid.ofRows
private theorem box11987_2_gram18_run0_eq : (box11987_2_gram17_left.bind (run row11987Orientation.signs 28 0x542054a742b6b276b47550744073704374306420431054a7b2a7a27440737430431054324271403143702130431042104071327021707130)) = box11987_2_gram18_run0 := by decide +kernel

private theorem box11987_2_gram18_run : box11987_2_gram17_left.bind (run row11987Orientation.signs 28 0x542054a742b6b276b47550744073704374306420431054a7b2a7a27440737430431054324271403143702130431042104071327021707130) = box11987_2_gram18_run0 :=
  box11987_2_gram18_run0_eq

def box11987_2_gram18 : Tree 12 := .close 28 0x542054a742b6b276b47550744073704374306420431054a7b2a7a27440737430431054324271403143702130431042104071327021707130
private theorem box11987_2_gram18_checked : box11987_2_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram18_run (by decide +kernel)

private def box11987_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram17_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_2_gram19_run0 : Option (Grid 12) := box11987_2_gram19_run0Rows.map Grid.ofRows
private theorem box11987_2_gram19_run0_eq : (box11987_2_gram17_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_2_gram19_run0 := by decide +kernel

private theorem box11987_2_gram19_run : box11987_2_gram17_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_2_gram19_run0 :=
  box11987_2_gram19_run0_eq

def box11987_2_gram19 : Tree 12 := .close 1 0x7230
private theorem box11987_2_gram19_checked : box11987_2_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram19_run (by decide +kernel)

def box11987_2_gram17 : Tree 12 := .split 0 0x0 0 7 (142902154408178) box11987_2_gram18 box11987_2_gram19
private theorem box11987_2_gram17_checked : box11987_2_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram17_run box11987_2_gram17_left_eq box11987_2_gram17_right_eq box11987_2_gram18_checked box11987_2_gram19_checked

def box11987_2_gram13 : Tree 12 := .split 2 0x60727230 0 5 (63039195157742) box11987_2_gram14 box11987_2_gram17
private theorem box11987_2_gram13_checked : box11987_2_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram13_run box11987_2_gram13_left_eq box11987_2_gram13_right_eq box11987_2_gram14_checked box11987_2_gram17_checked

def box11987_2_gram1 : Tree 12 := .split 0 0x0 0 7 (112690954108126) box11987_2_gram2 box11987_2_gram13
private theorem box11987_2_gram1_checked : box11987_2_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram1_run box11987_2_gram1_left_eq box11987_2_gram1_right_eq box11987_2_gram2_checked box11987_2_gram13_checked

private def box11987_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750))).map Grid.toRows)
private def box11987_2_gram20_run0 : Option (Grid 12) := box11987_2_gram20_run0Rows.map Grid.ofRows
private theorem box11987_2_gram20_run0_eq : (box11987_2_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750)) = box11987_2_gram20_run0 := by decide +kernel

private theorem box11987_2_gram20_run : box11987_2_gram0_right.bind (run row11987Orientation.signs 7 0x70a5b085a085b875b07560528750) = box11987_2_gram20_run0 :=
  box11987_2_gram20_run0_eq

private def box11987_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram20_run0 0 0 0 7 (77571590890237) false).map Grid.toRows)
private def box11987_2_gram20_left : Option (Grid 12) := box11987_2_gram20_leftRows.map Grid.ofRows
private theorem box11987_2_gram20_left_eq : splitChild? row11987Orientation.signs box11987_2_gram20_run0 0 0 0 7 (77571590890237) false = box11987_2_gram20_left := by decide +kernel

private def box11987_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram20_run0 0 0 0 7 (77571590890237) true).map Grid.toRows)
private def box11987_2_gram20_right : Option (Grid 12) := box11987_2_gram20_rightRows.map Grid.ofRows
private theorem box11987_2_gram20_right_eq : splitChild? row11987Orientation.signs box11987_2_gram20_run0 0 0 0 7 (77571590890237) true = box11987_2_gram20_right := by decide +kernel

private def box11987_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram20_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_2_gram21_run0 : Option (Grid 12) := box11987_2_gram21_run0Rows.map Grid.ofRows
private theorem box11987_2_gram21_run0_eq : (box11987_2_gram20_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_2_gram21_run0 := by decide +kernel

private theorem box11987_2_gram21_run : box11987_2_gram20_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_2_gram21_run0 :=
  box11987_2_gram21_run0_eq

private def box11987_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram21_run0 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box11987_2_gram21_left : Option (Grid 12) := box11987_2_gram21_leftRows.map Grid.ofRows
private theorem box11987_2_gram21_left_eq : splitChild? row11987Orientation.signs box11987_2_gram21_run0 0 0 0 5 (157610525625455) false = box11987_2_gram21_left := by decide +kernel

private def box11987_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram21_run0 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box11987_2_gram21_right : Option (Grid 12) := box11987_2_gram21_rightRows.map Grid.ofRows
private theorem box11987_2_gram21_right_eq : splitChild? row11987Orientation.signs box11987_2_gram21_run0 0 0 0 5 (157610525625455) true = box11987_2_gram21_right := by decide +kernel

private def box11987_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram21_left.bind (run row11987Orientation.signs 4 0xb375534054808470))).map Grid.toRows)
private def box11987_2_gram22_run0 : Option (Grid 12) := box11987_2_gram22_run0Rows.map Grid.ofRows
private theorem box11987_2_gram22_run0_eq : (box11987_2_gram21_left.bind (run row11987Orientation.signs 4 0xb375534054808470)) = box11987_2_gram22_run0 := by decide +kernel

private theorem box11987_2_gram22_run : box11987_2_gram21_left.bind (run row11987Orientation.signs 4 0xb375534054808470) = box11987_2_gram22_run0 :=
  box11987_2_gram22_run0_eq

private def box11987_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram22_run0 0 0 0 7 (49028654123588) false).map Grid.toRows)
private def box11987_2_gram22_left : Option (Grid 12) := box11987_2_gram22_leftRows.map Grid.ofRows
private theorem box11987_2_gram22_left_eq : splitChild? row11987Orientation.signs box11987_2_gram22_run0 0 0 0 7 (49028654123588) false = box11987_2_gram22_left := by decide +kernel

private def box11987_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram22_run0 0 0 0 7 (49028654123588) true).map Grid.toRows)
private def box11987_2_gram22_right : Option (Grid 12) := box11987_2_gram22_rightRows.map Grid.ofRows
private theorem box11987_2_gram22_right_eq : splitChild? row11987Orientation.signs box11987_2_gram22_run0 0 0 0 7 (49028654123588) true = box11987_2_gram22_right := by decide +kernel

private def box11987_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram22_left.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183b07376b28152b271b37054ba53b7b276b375b1a451748254b054a1835480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730))).map Grid.toRows)
private def box11987_2_gram23_run0 : Option (Grid 12) := box11987_2_gram23_run0Rows.map Grid.ofRows
private theorem box11987_2_gram23_run0_eq : (box11987_2_gram22_left.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183b07376b28152b271b37054ba53b7b276b375b1a451748254b054a1835480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730)) = box11987_2_gram23_run0 := by decide +kernel

private def box11987_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram23_run0.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183))).map Grid.toRows)
private def box11987_2_gram23_run32 : Option (Grid 12) := box11987_2_gram23_run32Rows.map Grid.ofRows
private theorem box11987_2_gram23_run32_eq : (box11987_2_gram23_run0.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183)) = box11987_2_gram23_run32 := by decide +kernel

private def box11987_2_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram23_run32.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b271))).map Grid.toRows)
private def box11987_2_gram23_run64 : Option (Grid 12) := box11987_2_gram23_run64Rows.map Grid.ofRows
private theorem box11987_2_gram23_run64_eq : (box11987_2_gram23_run32.bind (run row11987Orientation.signs 32 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b271)) = box11987_2_gram23_run64 := by decide +kernel

private def box11987_2_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram23_run64.bind (run row11987Orientation.signs 10 0x764276b1427172417421647061702170b1307620))).map Grid.toRows)
private def box11987_2_gram23_run96 : Option (Grid 12) := box11987_2_gram23_run96Rows.map Grid.ofRows
private theorem box11987_2_gram23_run96_eq : (box11987_2_gram23_run64.bind (run row11987Orientation.signs 10 0x764276b1427172417421647061702170b1307620)) = box11987_2_gram23_run96 := by decide +kernel

private theorem box11987_2_gram23_run : box11987_2_gram22_left.bind (run row11987Orientation.signs 106 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183b07376b28152b271b37054ba53b7b276b375b1a451748254b054a1835480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730) = box11987_2_gram23_run96 :=
  run_from_eq row11987Orientation.signs 32 74 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183b07376b28152b271b37054ba53b7b276b375b1a451748254b054a1835480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730 box11987_2_gram23_run0_eq (run_from_eq row11987Orientation.signs 32 42 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183 box11987_2_gram23_run32_eq (run_from_eq row11987Orientation.signs 32 10 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b271 box11987_2_gram23_run64_eq (box11987_2_gram23_run96_eq)))

def box11987_2_gram23 : Tree 12 := .close 106 0x764276b1427172417421647061702170b13076207420612060b772b642b6b054718360b281527642b2714271407176b05480b47084706470b370217042b6b1a45174607450748254b0547183b07381526052b2714271407176b05480b4708470b375b1a4517460745074b054a1837183b07376b281526052b2714071b47064708170217053b7b276b375b1a451745074a1837183b07376b28152b271b37054ba53b7b276b375b1a451748254b054a1835480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730
private theorem box11987_2_gram23_checked : box11987_2_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram23_run (by decide +kernel)

private def box11987_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram22_right.bind (run row11987Orientation.signs 25 0x647076b2b271b1a4a183b27681b5b875b1a451748254b0545480b47084704370a18360724271407181705170217087507130))).map Grid.toRows)
private def box11987_2_gram24_run0 : Option (Grid 12) := box11987_2_gram24_run0Rows.map Grid.ofRows
private theorem box11987_2_gram24_run0_eq : (box11987_2_gram22_right.bind (run row11987Orientation.signs 25 0x647076b2b271b1a4a183b27681b5b875b1a451748254b0545480b47084704370a18360724271407181705170217087507130)) = box11987_2_gram24_run0 := by decide +kernel

private theorem box11987_2_gram24_run : box11987_2_gram22_right.bind (run row11987Orientation.signs 25 0x647076b2b271b1a4a183b27681b5b875b1a451748254b0545480b47084704370a18360724271407181705170217087507130) = box11987_2_gram24_run0 :=
  box11987_2_gram24_run0_eq

private def box11987_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram24_run0 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box11987_2_gram24_left : Option (Grid 12) := box11987_2_gram24_leftRows.map Grid.ofRows
private theorem box11987_2_gram24_left_eq : splitChild? row11987Orientation.signs box11987_2_gram24_run0 0 0 0 5 (133967693008527) false = box11987_2_gram24_left := by decide +kernel

private def box11987_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram24_run0 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box11987_2_gram24_right : Option (Grid 12) := box11987_2_gram24_rightRows.map Grid.ofRows
private theorem box11987_2_gram24_right_eq : splitChild? row11987Orientation.signs box11987_2_gram24_run0 0 0 0 5 (133967693008527) true = box11987_2_gram24_right := by decide +kernel

private def box11987_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram24_left.bind (run row11987Orientation.signs 12 0xb375b1a4a18376b253a8a875b27687b5b850b05454805340))).map Grid.toRows)
private def box11987_2_gram25_run0 : Option (Grid 12) := box11987_2_gram25_run0Rows.map Grid.ofRows
private theorem box11987_2_gram25_run0_eq : (box11987_2_gram24_left.bind (run row11987Orientation.signs 12 0xb375b1a4a18376b253a8a875b27687b5b850b05454805340)) = box11987_2_gram25_run0 := by decide +kernel

private theorem box11987_2_gram25_run : box11987_2_gram24_left.bind (run row11987Orientation.signs 12 0xb375b1a4a18376b253a8a875b27687b5b850b05454805340) = box11987_2_gram25_run0 :=
  box11987_2_gram25_run0_eq

private def box11987_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram25_run0 0 0 0 7 (63300122506912) false).map Grid.toRows)
private def box11987_2_gram25_left : Option (Grid 12) := box11987_2_gram25_leftRows.map Grid.ofRows
private theorem box11987_2_gram25_left_eq : splitChild? row11987Orientation.signs box11987_2_gram25_run0 0 0 0 7 (63300122506912) false = box11987_2_gram25_left := by decide +kernel

private def box11987_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram25_run0 0 0 0 7 (63300122506912) true).map Grid.toRows)
private def box11987_2_gram25_right : Option (Grid 12) := box11987_2_gram25_rightRows.map Grid.ofRows
private theorem box11987_2_gram25_right_eq : splitChild? row11987Orientation.signs box11987_2_gram25_run0 0 0 0 7 (63300122506912) true = box11987_2_gram25_right := by decide +kernel

private def box11987_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram25_left.bind (run row11987Orientation.signs 22 0x706460b2647276b0b250642042b6b075407560745074b054b07376b2b271427140715480b470847021707130))).map Grid.toRows)
private def box11987_2_gram26_run0 : Option (Grid 12) := box11987_2_gram26_run0Rows.map Grid.ofRows
private theorem box11987_2_gram26_run0_eq : (box11987_2_gram25_left.bind (run row11987Orientation.signs 22 0x706460b2647276b0b250642042b6b075407560745074b054b07376b2b271427140715480b470847021707130)) = box11987_2_gram26_run0 := by decide +kernel

private theorem box11987_2_gram26_run : box11987_2_gram25_left.bind (run row11987Orientation.signs 22 0x706460b2647276b0b250642042b6b075407560745074b054b07376b2b271427140715480b470847021707130) = box11987_2_gram26_run0 :=
  box11987_2_gram26_run0_eq

def box11987_2_gram26 : Tree 12 := .close 22 0x706460b2647276b0b250642042b6b075407560745074b054b07376b2b271427140715480b470847021707130
private theorem box11987_2_gram26_checked : box11987_2_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram26_run (by decide +kernel)

private def box11987_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram25_right.bind (run row11987Orientation.signs 27 0x74212170724072b642b6b28582547642b4708470b850642042b6b28560748254b05476b2b271427140715480b4708470647021707130))).map Grid.toRows)
private def box11987_2_gram27_run0 : Option (Grid 12) := box11987_2_gram27_run0Rows.map Grid.ofRows
private theorem box11987_2_gram27_run0_eq : (box11987_2_gram25_right.bind (run row11987Orientation.signs 27 0x74212170724072b642b6b28582547642b4708470b850642042b6b28560748254b05476b2b271427140715480b4708470647021707130)) = box11987_2_gram27_run0 := by decide +kernel

private theorem box11987_2_gram27_run : box11987_2_gram25_right.bind (run row11987Orientation.signs 27 0x74212170724072b642b6b28582547642b4708470b850642042b6b28560748254b05476b2b271427140715480b4708470647021707130) = box11987_2_gram27_run0 :=
  box11987_2_gram27_run0_eq

def box11987_2_gram27 : Tree 12 := .close 27 0x74212170724072b642b6b28582547642b4708470b850642042b6b28560748254b05476b2b271427140715480b4708470647021707130
private theorem box11987_2_gram27_checked : box11987_2_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram27_run (by decide +kernel)

def box11987_2_gram25 : Tree 12 := .split 12 0xb375b1a4a18376b253a8a875b27687b5b850b05454805340 0 7 (63300122506912) box11987_2_gram26 box11987_2_gram27
private theorem box11987_2_gram25_checked : box11987_2_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram25_run box11987_2_gram25_left_eq box11987_2_gram25_right_eq box11987_2_gram26_checked box11987_2_gram27_checked

private def box11987_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram24_right.bind (run row11987Orientation.signs 17 0xb08680b58694607460b2647276b0647042b6b285b085b0546052b4805480b8508450))).map Grid.toRows)
private def box11987_2_gram28_run0 : Option (Grid 12) := box11987_2_gram28_run0Rows.map Grid.ofRows
private theorem box11987_2_gram28_run0_eq : (box11987_2_gram24_right.bind (run row11987Orientation.signs 17 0xb08680b58694607460b2647276b0647042b6b285b085b0546052b4805480b8508450)) = box11987_2_gram28_run0 := by decide +kernel

private theorem box11987_2_gram28_run : box11987_2_gram24_right.bind (run row11987Orientation.signs 17 0xb08680b58694607460b2647276b0647042b6b285b085b0546052b4805480b8508450) = box11987_2_gram28_run0 :=
  box11987_2_gram28_run0_eq

def box11987_2_gram28 : Tree 12 := .close 17 0xb08680b58694607460b2647276b0647042b6b285b085b0546052b4805480b8508450
private theorem box11987_2_gram28_checked : box11987_2_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram28_run (by decide +kernel)

def box11987_2_gram24 : Tree 12 := .split 25 0x647076b2b271b1a4a183b27681b5b875b1a451748254b0545480b47084704370a18360724271407181705170217087507130 0 5 (133967693008527) box11987_2_gram25 box11987_2_gram28
private theorem box11987_2_gram24_checked : box11987_2_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram24_run box11987_2_gram24_left_eq box11987_2_gram24_right_eq box11987_2_gram25_checked box11987_2_gram28_checked

def box11987_2_gram22 : Tree 12 := .split 4 0xb375534054808470 0 7 (49028654123588) box11987_2_gram23 box11987_2_gram24
private theorem box11987_2_gram22_checked : box11987_2_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram22_run box11987_2_gram22_left_eq box11987_2_gram22_right_eq box11987_2_gram23_checked box11987_2_gram24_checked

private def box11987_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram21_right.bind (run row11987Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11987_2_gram29_run0 : Option (Grid 12) := box11987_2_gram29_run0Rows.map Grid.ofRows
private theorem box11987_2_gram29_run0_eq : (box11987_2_gram21_right.bind (run row11987Orientation.signs 1 0x5130)) = box11987_2_gram29_run0 := by decide +kernel

private theorem box11987_2_gram29_run : box11987_2_gram21_right.bind (run row11987Orientation.signs 1 0x5130) = box11987_2_gram29_run0 :=
  box11987_2_gram29_run0_eq

def box11987_2_gram29 : Tree 12 := .close 1 0x5130
private theorem box11987_2_gram29_checked : box11987_2_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram29_run (by decide +kernel)

def box11987_2_gram21 : Tree 12 := .split 3 0x421040712170 0 5 (157610525625455) box11987_2_gram22 box11987_2_gram29
private theorem box11987_2_gram21_checked : box11987_2_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram21_run box11987_2_gram21_left_eq box11987_2_gram21_right_eq box11987_2_gram22_checked box11987_2_gram29_checked

private def box11987_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram20_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750))).map Grid.toRows)
private def box11987_2_gram30_run0 : Option (Grid 12) := box11987_2_gram30_run0Rows.map Grid.ofRows
private theorem box11987_2_gram30_run0_eq : (box11987_2_gram20_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750)) = box11987_2_gram30_run0 := by decide +kernel

private theorem box11987_2_gram30_run : box11987_2_gram20_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750) = box11987_2_gram30_run0 :=
  box11987_2_gram30_run0_eq

private def box11987_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram30_run0 0 0 0 5 (133700792452997) false).map Grid.toRows)
private def box11987_2_gram30_left : Option (Grid 12) := box11987_2_gram30_leftRows.map Grid.ofRows
private theorem box11987_2_gram30_left_eq : splitChild? row11987Orientation.signs box11987_2_gram30_run0 0 0 0 5 (133700792452997) false = box11987_2_gram30_left := by decide +kernel

private def box11987_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram30_run0 0 0 0 5 (133700792452997) true).map Grid.toRows)
private def box11987_2_gram30_right : Option (Grid 12) := box11987_2_gram30_rightRows.map Grid.ofRows
private theorem box11987_2_gram30_right_eq : splitChild? row11987Orientation.signs box11987_2_gram30_run0 0 0 0 5 (133700792452997) true = box11987_2_gram30_right := by decide +kernel

private def box11987_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram30_left.bind (run row11987Orientation.signs 16 0xb27676b28250b276b285807376b2407182507130b2a7b27670a5b07582a0a250))).map Grid.toRows)
private def box11987_2_gram31_run0 : Option (Grid 12) := box11987_2_gram31_run0Rows.map Grid.ofRows
private theorem box11987_2_gram31_run0_eq : (box11987_2_gram30_left.bind (run row11987Orientation.signs 16 0xb27676b28250b276b285807376b2407182507130b2a7b27670a5b07582a0a250)) = box11987_2_gram31_run0 := by decide +kernel

private theorem box11987_2_gram31_run : box11987_2_gram30_left.bind (run row11987Orientation.signs 16 0xb27676b28250b276b285807376b2407182507130b2a7b27670a5b07582a0a250) = box11987_2_gram31_run0 :=
  box11987_2_gram31_run0_eq

private def box11987_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram31_run0 0 0 0 7 (95092828426372) false).map Grid.toRows)
private def box11987_2_gram31_left : Option (Grid 12) := box11987_2_gram31_leftRows.map Grid.ofRows
private theorem box11987_2_gram31_left_eq : splitChild? row11987Orientation.signs box11987_2_gram31_run0 0 0 0 7 (95092828426372) false = box11987_2_gram31_left := by decide +kernel

private def box11987_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_2_gram31_run0 0 0 0 7 (95092828426372) true).map Grid.toRows)
private def box11987_2_gram31_right : Option (Grid 12) := box11987_2_gram31_rightRows.map Grid.ofRows
private theorem box11987_2_gram31_right_eq : splitChild? row11987Orientation.signs box11987_2_gram31_run0 0 0 0 7 (95092828426372) true = box11987_2_gram31_right := by decide +kernel

private def box11987_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram31_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b06260426520642060b8649842b68694607476b286b074a0b470847064708450b285a0746074807376b242714071647021707130))).map Grid.toRows)
private def box11987_2_gram32_run0 : Option (Grid 12) := box11987_2_gram32_run0Rows.map Grid.ofRows
private theorem box11987_2_gram32_run0_eq : (box11987_2_gram31_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b06260426520642060b8649842b68694607476b286b074a0b470847064708450b285a0746074807376b242714071647021707130)) = box11987_2_gram32_run0 := by decide +kernel

private theorem box11987_2_gram32_run : box11987_2_gram31_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b06260426520642060b8649842b68694607476b286b074a0b470847064708450b285a0746074807376b242714071647021707130) = box11987_2_gram32_run0 :=
  box11987_2_gram32_run0_eq

def box11987_2_gram32 : Tree 12 := .close 30 0x60b5b085b8658694b06260426520642060b8649842b68694607476b286b074a0b470847064708450b285a0746074807376b242714071647021707130
private theorem box11987_2_gram32_checked : box11987_2_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box11987_2_gram32_run (by decide +kernel)

private def box11987_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram31_right.bind (run row11987Orientation.signs 29 0xb36263426432427163b032a0b37043702170a250431050b863b7a0b7a38772b642b670b5b285b875a875b375b0756074b4706470537087507130))).map Grid.toRows)
private def box11987_2_gram33_run0 : Option (Grid 12) := box11987_2_gram33_run0Rows.map Grid.ofRows
private theorem box11987_2_gram33_run0_eq : (box11987_2_gram31_right.bind (run row11987Orientation.signs 29 0xb36263426432427163b032a0b37043702170a250431050b863b7a0b7a38772b642b670b5b285b875a875b375b0756074b4706470537087507130)) = box11987_2_gram33_run0 := by decide +kernel

private theorem box11987_2_gram33_run : box11987_2_gram31_right.bind (run row11987Orientation.signs 29 0xb36263426432427163b032a0b37043702170a250431050b863b7a0b7a38772b642b670b5b285b875a875b375b0756074b4706470537087507130) = box11987_2_gram33_run0 :=
  box11987_2_gram33_run0_eq

def box11987_2_gram33 : Tree 12 := .close 29 0xb36263426432427163b032a0b37043702170a250431050b863b7a0b7a38772b642b670b5b285b875a875b375b0756074b4706470537087507130
private theorem box11987_2_gram33_checked : box11987_2_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram33_run (by decide +kernel)

def box11987_2_gram31 : Tree 12 := .split 16 0xb27676b28250b276b285807376b2407182507130b2a7b27670a5b07582a0a250 0 7 (95092828426372) box11987_2_gram32 box11987_2_gram33
private theorem box11987_2_gram31_checked : box11987_2_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_2_gram31_run box11987_2_gram31_left_eq box11987_2_gram31_right_eq box11987_2_gram32_checked box11987_2_gram33_checked

private def box11987_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_2_gram30_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_2_gram34_run0 : Option (Grid 12) := box11987_2_gram34_run0Rows.map Grid.ofRows
private theorem box11987_2_gram34_run0_eq : (box11987_2_gram30_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_2_gram34_run0 := by decide +kernel

private theorem box11987_2_gram34_run : box11987_2_gram30_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_2_gram34_run0 :=
  box11987_2_gram34_run0_eq

def box11987_2_gram34 : Tree 12 := .close 1 0x7150
private theorem box11987_2_gram34_checked : box11987_2_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box11987_2_gram34_run (by decide +kernel)

def box11987_2_gram30 : Tree 12 := .split 8 0x42a0a250b875a0748073507240718750 0 5 (133700792452997) box11987_2_gram31 box11987_2_gram34
private theorem box11987_2_gram30_checked : box11987_2_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram30_run box11987_2_gram30_left_eq box11987_2_gram30_right_eq box11987_2_gram31_checked box11987_2_gram34_checked

def box11987_2_gram20 : Tree 12 := .split 7 0x70a5b085a085b875b07560528750 0 7 (77571590890237) box11987_2_gram21 box11987_2_gram30
private theorem box11987_2_gram20_checked : box11987_2_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_2_gram20_run box11987_2_gram20_left_eq box11987_2_gram20_right_eq box11987_2_gram21_checked box11987_2_gram30_checked

def box11987_2_gram0 : Tree 12 := .split 4 0x213053a8b8a54031 0 5 (110324860391599) box11987_2_gram1 box11987_2_gram20
private theorem box11987_2_gram0_checked : box11987_2_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_2_start = true :=
  Tree.checkToFrom_split_eq box11987_2_gram0_run box11987_2_gram0_left_eq box11987_2_gram0_right_eq box11987_2_gram1_checked box11987_2_gram20_checked

def box11987_2 : CoherenceTree 12 := .box box11987_2_gram0

theorem box11987_2_checked : box11987_2.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11987_2_gram0)
    box11987_2_start_eq box11987_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
