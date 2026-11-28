module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.Bounds

/-! # Gram checks for row 22839 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram0_left.bind (run row22839Orientation.signs 8 0x75322130321021532130321021539541))).map Grid.toRows)
private def box22839_10_gram1_run0 : Option (Grid 12) := box22839_10_gram1_run0Rows.map Grid.ofRows
private theorem box22839_10_gram1_run0_eq : (box22839_10_gram0_left.bind (run row22839Orientation.signs 8 0x75322130321021532130321021539541)) = box22839_10_gram1_run0 := by decide +kernel

private theorem box22839_10_gram1_run : box22839_10_gram0_left.bind (run row22839Orientation.signs 8 0x75322130321021532130321021539541) = box22839_10_gram1_run0 :=
  box22839_10_gram1_run0_eq

private def box22839_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram1_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box22839_10_gram1_left : Option (Grid 12) := box22839_10_gram1_leftRows.map Grid.ofRows
private theorem box22839_10_gram1_left_eq : splitChild? row22839Orientation.signs box22839_10_gram1_run0 0 0 4 5 (72829797055200) false = box22839_10_gram1_left := by decide +kernel

private def box22839_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram1_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box22839_10_gram1_right : Option (Grid 12) := box22839_10_gram1_rightRows.map Grid.ofRows
private theorem box22839_10_gram1_right_eq : splitChild? row22839Orientation.signs box22839_10_gram1_run0 0 0 4 5 (72829797055200) true = box22839_10_gram1_right := by decide +kernel

private def box22839_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram1_left.bind (run row22839Orientation.signs 5 0x649040314375a7434351))).map Grid.toRows)
private def box22839_10_gram2_run0 : Option (Grid 12) := box22839_10_gram2_run0Rows.map Grid.ofRows
private theorem box22839_10_gram2_run0_eq : (box22839_10_gram1_left.bind (run row22839Orientation.signs 5 0x649040314375a7434351)) = box22839_10_gram2_run0 := by decide +kernel

private theorem box22839_10_gram2_run : box22839_10_gram1_left.bind (run row22839Orientation.signs 5 0x649040314375a7434351) = box22839_10_gram2_run0 :=
  box22839_10_gram2_run0_eq

private def box22839_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram2_run0 0 0 0 5 (169443780206877) false).map Grid.toRows)
private def box22839_10_gram2_left : Option (Grid 12) := box22839_10_gram2_leftRows.map Grid.ofRows
private theorem box22839_10_gram2_left_eq : splitChild? row22839Orientation.signs box22839_10_gram2_run0 0 0 0 5 (169443780206877) false = box22839_10_gram2_left := by decide +kernel

private def box22839_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram2_run0 0 0 0 5 (169443780206877) true).map Grid.toRows)
private def box22839_10_gram2_right : Option (Grid 12) := box22839_10_gram2_rightRows.map Grid.ofRows
private theorem box22839_10_gram2_right_eq : splitChild? row22839Orientation.signs box22839_10_gram2_run0 0 0 0 5 (169443780206877) true = box22839_10_gram2_right := by decide +kernel

private def box22839_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram2_left.bind (run row22839Orientation.signs 14 0x64524231649042606450213043103210406560544051645021506540))).map Grid.toRows)
private def box22839_10_gram3_run0 : Option (Grid 12) := box22839_10_gram3_run0Rows.map Grid.ofRows
private theorem box22839_10_gram3_run0_eq : (box22839_10_gram2_left.bind (run row22839Orientation.signs 14 0x64524231649042606450213043103210406560544051645021506540)) = box22839_10_gram3_run0 := by decide +kernel

private theorem box22839_10_gram3_run : box22839_10_gram2_left.bind (run row22839Orientation.signs 14 0x64524231649042606450213043103210406560544051645021506540) = box22839_10_gram3_run0 :=
  box22839_10_gram3_run0_eq

def box22839_10_gram3 : Tree 12 := .close 14 0x64524231649042606450213043103210406560544051645021506540
private theorem box22839_10_gram3_checked : box22839_10_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram3_run (by decide +kernel)

private theorem box22839_10_gram4_run : box22839_10_gram2_right.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram2_right :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram2_right

private def box22839_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram2_right 0 0 4 5 (50713988727771) false).map Grid.toRows)
private def box22839_10_gram4_left : Option (Grid 12) := box22839_10_gram4_leftRows.map Grid.ofRows
private theorem box22839_10_gram4_left_eq : splitChild? row22839Orientation.signs box22839_10_gram2_right 0 0 4 5 (50713988727771) false = box22839_10_gram4_left := by decide +kernel

private def box22839_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram2_right 0 0 4 5 (50713988727771) true).map Grid.toRows)
private def box22839_10_gram4_right : Option (Grid 12) := box22839_10_gram4_rightRows.map Grid.ofRows
private theorem box22839_10_gram4_right_eq : splitChild? row22839Orientation.signs box22839_10_gram2_right 0 0 4 5 (50713988727771) true = box22839_10_gram4_right := by decide +kernel

private def box22839_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_10_gram5_run0 : Option (Grid 12) := box22839_10_gram5_run0Rows.map Grid.ofRows
private theorem box22839_10_gram5_run0_eq : (box22839_10_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_10_gram5_run0 := by decide +kernel

private theorem box22839_10_gram5_run : box22839_10_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_10_gram5_run0 :=
  box22839_10_gram5_run0_eq

def box22839_10_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_10_gram5_checked : box22839_10_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram5_run (by decide +kernel)

private def box22839_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram4_right.bind (run row22839Orientation.signs 7 0x4031649043757532403143757354))).map Grid.toRows)
private def box22839_10_gram6_run0 : Option (Grid 12) := box22839_10_gram6_run0Rows.map Grid.ofRows
private theorem box22839_10_gram6_run0_eq : (box22839_10_gram4_right.bind (run row22839Orientation.signs 7 0x4031649043757532403143757354)) = box22839_10_gram6_run0 := by decide +kernel

private theorem box22839_10_gram6_run : box22839_10_gram4_right.bind (run row22839Orientation.signs 7 0x4031649043757532403143757354) = box22839_10_gram6_run0 :=
  box22839_10_gram6_run0_eq

private def box22839_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram6_run0 0 0 0 5 (188647729160825) false).map Grid.toRows)
private def box22839_10_gram6_left : Option (Grid 12) := box22839_10_gram6_leftRows.map Grid.ofRows
private theorem box22839_10_gram6_left_eq : splitChild? row22839Orientation.signs box22839_10_gram6_run0 0 0 0 5 (188647729160825) false = box22839_10_gram6_left := by decide +kernel

private def box22839_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram6_run0 0 0 0 5 (188647729160825) true).map Grid.toRows)
private def box22839_10_gram6_right : Option (Grid 12) := box22839_10_gram6_rightRows.map Grid.ofRows
private theorem box22839_10_gram6_right_eq : splitChild? row22839Orientation.signs box22839_10_gram6_run0 0 0 0 5 (188647729160825) true = box22839_10_gram6_right := by decide +kernel

private def box22839_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram6_left.bind (run row22839Orientation.signs 15 0x54bab465a574753264906540321073546052753273514351215065405310))).map Grid.toRows)
private def box22839_10_gram7_run0 : Option (Grid 12) := box22839_10_gram7_run0Rows.map Grid.ofRows
private theorem box22839_10_gram7_run0_eq : (box22839_10_gram6_left.bind (run row22839Orientation.signs 15 0x54bab465a574753264906540321073546052753273514351215065405310)) = box22839_10_gram7_run0 := by decide +kernel

private theorem box22839_10_gram7_run : box22839_10_gram6_left.bind (run row22839Orientation.signs 15 0x54bab465a574753264906540321073546052753273514351215065405310) = box22839_10_gram7_run0 :=
  box22839_10_gram7_run0_eq

def box22839_10_gram7 : Tree 12 := .close 15 0x54bab465a574753264906540321073546052753273514351215065405310
private theorem box22839_10_gram7_checked : box22839_10_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram7_run (by decide +kernel)

private def box22839_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram6_right.bind (run row22839Orientation.signs 21 0xa34164903210a574a15421536052753265403210a5747354215360527532403132104351215065405310))).map Grid.toRows)
private def box22839_10_gram8_run0 : Option (Grid 12) := box22839_10_gram8_run0Rows.map Grid.ofRows
private theorem box22839_10_gram8_run0_eq : (box22839_10_gram6_right.bind (run row22839Orientation.signs 21 0xa34164903210a574a15421536052753265403210a5747354215360527532403132104351215065405310)) = box22839_10_gram8_run0 := by decide +kernel

private theorem box22839_10_gram8_run : box22839_10_gram6_right.bind (run row22839Orientation.signs 21 0xa34164903210a574a15421536052753265403210a5747354215360527532403132104351215065405310) = box22839_10_gram8_run0 :=
  box22839_10_gram8_run0_eq

private def box22839_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram8_run0 0 0 4 5 (61771892891485) false).map Grid.toRows)
private def box22839_10_gram8_left : Option (Grid 12) := box22839_10_gram8_leftRows.map Grid.ofRows
private theorem box22839_10_gram8_left_eq : splitChild? row22839Orientation.signs box22839_10_gram8_run0 0 0 4 5 (61771892891485) false = box22839_10_gram8_left := by decide +kernel

private def box22839_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram8_run0 0 0 4 5 (61771892891485) true).map Grid.toRows)
private def box22839_10_gram8_right : Option (Grid 12) := box22839_10_gram8_rightRows.map Grid.ofRows
private theorem box22839_10_gram8_right_eq : splitChild? row22839Orientation.signs box22839_10_gram8_run0 0 0 4 5 (61771892891485) true = box22839_10_gram8_right := by decide +kernel

private def box22839_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram8_left.bind (run row22839Orientation.signs 18 0x64b5b4a5a5747532a5416490654054bab465a5747354a1939143605243514051a5416540))).map Grid.toRows)
private def box22839_10_gram9_run0 : Option (Grid 12) := box22839_10_gram9_run0Rows.map Grid.ofRows
private theorem box22839_10_gram9_run0_eq : (box22839_10_gram8_left.bind (run row22839Orientation.signs 18 0x64b5b4a5a5747532a5416490654054bab465a5747354a1939143605243514051a5416540)) = box22839_10_gram9_run0 := by decide +kernel

private theorem box22839_10_gram9_run : box22839_10_gram8_left.bind (run row22839Orientation.signs 18 0x64b5b4a5a5747532a5416490654054bab465a5747354a1939143605243514051a5416540) = box22839_10_gram9_run0 :=
  box22839_10_gram9_run0_eq

def box22839_10_gram9 : Tree 12 := .close 18 0x64b5b4a5a5747532a5416490654054bab465a5747354a1939143605243514051a5416540
private theorem box22839_10_gram9_checked : box22839_10_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram9_run (by decide +kernel)

private def box22839_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram8_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b4656490654065baa5b6a6b5a57460527532a541a64065407354a054a1939143a0436052435140516540))).map Grid.toRows)
private def box22839_10_gram10_run0 : Option (Grid 12) := box22839_10_gram10_run0Rows.map Grid.ofRows
private theorem box22839_10_gram10_run0_eq : (box22839_10_gram8_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b4656490654065baa5b6a6b5a57460527532a541a64065407354a054a1939143a0436052435140516540)) = box22839_10_gram10_run0 := by decide +kernel

private theorem box22839_10_gram10_run : box22839_10_gram8_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b4656490654065baa5b6a6b5a57460527532a541a64065407354a054a1939143a0436052435140516540) = box22839_10_gram10_run0 :=
  box22839_10_gram10_run0_eq

def box22839_10_gram10 : Tree 12 := .close 23 0x64b5b4a5b4656490654065baa5b6a6b5a57460527532a541a64065407354a054a1939143a0436052435140516540
private theorem box22839_10_gram10_checked : box22839_10_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram10_run (by decide +kernel)

def box22839_10_gram8 : Tree 12 := .split 21 0xa34164903210a574a15421536052753265403210a5747354215360527532403132104351215065405310 4 5 (61771892891485) box22839_10_gram9 box22839_10_gram10
private theorem box22839_10_gram8_checked : box22839_10_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram8_run box22839_10_gram8_left_eq box22839_10_gram8_right_eq box22839_10_gram9_checked box22839_10_gram10_checked

def box22839_10_gram6 : Tree 12 := .split 7 0x4031649043757532403143757354 0 5 (188647729160825) box22839_10_gram7 box22839_10_gram8
private theorem box22839_10_gram6_checked : box22839_10_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram6_run box22839_10_gram6_left_eq box22839_10_gram6_right_eq box22839_10_gram7_checked box22839_10_gram8_checked

def box22839_10_gram4 : Tree 12 := .split 0 0x0 4 5 (50713988727771) box22839_10_gram5 box22839_10_gram6
private theorem box22839_10_gram4_checked : box22839_10_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram4_run box22839_10_gram4_left_eq box22839_10_gram4_right_eq box22839_10_gram5_checked box22839_10_gram6_checked

def box22839_10_gram2 : Tree 12 := .split 5 0x649040314375a7434351 0 5 (169443780206877) box22839_10_gram3 box22839_10_gram4
private theorem box22839_10_gram2_checked : box22839_10_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram2_run box22839_10_gram2_left_eq box22839_10_gram2_right_eq box22839_10_gram3_checked box22839_10_gram4_checked

private theorem box22839_10_gram11_run : box22839_10_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram1_right

private def box22839_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram1_right 0 0 0 5 (169443780206877) false).map Grid.toRows)
private def box22839_10_gram11_left : Option (Grid 12) := box22839_10_gram11_leftRows.map Grid.ofRows
private theorem box22839_10_gram11_left_eq : splitChild? row22839Orientation.signs box22839_10_gram1_right 0 0 0 5 (169443780206877) false = box22839_10_gram11_left := by decide +kernel

private def box22839_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram1_right 0 0 0 5 (169443780206877) true).map Grid.toRows)
private def box22839_10_gram11_right : Option (Grid 12) := box22839_10_gram11_rightRows.map Grid.ofRows
private theorem box22839_10_gram11_right_eq : splitChild? row22839Orientation.signs box22839_10_gram1_right 0 0 0 5 (169443780206877) true = box22839_10_gram11_right := by decide +kernel

private def box22839_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram11_left.bind (run row22839Orientation.signs 32 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a6748573605276427532713253717351435140514231502164904260215065408530213053103210a587738543757153a74375327351435140515021649021508530213053103210502121502130321060524051502121303210805121506540))).map Grid.toRows)
private def box22839_10_gram12_run0 : Option (Grid 12) := box22839_10_gram12_run0Rows.map Grid.ofRows
private theorem box22839_10_gram12_run0_eq : (box22839_10_gram11_left.bind (run row22839Orientation.signs 32 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a6748573605276427532713253717351435140514231502164904260215065408530213053103210a587738543757153a74375327351435140515021649021508530213053103210502121502130321060524051502121303210805121506540)) = box22839_10_gram12_run0 := by decide +kernel

private def box22839_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram12_run0.bind (run row22839Orientation.signs 32 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a674857360527642753271325371735143514051423150216490426021506540))).map Grid.toRows)
private def box22839_10_gram12_run32 : Option (Grid 12) := box22839_10_gram12_run32Rows.map Grid.ofRows
private theorem box22839_10_gram12_run32_eq : (box22839_10_gram12_run0.bind (run row22839Orientation.signs 32 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a674857360527642753271325371735143514051423150216490426021506540)) = box22839_10_gram12_run32 := by decide +kernel

private def box22839_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram12_run32.bind (run row22839Orientation.signs 5 0xa587a5b6a6b5a6748573))).map Grid.toRows)
private def box22839_10_gram12_run64 : Option (Grid 12) := box22839_10_gram12_run64Rows.map Grid.ofRows
private theorem box22839_10_gram12_run64_eq : (box22839_10_gram12_run32.bind (run row22839Orientation.signs 5 0xa587a5b6a6b5a6748573)) = box22839_10_gram12_run64 := by decide +kernel

private theorem box22839_10_gram12_run : box22839_10_gram11_left.bind (run row22839Orientation.signs 69 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a6748573605276427532713253717351435140514231502164904260215065408530213053103210a587738543757153a74375327351435140515021649021508530213053103210502121502130321060524051502121303210805121506540) = box22839_10_gram12_run64 :=
  run_from_eq row22839Orientation.signs 32 37 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a6748573605276427532713253717351435140514231502164904260215065408530213053103210a587738543757153a74375327351435140515021649021508530213053103210502121502130321060524051502121303210805121506540 box22839_10_gram12_run0_eq (run_from_eq row22839Orientation.signs 32 5 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a674857360527642753271325371735143514051423150216490426021506540 box22839_10_gram12_run32_eq (box22839_10_gram12_run64_eq))

def box22839_10_gram12 : Tree 12 := .close 69 0xa587a5b6a6b5a6748573764275325371735142316490426065408530213053203210a587a5b6a6b57385a6748573605276427532713253717351435140514231502164904260215065408530213053103210a587738543757153a74375327351435140515021649021508530213053103210502121502130321060524051502121303210805121506540
private theorem box22839_10_gram12_checked : box22839_10_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram12_run (by decide +kernel)

private theorem box22839_10_gram13_run : box22839_10_gram11_right.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram11_right :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram11_right

private def box22839_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram11_right 0 0 4 5 (94945605382629) false).map Grid.toRows)
private def box22839_10_gram13_left : Option (Grid 12) := box22839_10_gram13_leftRows.map Grid.ofRows
private theorem box22839_10_gram13_left_eq : splitChild? row22839Orientation.signs box22839_10_gram11_right 0 0 4 5 (94945605382629) false = box22839_10_gram13_left := by decide +kernel

private def box22839_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram11_right 0 0 4 5 (94945605382629) true).map Grid.toRows)
private def box22839_10_gram13_right : Option (Grid 12) := box22839_10_gram13_rightRows.map Grid.ofRows
private theorem box22839_10_gram13_right_eq : splitChild? row22839Orientation.signs box22839_10_gram11_right 0 0 4 5 (94945605382629) true = box22839_10_gram13_right := by decide +kernel

private def box22839_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051))).map Grid.toRows)
private def box22839_10_gram14_run0 : Option (Grid 12) := box22839_10_gram14_run0Rows.map Grid.ofRows
private theorem box22839_10_gram14_run0_eq : (box22839_10_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051)) = box22839_10_gram14_run0 := by decide +kernel

private theorem box22839_10_gram14_run : box22839_10_gram13_left.bind (run row22839Orientation.signs 3 0xa74343514051) = box22839_10_gram14_run0 :=
  box22839_10_gram14_run0_eq

private def box22839_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram14_run0 0 0 0 5 (188647729160825) false).map Grid.toRows)
private def box22839_10_gram14_left : Option (Grid 12) := box22839_10_gram14_leftRows.map Grid.ofRows
private theorem box22839_10_gram14_left_eq : splitChild? row22839Orientation.signs box22839_10_gram14_run0 0 0 0 5 (188647729160825) false = box22839_10_gram14_left := by decide +kernel

private def box22839_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram14_run0 0 0 0 5 (188647729160825) true).map Grid.toRows)
private def box22839_10_gram14_right : Option (Grid 12) := box22839_10_gram14_rightRows.map Grid.ofRows
private theorem box22839_10_gram14_right_eq : splitChild? row22839Orientation.signs box22839_10_gram14_run0 0 0 0 5 (188647729160825) true = box22839_10_gram14_right := by decide +kernel

private def box22839_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram14_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460654054baa574b0547532b4603210b05460526490b460654021303210b065b0546052b4606540b054b062649021303210b265a043605273514051215065405310))).map Grid.toRows)
private def box22839_10_gram15_run0 : Option (Grid 12) := box22839_10_gram15_run0Rows.map Grid.ofRows
private theorem box22839_10_gram15_run0_eq : (box22839_10_gram14_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460654054baa574b0547532b4603210b05460526490b460654021303210b065b0546052b4606540b054b062649021303210b265a043605273514051215065405310)) = box22839_10_gram15_run0 := by decide +kernel

private def box22839_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram15_run0.bind (run row22839Orientation.signs 15 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460))).map Grid.toRows)
private def box22839_10_gram15_run32 : Option (Grid 12) := box22839_10_gram15_run32Rows.map Grid.ofRows
private theorem box22839_10_gram15_run32_eq : (box22839_10_gram15_run0.bind (run row22839Orientation.signs 15 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460)) = box22839_10_gram15_run32 := by decide +kernel

private theorem box22839_10_gram15_run : box22839_10_gram14_left.bind (run row22839Orientation.signs 47 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460654054baa574b0547532b4603210b05460526490b460654021303210b065b0546052b4606540b054b062649021303210b265a043605273514051215065405310) = box22839_10_gram15_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460654054baa574b0547532b4603210b05460526490b460654021303210b065b0546052b4606540b054b062649021303210b265a043605273514051215065405310 box22839_10_gram15_run0_eq (box22839_10_gram15_run32_eq)

def box22839_10_gram15 : Tree 12 := .close 47 0x54baa5b6a6b5a574b460a640654054baa574b054a054605240516490b460654054baa574b0547532b4603210b05460526490b460654021303210b065b0546052b4606540b054b062649021303210b265a043605273514051215065405310
private theorem box22839_10_gram15_checked : box22839_10_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram15_run (by decide +kernel)

private def box22839_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310))).map Grid.toRows)
private def box22839_10_gram16_run0 : Option (Grid 12) := box22839_10_gram16_run0Rows.map Grid.ofRows
private theorem box22839_10_gram16_run0_eq : (box22839_10_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310)) = box22839_10_gram16_run0 := by decide +kernel

private theorem box22839_10_gram16_run : box22839_10_gram14_right.bind (run row22839Orientation.signs 8 0x75323210215332102153405121505310) = box22839_10_gram16_run0 :=
  box22839_10_gram16_run0_eq

private def box22839_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram16_run0 0 0 4 5 (83887701218914) false).map Grid.toRows)
private def box22839_10_gram16_left : Option (Grid 12) := box22839_10_gram16_leftRows.map Grid.ofRows
private theorem box22839_10_gram16_left_eq : splitChild? row22839Orientation.signs box22839_10_gram16_run0 0 0 4 5 (83887701218914) false = box22839_10_gram16_left := by decide +kernel

private def box22839_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram16_run0 0 0 4 5 (83887701218914) true).map Grid.toRows)
private def box22839_10_gram16_right : Option (Grid 12) := box22839_10_gram16_rightRows.map Grid.ofRows
private theorem box22839_10_gram16_right_eq : splitChild? row22839Orientation.signs box22839_10_gram16_run0 0 0 4 5 (83887701218914) true = box22839_10_gram16_right := by decide +kernel

private def box22839_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram16_left.bind (run row22839Orientation.signs 17 0x54baa5b6b460a640b054b0626490a6b5b265a0546540b4a5a574a043605240516540))).map Grid.toRows)
private def box22839_10_gram17_run0 : Option (Grid 12) := box22839_10_gram17_run0Rows.map Grid.ofRows
private theorem box22839_10_gram17_run0_eq : (box22839_10_gram16_left.bind (run row22839Orientation.signs 17 0x54baa5b6b460a640b054b0626490a6b5b265a0546540b4a5a574a043605240516540)) = box22839_10_gram17_run0 := by decide +kernel

private theorem box22839_10_gram17_run : box22839_10_gram16_left.bind (run row22839Orientation.signs 17 0x54baa5b6b460a640b054b0626490a6b5b265a0546540b4a5a574a043605240516540) = box22839_10_gram17_run0 :=
  box22839_10_gram17_run0_eq

def box22839_10_gram17 : Tree 12 := .close 17 0x54baa5b6b460a640b054b0626490a6b5b265a0546540b4a5a574a043605240516540
private theorem box22839_10_gram17_checked : box22839_10_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram17_run (by decide +kernel)

private def box22839_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram16_right.bind (run row22839Orientation.signs 7 0x60526540a0546490a574a0434051))).map Grid.toRows)
private def box22839_10_gram18_run0 : Option (Grid 12) := box22839_10_gram18_run0Rows.map Grid.ofRows
private theorem box22839_10_gram18_run0_eq : (box22839_10_gram16_right.bind (run row22839Orientation.signs 7 0x60526540a0546490a574a0434051)) = box22839_10_gram18_run0 := by decide +kernel

private theorem box22839_10_gram18_run : box22839_10_gram16_right.bind (run row22839Orientation.signs 7 0x60526540a0546490a574a0434051) = box22839_10_gram18_run0 :=
  box22839_10_gram18_run0_eq

private def box22839_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram18_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram18_left : Option (Grid 12) := box22839_10_gram18_leftRows.map Grid.ofRows
private theorem box22839_10_gram18_left_eq : splitChild? row22839Orientation.signs box22839_10_gram18_run0 0 0 0 5 (198249703637799) false = box22839_10_gram18_left := by decide +kernel

private def box22839_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram18_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram18_right : Option (Grid 12) := box22839_10_gram18_rightRows.map Grid.ofRows
private theorem box22839_10_gram18_right_eq : splitChild? row22839Orientation.signs box22839_10_gram18_run0 0 0 0 5 (198249703637799) true = box22839_10_gram18_right := by decide +kernel

private def box22839_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram18_left.bind (run row22839Orientation.signs 27 0xa4b5b4a5b465654065baa5b6a6b5a574605275326490a64065403210a5b6a6b5a574a054605275327351405132502150a64065405310))).map Grid.toRows)
private def box22839_10_gram19_run0 : Option (Grid 12) := box22839_10_gram19_run0Rows.map Grid.ofRows
private theorem box22839_10_gram19_run0_eq : (box22839_10_gram18_left.bind (run row22839Orientation.signs 27 0xa4b5b4a5b465654065baa5b6a6b5a574605275326490a64065403210a5b6a6b5a574a054605275327351405132502150a64065405310)) = box22839_10_gram19_run0 := by decide +kernel

private theorem box22839_10_gram19_run : box22839_10_gram18_left.bind (run row22839Orientation.signs 27 0xa4b5b4a5b465654065baa5b6a6b5a574605275326490a64065403210a5b6a6b5a574a054605275327351405132502150a64065405310) = box22839_10_gram19_run0 :=
  box22839_10_gram19_run0_eq

def box22839_10_gram19 : Tree 12 := .close 27 0xa4b5b4a5b465654065baa5b6a6b5a574605275326490a64065403210a5b6a6b5a574a054605275327351405132502150a64065405310
private theorem box22839_10_gram19_checked : box22839_10_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram19_run (by decide +kernel)

private def box22839_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram18_right.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b5a574a054605275326490a64065403210a574a05421536052753240513250215065405310))).map Grid.toRows)
private def box22839_10_gram20_run0 : Option (Grid 12) := box22839_10_gram20_run0Rows.map Grid.ofRows
private theorem box22839_10_gram20_run0_eq : (box22839_10_gram18_right.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b5a574a054605275326490a64065403210a574a05421536052753240513250215065405310)) = box22839_10_gram20_run0 := by decide +kernel

private theorem box22839_10_gram20_run : box22839_10_gram18_right.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b5a574a054605275326490a64065403210a574a05421536052753240513250215065405310) = box22839_10_gram20_run0 :=
  box22839_10_gram20_run0_eq

def box22839_10_gram20 : Tree 12 := .close 26 0x65baa5b6a6b5a640654065baa5b6a6b5a574a054605275326490a64065403210a574a05421536052753240513250215065405310
private theorem box22839_10_gram20_checked : box22839_10_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram20_run (by decide +kernel)

def box22839_10_gram18 : Tree 12 := .split 7 0x60526540a0546490a574a0434051 0 5 (198249703637799) box22839_10_gram19 box22839_10_gram20
private theorem box22839_10_gram18_checked : box22839_10_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram18_run box22839_10_gram18_left_eq box22839_10_gram18_right_eq box22839_10_gram19_checked box22839_10_gram20_checked

def box22839_10_gram16 : Tree 12 := .split 8 0x75323210215332102153405121505310 4 5 (83887701218914) box22839_10_gram17 box22839_10_gram18
private theorem box22839_10_gram16_checked : box22839_10_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram16_run box22839_10_gram16_left_eq box22839_10_gram16_right_eq box22839_10_gram17_checked box22839_10_gram18_checked

def box22839_10_gram14 : Tree 12 := .split 3 0xa74343514051 0 5 (188647729160825) box22839_10_gram15 box22839_10_gram16
private theorem box22839_10_gram14_checked : box22839_10_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram14_run box22839_10_gram14_left_eq box22839_10_gram14_right_eq box22839_10_gram15_checked box22839_10_gram16_checked

private theorem box22839_10_gram21_run : box22839_10_gram13_right.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram13_right :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram13_right

private def box22839_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram13_right 0 0 0 5 (188647729160825) false).map Grid.toRows)
private def box22839_10_gram21_left : Option (Grid 12) := box22839_10_gram21_leftRows.map Grid.ofRows
private theorem box22839_10_gram21_left_eq : splitChild? row22839Orientation.signs box22839_10_gram13_right 0 0 0 5 (188647729160825) false = box22839_10_gram21_left := by decide +kernel

private def box22839_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram13_right 0 0 0 5 (188647729160825) true).map Grid.toRows)
private def box22839_10_gram21_right : Option (Grid 12) := box22839_10_gram21_rightRows.map Grid.ofRows
private theorem box22839_10_gram21_right_eq : splitChild? row22839Orientation.signs box22839_10_gram13_right 0 0 0 5 (188647729160825) true = box22839_10_gram21_right := by decide +kernel

private def box22839_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram21_left.bind (run row22839Orientation.signs 27 0xb054b460b0546052b4606540b06275326490b265b054605265403210649021303210a587a74360527351435140518531215065405310))).map Grid.toRows)
private def box22839_10_gram22_run0 : Option (Grid 12) := box22839_10_gram22_run0Rows.map Grid.ofRows
private theorem box22839_10_gram22_run0_eq : (box22839_10_gram21_left.bind (run row22839Orientation.signs 27 0xb054b460b0546052b4606540b06275326490b265b054605265403210649021303210a587a74360527351435140518531215065405310)) = box22839_10_gram22_run0 := by decide +kernel

private theorem box22839_10_gram22_run : box22839_10_gram21_left.bind (run row22839Orientation.signs 27 0xb054b460b0546052b4606540b06275326490b265b054605265403210649021303210a587a74360527351435140518531215065405310) = box22839_10_gram22_run0 :=
  box22839_10_gram22_run0_eq

private def box22839_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram22_run0 0 0 4 5 (106003509546343) false).map Grid.toRows)
private def box22839_10_gram22_left : Option (Grid 12) := box22839_10_gram22_leftRows.map Grid.ofRows
private theorem box22839_10_gram22_left_eq : splitChild? row22839Orientation.signs box22839_10_gram22_run0 0 0 4 5 (106003509546343) false = box22839_10_gram22_left := by decide +kernel

private def box22839_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram22_run0 0 0 4 5 (106003509546343) true).map Grid.toRows)
private def box22839_10_gram22_right : Option (Grid 12) := box22839_10_gram22_rightRows.map Grid.ofRows
private theorem box22839_10_gram22_right_eq : splitChild? row22839Orientation.signs box22839_10_gram22_run0 0 0 4 5 (106003509546343) true = box22839_10_gram22_right := by decide +kernel

private def box22839_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram22_left.bind (run row22839Orientation.signs 16 0x54baa5b6b460a6406540a6b5b054a054a051b460a574a154b054a74343514051))).map Grid.toRows)
private def box22839_10_gram23_run0 : Option (Grid 12) := box22839_10_gram23_run0Rows.map Grid.ofRows
private theorem box22839_10_gram23_run0_eq : (box22839_10_gram22_left.bind (run row22839Orientation.signs 16 0x54baa5b6b460a6406540a6b5b054a054a051b460a574a154b054a74343514051)) = box22839_10_gram23_run0 := by decide +kernel

private theorem box22839_10_gram23_run : box22839_10_gram22_left.bind (run row22839Orientation.signs 16 0x54baa5b6b460a6406540a6b5b054a054a051b460a574a154b054a74343514051) = box22839_10_gram23_run0 :=
  box22839_10_gram23_run0_eq

def box22839_10_gram23 : Tree 12 := .close 16 0x54baa5b6b460a6406540a6b5b054a054a051b460a574a154b054a74343514051
private theorem box22839_10_gram23_checked : box22839_10_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram23_run (by decide +kernel)

private def box22839_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram22_right.bind (run row22839Orientation.signs 32 0x8574854184bab8a4b8548541b46084bab4a88475b8a48574b854b0548541b46084bab854b054b46084bab854b05460526490b460654084bab895b054985360528571b960b4609540654084757154b0544051b460))).map Grid.toRows)
private def box22839_10_gram24_run0 : Option (Grid 12) := box22839_10_gram24_run0Rows.map Grid.ofRows
private theorem box22839_10_gram24_run0_eq : (box22839_10_gram22_right.bind (run row22839Orientation.signs 32 0x8574854184bab8a4b8548541b46084bab4a88475b8a48574b854b0548541b46084bab854b054b46084bab854b05460526490b460654084bab895b054985360528571b960b4609540654084757154b0544051b460)) = box22839_10_gram24_run0 := by decide +kernel

private def box22839_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram24_run0.bind (run row22839Orientation.signs 10 0x8574854184bab8a4b8548541b46084bab4a88475))).map Grid.toRows)
private def box22839_10_gram24_run32 : Option (Grid 12) := box22839_10_gram24_run32Rows.map Grid.ofRows
private theorem box22839_10_gram24_run32_eq : (box22839_10_gram24_run0.bind (run row22839Orientation.signs 10 0x8574854184bab8a4b8548541b46084bab4a88475)) = box22839_10_gram24_run32 := by decide +kernel

private theorem box22839_10_gram24_run : box22839_10_gram22_right.bind (run row22839Orientation.signs 42 0x8574854184bab8a4b8548541b46084bab4a88475b8a48574b854b0548541b46084bab854b054b46084bab854b05460526490b460654084bab895b054985360528571b960b4609540654084757154b0544051b460) = box22839_10_gram24_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x8574854184bab8a4b8548541b46084bab4a88475b8a48574b854b0548541b46084bab854b054b46084bab854b05460526490b460654084bab895b054985360528571b960b4609540654084757154b0544051b460 box22839_10_gram24_run0_eq (box22839_10_gram24_run32_eq)

def box22839_10_gram24 : Tree 12 := .close 42 0x8574854184bab8a4b8548541b46084bab4a88475b8a48574b854b0548541b46084bab854b054b46084bab854b05460526490b460654084bab895b054985360528571b960b4609540654084757154b0544051b460
private theorem box22839_10_gram24_checked : box22839_10_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram24_run (by decide +kernel)

def box22839_10_gram22 : Tree 12 := .split 27 0xb054b460b0546052b4606540b06275326490b265b054605265403210649021303210a587a74360527351435140518531215065405310 4 5 (106003509546343) box22839_10_gram23 box22839_10_gram24
private theorem box22839_10_gram22_checked : box22839_10_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram22_run box22839_10_gram22_left_eq box22839_10_gram22_right_eq box22839_10_gram23_checked box22839_10_gram24_checked

private def box22839_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram21_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_10_gram25_run0 : Option (Grid 12) := box22839_10_gram25_run0Rows.map Grid.ofRows
private theorem box22839_10_gram25_run0_eq : (box22839_10_gram21_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_10_gram25_run0 := by decide +kernel

private theorem box22839_10_gram25_run : box22839_10_gram21_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_10_gram25_run0 :=
  box22839_10_gram25_run0_eq

private def box22839_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram25_run0 0 0 4 5 (106003509546343) false).map Grid.toRows)
private def box22839_10_gram25_left : Option (Grid 12) := box22839_10_gram25_leftRows.map Grid.ofRows
private theorem box22839_10_gram25_left_eq : splitChild? row22839Orientation.signs box22839_10_gram25_run0 0 0 4 5 (106003509546343) false = box22839_10_gram25_left := by decide +kernel

private def box22839_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram25_run0 0 0 4 5 (106003509546343) true).map Grid.toRows)
private def box22839_10_gram25_right : Option (Grid 12) := box22839_10_gram25_rightRows.map Grid.ofRows
private theorem box22839_10_gram25_right_eq : splitChild? row22839Orientation.signs box22839_10_gram25_run0 0 0 4 5 (106003509546343) true = box22839_10_gram25_right := by decide +kernel

private def box22839_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram25_left.bind (run row22839Orientation.signs 3 0xa587a7434351))).map Grid.toRows)
private def box22839_10_gram26_run0 : Option (Grid 12) := box22839_10_gram26_run0Rows.map Grid.ofRows
private theorem box22839_10_gram26_run0_eq : (box22839_10_gram25_left.bind (run row22839Orientation.signs 3 0xa587a7434351)) = box22839_10_gram26_run0 := by decide +kernel

private theorem box22839_10_gram26_run : box22839_10_gram25_left.bind (run row22839Orientation.signs 3 0xa587a7434351) = box22839_10_gram26_run0 :=
  box22839_10_gram26_run0_eq

private def box22839_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram26_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram26_left : Option (Grid 12) := box22839_10_gram26_leftRows.map Grid.ofRows
private theorem box22839_10_gram26_left_eq : splitChild? row22839Orientation.signs box22839_10_gram26_run0 0 0 0 5 (198249703637799) false = box22839_10_gram26_left := by decide +kernel

private def box22839_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram26_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram26_right : Option (Grid 12) := box22839_10_gram26_rightRows.map Grid.ofRows
private theorem box22839_10_gram26_right_eq : splitChild? row22839Orientation.signs box22839_10_gram26_run0 0 0 0 5 (198249703637799) true = box22839_10_gram26_right := by decide +kernel

private def box22839_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram26_left.bind (run row22839Orientation.signs 32 0x6054605264906450654065baa5b6a6b56052a64065baa5b6a6b5a054a6406540a5b6a6b5a674a574a754a0546052764275326490425065403210a5744253a743a043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_10_gram27_run0 : Option (Grid 12) := box22839_10_gram27_run0Rows.map Grid.ofRows
private theorem box22839_10_gram27_run0_eq : (box22839_10_gram26_left.bind (run row22839Orientation.signs 32 0x6054605264906450654065baa5b6a6b56052a64065baa5b6a6b5a054a6406540a5b6a6b5a674a574a754a0546052764275326490425065403210a5744253a743a043605275327351435140513250215065405310)) = box22839_10_gram27_run0 := by decide +kernel

private def box22839_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram27_run0.bind (run row22839Orientation.signs 10 0x6054605264906450654065baa5b6a6b56052a640))).map Grid.toRows)
private def box22839_10_gram27_run32 : Option (Grid 12) := box22839_10_gram27_run32Rows.map Grid.ofRows
private theorem box22839_10_gram27_run32_eq : (box22839_10_gram27_run0.bind (run row22839Orientation.signs 10 0x6054605264906450654065baa5b6a6b56052a640)) = box22839_10_gram27_run32 := by decide +kernel

private theorem box22839_10_gram27_run : box22839_10_gram26_left.bind (run row22839Orientation.signs 42 0x6054605264906450654065baa5b6a6b56052a64065baa5b6a6b5a054a6406540a5b6a6b5a674a574a754a0546052764275326490425065403210a5744253a743a043605275327351435140513250215065405310) = box22839_10_gram27_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x6054605264906450654065baa5b6a6b56052a64065baa5b6a6b5a054a6406540a5b6a6b5a674a574a754a0546052764275326490425065403210a5744253a743a043605275327351435140513250215065405310 box22839_10_gram27_run0_eq (box22839_10_gram27_run32_eq)

def box22839_10_gram27 : Tree 12 := .close 42 0x6054605264906450654065baa5b6a6b56052a64065baa5b6a6b5a054a6406540a5b6a6b5a674a574a754a0546052764275326490425065403210a5744253a743a043605275327351435140513250215065405310
private theorem box22839_10_gram27_checked : box22839_10_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram27_run (by decide +kernel)

private def box22839_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram26_right.bind (run row22839Orientation.signs 16 0xa574753232102153605265403210a587a0436052753240513250215065405310))).map Grid.toRows)
private def box22839_10_gram28_run0 : Option (Grid 12) := box22839_10_gram28_run0Rows.map Grid.ofRows
private theorem box22839_10_gram28_run0_eq : (box22839_10_gram26_right.bind (run row22839Orientation.signs 16 0xa574753232102153605265403210a587a0436052753240513250215065405310)) = box22839_10_gram28_run0 := by decide +kernel

private theorem box22839_10_gram28_run : box22839_10_gram26_right.bind (run row22839Orientation.signs 16 0xa574753232102153605265403210a587a0436052753240513250215065405310) = box22839_10_gram28_run0 :=
  box22839_10_gram28_run0_eq

private def box22839_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram28_run0 0 0 4 5 (100474557464486) false).map Grid.toRows)
private def box22839_10_gram28_left : Option (Grid 12) := box22839_10_gram28_leftRows.map Grid.ofRows
private theorem box22839_10_gram28_left_eq : splitChild? row22839Orientation.signs box22839_10_gram28_run0 0 0 4 5 (100474557464486) false = box22839_10_gram28_left := by decide +kernel

private def box22839_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram28_run0 0 0 4 5 (100474557464486) true).map Grid.toRows)
private def box22839_10_gram28_right : Option (Grid 12) := box22839_10_gram28_rightRows.map Grid.ofRows
private theorem box22839_10_gram28_right_eq : splitChild? row22839Orientation.signs box22839_10_gram28_run0 0 0 4 5 (100474557464486) true = box22839_10_gram28_right := by decide +kernel

private def box22839_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram28_left.bind (run row22839Orientation.signs 25 0x64936352645065baa5b6a6b56052a6406540a5b6a6b5a674a054764264906540a574a7544253a74390436052435140516540))).map Grid.toRows)
private def box22839_10_gram29_run0 : Option (Grid 12) := box22839_10_gram29_run0Rows.map Grid.ofRows
private theorem box22839_10_gram29_run0_eq : (box22839_10_gram28_left.bind (run row22839Orientation.signs 25 0x64936352645065baa5b6a6b56052a6406540a5b6a6b5a674a054764264906540a574a7544253a74390436052435140516540)) = box22839_10_gram29_run0 := by decide +kernel

private theorem box22839_10_gram29_run : box22839_10_gram28_left.bind (run row22839Orientation.signs 25 0x64936352645065baa5b6a6b56052a6406540a5b6a6b5a674a054764264906540a574a7544253a74390436052435140516540) = box22839_10_gram29_run0 :=
  box22839_10_gram29_run0_eq

def box22839_10_gram29 : Tree 12 := .close 25 0x64936352645065baa5b6a6b56052a6406540a5b6a6b5a674a054764264906540a574a7544253a74390436052435140516540
private theorem box22839_10_gram29_checked : box22839_10_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram29_run (by decide +kernel)

private def box22839_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram28_right.bind (run row22839Orientation.signs 24 0x54bab460b054b4a5a5b6a6b5a574a754a5b6a6b5a6406540a574a054a74360526540a574735460524351405164906540))).map Grid.toRows)
private def box22839_10_gram30_run0 : Option (Grid 12) := box22839_10_gram30_run0Rows.map Grid.ofRows
private theorem box22839_10_gram30_run0_eq : (box22839_10_gram28_right.bind (run row22839Orientation.signs 24 0x54bab460b054b4a5a5b6a6b5a574a754a5b6a6b5a6406540a574a054a74360526540a574735460524351405164906540)) = box22839_10_gram30_run0 := by decide +kernel

private theorem box22839_10_gram30_run : box22839_10_gram28_right.bind (run row22839Orientation.signs 24 0x54bab460b054b4a5a5b6a6b5a574a754a5b6a6b5a6406540a574a054a74360526540a574735460524351405164906540) = box22839_10_gram30_run0 :=
  box22839_10_gram30_run0_eq

def box22839_10_gram30 : Tree 12 := .close 24 0x54bab460b054b4a5a5b6a6b5a574a754a5b6a6b5a6406540a574a054a74360526540a574735460524351405164906540
private theorem box22839_10_gram30_checked : box22839_10_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram30_run (by decide +kernel)

def box22839_10_gram28 : Tree 12 := .split 16 0xa574753232102153605265403210a587a0436052753240513250215065405310 4 5 (100474557464486) box22839_10_gram29 box22839_10_gram30
private theorem box22839_10_gram28_checked : box22839_10_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram28_run box22839_10_gram28_left_eq box22839_10_gram28_right_eq box22839_10_gram29_checked box22839_10_gram30_checked

def box22839_10_gram26 : Tree 12 := .split 3 0xa587a7434351 0 5 (198249703637799) box22839_10_gram27 box22839_10_gram28
private theorem box22839_10_gram26_checked : box22839_10_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram26_run box22839_10_gram26_left_eq box22839_10_gram26_right_eq box22839_10_gram27_checked box22839_10_gram28_checked

private theorem box22839_10_gram31_run : box22839_10_gram25_right.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram25_right :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram25_right

private def box22839_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram25_right 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram31_left : Option (Grid 12) := box22839_10_gram31_leftRows.map Grid.ofRows
private theorem box22839_10_gram31_left_eq : splitChild? row22839Orientation.signs box22839_10_gram25_right 0 0 0 5 (198249703637799) false = box22839_10_gram31_left := by decide +kernel

private def box22839_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram25_right 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram31_right : Option (Grid 12) := box22839_10_gram31_rightRows.map Grid.ofRows
private theorem box22839_10_gram31_right_eq : splitChild? row22839Orientation.signs box22839_10_gram25_right 0 0 0 5 (198249703637799) true = box22839_10_gram31_right := by decide +kernel

private def box22839_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram31_left.bind (run row22839Orientation.signs 23 0xb265b0626540b9a6b26560526540753264903210a587a743a0436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_10_gram32_run0 : Option (Grid 12) := box22839_10_gram32_run0Rows.map Grid.ofRows
private theorem box22839_10_gram32_run0_eq : (box22839_10_gram31_left.bind (run row22839Orientation.signs 23 0xb265b0626540b9a6b26560526540753264903210a587a743a0436052753273514351405185313250215065405310)) = box22839_10_gram32_run0 := by decide +kernel

private theorem box22839_10_gram32_run : box22839_10_gram31_left.bind (run row22839Orientation.signs 23 0xb265b0626540b9a6b26560526540753264903210a587a743a0436052753273514351405185313250215065405310) = box22839_10_gram32_run0 :=
  box22839_10_gram32_run0_eq

private def box22839_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram32_run0 0 0 4 5 (111532461628200) false).map Grid.toRows)
private def box22839_10_gram32_left : Option (Grid 12) := box22839_10_gram32_leftRows.map Grid.ofRows
private theorem box22839_10_gram32_left_eq : splitChild? row22839Orientation.signs box22839_10_gram32_run0 0 0 4 5 (111532461628200) false = box22839_10_gram32_left := by decide +kernel

private def box22839_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram32_run0 0 0 4 5 (111532461628200) true).map Grid.toRows)
private def box22839_10_gram32_right : Option (Grid 12) := box22839_10_gram32_rightRows.map Grid.ofRows
private theorem box22839_10_gram32_right_eq : splitChild? row22839Orientation.signs box22839_10_gram32_run0 0 0 4 5 (111532461628200) true = box22839_10_gram32_right := by decide +kernel

private def box22839_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram32_left.bind (run row22839Orientation.signs 32 0xa4b5b485b475a5b485b4b8a4b7a4b7548541b4a0b46084bab895b795b0a49754b054a0549853b74385716490b960b46095408475a574b3547154b054a743b062605243514051b4606540))).map Grid.toRows)
private def box22839_10_gram33_run0 : Option (Grid 12) := box22839_10_gram33_run0Rows.map Grid.ofRows
private theorem box22839_10_gram33_run0_eq : (box22839_10_gram32_left.bind (run row22839Orientation.signs 32 0xa4b5b485b475a5b485b4b8a4b7a4b7548541b4a0b46084bab895b795b0a49754b054a0549853b74385716490b960b46095408475a574b3547154b054a743b062605243514051b4606540)) = box22839_10_gram33_run0 := by decide +kernel

private def box22839_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram33_run0.bind (run row22839Orientation.signs 5 0xa4b5b485b475a5b485b4))).map Grid.toRows)
private def box22839_10_gram33_run32 : Option (Grid 12) := box22839_10_gram33_run32Rows.map Grid.ofRows
private theorem box22839_10_gram33_run32_eq : (box22839_10_gram33_run0.bind (run row22839Orientation.signs 5 0xa4b5b485b475a5b485b4)) = box22839_10_gram33_run32 := by decide +kernel

private theorem box22839_10_gram33_run : box22839_10_gram32_left.bind (run row22839Orientation.signs 37 0xa4b5b485b475a5b485b4b8a4b7a4b7548541b4a0b46084bab895b795b0a49754b054a0549853b74385716490b960b46095408475a574b3547154b054a743b062605243514051b4606540) = box22839_10_gram33_run32 :=
  run_from_eq row22839Orientation.signs 32 5 0xa4b5b485b475a5b485b4b8a4b7a4b7548541b4a0b46084bab895b795b0a49754b054a0549853b74385716490b960b46095408475a574b3547154b054a743b062605243514051b4606540 box22839_10_gram33_run0_eq (box22839_10_gram33_run32_eq)

def box22839_10_gram33 : Tree 12 := .close 37 0xa4b5b485b475a5b485b4b8a4b7a4b7548541b4a0b46084bab895b795b0a49754b054a0549853b74385716490b960b46095408475a574b3547154b054a743b062605243514051b4606540
private theorem box22839_10_gram33_checked : box22839_10_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram33_run (by decide +kernel)

private def box22839_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram32_right.bind (run row22839Orientation.signs 20 0x84ba8475b8a4b8548541b46084bab895b05498538571b960b460954084757154b054b0624051b460))).map Grid.toRows)
private def box22839_10_gram34_run0 : Option (Grid 12) := box22839_10_gram34_run0Rows.map Grid.ofRows
private theorem box22839_10_gram34_run0_eq : (box22839_10_gram32_right.bind (run row22839Orientation.signs 20 0x84ba8475b8a4b8548541b46084bab895b05498538571b960b460954084757154b054b0624051b460)) = box22839_10_gram34_run0 := by decide +kernel

private theorem box22839_10_gram34_run : box22839_10_gram32_right.bind (run row22839Orientation.signs 20 0x84ba8475b8a4b8548541b46084bab895b05498538571b960b460954084757154b054b0624051b460) = box22839_10_gram34_run0 :=
  box22839_10_gram34_run0_eq

def box22839_10_gram34 : Tree 12 := .close 20 0x84ba8475b8a4b8548541b46084bab895b05498538571b960b460954084757154b054b0624051b460
private theorem box22839_10_gram34_checked : box22839_10_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram34_run (by decide +kernel)

def box22839_10_gram32 : Tree 12 := .split 23 0xb265b0626540b9a6b26560526540753264903210a587a743a0436052753273514351405185313250215065405310 4 5 (111532461628200) box22839_10_gram33 box22839_10_gram34
private theorem box22839_10_gram32_checked : box22839_10_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram32_run box22839_10_gram32_left_eq box22839_10_gram32_right_eq box22839_10_gram33_checked box22839_10_gram34_checked

private def box22839_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram31_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_10_gram35_run0 : Option (Grid 12) := box22839_10_gram35_run0Rows.map Grid.ofRows
private theorem box22839_10_gram35_run0_eq : (box22839_10_gram31_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_10_gram35_run0 := by decide +kernel

private theorem box22839_10_gram35_run : box22839_10_gram31_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_10_gram35_run0 :=
  box22839_10_gram35_run0_eq

private def box22839_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram35_run0 0 0 4 5 (111532461628200) false).map Grid.toRows)
private def box22839_10_gram35_left : Option (Grid 12) := box22839_10_gram35_leftRows.map Grid.ofRows
private theorem box22839_10_gram35_left_eq : splitChild? row22839Orientation.signs box22839_10_gram35_run0 0 0 4 5 (111532461628200) false = box22839_10_gram35_left := by decide +kernel

private def box22839_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram35_run0 0 0 4 5 (111532461628200) true).map Grid.toRows)
private def box22839_10_gram35_right : Option (Grid 12) := box22839_10_gram35_rightRows.map Grid.ofRows
private theorem box22839_10_gram35_right_eq : splitChild? row22839Orientation.signs box22839_10_gram35_run0 0 0 4 5 (111532461628200) true = box22839_10_gram35_right := by decide +kernel

private theorem box22839_10_gram36_run : box22839_10_gram35_left.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram35_left :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram35_left

private def box22839_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram35_left 0 0 0 5 (203050690876286) false).map Grid.toRows)
private def box22839_10_gram36_left : Option (Grid 12) := box22839_10_gram36_leftRows.map Grid.ofRows
private theorem box22839_10_gram36_left_eq : splitChild? row22839Orientation.signs box22839_10_gram35_left 0 0 0 5 (203050690876286) false = box22839_10_gram36_left := by decide +kernel

private def box22839_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram35_left 0 0 0 5 (203050690876286) true).map Grid.toRows)
private def box22839_10_gram36_right : Option (Grid 12) := box22839_10_gram36_rightRows.map Grid.ofRows
private theorem box22839_10_gram36_right_eq : splitChild? row22839Orientation.signs box22839_10_gram35_left 0 0 0 5 (203050690876286) true = box22839_10_gram36_right := by decide +kernel

private def box22839_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram36_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5b465605265baa5b6a6b5a674a574a75475326540a5b6a6b5a784a674a574a7436052764264904250654084303210a58773548053a74390436052853275328032827173514351405185313250215065405310))).map Grid.toRows)
private def box22839_10_gram37_run0 : Option (Grid 12) := box22839_10_gram37_run0Rows.map Grid.ofRows
private theorem box22839_10_gram37_run0_eq : (box22839_10_gram36_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5b465605265baa5b6a6b5a674a574a75475326540a5b6a6b5a784a674a574a7436052764264904250654084303210a58773548053a74390436052853275328032827173514351405185313250215065405310)) = box22839_10_gram37_run0 := by decide +kernel

private def box22839_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram37_run0.bind (run row22839Orientation.signs 12 0x409664b5b4a5b465605265baa5b6a6b5a674a574a7547532))).map Grid.toRows)
private def box22839_10_gram37_run32 : Option (Grid 12) := box22839_10_gram37_run32Rows.map Grid.ofRows
private theorem box22839_10_gram37_run32_eq : (box22839_10_gram37_run0.bind (run row22839Orientation.signs 12 0x409664b5b4a5b465605265baa5b6a6b5a674a574a7547532)) = box22839_10_gram37_run32 := by decide +kernel

private theorem box22839_10_gram37_run : box22839_10_gram36_left.bind (run row22839Orientation.signs 44 0x409664b5b4a5b465605265baa5b6a6b5a674a574a75475326540a5b6a6b5a784a674a574a7436052764264904250654084303210a58773548053a74390436052853275328032827173514351405185313250215065405310) = box22839_10_gram37_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x409664b5b4a5b465605265baa5b6a6b5a674a574a75475326540a5b6a6b5a784a674a574a7436052764264904250654084303210a58773548053a74390436052853275328032827173514351405185313250215065405310 box22839_10_gram37_run0_eq (box22839_10_gram37_run32_eq)

def box22839_10_gram37 : Tree 12 := .close 44 0x409664b5b4a5b465605265baa5b6a6b5a674a574a75475326540a5b6a6b5a784a674a574a7436052764264904250654084303210a58773548053a74390436052853275328032827173514351405185313250215065405310
private theorem box22839_10_gram37_checked : box22839_10_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram37_run (by decide +kernel)

private def box22839_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram36_right.bind (run row22839Orientation.signs 26 0x80438042824084bab895985385328271b960b460b0957154b0544253b04364903210b9a6b495b354954390434351405121505310))).map Grid.toRows)
private def box22839_10_gram38_run0 : Option (Grid 12) := box22839_10_gram38_run0Rows.map Grid.ofRows
private theorem box22839_10_gram38_run0_eq : (box22839_10_gram36_right.bind (run row22839Orientation.signs 26 0x80438042824084bab895985385328271b960b460b0957154b0544253b04364903210b9a6b495b354954390434351405121505310)) = box22839_10_gram38_run0 := by decide +kernel

private theorem box22839_10_gram38_run : box22839_10_gram36_right.bind (run row22839Orientation.signs 26 0x80438042824084bab895985385328271b960b460b0957154b0544253b04364903210b9a6b495b354954390434351405121505310) = box22839_10_gram38_run0 :=
  box22839_10_gram38_run0_eq

def box22839_10_gram38 : Tree 12 := .close 26 0x80438042824084bab895985385328271b960b460b0957154b0544253b04364903210b9a6b495b354954390434351405121505310
private theorem box22839_10_gram38_checked : box22839_10_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram38_run (by decide +kernel)

def box22839_10_gram36 : Tree 12 := .split 0 0x0 0 5 (203050690876286) box22839_10_gram37 box22839_10_gram38
private theorem box22839_10_gram36_checked : box22839_10_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram36_run box22839_10_gram36_left_eq box22839_10_gram36_right_eq box22839_10_gram37_checked box22839_10_gram38_checked

private def box22839_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram35_right.bind (run row22839Orientation.signs 5 0xb354b9a6b49595434351))).map Grid.toRows)
private def box22839_10_gram39_run0 : Option (Grid 12) := box22839_10_gram39_run0Rows.map Grid.ofRows
private theorem box22839_10_gram39_run0_eq : (box22839_10_gram35_right.bind (run row22839Orientation.signs 5 0xb354b9a6b49595434351)) = box22839_10_gram39_run0 := by decide +kernel

private theorem box22839_10_gram39_run : box22839_10_gram35_right.bind (run row22839Orientation.signs 5 0xb354b9a6b49595434351) = box22839_10_gram39_run0 :=
  box22839_10_gram39_run0_eq

private def box22839_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram39_run0 0 0 0 5 (203050690876286) false).map Grid.toRows)
private def box22839_10_gram39_left : Option (Grid 12) := box22839_10_gram39_leftRows.map Grid.ofRows
private theorem box22839_10_gram39_left_eq : splitChild? row22839Orientation.signs box22839_10_gram39_run0 0 0 0 5 (203050690876286) false = box22839_10_gram39_left := by decide +kernel

private def box22839_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram39_run0 0 0 0 5 (203050690876286) true).map Grid.toRows)
private def box22839_10_gram39_right : Option (Grid 12) := box22839_10_gram39_rightRows.map Grid.ofRows
private theorem box22839_10_gram39_right_eq : splitChild? row22839Orientation.signs box22839_10_gram39_run0 0 0 0 5 (203050690876286) true = box22839_10_gram39_right := by decide +kernel

private def box22839_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram39_left.bind (run row22839Orientation.signs 22 0x82538543824384bab8959853425385328271b960b460b0549543b04360524351405185313250215065405310))).map Grid.toRows)
private def box22839_10_gram40_run0 : Option (Grid 12) := box22839_10_gram40_run0Rows.map Grid.ofRows
private theorem box22839_10_gram40_run0_eq : (box22839_10_gram39_left.bind (run row22839Orientation.signs 22 0x82538543824384bab8959853425385328271b960b460b0549543b04360524351405185313250215065405310)) = box22839_10_gram40_run0 := by decide +kernel

private theorem box22839_10_gram40_run : box22839_10_gram39_left.bind (run row22839Orientation.signs 22 0x82538543824384bab8959853425385328271b960b460b0549543b04360524351405185313250215065405310) = box22839_10_gram40_run0 :=
  box22839_10_gram40_run0_eq

def box22839_10_gram40 : Tree 12 := .close 22 0x82538543824384bab8959853425385328271b960b460b0549543b04360524351405185313250215065405310
private theorem box22839_10_gram40_checked : box22839_10_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram40_run (by decide +kernel)

private def box22839_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram39_right.bind (run row22839Orientation.signs 21 0x80438042824084bab8959853425385328271b960b4603210b0957154b0549543b0434351405121505310))).map Grid.toRows)
private def box22839_10_gram41_run0 : Option (Grid 12) := box22839_10_gram41_run0Rows.map Grid.ofRows
private theorem box22839_10_gram41_run0_eq : (box22839_10_gram39_right.bind (run row22839Orientation.signs 21 0x80438042824084bab8959853425385328271b960b4603210b0957154b0549543b0434351405121505310)) = box22839_10_gram41_run0 := by decide +kernel

private theorem box22839_10_gram41_run : box22839_10_gram39_right.bind (run row22839Orientation.signs 21 0x80438042824084bab8959853425385328271b960b4603210b0957154b0549543b0434351405121505310) = box22839_10_gram41_run0 :=
  box22839_10_gram41_run0_eq

def box22839_10_gram41 : Tree 12 := .close 21 0x80438042824084bab8959853425385328271b960b4603210b0957154b0549543b0434351405121505310
private theorem box22839_10_gram41_checked : box22839_10_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram41_run (by decide +kernel)

def box22839_10_gram39 : Tree 12 := .split 5 0xb354b9a6b49595434351 0 5 (203050690876286) box22839_10_gram40 box22839_10_gram41
private theorem box22839_10_gram39_checked : box22839_10_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram39_run box22839_10_gram39_left_eq box22839_10_gram39_right_eq box22839_10_gram40_checked box22839_10_gram41_checked

def box22839_10_gram35 : Tree 12 := .split 1 0x5310 4 5 (111532461628200) box22839_10_gram36 box22839_10_gram39
private theorem box22839_10_gram35_checked : box22839_10_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram35_run box22839_10_gram35_left_eq box22839_10_gram35_right_eq box22839_10_gram36_checked box22839_10_gram39_checked

def box22839_10_gram31 : Tree 12 := .split 0 0x0 0 5 (198249703637799) box22839_10_gram32 box22839_10_gram35
private theorem box22839_10_gram31_checked : box22839_10_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram31_run box22839_10_gram31_left_eq box22839_10_gram31_right_eq box22839_10_gram32_checked box22839_10_gram35_checked

def box22839_10_gram25 : Tree 12 := .split 2 0x64904051 4 5 (106003509546343) box22839_10_gram26 box22839_10_gram31
private theorem box22839_10_gram25_checked : box22839_10_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram25_run box22839_10_gram25_left_eq box22839_10_gram25_right_eq box22839_10_gram26_checked box22839_10_gram31_checked

def box22839_10_gram21 : Tree 12 := .split 0 0x0 0 5 (188647729160825) box22839_10_gram22 box22839_10_gram25
private theorem box22839_10_gram21_checked : box22839_10_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram21_run box22839_10_gram21_left_eq box22839_10_gram21_right_eq box22839_10_gram22_checked box22839_10_gram25_checked

def box22839_10_gram13 : Tree 12 := .split 0 0x0 4 5 (94945605382629) box22839_10_gram14 box22839_10_gram21
private theorem box22839_10_gram13_checked : box22839_10_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram13_run box22839_10_gram13_left_eq box22839_10_gram13_right_eq box22839_10_gram14_checked box22839_10_gram21_checked

def box22839_10_gram11 : Tree 12 := .split 0 0x0 0 5 (169443780206877) box22839_10_gram12 box22839_10_gram13
private theorem box22839_10_gram11_checked : box22839_10_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram11_run box22839_10_gram11_left_eq box22839_10_gram11_right_eq box22839_10_gram12_checked box22839_10_gram13_checked

def box22839_10_gram1 : Tree 12 := .split 8 0x75322130321021532130321021539541 4 5 (72829797055200) box22839_10_gram2 box22839_10_gram11
theorem box22839_10_gram1_checked : box22839_10_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram1_run box22839_10_gram1_left_eq box22839_10_gram1_right_eq box22839_10_gram2_checked box22839_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
