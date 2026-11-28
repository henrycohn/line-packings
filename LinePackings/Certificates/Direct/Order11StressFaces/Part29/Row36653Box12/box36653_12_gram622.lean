module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram546_right.bind (run row36653Orientation.signs 4 0x4380326060834083))).map Grid.toRows)
private def box36653_12_gram622_run0 : Option (Grid 11) := box36653_12_gram622_run0Rows.map Grid.ofRows
private theorem box36653_12_gram622_run0_eq : (box36653_12_gram546_right.bind (run row36653Orientation.signs 4 0x4380326060834083)) = box36653_12_gram622_run0 := by decide +kernel

private theorem box36653_12_gram622_run : box36653_12_gram546_right.bind (run row36653Orientation.signs 4 0x4380326060834083) = box36653_12_gram622_run0 :=
  box36653_12_gram622_run0_eq

private def box36653_12_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram622_run0 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram622_left : Option (Grid 11) := box36653_12_gram622_leftRows.map Grid.ofRows
private theorem box36653_12_gram622_left_eq : splitChild? row36653Orientation.signs box36653_12_gram622_run0 0 0 5 8 (-50680265935301) false = box36653_12_gram622_left := by decide +kernel

private def box36653_12_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram622_run0 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram622_right : Option (Grid 11) := box36653_12_gram622_rightRows.map Grid.ofRows
private theorem box36653_12_gram622_right_eq : splitChild? row36653Orientation.signs box36653_12_gram622_run0 0 0 5 8 (-50680265935301) true = box36653_12_gram622_right := by decide +kernel

private def box36653_12_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram622_left.bind (run row36653Orientation.signs 2 0x60526580))).map Grid.toRows)
private def box36653_12_gram623_run0 : Option (Grid 11) := box36653_12_gram623_run0Rows.map Grid.ofRows
private theorem box36653_12_gram623_run0_eq : (box36653_12_gram622_left.bind (run row36653Orientation.signs 2 0x60526580)) = box36653_12_gram623_run0 := by decide +kernel

private theorem box36653_12_gram623_run : box36653_12_gram622_left.bind (run row36653Orientation.signs 2 0x60526580) = box36653_12_gram623_run0 :=
  box36653_12_gram623_run0_eq

private def box36653_12_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram623_run0 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram623_left : Option (Grid 11) := box36653_12_gram623_leftRows.map Grid.ofRows
private theorem box36653_12_gram623_left_eq : splitChild? row36653Orientation.signs box36653_12_gram623_run0 0 0 0 5 (174951694146125) false = box36653_12_gram623_left := by decide +kernel

private def box36653_12_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram623_run0 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram623_right : Option (Grid 11) := box36653_12_gram623_rightRows.map Grid.ofRows
private theorem box36653_12_gram623_right_eq : splitChild? row36653Orientation.signs box36653_12_gram623_run0 0 0 0 5 (174951694146125) true = box36653_12_gram623_right := by decide +kernel

private def box36653_12_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram623_left.bind (run row36653Orientation.signs 8 0x61844083605253606430813065206120605240514380652031205410408360522150534065205320))).map Grid.toRows)
private def box36653_12_gram624_run0 : Option (Grid 11) := box36653_12_gram624_run0Rows.map Grid.ofRows
private theorem box36653_12_gram624_run0_eq : (box36653_12_gram623_left.bind (run row36653Orientation.signs 8 0x61844083605253606430813065206120605240514380652031205410408360522150534065205320)) = box36653_12_gram624_run0 := by decide +kernel

private def box36653_12_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram624_run0.bind (run row36653Orientation.signs 8 0x618440836052536064308130652061206052405143806520))).map Grid.toRows)
private def box36653_12_gram624_run8 : Option (Grid 11) := box36653_12_gram624_run8Rows.map Grid.ofRows
private theorem box36653_12_gram624_run8_eq : (box36653_12_gram624_run0.bind (run row36653Orientation.signs 8 0x618440836052536064308130652061206052405143806520)) = box36653_12_gram624_run8 := by decide +kernel

private def box36653_12_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram624_run8.bind (run row36653Orientation.signs 4 0x6184408360525360))).map Grid.toRows)
private def box36653_12_gram624_run16 : Option (Grid 11) := box36653_12_gram624_run16Rows.map Grid.ofRows
private theorem box36653_12_gram624_run16_eq : (box36653_12_gram624_run8.bind (run row36653Orientation.signs 4 0x6184408360525360)) = box36653_12_gram624_run16 := by decide +kernel

private theorem box36653_12_gram624_run : box36653_12_gram623_left.bind (run row36653Orientation.signs 20 0x61844083605253606430813065206120605240514380652031205410408360522150534065205320) = box36653_12_gram624_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61844083605253606430813065206120605240514380652031205410408360522150534065205320 box36653_12_gram624_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x618440836052536064308130652061206052405143806520 box36653_12_gram624_run8_eq (box36653_12_gram624_run16_eq))

private def box36653_12_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram624_run16 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram624_left : Option (Grid 11) := box36653_12_gram624_leftRows.map Grid.ofRows
private theorem box36653_12_gram624_left_eq : splitChild? row36653Orientation.signs box36653_12_gram624_run16 0 0 0 8 (174951694146125) false = box36653_12_gram624_left := by decide +kernel

private def box36653_12_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram624_run16 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram624_right : Option (Grid 11) := box36653_12_gram624_rightRows.map Grid.ofRows
private theorem box36653_12_gram624_right_eq : splitChild? row36653Orientation.signs box36653_12_gram624_run16 0 0 0 8 (174951694146125) true = box36653_12_gram624_right := by decide +kernel

private def box36653_12_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram624_left.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380541053a8a38461844083643143803180))).map Grid.toRows)
private def box36653_12_gram625_run0 : Option (Grid 11) := box36653_12_gram625_run0Rows.map Grid.ofRows
private theorem box36653_12_gram625_run0_eq : (box36653_12_gram624_left.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380541053a8a38461844083643143803180)) = box36653_12_gram625_run0 := by decide +kernel

private def box36653_12_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram625_run0.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380))).map Grid.toRows)
private def box36653_12_gram625_run8 : Option (Grid 11) := box36653_12_gram625_run8Rows.map Grid.ofRows
private theorem box36653_12_gram625_run8_eq : (box36653_12_gram625_run0.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380)) = box36653_12_gram625_run8 := by decide +kernel

private def box36653_12_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram625_run8.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261))).map Grid.toRows)
private def box36653_12_gram625_run16 : Option (Grid 11) := box36653_12_gram625_run16Rows.map Grid.ofRows
private theorem box36653_12_gram625_run16_eq : (box36653_12_gram625_run8.bind (run row36653Orientation.signs 8 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261)) = box36653_12_gram625_run16 := by decide +kernel

private def box36653_12_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram625_run16.bind (run row36653Orientation.signs 8 0x316553a465843164635464536153614354314360))).map Grid.toRows)
private def box36653_12_gram625_run24 : Option (Grid 11) := box36653_12_gram625_run24Rows.map Grid.ofRows
private theorem box36653_12_gram625_run24_eq : (box36653_12_gram625_run16.bind (run row36653Orientation.signs 8 0x316553a465843164635464536153614354314360)) = box36653_12_gram625_run24 := by decide +kernel

private def box36653_12_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram625_run24.bind (run row36653Orientation.signs 2 0x316553a4))).map Grid.toRows)
private def box36653_12_gram625_run32 : Option (Grid 11) := box36653_12_gram625_run32Rows.map Grid.ofRows
private theorem box36653_12_gram625_run32_eq : (box36653_12_gram625_run24.bind (run row36653Orientation.signs 2 0x316553a4)) = box36653_12_gram625_run32 := by decide +kernel

private theorem box36653_12_gram625_run : box36653_12_gram624_left.bind (run row36653Orientation.signs 34 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380541053a8a38461844083643143803180) = box36653_12_gram625_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380541053a8a38461844083643143803180 box36653_12_gram625_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380 box36653_12_gram625_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261 box36653_12_gram625_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x316553a465843164635464536153614354314360 box36653_12_gram625_run24_eq (box36653_12_gram625_run32_eq))))

def box36653_12_gram625 : Tree 11 := .close 34 0x316553a46584316463546453615361435431436031606520532053a8a354614360523261405165315431316053a8a35461434380541053a8a38461844083643143803180
private theorem box36653_12_gram625_checked : box36653_12_gram625.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram624_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram625_run (by decide +kernel)

private def box36653_12_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram624_right.bind (run row36653Orientation.signs 8 0x60416120406361436052643165804380318081508130))).map Grid.toRows)
private def box36653_12_gram626_run0 : Option (Grid 11) := box36653_12_gram626_run0Rows.map Grid.ofRows
private theorem box36653_12_gram626_run0_eq : (box36653_12_gram624_right.bind (run row36653Orientation.signs 8 0x60416120406361436052643165804380318081508130)) = box36653_12_gram626_run0 := by decide +kernel

private def box36653_12_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram626_run0.bind (run row36653Orientation.signs 3 0x604161204063))).map Grid.toRows)
private def box36653_12_gram626_run8 : Option (Grid 11) := box36653_12_gram626_run8Rows.map Grid.ofRows
private theorem box36653_12_gram626_run8_eq : (box36653_12_gram626_run0.bind (run row36653Orientation.signs 3 0x604161204063)) = box36653_12_gram626_run8 := by decide +kernel

private theorem box36653_12_gram626_run : box36653_12_gram624_right.bind (run row36653Orientation.signs 11 0x60416120406361436052643165804380318081508130) = box36653_12_gram626_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60416120406361436052643165804380318081508130 box36653_12_gram626_run0_eq (box36653_12_gram626_run8_eq)

def box36653_12_gram626 : Tree 11 := .close 11 0x60416120406361436052643165804380318081508130
private theorem box36653_12_gram626_checked : box36653_12_gram626.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram624_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram626_run (by decide +kernel)

def box36653_12_gram624 : Tree 11 := .split 20 0x61844083605253606430813065206120605240514380652031205410408360522150534065205320 0 8 (174951694146125) box36653_12_gram625 box36653_12_gram626
private theorem box36653_12_gram624_checked : box36653_12_gram624.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram623_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram624_run box36653_12_gram624_left_eq box36653_12_gram624_right_eq box36653_12_gram625_checked box36653_12_gram626_checked

private def box36653_12_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram623_right.bind (run row36653Orientation.signs 8 0x5041548664314380316065206120651061846052643081306520612031204085605240516580215065205410))).map Grid.toRows)
private def box36653_12_gram627_run0 : Option (Grid 11) := box36653_12_gram627_run0Rows.map Grid.ofRows
private theorem box36653_12_gram627_run0_eq : (box36653_12_gram623_right.bind (run row36653Orientation.signs 8 0x5041548664314380316065206120651061846052643081306520612031204085605240516580215065205410)) = box36653_12_gram627_run0 := by decide +kernel

private def box36653_12_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram627_run0.bind (run row36653Orientation.signs 8 0x50415486643143803160652061206510618460526430813065206120))).map Grid.toRows)
private def box36653_12_gram627_run8 : Option (Grid 11) := box36653_12_gram627_run8Rows.map Grid.ofRows
private theorem box36653_12_gram627_run8_eq : (box36653_12_gram627_run0.bind (run row36653Orientation.signs 8 0x50415486643143803160652061206510618460526430813065206120)) = box36653_12_gram627_run8 := by decide +kernel

private def box36653_12_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram627_run8.bind (run row36653Orientation.signs 6 0x504154866431438031606520))).map Grid.toRows)
private def box36653_12_gram627_run16 : Option (Grid 11) := box36653_12_gram627_run16Rows.map Grid.ofRows
private theorem box36653_12_gram627_run16_eq : (box36653_12_gram627_run8.bind (run row36653Orientation.signs 6 0x504154866431438031606520)) = box36653_12_gram627_run16 := by decide +kernel

private theorem box36653_12_gram627_run : box36653_12_gram623_right.bind (run row36653Orientation.signs 22 0x5041548664314380316065206120651061846052643081306520612031204085605240516580215065205410) = box36653_12_gram627_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5041548664314380316065206120651061846052643081306520612031204085605240516580215065205410 box36653_12_gram627_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50415486643143803160652061206510618460526430813065206120 box36653_12_gram627_run8_eq (box36653_12_gram627_run16_eq))

def box36653_12_gram627 : Tree 11 := .close 22 0x5041548664314380316065206120651061846052643081306520612031204085605240516580215065205410
private theorem box36653_12_gram627_checked : box36653_12_gram627.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram623_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram627_run (by decide +kernel)

def box36653_12_gram623 : Tree 11 := .split 2 0x60526580 0 5 (174951694146125) box36653_12_gram624 box36653_12_gram627
private theorem box36653_12_gram623_checked : box36653_12_gram623.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram622_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram623_run box36653_12_gram623_left_eq box36653_12_gram623_right_eq box36653_12_gram624_checked box36653_12_gram627_checked

private def box36653_12_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram622_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram628_run0 : Option (Grid 11) := box36653_12_gram628_run0Rows.map Grid.ofRows
private theorem box36653_12_gram628_run0_eq : (box36653_12_gram622_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram628_run0 := by decide +kernel

private theorem box36653_12_gram628_run : box36653_12_gram622_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram628_run0 :=
  box36653_12_gram628_run0_eq

private def box36653_12_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram628_run0 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram628_left : Option (Grid 11) := box36653_12_gram628_leftRows.map Grid.ofRows
private theorem box36653_12_gram628_left_eq : splitChild? row36653Orientation.signs box36653_12_gram628_run0 0 0 0 5 (174951694146125) false = box36653_12_gram628_left := by decide +kernel

private def box36653_12_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram628_run0 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram628_right : Option (Grid 11) := box36653_12_gram628_rightRows.map Grid.ofRows
private theorem box36653_12_gram628_right_eq : splitChild? row36653Orientation.signs box36653_12_gram628_run0 0 0 0 5 (174951694146125) true = box36653_12_gram628_right := by decide +kernel

private def box36653_12_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram628_left.bind (run row36653Orientation.signs 8 0x6184648340834385534054104385408340515340541043854083534081306120312054104051215053205410))).map Grid.toRows)
private def box36653_12_gram629_run0 : Option (Grid 11) := box36653_12_gram629_run0Rows.map Grid.ofRows
private theorem box36653_12_gram629_run0_eq : (box36653_12_gram628_left.bind (run row36653Orientation.signs 8 0x6184648340834385534054104385408340515340541043854083534081306120312054104051215053205410)) = box36653_12_gram629_run0 := by decide +kernel

private def box36653_12_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram629_run0.bind (run row36653Orientation.signs 8 0x61846483408343855340541043854083405153405410438540835340))).map Grid.toRows)
private def box36653_12_gram629_run8 : Option (Grid 11) := box36653_12_gram629_run8Rows.map Grid.ofRows
private theorem box36653_12_gram629_run8_eq : (box36653_12_gram629_run0.bind (run row36653Orientation.signs 8 0x61846483408343855340541043854083405153405410438540835340)) = box36653_12_gram629_run8 := by decide +kernel

private def box36653_12_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram629_run8.bind (run row36653Orientation.signs 6 0x618464834083438553405410))).map Grid.toRows)
private def box36653_12_gram629_run16 : Option (Grid 11) := box36653_12_gram629_run16Rows.map Grid.ofRows
private theorem box36653_12_gram629_run16_eq : (box36653_12_gram629_run8.bind (run row36653Orientation.signs 6 0x618464834083438553405410)) = box36653_12_gram629_run16 := by decide +kernel

private theorem box36653_12_gram629_run : box36653_12_gram628_left.bind (run row36653Orientation.signs 22 0x6184648340834385534054104385408340515340541043854083534081306120312054104051215053205410) = box36653_12_gram629_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6184648340834385534054104385408340515340541043854083534081306120312054104051215053205410 box36653_12_gram629_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x61846483408343855340541043854083405153405410438540835340 box36653_12_gram629_run8_eq (box36653_12_gram629_run16_eq))

private def box36653_12_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram629_run16 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram629_left : Option (Grid 11) := box36653_12_gram629_leftRows.map Grid.ofRows
private theorem box36653_12_gram629_left_eq : splitChild? row36653Orientation.signs box36653_12_gram629_run16 0 0 0 8 (174951694146125) false = box36653_12_gram629_left := by decide +kernel

private def box36653_12_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram629_run16 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram629_right : Option (Grid 11) := box36653_12_gram629_rightRows.map Grid.ofRows
private theorem box36653_12_gram629_right_eq : splitChild? row36653Orientation.signs box36653_12_gram629_run16 0 0 0 8 (174951694146125) true = box36653_12_gram629_right := by decide +kernel

private def box36653_12_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram629_left.bind (run row36653Orientation.signs 8 0x60416120406361436052316065206510614360526431438065844083658240516431438082305410618440836431438031808130))).map Grid.toRows)
private def box36653_12_gram630_run0 : Option (Grid 11) := box36653_12_gram630_run0Rows.map Grid.ofRows
private theorem box36653_12_gram630_run0_eq : (box36653_12_gram629_left.bind (run row36653Orientation.signs 8 0x60416120406361436052316065206510614360526431438065844083658240516431438082305410618440836431438031808130)) = box36653_12_gram630_run0 := by decide +kernel

private def box36653_12_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram630_run0.bind (run row36653Orientation.signs 8 0x604161204063614360523160652065106143605264314380658440836582405164314380))).map Grid.toRows)
private def box36653_12_gram630_run8 : Option (Grid 11) := box36653_12_gram630_run8Rows.map Grid.ofRows
private theorem box36653_12_gram630_run8_eq : (box36653_12_gram630_run0.bind (run row36653Orientation.signs 8 0x604161204063614360523160652065106143605264314380658440836582405164314380)) = box36653_12_gram630_run8 := by decide +kernel

private def box36653_12_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram630_run8.bind (run row36653Orientation.signs 8 0x6041612040636143605231606520651061436052))).map Grid.toRows)
private def box36653_12_gram630_run16 : Option (Grid 11) := box36653_12_gram630_run16Rows.map Grid.ofRows
private theorem box36653_12_gram630_run16_eq : (box36653_12_gram630_run8.bind (run row36653Orientation.signs 8 0x6041612040636143605231606520651061436052)) = box36653_12_gram630_run16 := by decide +kernel

private def box36653_12_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram630_run16.bind (run row36653Orientation.signs 2 0x60416120))).map Grid.toRows)
private def box36653_12_gram630_run24 : Option (Grid 11) := box36653_12_gram630_run24Rows.map Grid.ofRows
private theorem box36653_12_gram630_run24_eq : (box36653_12_gram630_run16.bind (run row36653Orientation.signs 2 0x60416120)) = box36653_12_gram630_run24 := by decide +kernel

private theorem box36653_12_gram630_run : box36653_12_gram629_left.bind (run row36653Orientation.signs 26 0x60416120406361436052316065206510614360526431438065844083658240516431438082305410618440836431438031808130) = box36653_12_gram630_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x60416120406361436052316065206510614360526431438065844083658240516431438082305410618440836431438031808130 box36653_12_gram630_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x604161204063614360523160652065106143605264314380658440836582405164314380 box36653_12_gram630_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6041612040636143605231606520651061436052 box36653_12_gram630_run16_eq (box36653_12_gram630_run24_eq)))

def box36653_12_gram630 : Tree 11 := .close 26 0x60416120406361436052316065206510614360526431438065844083658240516431438082305410618440836431438031808130
private theorem box36653_12_gram630_checked : box36653_12_gram630.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram629_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram630_run (by decide +kernel)

private def box36653_12_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram629_right.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a3546143605243805360652054106584618460834083643165804380318081305410))).map Grid.toRows)
private def box36653_12_gram631_run0 : Option (Grid 11) := box36653_12_gram631_run0Rows.map Grid.ofRows
private theorem box36653_12_gram631_run0_eq : (box36653_12_gram629_right.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a3546143605243805360652054106584618460834083643165804380318081305410)) = box36653_12_gram631_run0 := by decide +kernel

private def box36653_12_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram631_run0.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a35461436052438053606520541065846184))).map Grid.toRows)
private def box36653_12_gram631_run8 : Option (Grid 11) := box36653_12_gram631_run8Rows.map Grid.ofRows
private theorem box36653_12_gram631_run8_eq : (box36653_12_gram631_run0.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a35461436052438053606520541065846184)) = box36653_12_gram631_run8 := by decide +kernel

private def box36653_12_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram631_run8.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a354))).map Grid.toRows)
private def box36653_12_gram631_run16 : Option (Grid 11) := box36653_12_gram631_run16Rows.map Grid.ofRows
private theorem box36653_12_gram631_run16_eq : (box36653_12_gram631_run8.bind (run row36653Orientation.signs 8 0x652065106143605265313160438553a4a354)) = box36653_12_gram631_run16 := by decide +kernel

private def box36653_12_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram631_run16.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_12_gram631_run24 : Option (Grid 11) := box36653_12_gram631_run24Rows.map Grid.ofRows
private theorem box36653_12_gram631_run24_eq : (box36653_12_gram631_run16.bind (run row36653Orientation.signs 1 0x6520)) = box36653_12_gram631_run24 := by decide +kernel

private theorem box36653_12_gram631_run : box36653_12_gram629_right.bind (run row36653Orientation.signs 25 0x652065106143605265313160438553a4a3546143605243805360652054106584618460834083643165804380318081305410) = box36653_12_gram631_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x652065106143605265313160438553a4a3546143605243805360652054106584618460834083643165804380318081305410 box36653_12_gram631_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x652065106143605265313160438553a4a35461436052438053606520541065846184 box36653_12_gram631_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x652065106143605265313160438553a4a354 box36653_12_gram631_run16_eq (box36653_12_gram631_run24_eq)))

def box36653_12_gram631 : Tree 11 := .close 25 0x652065106143605265313160438553a4a3546143605243805360652054106584618460834083643165804380318081305410
private theorem box36653_12_gram631_checked : box36653_12_gram631.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram629_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram631_run (by decide +kernel)

def box36653_12_gram629 : Tree 11 := .split 22 0x6184648340834385534054104385408340515340541043854083534081306120312054104051215053205410 0 8 (174951694146125) box36653_12_gram630 box36653_12_gram631
private theorem box36653_12_gram629_checked : box36653_12_gram629.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram628_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram629_run box36653_12_gram629_left_eq box36653_12_gram629_right_eq box36653_12_gram630_checked box36653_12_gram631_checked

private def box36653_12_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram628_right.bind (run row36653Orientation.signs 8 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051534054104385408340515340541043854051532054103210408340514380318081306120312054104051215065205410))).map Grid.toRows)
private def box36653_12_gram632_run0 : Option (Grid 11) := box36653_12_gram632_run0Rows.map Grid.ofRows
private theorem box36653_12_gram632_run0_eq : (box36653_12_gram628_right.bind (run row36653Orientation.signs 8 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051534054104385408340515340541043854051532054103210408340514380318081306120312054104051215065205410)) = box36653_12_gram632_run0 := by decide +kernel

private def box36653_12_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_run0.bind (run row36653Orientation.signs 8 0x618464314385618453405410438540836453405153405410438540834051534054104385408340515340541043854083405153405410438540515320541032104083405143803180))).map Grid.toRows)
private def box36653_12_gram632_run8 : Option (Grid 11) := box36653_12_gram632_run8Rows.map Grid.ofRows
private theorem box36653_12_gram632_run8_eq : (box36653_12_gram632_run0.bind (run row36653Orientation.signs 8 0x618464314385618453405410438540836453405153405410438540834051534054104385408340515340541043854083405153405410438540515320541032104083405143803180)) = box36653_12_gram632_run8 := by decide +kernel

private def box36653_12_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_run8.bind (run row36653Orientation.signs 8 0x6184643143856184534054104385408364534051534054104385408340515340541043854083405153405410438540834051534054104385))).map Grid.toRows)
private def box36653_12_gram632_run16 : Option (Grid 11) := box36653_12_gram632_run16Rows.map Grid.ofRows
private theorem box36653_12_gram632_run16_eq : (box36653_12_gram632_run8.bind (run row36653Orientation.signs 8 0x6184643143856184534054104385408364534051534054104385408340515340541043854083405153405410438540834051534054104385)) = box36653_12_gram632_run16 := by decide +kernel

private def box36653_12_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_run16.bind (run row36653Orientation.signs 8 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051))).map Grid.toRows)
private def box36653_12_gram632_run24 : Option (Grid 11) := box36653_12_gram632_run24Rows.map Grid.ofRows
private theorem box36653_12_gram632_run24_eq : (box36653_12_gram632_run16.bind (run row36653Orientation.signs 8 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051)) = box36653_12_gram632_run24 := by decide +kernel

private def box36653_12_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_run24.bind (run row36653Orientation.signs 8 0x618464314385618453405410438540836453405153405410))).map Grid.toRows)
private def box36653_12_gram632_run32 : Option (Grid 11) := box36653_12_gram632_run32Rows.map Grid.ofRows
private theorem box36653_12_gram632_run32_eq : (box36653_12_gram632_run24.bind (run row36653Orientation.signs 8 0x618464314385618453405410438540836453405153405410)) = box36653_12_gram632_run32 := by decide +kernel

private def box36653_12_gram632_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_run32.bind (run row36653Orientation.signs 4 0x6184643143856184))).map Grid.toRows)
private def box36653_12_gram632_run40 : Option (Grid 11) := box36653_12_gram632_run40Rows.map Grid.ofRows
private theorem box36653_12_gram632_run40_eq : (box36653_12_gram632_run32.bind (run row36653Orientation.signs 4 0x6184643143856184)) = box36653_12_gram632_run40 := by decide +kernel

private theorem box36653_12_gram632_run : box36653_12_gram628_right.bind (run row36653Orientation.signs 44 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051534054104385408340515340541043854051532054103210408340514380318081306120312054104051215065205410) = box36653_12_gram632_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051534054104385408340515340541043854051532054103210408340514380318081306120312054104051215065205410 box36653_12_gram632_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x618464314385618453405410438540836453405153405410438540834051534054104385408340515340541043854083405153405410438540515320541032104083405143803180 box36653_12_gram632_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x6184643143856184534054104385408364534051534054104385408340515340541043854083405153405410438540834051534054104385 box36653_12_gram632_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051 box36653_12_gram632_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x618464314385618453405410438540836453405153405410 box36653_12_gram632_run32_eq (box36653_12_gram632_run40_eq)))))

private def box36653_12_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram632_run40 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram632_left : Option (Grid 11) := box36653_12_gram632_leftRows.map Grid.ofRows
private theorem box36653_12_gram632_left_eq : splitChild? row36653Orientation.signs box36653_12_gram632_run40 0 0 0 8 (174951694146125) false = box36653_12_gram632_left := by decide +kernel

private def box36653_12_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram632_run40 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram632_right : Option (Grid 11) := box36653_12_gram632_rightRows.map Grid.ofRows
private theorem box36653_12_gram632_right_eq : splitChild? row36653Orientation.signs box36653_12_gram632_run40 0 0 0 8 (174951694146125) true = box36653_12_gram632_right := by decide +kernel

private def box36653_12_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_left.bind (run row36653Orientation.signs 8 0x6120216565845463614354314380316065205320612040636052326165846143643143803180))).map Grid.toRows)
private def box36653_12_gram633_run0 : Option (Grid 11) := box36653_12_gram633_run0Rows.map Grid.ofRows
private theorem box36653_12_gram633_run0_eq : (box36653_12_gram632_left.bind (run row36653Orientation.signs 8 0x6120216565845463614354314380316065205320612040636052326165846143643143803180)) = box36653_12_gram633_run0 := by decide +kernel

private def box36653_12_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram633_run0.bind (run row36653Orientation.signs 8 0x61202165658454636143543143803160652053206120))).map Grid.toRows)
private def box36653_12_gram633_run8 : Option (Grid 11) := box36653_12_gram633_run8Rows.map Grid.ofRows
private theorem box36653_12_gram633_run8_eq : (box36653_12_gram633_run0.bind (run row36653Orientation.signs 8 0x61202165658454636143543143803160652053206120)) = box36653_12_gram633_run8 := by decide +kernel

private def box36653_12_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram633_run8.bind (run row36653Orientation.signs 3 0x612021656584))).map Grid.toRows)
private def box36653_12_gram633_run16 : Option (Grid 11) := box36653_12_gram633_run16Rows.map Grid.ofRows
private theorem box36653_12_gram633_run16_eq : (box36653_12_gram633_run8.bind (run row36653Orientation.signs 3 0x612021656584)) = box36653_12_gram633_run16 := by decide +kernel

private theorem box36653_12_gram633_run : box36653_12_gram632_left.bind (run row36653Orientation.signs 19 0x6120216565845463614354314380316065205320612040636052326165846143643143803180) = box36653_12_gram633_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6120216565845463614354314380316065205320612040636052326165846143643143803180 box36653_12_gram633_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61202165658454636143543143803160652053206120 box36653_12_gram633_run8_eq (box36653_12_gram633_run16_eq))

def box36653_12_gram633 : Tree 11 := .close 19 0x6120216565845463614354314380316065205320612040636052326165846143643143803180
private theorem box36653_12_gram633_checked : box36653_12_gram633.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram632_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram633_run (by decide +kernel)

private def box36653_12_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram632_right.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040836143605264316580438031808130))).map Grid.toRows)
private def box36653_12_gram634_run0 : Option (Grid 11) := box36653_12_gram634_run0Rows.map Grid.ofRows
private theorem box36653_12_gram634_run0_eq : (box36653_12_gram632_right.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040836143605264316580438031808130)) = box36653_12_gram634_run0 := by decide +kernel

private def box36653_12_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram634_run0.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510))).map Grid.toRows)
private def box36653_12_gram634_run8 : Option (Grid 11) := box36653_12_gram634_run8Rows.map Grid.ofRows
private theorem box36653_12_gram634_run8_eq : (box36653_12_gram634_run0.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510)) = box36653_12_gram634_run8 := by decide +kernel

private theorem box36653_12_gram634_run : box36653_12_gram632_right.bind (run row36653Orientation.signs 16 0x6520651061436052438031606520651040836143605264316580438031808130) = box36653_12_gram634_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6520651061436052438031606520651040836143605264316580438031808130 box36653_12_gram634_run0_eq (box36653_12_gram634_run8_eq)

def box36653_12_gram634 : Tree 11 := .close 16 0x6520651061436052438031606520651040836143605264316580438031808130
private theorem box36653_12_gram634_checked : box36653_12_gram634.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram632_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram634_run (by decide +kernel)

def box36653_12_gram632 : Tree 11 := .split 44 0x61846431438561845340541043854083645340515340541043854083405153405410438540834051534054104385408340515340541043854051532054103210408340514380318081306120312054104051215065205410 0 8 (174951694146125) box36653_12_gram633 box36653_12_gram634
private theorem box36653_12_gram632_checked : box36653_12_gram632.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram628_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram632_run box36653_12_gram632_left_eq box36653_12_gram632_right_eq box36653_12_gram633_checked box36653_12_gram634_checked

def box36653_12_gram628 : Tree 11 := .split 1 0x53a8 0 5 (174951694146125) box36653_12_gram629 box36653_12_gram632
private theorem box36653_12_gram628_checked : box36653_12_gram628.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram622_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram628_run box36653_12_gram628_left_eq box36653_12_gram628_right_eq box36653_12_gram629_checked box36653_12_gram632_checked

def box36653_12_gram622 : Tree 11 := .split 4 0x4380326060834083 5 8 (-50680265935301) box36653_12_gram623 box36653_12_gram628
theorem box36653_12_gram622_checked : box36653_12_gram622.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram546_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram622_run box36653_12_gram622_left_eq box36653_12_gram622_right_eq box36653_12_gram623_checked box36653_12_gram628_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
