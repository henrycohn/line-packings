module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram769_run : box36647_14_gram711_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram711_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram711_right

private def box36647_14_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram711_right 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram769_left : Option (Grid 11) := box36647_14_gram769_leftRows.map Grid.ofRows
private theorem box36647_14_gram769_left_eq : splitChild? row36647Orientation.signs box36647_14_gram711_right 0 0 5 6 (126695877778564) false = box36647_14_gram769_left := by decide +kernel

private def box36647_14_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram711_right 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram769_right : Option (Grid 11) := box36647_14_gram769_rightRows.map Grid.ofRows
private theorem box36647_14_gram769_right_eq : splitChild? row36647Orientation.signs box36647_14_gram711_right 0 0 5 6 (126695877778564) true = box36647_14_gram769_right := by decide +kernel

private def box36647_14_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram769_left.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_14_gram770_run0 : Option (Grid 11) := box36647_14_gram770_run0Rows.map Grid.ofRows
private theorem box36647_14_gram770_run0_eq : (box36647_14_gram769_left.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452425121a642656194915442a6a2659564)) = box36647_14_gram770_run0 := by decide +kernel

private def box36647_14_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run0.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452))).map Grid.toRows)
private def box36647_14_gram770_run8 : Option (Grid 11) := box36647_14_gram770_run8Rows.map Grid.ofRows
private theorem box36647_14_gram770_run8_eq : (box36647_14_gram770_run0.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452)) = box36647_14_gram770_run8 := by decide +kernel

private def box36647_14_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run8.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154))).map Grid.toRows)
private def box36647_14_gram770_run16 : Option (Grid 11) := box36647_14_gram770_run16Rows.map Grid.ofRows
private theorem box36647_14_gram770_run16_eq : (box36647_14_gram770_run8.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154)) = box36647_14_gram770_run16 := by decide +kernel

private def box36647_14_gram770_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run16.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a4656194))).map Grid.toRows)
private def box36647_14_gram770_run24 : Option (Grid 11) := box36647_14_gram770_run24Rows.map Grid.ofRows
private theorem box36647_14_gram770_run24_eq : (box36647_14_gram770_run16.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a4656194)) = box36647_14_gram770_run24 := by decide +kernel

private def box36647_14_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run24.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154))).map Grid.toRows)
private def box36647_14_gram770_run32 : Option (Grid 11) := box36647_14_gram770_run32Rows.map Grid.ofRows
private theorem box36647_14_gram770_run32_eq : (box36647_14_gram770_run24.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154)) = box36647_14_gram770_run32 := by decide +kernel

private def box36647_14_gram770_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run32.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154))).map Grid.toRows)
private def box36647_14_gram770_run40 : Option (Grid 11) := box36647_14_gram770_run40Rows.map Grid.ofRows
private theorem box36647_14_gram770_run40_eq : (box36647_14_gram770_run32.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154)) = box36647_14_gram770_run40 := by decide +kernel

private def box36647_14_gram770_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram770_run40.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462))).map Grid.toRows)
private def box36647_14_gram770_run48 : Option (Grid 11) := box36647_14_gram770_run48Rows.map Grid.ofRows
private theorem box36647_14_gram770_run48_eq : (box36647_14_gram770_run40.bind (run row36647Orientation.signs 8 0x524142a621a6a465a265a16561545462)) = box36647_14_gram770_run48 := by decide +kernel

private theorem box36647_14_gram770_run : box36647_14_gram769_left.bind (run row36647Orientation.signs 56 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452425121a642656194915442a6a2659564) = box36647_14_gram770_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452425121a642656194915442a6a2659564 box36647_14_gram770_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452 box36647_14_gram770_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154 box36647_14_gram770_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a4656194 box36647_14_gram770_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154 box36647_14_gram770_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154 box36647_14_gram770_run40_eq (box36647_14_gram770_run48_eq))))))

def box36647_14_gram770 : Tree 11 := .close 56 0x524142a621a6a465a265a16561545462645261526542425142a6a465a2652154a45264526542425142a621a661949154a45295646452425142a621a6a46561949154a4526452425121a6619495649154645242a69564a452645242a6a465a452425121a642656194915442a6a2659564
private theorem box36647_14_gram770_checked : box36647_14_gram770.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram769_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram770_run (by decide +kernel)

private def box36647_14_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram769_right.bind (run row36647Orientation.signs 3 0x927621a5a265))).map Grid.toRows)
private def box36647_14_gram771_run0 : Option (Grid 11) := box36647_14_gram771_run0Rows.map Grid.ofRows
private theorem box36647_14_gram771_run0_eq : (box36647_14_gram769_right.bind (run row36647Orientation.signs 3 0x927621a5a265)) = box36647_14_gram771_run0 := by decide +kernel

private theorem box36647_14_gram771_run : box36647_14_gram769_right.bind (run row36647Orientation.signs 3 0x927621a5a265) = box36647_14_gram771_run0 :=
  box36647_14_gram771_run0_eq

private def box36647_14_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram771_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram771_left : Option (Grid 11) := box36647_14_gram771_leftRows.map Grid.ofRows
private theorem box36647_14_gram771_left_eq : splitChild? row36647Orientation.signs box36647_14_gram771_run0 0 0 4 5 (65054350993799) false = box36647_14_gram771_left := by decide +kernel

private def box36647_14_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram771_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram771_right : Option (Grid 11) := box36647_14_gram771_rightRows.map Grid.ofRows
private theorem box36647_14_gram771_right_eq : splitChild? row36647Orientation.signs box36647_14_gram771_run0 0 0 4 5 (65054350993799) true = box36647_14_gram771_right := by decide +kernel

private def box36647_14_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram771_left.bind (run row36647Orientation.signs 6 0x615221a66194915461529564))).map Grid.toRows)
private def box36647_14_gram772_run0 : Option (Grid 11) := box36647_14_gram772_run0Rows.map Grid.ofRows
private theorem box36647_14_gram772_run0_eq : (box36647_14_gram771_left.bind (run row36647Orientation.signs 6 0x615221a66194915461529564)) = box36647_14_gram772_run0 := by decide +kernel

private theorem box36647_14_gram772_run : box36647_14_gram771_left.bind (run row36647Orientation.signs 6 0x615221a66194915461529564) = box36647_14_gram772_run0 :=
  box36647_14_gram772_run0_eq

private def box36647_14_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram772_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram772_left : Option (Grid 11) := box36647_14_gram772_leftRows.map Grid.ofRows
private theorem box36647_14_gram772_left_eq : splitChild? row36647Orientation.signs box36647_14_gram772_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram772_left := by decide +kernel

private def box36647_14_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram772_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram772_right : Option (Grid 11) := box36647_14_gram772_rightRows.map Grid.ofRows
private theorem box36647_14_gram772_right_eq : splitChild? row36647Orientation.signs box36647_14_gram772_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram772_right := by decide +kernel

private def box36647_14_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram772_left.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a052854265425061425182a94265216561949154a96182a642a6a496a964986495648654))).map Grid.toRows)
private def box36647_14_gram773_run0 : Option (Grid 11) := box36647_14_gram773_run0Rows.map Grid.ofRows
private theorem box36647_14_gram773_run0_eq : (box36647_14_gram772_left.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a052854265425061425182a94265216561949154a96182a642a6a496a964986495648654)) = box36647_14_gram773_run0 := by decide +kernel

private def box36647_14_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram773_run0.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a052854265425061425182a94265216561949154))).map Grid.toRows)
private def box36647_14_gram773_run8 : Option (Grid 11) := box36647_14_gram773_run8Rows.map Grid.ofRows
private theorem box36647_14_gram773_run8_eq : (box36647_14_gram773_run0.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a052854265425061425182a94265216561949154)) = box36647_14_gram773_run8 := by decide +kernel

private def box36647_14_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram773_run8.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a0528542))).map Grid.toRows)
private def box36647_14_gram773_run16 : Option (Grid 11) := box36647_14_gram773_run16Rows.map Grid.ofRows
private theorem box36647_14_gram773_run16_eq : (box36647_14_gram773_run8.bind (run row36647Orientation.signs 8 0x85a9615261542154a9616152a0528542)) = box36647_14_gram773_run16 := by decide +kernel

private theorem box36647_14_gram773_run : box36647_14_gram772_left.bind (run row36647Orientation.signs 24 0x85a9615261542154a9616152a052854265425061425182a94265216561949154a96182a642a6a496a964986495648654) = box36647_14_gram773_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a9615261542154a9616152a052854265425061425182a94265216561949154a96182a642a6a496a964986495648654 box36647_14_gram773_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a9615261542154a9616152a052854265425061425182a94265216561949154 box36647_14_gram773_run8_eq (box36647_14_gram773_run16_eq))

private def box36647_14_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram773_run16 0 0 5 6 (139330389020864) false).map Grid.toRows)
private def box36647_14_gram773_left : Option (Grid 11) := box36647_14_gram773_leftRows.map Grid.ofRows
private theorem box36647_14_gram773_left_eq : splitChild? row36647Orientation.signs box36647_14_gram773_run16 0 0 5 6 (139330389020864) false = box36647_14_gram773_left := by decide +kernel

private def box36647_14_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram773_run16 0 0 5 6 (139330389020864) true).map Grid.toRows)
private def box36647_14_gram773_right : Option (Grid 11) := box36647_14_gram773_rightRows.map Grid.ofRows
private theorem box36647_14_gram773_right_eq : splitChild? row36647Orientation.signs box36647_14_gram773_run16 0 0 5 6 (139330389020864) true = box36647_14_gram773_right := by decide +kernel

private def box36647_14_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram773_left.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_14_gram774_run0 : Option (Grid 11) := box36647_14_gram774_run0Rows.map Grid.ofRows
private theorem box36647_14_gram774_run0_eq : (box36647_14_gram773_left.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_14_gram774_run0 := by decide +kernel

private theorem box36647_14_gram774_run : box36647_14_gram773_left.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_14_gram774_run0 :=
  box36647_14_gram774_run0_eq

def box36647_14_gram774 : Tree 11 := .close 3 0x654161546152
private theorem box36647_14_gram774_checked : box36647_14_gram774.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram773_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram774_run (by decide +kernel)

private def box36647_14_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram773_right.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854615461526052a9619561506140515021))).map Grid.toRows)
private def box36647_14_gram775_run0 : Option (Grid 11) := box36647_14_gram775_run0Rows.map Grid.ofRows
private theorem box36647_14_gram775_run0_eq : (box36647_14_gram773_right.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854615461526052a9619561506140515021)) = box36647_14_gram775_run0 := by decide +kernel

private def box36647_14_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram775_run0.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854))).map Grid.toRows)
private def box36647_14_gram775_run8 : Option (Grid 11) := box36647_14_gram775_run8Rows.map Grid.ofRows
private theorem box36647_14_gram775_run8_eq : (box36647_14_gram775_run0.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854)) = box36647_14_gram775_run8 := by decide +kernel

private def box36647_14_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram775_run8.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a9))).map Grid.toRows)
private def box36647_14_gram775_run16 : Option (Grid 11) := box36647_14_gram775_run16Rows.map Grid.ofRows
private theorem box36647_14_gram775_run16_eq : (box36647_14_gram775_run8.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a9)) = box36647_14_gram775_run16 := by decide +kernel

private def box36647_14_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram775_run16.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a462))).map Grid.toRows)
private def box36647_14_gram775_run24 : Option (Grid 11) := box36647_14_gram775_run24Rows.map Grid.ofRows
private theorem box36647_14_gram775_run24_eq : (box36647_14_gram775_run16.bind (run row36647Orientation.signs 8 0x50415021214040a84296a465a084926492548054a462)) = box36647_14_gram775_run24 := by decide +kernel

private def box36647_14_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram775_run24.bind (run row36647Orientation.signs 3 0x504150212140))).map Grid.toRows)
private def box36647_14_gram775_run32 : Option (Grid 11) := box36647_14_gram775_run32Rows.map Grid.ofRows
private theorem box36647_14_gram775_run32_eq : (box36647_14_gram775_run24.bind (run row36647Orientation.signs 3 0x504150212140)) = box36647_14_gram775_run32 := by decide +kernel

private theorem box36647_14_gram775_run : box36647_14_gram773_right.bind (run row36647Orientation.signs 35 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854615461526052a9619561506140515021) = box36647_14_gram775_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854615461526052a9619561506140515021 box36647_14_gram775_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854 box36647_14_gram775_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a9 box36647_14_gram775_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x50415021214040a84296a465a084926492548054a462 box36647_14_gram775_run24_eq (box36647_14_gram775_run32_eq))))

def box36647_14_gram775 : Tree 11 := .close 35 0x50415021214040a84296a465a084926492548054a46264525461a061506140518041502185a981a9a465a2654265a165216595649854615461526052a9619561506140515021
private theorem box36647_14_gram775_checked : box36647_14_gram775.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram773_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram775_run (by decide +kernel)

def box36647_14_gram773 : Tree 11 := .split 24 0x85a9615261542154a9616152a052854265425061425182a94265216561949154a96182a642a6a496a964986495648654 5 6 (139330389020864) box36647_14_gram774 box36647_14_gram775
private theorem box36647_14_gram773_checked : box36647_14_gram773.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram772_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram773_run box36647_14_gram773_left_eq box36647_14_gram773_right_eq box36647_14_gram774_checked box36647_14_gram775_checked

private def box36647_14_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram772_right.bind (run row36647Orientation.signs 8 0x615454626542425142a6a46521656194))).map Grid.toRows)
private def box36647_14_gram776_run0 : Option (Grid 11) := box36647_14_gram776_run0Rows.map Grid.ofRows
private theorem box36647_14_gram776_run0_eq : (box36647_14_gram772_right.bind (run row36647Orientation.signs 8 0x615454626542425142a6a46521656194)) = box36647_14_gram776_run0 := by decide +kernel

private theorem box36647_14_gram776_run : box36647_14_gram772_right.bind (run row36647Orientation.signs 8 0x615454626542425142a6a46521656194) = box36647_14_gram776_run0 :=
  box36647_14_gram776_run0_eq

def box36647_14_gram776 : Tree 11 := .close 8 0x615454626542425142a6a46521656194
private theorem box36647_14_gram776_checked : box36647_14_gram776.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram772_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram776_run (by decide +kernel)

def box36647_14_gram772 : Tree 11 := .split 6 0x615221a66194915461529564 4 6 (-163680793849423) box36647_14_gram773 box36647_14_gram776
private theorem box36647_14_gram772_checked : box36647_14_gram772.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram771_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram772_run box36647_14_gram772_left_eq box36647_14_gram772_right_eq box36647_14_gram773_checked box36647_14_gram776_checked

private def box36647_14_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram771_right.bind (run row36647Orientation.signs 8 0x61949864915421546152954242658254425121a9429692a1a961a964615221a661949154615282a6a46595648654))).map Grid.toRows)
private def box36647_14_gram777_run0 : Option (Grid 11) := box36647_14_gram777_run0Rows.map Grid.ofRows
private theorem box36647_14_gram777_run0_eq : (box36647_14_gram771_right.bind (run row36647Orientation.signs 8 0x61949864915421546152954242658254425121a9429692a1a961a964615221a661949154615282a6a46595648654)) = box36647_14_gram777_run0 := by decide +kernel

private def box36647_14_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram777_run0.bind (run row36647Orientation.signs 8 0x61949864915421546152954242658254425121a9429692a1a961a9646152))).map Grid.toRows)
private def box36647_14_gram777_run8 : Option (Grid 11) := box36647_14_gram777_run8Rows.map Grid.ofRows
private theorem box36647_14_gram777_run8_eq : (box36647_14_gram777_run0.bind (run row36647Orientation.signs 8 0x61949864915421546152954242658254425121a9429692a1a961a9646152)) = box36647_14_gram777_run8 := by decide +kernel

private def box36647_14_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram777_run8.bind (run row36647Orientation.signs 7 0x6194986491542154615295424265))).map Grid.toRows)
private def box36647_14_gram777_run16 : Option (Grid 11) := box36647_14_gram777_run16Rows.map Grid.ofRows
private theorem box36647_14_gram777_run16_eq : (box36647_14_gram777_run8.bind (run row36647Orientation.signs 7 0x6194986491542154615295424265)) = box36647_14_gram777_run16 := by decide +kernel

private theorem box36647_14_gram777_run : box36647_14_gram771_right.bind (run row36647Orientation.signs 23 0x61949864915421546152954242658254425121a9429692a1a961a964615221a661949154615282a6a46595648654) = box36647_14_gram777_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x61949864915421546152954242658254425121a9429692a1a961a964615221a661949154615282a6a46595648654 box36647_14_gram777_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x61949864915421546152954242658254425121a9429692a1a961a9646152 box36647_14_gram777_run8_eq (box36647_14_gram777_run16_eq))

private def box36647_14_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram777_run16 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram777_left : Option (Grid 11) := box36647_14_gram777_leftRows.map Grid.ofRows
private theorem box36647_14_gram777_left_eq : splitChild? row36647Orientation.signs box36647_14_gram777_run16 0 0 5 6 (139024183135517) false = box36647_14_gram777_left := by decide +kernel

private def box36647_14_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram777_run16 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram777_right : Option (Grid 11) := box36647_14_gram777_rightRows.map Grid.ofRows
private theorem box36647_14_gram777_right_eq : splitChild? row36647Orientation.signs box36647_14_gram777_run16 0 0 5 6 (139024183135517) true = box36647_14_gram777_right := by decide +kernel

private def box36647_14_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram777_left.bind (run row36647Orientation.signs 4 0x5461615464526152))).map Grid.toRows)
private def box36647_14_gram778_run0 : Option (Grid 11) := box36647_14_gram778_run0Rows.map Grid.ofRows
private theorem box36647_14_gram778_run0_eq : (box36647_14_gram777_left.bind (run row36647Orientation.signs 4 0x5461615464526152)) = box36647_14_gram778_run0 := by decide +kernel

private theorem box36647_14_gram778_run : box36647_14_gram777_left.bind (run row36647Orientation.signs 4 0x5461615464526152) = box36647_14_gram778_run0 :=
  box36647_14_gram778_run0_eq

def box36647_14_gram778 : Tree 11 := .close 4 0x5461615464526152
private theorem box36647_14_gram778_checked : box36647_14_gram778.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram777_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram778_run (by decide +kernel)

private def box36647_14_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram777_right.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a99276a265426571659154765261529561))).map Grid.toRows)
private def box36647_14_gram779_run0 : Option (Grid 11) := box36647_14_gram779_run0Rows.map Grid.ofRows
private theorem box36647_14_gram779_run0_eq : (box36647_14_gram777_right.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a99276a265426571659154765261529561)) = box36647_14_gram779_run0 := by decide +kernel

private def box36647_14_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run0.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a9))).map Grid.toRows)
private def box36647_14_gram779_run8 : Option (Grid 11) := box36647_14_gram779_run8Rows.map Grid.ofRows
private theorem box36647_14_gram779_run8_eq : (box36647_14_gram779_run0.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a9)) = box36647_14_gram779_run8 := by decide +kernel

private def box36647_14_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run8.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562))).map Grid.toRows)
private def box36647_14_gram779_run16 : Option (Grid 11) := box36647_14_gram779_run16Rows.map Grid.ofRows
private theorem box36647_14_gram779_run16_eq : (box36647_14_gram779_run8.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562)) = box36647_14_gram779_run16 := by decide +kernel

private def box36647_14_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run16.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a9))).map Grid.toRows)
private def box36647_14_gram779_run24 : Option (Grid 11) := box36647_14_gram779_run24Rows.map Grid.ofRows
private theorem box36647_14_gram779_run24_eq : (box36647_14_gram779_run16.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a9)) = box36647_14_gram779_run24 := by decide +kernel

private def box36647_14_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run24.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562))).map Grid.toRows)
private def box36647_14_gram779_run32 : Option (Grid 11) := box36647_14_gram779_run32Rows.map Grid.ofRows
private theorem box36647_14_gram779_run32_eq : (box36647_14_gram779_run24.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562)) = box36647_14_gram779_run32 := by decide +kernel

private def box36647_14_gram779_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run32.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a4))).map Grid.toRows)
private def box36647_14_gram779_run40 : Option (Grid 11) := box36647_14_gram779_run40Rows.map Grid.ofRows
private theorem box36647_14_gram779_run40_eq : (box36647_14_gram779_run32.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a4)) = box36647_14_gram779_run40 := by decide +kernel

private def box36647_14_gram779_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run40.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a1))).map Grid.toRows)
private def box36647_14_gram779_run48 : Option (Grid 11) := box36647_14_gram779_run48Rows.map Grid.ofRows
private theorem box36647_14_gram779_run48_eq : (box36647_14_gram779_run40.bind (run row36647Orientation.signs 8 0x321032977296927631767195926491646154215476929562645293a163a1)) = box36647_14_gram779_run48 := by decide +kernel

private def box36647_14_gram779_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram779_run48.bind (run row36647Orientation.signs 7 0x3210329772969276317671959264))).map Grid.toRows)
private def box36647_14_gram779_run56 : Option (Grid 11) := box36647_14_gram779_run56Rows.map Grid.ofRows
private theorem box36647_14_gram779_run56_eq : (box36647_14_gram779_run48.bind (run row36647Orientation.signs 7 0x3210329772969276317671959264)) = box36647_14_gram779_run56 := by decide +kernel

private theorem box36647_14_gram779_run : box36647_14_gram777_right.bind (run row36647Orientation.signs 63 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a99276a265426571659154765261529561) = box36647_14_gram779_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a99276a265426571659154765261529561 box36647_14_gram779_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a9 box36647_14_gram779_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562 box36647_14_gram779_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a9 box36647_14_gram779_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562 box36647_14_gram779_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a4 box36647_14_gram779_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x321032977296927631767195926491646154215476929562645293a163a1 box36647_14_gram779_run48_eq (box36647_14_gram779_run56_eq)))))))

def box36647_14_gram779 : Tree 11 := .close 63 0x321032977296927631767195926491646154215476929562645293a163a16391a961312093a872964296a16532a492649164985463549154615443829562a462645261529542a34292a1a96185a982a94296956492549154215443729562a45264529842854292a1a961745182a99276a265426571659154765261529561
private theorem box36647_14_gram779_checked : box36647_14_gram779.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram777_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram779_run (by decide +kernel)

def box36647_14_gram777 : Tree 11 := .split 23 0x61949864915421546152954242658254425121a9429692a1a961a964615221a661949154615282a6a46595648654 5 6 (139024183135517) box36647_14_gram778 box36647_14_gram779
private theorem box36647_14_gram777_checked : box36647_14_gram777.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram771_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram777_run box36647_14_gram777_left_eq box36647_14_gram777_right_eq box36647_14_gram778_checked box36647_14_gram779_checked

def box36647_14_gram771 : Tree 11 := .split 3 0x927621a5a265 4 5 (65054350993799) box36647_14_gram772 box36647_14_gram777
private theorem box36647_14_gram771_checked : box36647_14_gram771.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram769_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram771_run box36647_14_gram771_left_eq box36647_14_gram771_right_eq box36647_14_gram772_checked box36647_14_gram777_checked

def box36647_14_gram769 : Tree 11 := .split 0 0x0 5 6 (126695877778564) box36647_14_gram770 box36647_14_gram771
theorem box36647_14_gram769_checked : box36647_14_gram769.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram711_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram769_run box36647_14_gram769_left_eq box36647_14_gram769_right_eq box36647_14_gram770_checked box36647_14_gram771_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
