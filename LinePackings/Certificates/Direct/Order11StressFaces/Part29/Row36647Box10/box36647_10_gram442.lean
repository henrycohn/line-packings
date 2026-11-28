module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram422_right.bind (run row36647Orientation.signs 4 0x82a69276a2657652))).map Grid.toRows)
private def box36647_10_gram442_run0 : Option (Grid 11) := box36647_10_gram442_run0Rows.map Grid.ofRows
private theorem box36647_10_gram442_run0_eq : (box36647_10_gram422_right.bind (run row36647Orientation.signs 4 0x82a69276a2657652)) = box36647_10_gram442_run0 := by decide +kernel

private theorem box36647_10_gram442_run : box36647_10_gram422_right.bind (run row36647Orientation.signs 4 0x82a69276a2657652) = box36647_10_gram442_run0 :=
  box36647_10_gram442_run0_eq

private def box36647_10_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram442_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram442_left : Option (Grid 11) := box36647_10_gram442_leftRows.map Grid.ofRows
private theorem box36647_10_gram442_left_eq : splitChild? row36647Orientation.signs box36647_10_gram442_run0 0 0 4 5 (61167687849076) false = box36647_10_gram442_left := by decide +kernel

private def box36647_10_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram442_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram442_right : Option (Grid 11) := box36647_10_gram442_rightRows.map Grid.ofRows
private theorem box36647_10_gram442_right_eq : splitChild? row36647Orientation.signs box36647_10_gram442_run0 0 0 4 5 (61167687849076) true = box36647_10_gram442_right := by decide +kernel

private theorem box36647_10_gram443_run : box36647_10_gram442_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram442_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram442_left

private def box36647_10_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram442_left 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram443_left : Option (Grid 11) := box36647_10_gram443_leftRows.map Grid.ofRows
private theorem box36647_10_gram443_left_eq : splitChild? row36647Orientation.signs box36647_10_gram442_left 0 0 4 6 (-186420925855644) false = box36647_10_gram443_left := by decide +kernel

private def box36647_10_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram442_left 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram443_right : Option (Grid 11) := box36647_10_gram443_rightRows.map Grid.ofRows
private theorem box36647_10_gram443_right_eq : splitChild? row36647Orientation.signs box36647_10_gram442_left 0 0 4 6 (-186420925855644) true = box36647_10_gram443_right := by decide +kernel

private def box36647_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram443_left.bind (run row36647Orientation.signs 8 0x429692542154a05242969254506181a94296615292a1a961425121a96152a96121a96194a9649864915495646154))).map Grid.toRows)
private def box36647_10_gram444_run0 : Option (Grid 11) := box36647_10_gram444_run0Rows.map Grid.ofRows
private theorem box36647_10_gram444_run0_eq : (box36647_10_gram443_left.bind (run row36647Orientation.signs 8 0x429692542154a05242969254506181a94296615292a1a961425121a96152a96121a96194a9649864915495646154)) = box36647_10_gram444_run0 := by decide +kernel

private def box36647_10_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram444_run0.bind (run row36647Orientation.signs 8 0x429692542154a05242969254506181a94296615292a1a961425121a96152))).map Grid.toRows)
private def box36647_10_gram444_run8 : Option (Grid 11) := box36647_10_gram444_run8Rows.map Grid.ofRows
private theorem box36647_10_gram444_run8_eq : (box36647_10_gram444_run0.bind (run row36647Orientation.signs 8 0x429692542154a05242969254506181a94296615292a1a961425121a96152)) = box36647_10_gram444_run8 := by decide +kernel

private def box36647_10_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram444_run8.bind (run row36647Orientation.signs 7 0x429692542154a052429692545061))).map Grid.toRows)
private def box36647_10_gram444_run16 : Option (Grid 11) := box36647_10_gram444_run16Rows.map Grid.ofRows
private theorem box36647_10_gram444_run16_eq : (box36647_10_gram444_run8.bind (run row36647Orientation.signs 7 0x429692542154a052429692545061)) = box36647_10_gram444_run16 := by decide +kernel

private theorem box36647_10_gram444_run : box36647_10_gram443_left.bind (run row36647Orientation.signs 23 0x429692542154a05242969254506181a94296615292a1a961425121a96152a96121a96194a9649864915495646154) = box36647_10_gram444_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x429692542154a05242969254506181a94296615292a1a961425121a96152a96121a96194a9649864915495646154 box36647_10_gram444_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x429692542154a05242969254506181a94296615292a1a961425121a96152 box36647_10_gram444_run8_eq (box36647_10_gram444_run16_eq))

private def box36647_10_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram444_run16 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram444_left : Option (Grid 11) := box36647_10_gram444_leftRows.map Grid.ofRows
private theorem box36647_10_gram444_left_eq : splitChild? row36647Orientation.signs box36647_10_gram444_run16 0 0 5 6 (136319630653016) false = box36647_10_gram444_left := by decide +kernel

private def box36647_10_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram444_run16 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram444_right : Option (Grid 11) := box36647_10_gram444_rightRows.map Grid.ofRows
private theorem box36647_10_gram444_right_eq : splitChild? row36647Orientation.signs box36647_10_gram444_run16 0 0 5 6 (136319630653016) true = box36647_10_gram444_right := by decide +kernel

private def box36647_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram444_left.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a96185a66194915421546152a26542659564))).map Grid.toRows)
private def box36647_10_gram445_run0 : Option (Grid 11) := box36647_10_gram445_run0Rows.map Grid.ofRows
private theorem box36647_10_gram445_run0_eq : (box36647_10_gram444_left.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a96185a66194915421546152a26542659564)) = box36647_10_gram445_run0 := by decide +kernel

private def box36647_10_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram445_run0.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a961))).map Grid.toRows)
private def box36647_10_gram445_run8 : Option (Grid 11) := box36647_10_gram445_run8Rows.map Grid.ofRows
private theorem box36647_10_gram445_run8_eq : (box36647_10_gram445_run0.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a961)) = box36647_10_gram445_run8 := by decide +kernel

private def box36647_10_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram445_run8.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a961))).map Grid.toRows)
private def box36647_10_gram445_run16 : Option (Grid 11) := box36647_10_gram445_run16Rows.map Grid.ofRows
private theorem box36647_10_gram445_run16_eq : (box36647_10_gram445_run8.bind (run row36647Orientation.signs 8 0x8041321082a998548154637240513120321085a99854605292a1a961)) = box36647_10_gram445_run16 := by decide +kernel

private def box36647_10_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram445_run16.bind (run row36647Orientation.signs 6 0x8041321082a9985481546372))).map Grid.toRows)
private def box36647_10_gram445_run24 : Option (Grid 11) := box36647_10_gram445_run24Rows.map Grid.ofRows
private theorem box36647_10_gram445_run24_eq : (box36647_10_gram445_run16.bind (run row36647Orientation.signs 6 0x8041321082a9985481546372)) = box36647_10_gram445_run24 := by decide +kernel

private theorem box36647_10_gram445_run : box36647_10_gram444_left.bind (run row36647Orientation.signs 30 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a96185a66194915421546152a26542659564) = box36647_10_gram445_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a96185a66194915421546152a26542659564 box36647_10_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a961 box36647_10_gram445_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8041321082a998548154637240513120321085a99854605292a1a961 box36647_10_gram445_run16_eq (box36647_10_gram445_run24_eq)))

private def box36647_10_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram445_run24 0 0 4 5 (54905025948748) false).map Grid.toRows)
private def box36647_10_gram445_left : Option (Grid 11) := box36647_10_gram445_leftRows.map Grid.ofRows
private theorem box36647_10_gram445_left_eq : splitChild? row36647Orientation.signs box36647_10_gram445_run24 0 0 4 5 (54905025948748) false = box36647_10_gram445_left := by decide +kernel

private def box36647_10_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram445_run24 0 0 4 5 (54905025948748) true).map Grid.toRows)
private def box36647_10_gram445_right : Option (Grid 11) := box36647_10_gram445_rightRows.map Grid.ofRows
private theorem box36647_10_gram445_right_eq : splitChild? row36647Orientation.signs box36647_10_gram445_run24 0 0 4 5 (54905025948748) true = box36647_10_gram445_right := by decide +kernel

private def box36647_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram445_left.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a061506140515021a465a16581546154215460525061))).map Grid.toRows)
private def box36647_10_gram446_run0 : Option (Grid 11) := box36647_10_gram446_run0Rows.map Grid.ofRows
private theorem box36647_10_gram446_run0_eq : (box36647_10_gram445_left.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a061506140515021a465a16581546154215460525061)) = box36647_10_gram446_run0 := by decide +kernel

private def box36647_10_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram446_run0.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a06150614051))).map Grid.toRows)
private def box36647_10_gram446_run8 : Option (Grid 11) := box36647_10_gram446_run8Rows.map Grid.ofRows
private theorem box36647_10_gram446_run8_eq : (box36647_10_gram446_run0.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a06150614051)) = box36647_10_gram446_run8 := by decide +kernel

private def box36647_10_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram446_run8.bind (run row36647Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36647_10_gram446_run16 : Option (Grid 11) := box36647_10_gram446_run16Rows.map Grid.ofRows
private theorem box36647_10_gram446_run16_eq : (box36647_10_gram446_run8.bind (run row36647Orientation.signs 1 0x5042)) = box36647_10_gram446_run16 := by decide +kernel

private theorem box36647_10_gram446_run : box36647_10_gram445_left.bind (run row36647Orientation.signs 17 0x5042504140a8408580544081a061506140515021a465a16581546154215460525061) = box36647_10_gram446_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x5042504140a8408580544081a061506140515021a465a16581546154215460525061 box36647_10_gram446_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x5042504140a8408580544081a06150614051 box36647_10_gram446_run8_eq (box36647_10_gram446_run16_eq))

def box36647_10_gram446 : Tree 11 := .close 17 0x5042504140a8408580544081a061506140515021a465a16581546154215460525061
private theorem box36647_10_gram446_checked : box36647_10_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram445_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram446_run (by decide +kernel)

private def box36647_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram445_right.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a1659564635481546154a3929382a4526052506142518210))).map Grid.toRows)
private def box36647_10_gram447_run0 : Option (Grid 11) := box36647_10_gram447_run0Rows.map Grid.ofRows
private theorem box36647_10_gram447_run0_eq : (box36647_10_gram445_right.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a1659564635481546154a3929382a4526052506142518210)) = box36647_10_gram447_run0 := by decide +kernel

private def box36647_10_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram447_run0.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a165956463548154))).map Grid.toRows)
private def box36647_10_gram447_run8 : Option (Grid 11) := box36647_10_gram447_run8Rows.map Grid.ofRows
private theorem box36647_10_gram447_run8_eq : (box36647_10_gram447_run0.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a165956463548154)) = box36647_10_gram447_run8 := by decide +kernel

private def box36647_10_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram447_run8.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a0615061))).map Grid.toRows)
private def box36647_10_gram447_run16 : Option (Grid 11) := box36647_10_gram447_run16Rows.map Grid.ofRows
private theorem box36647_10_gram447_run16_eq : (box36647_10_gram447_run8.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a840858054a3424081a361a0615061)) = box36647_10_gram447_run16 := by decide +kernel

private def box36647_10_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram447_run16.bind (run row36647Orientation.signs 7 0xa083a052a34250425041324043a8))).map Grid.toRows)
private def box36647_10_gram447_run24 : Option (Grid 11) := box36647_10_gram447_run24Rows.map Grid.ofRows
private theorem box36647_10_gram447_run24_eq : (box36647_10_gram447_run16.bind (run row36647Orientation.signs 7 0xa083a052a34250425041324043a8)) = box36647_10_gram447_run24 := by decide +kernel

private theorem box36647_10_gram447_run : box36647_10_gram445_right.bind (run row36647Orientation.signs 31 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a1659564635481546154a3929382a4526052506142518210) = box36647_10_gram447_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a1659564635481546154a3929382a4526052506142518210 box36647_10_gram447_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a165956463548154 box36647_10_gram447_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa083a052a34250425041324043a840a840858054a3424081a361a0615061 box36647_10_gram447_run16_eq (box36647_10_gram447_run24_eq)))

def box36647_10_gram447 : Tree 11 := .close 31 0xa083a052a34250425041324043a840a840858054a3424081a361a061506185a943a8a4654265a1659564635481546154a3929382a4526052506142518210
private theorem box36647_10_gram447_checked : box36647_10_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram445_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram447_run (by decide +kernel)

def box36647_10_gram445 : Tree 11 := .split 30 0x8041321082a998548154637240513120321085a99854605292a1a9615021312085a9a165216561546152a96185a66194915421546152a26542659564 4 5 (54905025948748) box36647_10_gram446 box36647_10_gram447
private theorem box36647_10_gram445_checked : box36647_10_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram444_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram445_run box36647_10_gram445_left_eq box36647_10_gram445_right_eq box36647_10_gram446_checked box36647_10_gram447_checked

private def box36647_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram444_right.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a2659864956486546354925421546152a961))).map Grid.toRows)
private def box36647_10_gram448_run0 : Option (Grid 11) := box36647_10_gram448_run0Rows.map Grid.ofRows
private theorem box36647_10_gram448_run0_eq : (box36647_10_gram444_right.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a2659864956486546354925421546152a961)) = box36647_10_gram448_run0 := by decide +kernel

private def box36647_10_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run0.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a265))).map Grid.toRows)
private def box36647_10_gram448_run8 : Option (Grid 11) := box36647_10_gram448_run8Rows.map Grid.ofRows
private theorem box36647_10_gram448_run8_eq : (box36647_10_gram448_run0.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a265)) = box36647_10_gram448_run8 := by decide +kernel

private def box36647_10_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run8.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a97496429698547654925491542154))).map Grid.toRows)
private def box36647_10_gram448_run16 : Option (Grid 11) := box36647_10_gram448_run16Rows.map Grid.ofRows
private theorem box36647_10_gram448_run16_eq : (box36647_10_gram448_run8.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a97496429698547654925491542154)) = box36647_10_gram448_run16 := by decide +kernel

private def box36647_10_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run16.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a961405150213120))).map Grid.toRows)
private def box36647_10_gram448_run24 : Option (Grid 11) := box36647_10_gram448_run24Rows.map Grid.ofRows
private theorem box36647_10_gram448_run24_eq : (box36647_10_gram448_run16.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a961405150213120)) = box36647_10_gram448_run24 := by decide +kernel

private def box36647_10_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run24.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a94296927676946194985491548154))).map Grid.toRows)
private def box36647_10_gram448_run32 : Option (Grid 11) := box36647_10_gram448_run32Rows.map Grid.ofRows
private theorem box36647_10_gram448_run32_eq : (box36647_10_gram448_run24.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a94296927676946194985491548154)) = box36647_10_gram448_run32 := by decide +kernel

private def box36647_10_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run32.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a9618041))).map Grid.toRows)
private def box36647_10_gram448_run40 : Option (Grid 11) := box36647_10_gram448_run40Rows.map Grid.ofRows
private theorem box36647_10_gram448_run40_eq : (box36647_10_gram448_run32.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a9618041)) = box36647_10_gram448_run40 := by decide +kernel

private def box36647_10_gram448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run40.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a9))).map Grid.toRows)
private def box36647_10_gram448_run48 : Option (Grid 11) := box36647_10_gram448_run48Rows.map Grid.ofRows
private theorem box36647_10_gram448_run48_eq : (box36647_10_gram448_run40.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a9)) = box36647_10_gram448_run48 := by decide +kernel

private def box36647_10_gram448_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run48.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a1))).map Grid.toRows)
private def box36647_10_gram448_run56 : Option (Grid 11) := box36647_10_gram448_run56Rows.map Grid.ofRows
private theorem box36647_10_gram448_run56_eq : (box36647_10_gram448_run48.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a1)) = box36647_10_gram448_run56 := by decide +kernel

private def box36647_10_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run56.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a9))).map Grid.toRows)
private def box36647_10_gram448_run64 : Option (Grid 11) := box36647_10_gram448_run64Rows.map Grid.ofRows
private theorem box36647_10_gram448_run64_eq : (box36647_10_gram448_run56.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a9)) = box36647_10_gram448_run64 := by decide +kernel

private def box36647_10_gram448_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run64.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a16531849854815421548054438295628652))).map Grid.toRows)
private def box36647_10_gram448_run72 : Option (Grid 11) := box36647_10_gram448_run72Rows.map Grid.ofRows
private theorem box36647_10_gram448_run72_eq : (box36647_10_gram448_run64.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a16531849854815421548054438295628652)) = box36647_10_gram448_run72 := by decide +kernel

private def box36647_10_gram448_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run72.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a165))).map Grid.toRows)
private def box36647_10_gram448_run80 : Option (Grid 11) := box36647_10_gram448_run80Rows.map Grid.ofRows
private theorem box36647_10_gram448_run80_eq : (box36647_10_gram448_run72.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a165)) = box36647_10_gram448_run80 := by decide +kernel

private def box36647_10_gram448_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram448_run80.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1))).map Grid.toRows)
private def box36647_10_gram448_run88 : Option (Grid 11) := box36647_10_gram448_run88Rows.map Grid.ofRows
private theorem box36647_10_gram448_run88_eq : (box36647_10_gram448_run80.bind (run row36647Orientation.signs 8 0xa065a083a382508280526052a34232a1)) = box36647_10_gram448_run88 := by decide +kernel

private theorem box36647_10_gram448_run : box36647_10_gram444_right.bind (run row36647Orientation.signs 96 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a2659864956486546354925421546152a961) = box36647_10_gram448_run88 :=
  run_from_eq row36647Orientation.signs 8 88 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a2659864956486546354925421546152a961 box36647_10_gram448_run0_eq (run_from_eq row36647Orientation.signs 8 80 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a265 box36647_10_gram448_run8_eq (run_from_eq row36647Orientation.signs 8 72 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a97496429698547654925491542154 box36647_10_gram448_run16_eq (run_from_eq row36647Orientation.signs 8 64 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a961405150213120 box36647_10_gram448_run24_eq (run_from_eq row36647Orientation.signs 8 56 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a94296927676946194985491548154 box36647_10_gram448_run32_eq (run_from_eq row36647Orientation.signs 8 48 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a9618041 box36647_10_gram448_run40_eq (run_from_eq row36647Orientation.signs 8 40 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a9 box36647_10_gram448_run48_eq (run_from_eq row36647Orientation.signs 8 32 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a1 box36647_10_gram448_run56_eq (run_from_eq row36647Orientation.signs 8 24 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a9 box36647_10_gram448_run64_eq (run_from_eq row36647Orientation.signs 8 16 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a16531849854815421548054438295628652 box36647_10_gram448_run72_eq (run_from_eq row36647Orientation.signs 8 8 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a165 box36647_10_gram448_run80_eq (box36647_10_gram448_run88_eq)))))))))))

def box36647_10_gram448 : Tree 11 := .close 96 0xa065a083a382508280526052a34232a1504131603240821082a963a84085a1653184985481542154805443829562865261526052a34250425041821085a982a943a84296408581548054a392938292a14081a9615061405150218210321085a982a9985481542154a4526152a961804185a9429692767694619498549154815421549562615292a1a96140515021312085a974964296985476549254915421546152a96185a985a6749642967465a2659864956486546354925421546152a961
private theorem box36647_10_gram448_checked : box36647_10_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram444_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram448_run (by decide +kernel)

def box36647_10_gram444 : Tree 11 := .split 23 0x429692542154a05242969254506181a94296615292a1a961425121a96152a96121a96194a9649864915495646154 5 6 (136319630653016) box36647_10_gram445 box36647_10_gram448
private theorem box36647_10_gram444_checked : box36647_10_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram443_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram444_run box36647_10_gram444_left_eq box36647_10_gram444_right_eq box36647_10_gram445_checked box36647_10_gram448_checked

private def box36647_10_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram443_right.bind (run row36647Orientation.signs 8 0x637231202154a0626052425121a642656194915442a698649564))).map Grid.toRows)
private def box36647_10_gram449_run0 : Option (Grid 11) := box36647_10_gram449_run0Rows.map Grid.ofRows
private theorem box36647_10_gram449_run0_eq : (box36647_10_gram443_right.bind (run row36647Orientation.signs 8 0x637231202154a0626052425121a642656194915442a698649564)) = box36647_10_gram449_run0 := by decide +kernel

private def box36647_10_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram449_run0.bind (run row36647Orientation.signs 5 0x637231202154a0626052))).map Grid.toRows)
private def box36647_10_gram449_run8 : Option (Grid 11) := box36647_10_gram449_run8Rows.map Grid.ofRows
private theorem box36647_10_gram449_run8_eq : (box36647_10_gram449_run0.bind (run row36647Orientation.signs 5 0x637231202154a0626052)) = box36647_10_gram449_run8 := by decide +kernel

private theorem box36647_10_gram449_run : box36647_10_gram443_right.bind (run row36647Orientation.signs 13 0x637231202154a0626052425121a642656194915442a698649564) = box36647_10_gram449_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x637231202154a0626052425121a642656194915442a698649564 box36647_10_gram449_run0_eq (box36647_10_gram449_run8_eq)

private def box36647_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram449_run8 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram449_left : Option (Grid 11) := box36647_10_gram449_leftRows.map Grid.ofRows
private theorem box36647_10_gram449_left_eq : splitChild? row36647Orientation.signs box36647_10_gram449_run8 0 0 5 6 (136319630653016) false = box36647_10_gram449_left := by decide +kernel

private def box36647_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram449_run8 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram449_right : Option (Grid 11) := box36647_10_gram449_rightRows.map Grid.ofRows
private theorem box36647_10_gram449_right_eq : splitChild? row36647Orientation.signs box36647_10_gram449_run8 0 0 5 6 (136319630653016) true = box36647_10_gram449_right := by decide +kernel

private def box36647_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram449_left.bind (run row36647Orientation.signs 6 0x526464525461426561546152))).map Grid.toRows)
private def box36647_10_gram450_run0 : Option (Grid 11) := box36647_10_gram450_run0Rows.map Grid.ofRows
private theorem box36647_10_gram450_run0_eq : (box36647_10_gram449_left.bind (run row36647Orientation.signs 6 0x526464525461426561546152)) = box36647_10_gram450_run0 := by decide +kernel

private theorem box36647_10_gram450_run : box36647_10_gram449_left.bind (run row36647Orientation.signs 6 0x526464525461426561546152) = box36647_10_gram450_run0 :=
  box36647_10_gram450_run0_eq

def box36647_10_gram450 : Tree 11 := .close 6 0x526464525461426561546152
private theorem box36647_10_gram450_checked : box36647_10_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram449_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram450_run (by decide +kernel)

private def box36647_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram449_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465a2654265a16595646354615461523210))).map Grid.toRows)
private def box36647_10_gram451_run0 : Option (Grid 11) := box36647_10_gram451_run0Rows.map Grid.ofRows
private theorem box36647_10_gram451_run0_eq : (box36647_10_gram449_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465a2654265a16595646354615461523210)) = box36647_10_gram451_run0 := by decide +kernel

private def box36647_10_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram451_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465))).map Grid.toRows)
private def box36647_10_gram451_run8 : Option (Grid 11) := box36647_10_gram451_run8Rows.map Grid.ofRows
private theorem box36647_10_gram451_run8_eq : (box36647_10_gram451_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465)) = box36647_10_gram451_run8 := by decide +kernel

private def box36647_10_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram451_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154))).map Grid.toRows)
private def box36647_10_gram451_run16 : Option (Grid 11) := box36647_10_gram451_run16Rows.map Grid.ofRows
private theorem box36647_10_gram451_run16_eq : (box36647_10_gram451_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a061804181a943a8429692549154)) = box36647_10_gram451_run16 := by decide +kernel

private def box36647_10_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram451_run16.bind (run row36647Orientation.signs 4 0xa120a2102154a083))).map Grid.toRows)
private def box36647_10_gram451_run24 : Option (Grid 11) := box36647_10_gram451_run24Rows.map Grid.ofRows
private theorem box36647_10_gram451_run24_eq : (box36647_10_gram451_run16.bind (run row36647Orientation.signs 4 0xa120a2102154a083)) = box36647_10_gram451_run24 := by decide +kernel

private theorem box36647_10_gram451_run : box36647_10_gram449_right.bind (run row36647Orientation.signs 28 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465a2654265a16595646354615461523210) = box36647_10_gram451_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465a2654265a16595646354615461523210 box36647_10_gram451_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465 box36647_10_gram451_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a2102154a083a342a061804181a943a8429692549154 box36647_10_gram451_run16_eq (box36647_10_gram451_run24_eq)))

def box36647_10_gram451 : Tree 11 := .close 28 0xa120a2102154a083a342a061804181a943a8429692549154a4526052a961a361506140515021a465a2654265a16595646354615461523210
private theorem box36647_10_gram451_checked : box36647_10_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram449_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram451_run (by decide +kernel)

def box36647_10_gram449 : Tree 11 := .split 13 0x637231202154a0626052425121a642656194915442a698649564 5 6 (136319630653016) box36647_10_gram450 box36647_10_gram451
private theorem box36647_10_gram449_checked : box36647_10_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram443_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram449_run box36647_10_gram449_left_eq box36647_10_gram449_right_eq box36647_10_gram450_checked box36647_10_gram451_checked

def box36647_10_gram443 : Tree 11 := .split 0 0x0 4 6 (-186420925855644) box36647_10_gram444 box36647_10_gram449
private theorem box36647_10_gram443_checked : box36647_10_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram442_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram443_run box36647_10_gram443_left_eq box36647_10_gram443_right_eq box36647_10_gram444_checked box36647_10_gram449_checked

private def box36647_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram442_right.bind (run row36647Orientation.signs 8 0xa062605250618254615242512154425121a9429692a1a961615221a96194a9649154a4659564))).map Grid.toRows)
private def box36647_10_gram452_run0 : Option (Grid 11) := box36647_10_gram452_run0Rows.map Grid.ofRows
private theorem box36647_10_gram452_run0_eq : (box36647_10_gram442_right.bind (run row36647Orientation.signs 8 0xa062605250618254615242512154425121a9429692a1a961615221a96194a9649154a4659564)) = box36647_10_gram452_run0 := by decide +kernel

private def box36647_10_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram452_run0.bind (run row36647Orientation.signs 8 0xa062605250618254615242512154425121a9429692a1))).map Grid.toRows)
private def box36647_10_gram452_run8 : Option (Grid 11) := box36647_10_gram452_run8Rows.map Grid.ofRows
private theorem box36647_10_gram452_run8_eq : (box36647_10_gram452_run0.bind (run row36647Orientation.signs 8 0xa062605250618254615242512154425121a9429692a1)) = box36647_10_gram452_run8 := by decide +kernel

private def box36647_10_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram452_run8.bind (run row36647Orientation.signs 3 0xa06260525061))).map Grid.toRows)
private def box36647_10_gram452_run16 : Option (Grid 11) := box36647_10_gram452_run16Rows.map Grid.ofRows
private theorem box36647_10_gram452_run16_eq : (box36647_10_gram452_run8.bind (run row36647Orientation.signs 3 0xa06260525061)) = box36647_10_gram452_run16 := by decide +kernel

private theorem box36647_10_gram452_run : box36647_10_gram442_right.bind (run row36647Orientation.signs 19 0xa062605250618254615242512154425121a9429692a1a961615221a96194a9649154a4659564) = box36647_10_gram452_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa062605250618254615242512154425121a9429692a1a961615221a96194a9649154a4659564 box36647_10_gram452_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa062605250618254615242512154425121a9429692a1 box36647_10_gram452_run8_eq (box36647_10_gram452_run16_eq))

private def box36647_10_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram452_run16 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram452_left : Option (Grid 11) := box36647_10_gram452_leftRows.map Grid.ofRows
private theorem box36647_10_gram452_left_eq : splitChild? row36647Orientation.signs box36647_10_gram452_run16 0 0 4 6 (-186420925855644) false = box36647_10_gram452_left := by decide +kernel

private def box36647_10_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram452_run16 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram452_right : Option (Grid 11) := box36647_10_gram452_rightRows.map Grid.ofRows
private theorem box36647_10_gram452_right_eq : splitChild? row36647Orientation.signs box36647_10_gram452_run16 0 0 4 6 (-186420925855644) true = box36647_10_gram452_right := by decide +kernel

private def box36647_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram452_left.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a985a6a49674967465986495648654a961))).map Grid.toRows)
private def box36647_10_gram453_run0 : Option (Grid 11) := box36647_10_gram453_run0Rows.map Grid.ofRows
private theorem box36647_10_gram453_run0_eq : (box36647_10_gram452_left.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a985a6a49674967465986495648654a961)) = box36647_10_gram453_run0 := by decide +kernel

private def box36647_10_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run0.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a9))).map Grid.toRows)
private def box36647_10_gram453_run8 : Option (Grid 11) := box36647_10_gram453_run8Rows.map Grid.ofRows
private theorem box36647_10_gram453_run8_eq : (box36647_10_gram453_run0.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a9)) = box36647_10_gram453_run8 := by decide +kernel

private def box36647_10_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run8.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a974967694215461523120749642967694925421547496429692767694))).map Grid.toRows)
private def box36647_10_gram453_run16 : Option (Grid 11) := box36647_10_gram453_run16Rows.map Grid.ofRows
private theorem box36647_10_gram453_run16_eq : (box36647_10_gram453_run8.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a974967694215461523120749642967694925421547496429692767694)) = box36647_10_gram453_run16 := by decide +kernel

private def box36647_10_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run16.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a9749676942154615231207496))).map Grid.toRows)
private def box36647_10_gram453_run24 : Option (Grid 11) := box36647_10_gram453_run24Rows.map Grid.ofRows
private theorem box36647_10_gram453_run24_eq : (box36647_10_gram453_run16.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a9749676942154615231207496)) = box36647_10_gram453_run24 := by decide +kernel

private def box36647_10_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run24.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120))).map Grid.toRows)
private def box36647_10_gram453_run32 : Option (Grid 11) := box36647_10_gram453_run32Rows.map Grid.ofRows
private theorem box36647_10_gram453_run32_eq : (box36647_10_gram453_run24.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120)) = box36647_10_gram453_run32 := by decide +kernel

private def box36647_10_gram453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run32.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a9613120321074967694985421547496))).map Grid.toRows)
private def box36647_10_gram453_run40 : Option (Grid 11) := box36647_10_gram453_run40Rows.map Grid.ofRows
private theorem box36647_10_gram453_run40_eq : (box36647_10_gram453_run32.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a9613120321074967694985421547496)) = box36647_10_gram453_run40 := by decide +kernel

private def box36647_10_gram453_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run40.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1))).map Grid.toRows)
private def box36647_10_gram453_run48 : Option (Grid 11) := box36647_10_gram453_run48Rows.map Grid.ofRows
private theorem box36647_10_gram453_run48_eq : (box36647_10_gram453_run40.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1)) = box36647_10_gram453_run48 := by decide +kernel

private def box36647_10_gram453_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run48.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a96131203210))).map Grid.toRows)
private def box36647_10_gram453_run56 : Option (Grid 11) := box36647_10_gram453_run56Rows.map Grid.ofRows
private theorem box36647_10_gram453_run56_eq : (box36647_10_gram453_run48.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a96131203210)) = box36647_10_gram453_run56 := by decide +kernel

private def box36647_10_gram453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run56.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296))).map Grid.toRows)
private def box36647_10_gram453_run64 : Option (Grid 11) := box36647_10_gram453_run64Rows.map Grid.ofRows
private theorem box36647_10_gram453_run64_eq : (box36647_10_gram453_run56.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296)) = box36647_10_gram453_run64 := by decide +kernel

private def box36647_10_gram453_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run64.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a974967694))).map Grid.toRows)
private def box36647_10_gram453_run72 : Option (Grid 11) := box36647_10_gram453_run72Rows.map Grid.ofRows
private theorem box36647_10_gram453_run72_eq : (box36647_10_gram453_run64.bind (run row36647Orientation.signs 8 0x85a9749642969276769498546152954292a1a9613120321085a974967694)) = box36647_10_gram453_run72 := by decide +kernel

private def box36647_10_gram453_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_run72.bind (run row36647Orientation.signs 7 0x85a9749642969276769498546152))).map Grid.toRows)
private def box36647_10_gram453_run80 : Option (Grid 11) := box36647_10_gram453_run80Rows.map Grid.ofRows
private theorem box36647_10_gram453_run80_eq : (box36647_10_gram453_run72.bind (run row36647Orientation.signs 7 0x85a9749642969276769498546152)) = box36647_10_gram453_run80 := by decide +kernel

private theorem box36647_10_gram453_run : box36647_10_gram452_left.bind (run row36647Orientation.signs 87 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a985a6a49674967465986495648654a961) = box36647_10_gram453_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a985a6a49674967465986495648654a961 box36647_10_gram453_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a9 box36647_10_gram453_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a974967694215461523120749642967694925421547496429692767694 box36647_10_gram453_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a9749676942154615231207496 box36647_10_gram453_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120 box36647_10_gram453_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a9613120321074967694985421547496 box36647_10_gram453_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1 box36647_10_gram453_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a96131203210 box36647_10_gram453_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296 box36647_10_gram453_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x85a9749642969276769498546152954292a1a9613120321085a974967694 box36647_10_gram453_run72_eq (box36647_10_gram453_run80_eq))))))))))

private def box36647_10_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram453_run80 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram453_left : Option (Grid 11) := box36647_10_gram453_leftRows.map Grid.ofRows
private theorem box36647_10_gram453_left_eq : splitChild? row36647Orientation.signs box36647_10_gram453_run80 0 0 5 6 (136319630653016) false = box36647_10_gram453_left := by decide +kernel

private def box36647_10_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram453_run80 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram453_right : Option (Grid 11) := box36647_10_gram453_rightRows.map Grid.ofRows
private theorem box36647_10_gram453_right_eq : splitChild? row36647Orientation.signs box36647_10_gram453_run80 0 0 5 6 (136319630653016) true = box36647_10_gram453_right := by decide +kernel

private def box36647_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a1657694985421549562615292a1a9613210))).map Grid.toRows)
private def box36647_10_gram454_run0 : Option (Grid 11) := box36647_10_gram454_run0Rows.map Grid.ofRows
private theorem box36647_10_gram454_run0_eq : (box36647_10_gram453_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a1657694985421549562615292a1a9613210)) = box36647_10_gram454_run0 := by decide +kernel

private def box36647_10_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a165))).map Grid.toRows)
private def box36647_10_gram454_run8 : Option (Grid 11) := box36647_10_gram454_run8Rows.map Grid.ofRows
private theorem box36647_10_gram454_run8_eq : (box36647_10_gram454_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a165)) = box36647_10_gram454_run8 := by decide +kernel

private def box36647_10_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a96140515021))).map Grid.toRows)
private def box36647_10_gram454_run16 : Option (Grid 11) := box36647_10_gram454_run16Rows.map Grid.ofRows
private theorem box36647_10_gram454_run16_eq : (box36647_10_gram454_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a96140515021)) = box36647_10_gram454_run16 := by decide +kernel

private def box36647_10_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854))).map Grid.toRows)
private def box36647_10_gram454_run24 : Option (Grid 11) := box36647_10_gram454_run24Rows.map Grid.ofRows
private theorem box36647_10_gram454_run24_eq : (box36647_10_gram454_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854)) = box36647_10_gram454_run24 := by decide +kernel

private def box36647_10_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1))).map Grid.toRows)
private def box36647_10_gram454_run32 : Option (Grid 11) := box36647_10_gram454_run32Rows.map Grid.ofRows
private theorem box36647_10_gram454_run32_eq : (box36647_10_gram454_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1)) = box36647_10_gram454_run32 := by decide +kernel

private def box36647_10_gram454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a974964296))).map Grid.toRows)
private def box36647_10_gram454_run40 : Option (Grid 11) := box36647_10_gram454_run40Rows.map Grid.ofRows
private theorem box36647_10_gram454_run40_eq : (box36647_10_gram454_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a974964296)) = box36647_10_gram454_run40 := by decide +kernel

private def box36647_10_gram454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382))).map Grid.toRows)
private def box36647_10_gram454_run48 : Option (Grid 11) := box36647_10_gram454_run48Rows.map Grid.ofRows
private theorem box36647_10_gram454_run48_eq : (box36647_10_gram454_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382)) = box36647_10_gram454_run48 := by decide +kernel

private def box36647_10_gram454_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a342))).map Grid.toRows)
private def box36647_10_gram454_run56 : Option (Grid 11) := box36647_10_gram454_run56Rows.map Grid.ofRows
private theorem box36647_10_gram454_run56_eq : (box36647_10_gram454_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a3428041a021324043a8a342408143a8a342)) = box36647_10_gram454_run56 := by decide +kernel

private def box36647_10_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram454_run56.bind (run row36647Orientation.signs 5 0x21a0a120a210a083a342))).map Grid.toRows)
private def box36647_10_gram454_run64 : Option (Grid 11) := box36647_10_gram454_run64Rows.map Grid.ofRows
private theorem box36647_10_gram454_run64_eq : (box36647_10_gram454_run56.bind (run row36647Orientation.signs 5 0x21a0a120a210a083a342)) = box36647_10_gram454_run64 := by decide +kernel

private theorem box36647_10_gram454_run : box36647_10_gram453_left.bind (run row36647Orientation.signs 69 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a1657694985421549562615292a1a9613210) = box36647_10_gram454_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a1657694985421549562615292a1a9613210 box36647_10_gram454_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a165 box36647_10_gram454_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a96140515021 box36647_10_gram454_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854 box36647_10_gram454_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1 box36647_10_gram454_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a974964296 box36647_10_gram454_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382 box36647_10_gram454_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x21a0a120a210a083a3428041a021324043a8a342408143a8a342 box36647_10_gram454_run56_eq (box36647_10_gram454_run64_eq))))))))

def box36647_10_gram454 : Tree 11 := .close 69 0x21a0a120a210a083a3428041a021324043a8a342408143a8a34243a842969276769481542154a3929382a45292a1a961821085a982a9749642969276a1657694985481549562615292a1a961804185a974969276a16576949854815421549562615292a1a9614051502185a9749642969276a4657465a265a1657694985421549562615292a1a9613210
private theorem box36647_10_gram454_checked : box36647_10_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram453_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram454_run (by decide +kernel)

private def box36647_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram453_right.bind (run row36647Orientation.signs 8 0xa1202154a083a3428041a0213210429631849254815443724051502185a9a4657465a2659564))).map Grid.toRows)
private def box36647_10_gram455_run0 : Option (Grid 11) := box36647_10_gram455_run0Rows.map Grid.ofRows
private theorem box36647_10_gram455_run0_eq : (box36647_10_gram453_right.bind (run row36647Orientation.signs 8 0xa1202154a083a3428041a0213210429631849254815443724051502185a9a4657465a2659564)) = box36647_10_gram455_run0 := by decide +kernel

private def box36647_10_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram455_run0.bind (run row36647Orientation.signs 8 0xa1202154a083a3428041a02132104296318492548154))).map Grid.toRows)
private def box36647_10_gram455_run8 : Option (Grid 11) := box36647_10_gram455_run8Rows.map Grid.ofRows
private theorem box36647_10_gram455_run8_eq : (box36647_10_gram455_run0.bind (run row36647Orientation.signs 8 0xa1202154a083a3428041a02132104296318492548154)) = box36647_10_gram455_run8 := by decide +kernel

private def box36647_10_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram455_run8.bind (run row36647Orientation.signs 3 0xa1202154a083))).map Grid.toRows)
private def box36647_10_gram455_run16 : Option (Grid 11) := box36647_10_gram455_run16Rows.map Grid.ofRows
private theorem box36647_10_gram455_run16_eq : (box36647_10_gram455_run8.bind (run row36647Orientation.signs 3 0xa1202154a083)) = box36647_10_gram455_run16 := by decide +kernel

private theorem box36647_10_gram455_run : box36647_10_gram453_right.bind (run row36647Orientation.signs 19 0xa1202154a083a3428041a0213210429631849254815443724051502185a9a4657465a2659564) = box36647_10_gram455_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa1202154a083a3428041a0213210429631849254815443724051502185a9a4657465a2659564 box36647_10_gram455_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa1202154a083a3428041a02132104296318492548154 box36647_10_gram455_run8_eq (box36647_10_gram455_run16_eq))

def box36647_10_gram455 : Tree 11 := .close 19 0xa1202154a083a3428041a0213210429631849254815443724051502185a9a4657465a2659564
private theorem box36647_10_gram455_checked : box36647_10_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram453_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram455_run (by decide +kernel)

def box36647_10_gram453 : Tree 11 := .split 87 0x85a9749642969276769498546152954292a1a9613120321085a9749676949854215461523120321085a974964296927676949854215492a1a9613120321085a974964296927676946152954292a1a96131203210749676949854215474964296927676946152954292a1a9613120321085a97496769421546152312074964296769492542154749642969276769492a1a9617496769461849154815481a985a6a49674967465986495648654a961 5 6 (136319630653016) box36647_10_gram454 box36647_10_gram455
private theorem box36647_10_gram453_checked : box36647_10_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram452_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram453_run box36647_10_gram453_left_eq box36647_10_gram453_right_eq box36647_10_gram454_checked box36647_10_gram455_checked

private def box36647_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram452_right.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a9429692549154215485424296925498649564))).map Grid.toRows)
private def box36647_10_gram456_run0 : Option (Grid 11) := box36647_10_gram456_run0Rows.map Grid.ofRows
private theorem box36647_10_gram456_run0_eq : (box36647_10_gram452_right.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a9429692549154215485424296925498649564)) = box36647_10_gram456_run0 := by decide +kernel

private def box36647_10_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_run0.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a94296))).map Grid.toRows)
private def box36647_10_gram456_run8 : Option (Grid 11) := box36647_10_gram456_run8Rows.map Grid.ofRows
private theorem box36647_10_gram456_run8_eq : (box36647_10_gram456_run0.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a94296)) = box36647_10_gram456_run8 := by decide +kernel

private def box36647_10_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_run8.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a961312032104296925421546152))).map Grid.toRows)
private def box36647_10_gram456_run16 : Option (Grid 11) := box36647_10_gram456_run16Rows.map Grid.ofRows
private theorem box36647_10_gram456_run16_eq : (box36647_10_gram456_run8.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a961312032104296925421546152)) = box36647_10_gram456_run16 := by decide +kernel

private def box36647_10_gram456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_run16.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a9429692542154))).map Grid.toRows)
private def box36647_10_gram456_run24 : Option (Grid 11) := box36647_10_gram456_run24Rows.map Grid.ofRows
private theorem box36647_10_gram456_run24_eq : (box36647_10_gram456_run16.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a9429692542154)) = box36647_10_gram456_run24 := by decide +kernel

private def box36647_10_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_run24.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a942969854925421546152))).map Grid.toRows)
private def box36647_10_gram456_run32 : Option (Grid 11) := box36647_10_gram456_run32Rows.map Grid.ofRows
private theorem box36647_10_gram456_run32_eq : (box36647_10_gram456_run24.bind (run row36647Orientation.signs 8 0x85a99854925421546152a961321085a942969854925421546152)) = box36647_10_gram456_run32 := by decide +kernel

private def box36647_10_gram456_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_run32.bind (run row36647Orientation.signs 5 0x85a99854925421546152))).map Grid.toRows)
private def box36647_10_gram456_run40 : Option (Grid 11) := box36647_10_gram456_run40Rows.map Grid.ofRows
private theorem box36647_10_gram456_run40_eq : (box36647_10_gram456_run32.bind (run row36647Orientation.signs 5 0x85a99854925421546152)) = box36647_10_gram456_run40 := by decide +kernel

private theorem box36647_10_gram456_run : box36647_10_gram452_right.bind (run row36647Orientation.signs 45 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a9429692549154215485424296925498649564) = box36647_10_gram456_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a9429692549154215485424296925498649564 box36647_10_gram456_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a94296 box36647_10_gram456_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a961312032104296925421546152 box36647_10_gram456_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a9429692542154 box36647_10_gram456_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x85a99854925421546152a961321085a942969854925421546152 box36647_10_gram456_run32_eq (box36647_10_gram456_run40_eq)))))

private def box36647_10_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram456_run40 0 0 5 6 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram456_left : Option (Grid 11) := box36647_10_gram456_leftRows.map Grid.ofRows
private theorem box36647_10_gram456_left_eq : splitChild? row36647Orientation.signs box36647_10_gram456_run40 0 0 5 6 (136319630653016) false = box36647_10_gram456_left := by decide +kernel

private def box36647_10_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram456_run40 0 0 5 6 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram456_right : Option (Grid 11) := box36647_10_gram456_rightRows.map Grid.ofRows
private theorem box36647_10_gram456_right_eq : splitChild? row36647Orientation.signs box36647_10_gram456_run40 0 0 5 6 (136319630653016) true = box36647_10_gram456_right := by decide +kernel

private def box36647_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_left.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a165716521659564985491546154a452615240515021))).map Grid.toRows)
private def box36647_10_gram457_run0 : Option (Grid 11) := box36647_10_gram457_run0Rows.map Grid.ofRows
private theorem box36647_10_gram457_run0_eq : (box36647_10_gram456_left.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a165716521659564985491546154a452615240515021)) = box36647_10_gram457_run0 := by decide +kernel

private def box36647_10_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run0.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a16571652165))).map Grid.toRows)
private def box36647_10_gram457_run8 : Option (Grid 11) := box36647_10_gram457_run8Rows.map Grid.ofRows
private theorem box36647_10_gram457_run8_eq : (box36647_10_gram457_run0.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a16571652165)) = box36647_10_gram457_run8 := by decide +kernel

private def box36647_10_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run8.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a9619561405180415021))).map Grid.toRows)
private def box36647_10_gram457_run16 : Option (Grid 11) := box36647_10_gram457_run16Rows.map Grid.ofRows
private theorem box36647_10_gram457_run16_eq : (box36647_10_gram457_run8.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a9619561405180415021)) = box36647_10_gram457_run16 := by decide +kernel

private def box36647_10_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run16.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a392))).map Grid.toRows)
private def box36647_10_gram457_run24 : Option (Grid 11) := box36647_10_gram457_run24Rows.map Grid.ofRows
private theorem box36647_10_gram457_run24_eq : (box36647_10_gram457_run16.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a392)) = box36647_10_gram457_run24 := by decide +kernel

private def box36647_10_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run24.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a9))).map Grid.toRows)
private def box36647_10_gram457_run32 : Option (Grid 11) := box36647_10_gram457_run32Rows.map Grid.ofRows
private theorem box36647_10_gram457_run32_eq : (box36647_10_gram457_run24.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a9)) = box36647_10_gram457_run32 := by decide +kernel

private def box36647_10_gram457_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run32.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562))).map Grid.toRows)
private def box36647_10_gram457_run40 : Option (Grid 11) := box36647_10_gram457_run40Rows.map Grid.ofRows
private theorem box36647_10_gram457_run40_eq : (box36647_10_gram457_run32.bind (run row36647Orientation.signs 8 0x312032103197719532a4938491649854915443829562)) = box36647_10_gram457_run40 := by decide +kernel

private def box36647_10_gram457_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram457_run40.bind (run row36647Orientation.signs 3 0x312032103197))).map Grid.toRows)
private def box36647_10_gram457_run48 : Option (Grid 11) := box36647_10_gram457_run48Rows.map Grid.ofRows
private theorem box36647_10_gram457_run48_eq : (box36647_10_gram457_run40.bind (run row36647Orientation.signs 3 0x312032103197)) = box36647_10_gram457_run48 := by decide +kernel

private theorem box36647_10_gram457_run : box36647_10_gram456_left.bind (run row36647Orientation.signs 51 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a165716521659564985491546154a452615240515021) = box36647_10_gram457_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a165716521659564985491546154a452615240515021 box36647_10_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a16571652165 box36647_10_gram457_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a9619561405180415021 box36647_10_gram457_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a392 box36647_10_gram457_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a9 box36647_10_gram457_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x312032103197719532a4938491649854915443829562 box36647_10_gram457_run40_eq (box36647_10_gram457_run48_eq))))))

def box36647_10_gram457 : Tree 11 := .close 51 0x312032103197719532a4938491649854915443829562a462a45264523240821085a982a981a943a8429692649854915421548054a39293a192a14081a961956140518041502185a981a942a6a465a265a165716521659564985491546154a452615240515021
private theorem box36647_10_gram457_checked : box36647_10_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram456_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram457_run (by decide +kernel)

private def box36647_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram456_right.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a1657165956498549254915481549562765261529542a96140515021))).map Grid.toRows)
private def box36647_10_gram458_run0 : Option (Grid 11) := box36647_10_gram458_run0Rows.map Grid.ofRows
private theorem box36647_10_gram458_run0_eq : (box36647_10_gram456_right.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a1657165956498549254915481549562765261529542a96140515021)) = box36647_10_gram458_run0 := by decide +kernel

private def box36647_10_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run0.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a16571659564985492549154))).map Grid.toRows)
private def box36647_10_gram458_run8 : Option (Grid 11) := box36647_10_gram458_run8Rows.map Grid.ofRows
private theorem box36647_10_gram458_run8_eq : (box36647_10_gram458_run0.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a16571659564985492549154)) = box36647_10_gram458_run8 := by decide +kernel

private def box36647_10_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run8.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495))).map Grid.toRows)
private def box36647_10_gram458_run16 : Option (Grid 11) := box36647_10_gram458_run16Rows.map Grid.ofRows
private theorem box36647_10_gram458_run16_eq : (box36647_10_gram458_run8.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495)) = box36647_10_gram458_run16 := by decide +kernel

private def box36647_10_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run16.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1))).map Grid.toRows)
private def box36647_10_gram458_run24 : Option (Grid 11) := box36647_10_gram458_run24Rows.map Grid.ofRows
private theorem box36647_10_gram458_run24_eq : (box36647_10_gram458_run16.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1)) = box36647_10_gram458_run24 := by decide +kernel

private def box36647_10_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run24.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184))).map Grid.toRows)
private def box36647_10_gram458_run32 : Option (Grid 11) := box36647_10_gram458_run32Rows.map Grid.ofRows
private theorem box36647_10_gram458_run32_eq : (box36647_10_gram458_run24.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184)) = box36647_10_gram458_run32 := by decide +kernel

private def box36647_10_gram458_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run32.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a3425042))).map Grid.toRows)
private def box36647_10_gram458_run40 : Option (Grid 11) := box36647_10_gram458_run40Rows.map Grid.ofRows
private theorem box36647_10_gram458_run40_eq : (box36647_10_gram458_run32.bind (run row36647Orientation.signs 8 0xa210a165a06561542154a08361526052a3425042)) = box36647_10_gram458_run40 := by decide +kernel

private def box36647_10_gram458_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram458_run40.bind (run row36647Orientation.signs 2 0xa210a165))).map Grid.toRows)
private def box36647_10_gram458_run48 : Option (Grid 11) := box36647_10_gram458_run48Rows.map Grid.ofRows
private theorem box36647_10_gram458_run48_eq : (box36647_10_gram458_run40.bind (run row36647Orientation.signs 2 0xa210a165)) = box36647_10_gram458_run48 := by decide +kernel

private theorem box36647_10_gram458_run : box36647_10_gram456_right.bind (run row36647Orientation.signs 50 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a1657165956498549254915481549562765261529542a96140515021) = box36647_10_gram458_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a1657165956498549254915481549562765261529542a96140515021 box36647_10_gram458_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a16571659564985492549154 box36647_10_gram458_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495 box36647_10_gram458_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1 box36647_10_gram458_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184 box36647_10_gram458_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa210a165a06561542154a08361526052a3425042 box36647_10_gram458_run40_eq (box36647_10_gram458_run48_eq))))))

def box36647_10_gram458 : Tree 11 := .close 50 0xa210a165a06561542154a08361526052a342504240815061321043a84296927676943184926481542154a39293824372a45292a1a9617451804185a982a9429692767495a465a265a1657165956498549254915481549562765261529542a96140515021
private theorem box36647_10_gram458_checked : box36647_10_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram456_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram458_run (by decide +kernel)

def box36647_10_gram456 : Tree 11 := .split 45 0x85a99854925421546152a961321085a9429698549254215461529542a9613120321085a94296925421546152a96131203210429692542154615231203210429692542154312081a9429692549154215485424296925498649564 5 6 (136319630653016) box36647_10_gram457 box36647_10_gram458
private theorem box36647_10_gram456_checked : box36647_10_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram452_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram456_run box36647_10_gram456_left_eq box36647_10_gram456_right_eq box36647_10_gram457_checked box36647_10_gram458_checked

def box36647_10_gram452 : Tree 11 := .split 19 0xa062605250618254615242512154425121a9429692a1a961615221a96194a9649154a4659564 4 6 (-186420925855644) box36647_10_gram453 box36647_10_gram456
private theorem box36647_10_gram452_checked : box36647_10_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram442_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram452_run box36647_10_gram452_left_eq box36647_10_gram452_right_eq box36647_10_gram453_checked box36647_10_gram456_checked

def box36647_10_gram442 : Tree 11 := .split 4 0x82a69276a2657652 4 5 (61167687849076) box36647_10_gram443 box36647_10_gram452
theorem box36647_10_gram442_checked : box36647_10_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram422_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram442_run box36647_10_gram442_left_eq box36647_10_gram442_right_eq box36647_10_gram443_checked box36647_10_gram452_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
