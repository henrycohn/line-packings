module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram211_run : box36647_4_gram210_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram210_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram210_left

private def box36647_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram210_left 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram211_left : Option (Grid 11) := box36647_4_gram211_leftRows.map Grid.ofRows
private theorem box36647_4_gram211_left_eq : splitChild? row36647Orientation.signs box36647_4_gram210_left 0 0 4 6 (-170735203596236) false = box36647_4_gram211_left := by decide +kernel

private def box36647_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram210_left 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram211_right : Option (Grid 11) := box36647_4_gram211_rightRows.map Grid.ofRows
private theorem box36647_4_gram211_right_eq : splitChild? row36647Orientation.signs box36647_4_gram210_left 0 0 4 6 (-170735203596236) true = box36647_4_gram211_right := by decide +kernel

private def box36647_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram211_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_4_gram212_run0 : Option (Grid 11) := box36647_4_gram212_run0Rows.map Grid.ofRows
private theorem box36647_4_gram212_run0_eq : (box36647_4_gram211_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_4_gram212_run0 := by decide +kernel

private theorem box36647_4_gram212_run : box36647_4_gram211_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_4_gram212_run0 :=
  box36647_4_gram212_run0_eq

private def box36647_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram212_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram212_left : Option (Grid 11) := box36647_4_gram212_leftRows.map Grid.ofRows
private theorem box36647_4_gram212_left_eq : splitChild? row36647Orientation.signs box36647_4_gram212_run0 0 0 5 6 (119471492268051) false = box36647_4_gram212_left := by decide +kernel

private def box36647_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram212_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram212_right : Option (Grid 11) := box36647_4_gram212_rightRows.map Grid.ofRows
private theorem box36647_4_gram212_right_eq : splitChild? row36647Orientation.signs box36647_4_gram212_run0 0 0 5 6 (119471492268051) true = box36647_4_gram212_right := by decide +kernel

private def box36647_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram212_left.bind (run row36647Orientation.signs 8 0x42a6a465a452425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_4_gram213_run0 : Option (Grid 11) := box36647_4_gram213_run0Rows.map Grid.ofRows
private theorem box36647_4_gram213_run0_eq : (box36647_4_gram212_left.bind (run row36647Orientation.signs 8 0x42a6a465a452425121a642656194915442a6a2659564)) = box36647_4_gram213_run0 := by decide +kernel

private def box36647_4_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram213_run0.bind (run row36647Orientation.signs 3 0x42a6a465a452))).map Grid.toRows)
private def box36647_4_gram213_run8 : Option (Grid 11) := box36647_4_gram213_run8Rows.map Grid.ofRows
private theorem box36647_4_gram213_run8_eq : (box36647_4_gram213_run0.bind (run row36647Orientation.signs 3 0x42a6a465a452)) = box36647_4_gram213_run8 := by decide +kernel

private theorem box36647_4_gram213_run : box36647_4_gram212_left.bind (run row36647Orientation.signs 11 0x42a6a465a452425121a642656194915442a6a2659564) = box36647_4_gram213_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42a6a465a452425121a642656194915442a6a2659564 box36647_4_gram213_run0_eq (box36647_4_gram213_run8_eq)

private def box36647_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram213_run8 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram213_left : Option (Grid 11) := box36647_4_gram213_leftRows.map Grid.ofRows
private theorem box36647_4_gram213_left_eq : splitChild? row36647Orientation.signs box36647_4_gram213_run8 0 0 4 5 (55391853107820) false = box36647_4_gram213_left := by decide +kernel

private def box36647_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram213_run8 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram213_right : Option (Grid 11) := box36647_4_gram213_rightRows.map Grid.ofRows
private theorem box36647_4_gram213_right_eq : splitChild? row36647Orientation.signs box36647_4_gram213_run8 0 0 4 5 (55391853107820) true = box36647_4_gram213_right := by decide +kernel

private def box36647_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram213_left.bind (run row36647Orientation.signs 8 0x4051502142a681a6a16561542154a45242a6a465a45264526152425121a6426561949154))).map Grid.toRows)
private def box36647_4_gram214_run0 : Option (Grid 11) := box36647_4_gram214_run0Rows.map Grid.ofRows
private theorem box36647_4_gram214_run0_eq : (box36647_4_gram213_left.bind (run row36647Orientation.signs 8 0x4051502142a681a6a16561542154a45242a6a465a45264526152425121a6426561949154)) = box36647_4_gram214_run0 := by decide +kernel

private def box36647_4_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram214_run0.bind (run row36647Orientation.signs 8 0x4051502142a681a6a16561542154a45242a6a465))).map Grid.toRows)
private def box36647_4_gram214_run8 : Option (Grid 11) := box36647_4_gram214_run8Rows.map Grid.ofRows
private theorem box36647_4_gram214_run8_eq : (box36647_4_gram214_run0.bind (run row36647Orientation.signs 8 0x4051502142a681a6a16561542154a45242a6a465)) = box36647_4_gram214_run8 := by decide +kernel

private def box36647_4_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram214_run8.bind (run row36647Orientation.signs 2 0x40515021))).map Grid.toRows)
private def box36647_4_gram214_run16 : Option (Grid 11) := box36647_4_gram214_run16Rows.map Grid.ofRows
private theorem box36647_4_gram214_run16_eq : (box36647_4_gram214_run8.bind (run row36647Orientation.signs 2 0x40515021)) = box36647_4_gram214_run16 := by decide +kernel

private theorem box36647_4_gram214_run : box36647_4_gram213_left.bind (run row36647Orientation.signs 18 0x4051502142a681a6a16561542154a45242a6a465a45264526152425121a6426561949154) = box36647_4_gram214_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x4051502142a681a6a16561542154a45242a6a465a45264526152425121a6426561949154 box36647_4_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4051502142a681a6a16561542154a45242a6a465 box36647_4_gram214_run8_eq (box36647_4_gram214_run16_eq))

private def box36647_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram214_run16 0 0 5 6 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram214_left : Option (Grid 11) := box36647_4_gram214_leftRows.map Grid.ofRows
private theorem box36647_4_gram214_left_eq : splitChild? row36647Orientation.signs box36647_4_gram214_run16 0 0 5 6 (106655564436005) false = box36647_4_gram214_left := by decide +kernel

private def box36647_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram214_run16 0 0 5 6 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram214_right : Option (Grid 11) := box36647_4_gram214_rightRows.map Grid.ofRows
private theorem box36647_4_gram214_right_eq : splitChild? row36647Orientation.signs box36647_4_gram214_run16 0 0 5 6 (106655564436005) true = box36647_4_gram214_right := by decide +kernel

private def box36647_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram214_left.bind (run row36647Orientation.signs 2 0x65416152))).map Grid.toRows)
private def box36647_4_gram215_run0 : Option (Grid 11) := box36647_4_gram215_run0Rows.map Grid.ofRows
private theorem box36647_4_gram215_run0_eq : (box36647_4_gram214_left.bind (run row36647Orientation.signs 2 0x65416152)) = box36647_4_gram215_run0 := by decide +kernel

private theorem box36647_4_gram215_run : box36647_4_gram214_left.bind (run row36647Orientation.signs 2 0x65416152) = box36647_4_gram215_run0 :=
  box36647_4_gram215_run0_eq

def box36647_4_gram215 : Tree 11 := .close 2 0x65416152
private theorem box36647_4_gram215_checked : box36647_4_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram214_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram215_run (by decide +kernel)

private def box36647_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram214_right.bind (run row36647Orientation.signs 8 0x80738742704240818041821082a642a681a67495a465a265a165869495646154a452645261528041))).map Grid.toRows)
private def box36647_4_gram216_run0 : Option (Grid 11) := box36647_4_gram216_run0Rows.map Grid.ofRows
private theorem box36647_4_gram216_run0_eq : (box36647_4_gram214_right.bind (run row36647Orientation.signs 8 0x80738742704240818041821082a642a681a67495a465a265a165869495646154a452645261528041)) = box36647_4_gram216_run0 := by decide +kernel

private def box36647_4_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram216_run0.bind (run row36647Orientation.signs 8 0x80738742704240818041821082a642a681a67495a465a265))).map Grid.toRows)
private def box36647_4_gram216_run8 : Option (Grid 11) := box36647_4_gram216_run8Rows.map Grid.ofRows
private theorem box36647_4_gram216_run8_eq : (box36647_4_gram216_run0.bind (run row36647Orientation.signs 8 0x80738742704240818041821082a642a681a67495a465a265)) = box36647_4_gram216_run8 := by decide +kernel

private def box36647_4_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram216_run8.bind (run row36647Orientation.signs 4 0x8073874270424081))).map Grid.toRows)
private def box36647_4_gram216_run16 : Option (Grid 11) := box36647_4_gram216_run16Rows.map Grid.ofRows
private theorem box36647_4_gram216_run16_eq : (box36647_4_gram216_run8.bind (run row36647Orientation.signs 4 0x8073874270424081)) = box36647_4_gram216_run16 := by decide +kernel

private theorem box36647_4_gram216_run : box36647_4_gram214_right.bind (run row36647Orientation.signs 20 0x80738742704240818041821082a642a681a67495a465a265a165869495646154a452645261528041) = box36647_4_gram216_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x80738742704240818041821082a642a681a67495a465a265a165869495646154a452645261528041 box36647_4_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x80738742704240818041821082a642a681a67495a465a265 box36647_4_gram216_run8_eq (box36647_4_gram216_run16_eq))

def box36647_4_gram216 : Tree 11 := .close 20 0x80738742704240818041821082a642a681a67495a465a265a165869495646154a452645261528041
private theorem box36647_4_gram216_checked : box36647_4_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram214_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram216_run (by decide +kernel)

def box36647_4_gram214 : Tree 11 := .split 18 0x4051502142a681a6a16561542154a45242a6a465a45264526152425121a6426561949154 5 6 (106655564436005) box36647_4_gram215 box36647_4_gram216
private theorem box36647_4_gram214_checked : box36647_4_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram214_run box36647_4_gram214_left_eq box36647_4_gram214_right_eq box36647_4_gram215_checked box36647_4_gram216_checked

private def box36647_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram213_right.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542425142a621a6a46561949154a4524251))).map Grid.toRows)
private def box36647_4_gram217_run0 : Option (Grid 11) := box36647_4_gram217_run0Rows.map Grid.ofRows
private theorem box36647_4_gram217_run0_eq : (box36647_4_gram213_right.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542425142a621a6a46561949154a4524251)) = box36647_4_gram217_run0 := by decide +kernel

private def box36647_4_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run0.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542))).map Grid.toRows)
private def box36647_4_gram217_run8 : Option (Grid 11) := box36647_4_gram217_run8Rows.map Grid.ofRows
private theorem box36647_4_gram217_run8_eq : (box36647_4_gram217_run0.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542)) = box36647_4_gram217_run8 := by decide +kernel

private def box36647_4_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run8.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051))).map Grid.toRows)
private def box36647_4_gram217_run16 : Option (Grid 11) := box36647_4_gram217_run16Rows.map Grid.ofRows
private theorem box36647_4_gram217_run16_eq : (box36647_4_gram217_run8.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051)) = box36647_4_gram217_run16 := by decide +kernel

private def box36647_4_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run16.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a16586946154))).map Grid.toRows)
private def box36647_4_gram217_run24 : Option (Grid 11) := box36647_4_gram217_run24Rows.map Grid.ofRows
private theorem box36647_4_gram217_run24_eq : (box36647_4_gram217_run16.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a16586946154)) = box36647_4_gram217_run24 := by decide +kernel

private def box36647_4_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run24.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a061405180415021))).map Grid.toRows)
private def box36647_4_gram217_run32 : Option (Grid 11) := box36647_4_gram217_run32Rows.map Grid.ofRows
private theorem box36647_4_gram217_run32_eq : (box36647_4_gram217_run24.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a061405180415021)) = box36647_4_gram217_run32 := by decide +kernel

private def box36647_4_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run32.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154))).map Grid.toRows)
private def box36647_4_gram217_run40 : Option (Grid 11) := box36647_4_gram217_run40Rows.map Grid.ofRows
private theorem box36647_4_gram217_run40_eq : (box36647_4_gram217_run32.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154)) = box36647_4_gram217_run40 := by decide +kernel

private def box36647_4_gram217_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run40.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a6))).map Grid.toRows)
private def box36647_4_gram217_run48 : Option (Grid 11) := box36647_4_gram217_run48Rows.map Grid.ofRows
private theorem box36647_4_gram217_run48_eq : (box36647_4_gram217_run40.bind (run row36647Orientation.signs 8 0x40a8407570838742506140518041a0215021821042a681a6)) = box36647_4_gram217_run48 := by decide +kernel

private def box36647_4_gram217_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram217_run48.bind (run row36647Orientation.signs 4 0x40a8407570838742))).map Grid.toRows)
private def box36647_4_gram217_run56 : Option (Grid 11) := box36647_4_gram217_run56Rows.map Grid.ofRows
private theorem box36647_4_gram217_run56_eq : (box36647_4_gram217_run48.bind (run row36647Orientation.signs 4 0x40a8407570838742)) = box36647_4_gram217_run56 := by decide +kernel

private theorem box36647_4_gram217_run : box36647_4_gram213_right.bind (run row36647Orientation.signs 60 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542425142a621a6a46561949154a4524251) = box36647_4_gram217_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542425142a621a6a46561949154a4524251 box36647_4_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542 box36647_4_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051 box36647_4_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a16586946154 box36647_4_gram217_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a061405180415021 box36647_4_gram217_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154 box36647_4_gram217_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8407570838742506140518041a0215021821042a681a6 box36647_4_gram217_run48_eq (box36647_4_gram217_run56_eq)))))))

def box36647_4_gram217 : Tree 11 := .close 60 0x40a8407570838742506140518041a0215021821042a681a67495a465a265a1658694956461542154a452645261526542a06140518041502182a642a681a6a465a265a165869461542154a45264526152a052605265424051502142a6a465a2652154a45264526542425142a621a6a46561949154a4524251
private theorem box36647_4_gram217_checked : box36647_4_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram213_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram217_run (by decide +kernel)

def box36647_4_gram213 : Tree 11 := .split 11 0x42a6a465a452425121a642656194915442a6a2659564 4 5 (55391853107820) box36647_4_gram214 box36647_4_gram217
private theorem box36647_4_gram213_checked : box36647_4_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram213_run box36647_4_gram213_left_eq box36647_4_gram213_right_eq box36647_4_gram214_checked box36647_4_gram217_checked

private def box36647_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram212_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2657652))).map Grid.toRows)
private def box36647_4_gram218_run0 : Option (Grid 11) := box36647_4_gram218_run0Rows.map Grid.ofRows
private theorem box36647_4_gram218_run0_eq : (box36647_4_gram212_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2657652)) = box36647_4_gram218_run0 := by decide +kernel

private theorem box36647_4_gram218_run : box36647_4_gram212_right.bind (run row36647Orientation.signs 6 0x615242a6927621a5a2657652) = box36647_4_gram218_run0 :=
  box36647_4_gram218_run0_eq

private def box36647_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram218_run0 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram218_left : Option (Grid 11) := box36647_4_gram218_leftRows.map Grid.ofRows
private theorem box36647_4_gram218_left_eq : splitChild? row36647Orientation.signs box36647_4_gram218_run0 0 0 4 5 (55391853107820) false = box36647_4_gram218_left := by decide +kernel

private def box36647_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram218_run0 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram218_right : Option (Grid 11) := box36647_4_gram218_rightRows.map Grid.ofRows
private theorem box36647_4_gram218_right_eq : splitChild? row36647Orientation.signs box36647_4_gram218_run0 0 0 4 5 (55391853107820) true = box36647_4_gram218_right := by decide +kernel

private def box36647_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram218_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_4_gram219_run0 : Option (Grid 11) := box36647_4_gram219_run0Rows.map Grid.ofRows
private theorem box36647_4_gram219_run0_eq : (box36647_4_gram218_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_4_gram219_run0 := by decide +kernel

private theorem box36647_4_gram219_run : box36647_4_gram218_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_4_gram219_run0 :=
  box36647_4_gram219_run0_eq

private def box36647_4_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram219_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram219_left : Option (Grid 11) := box36647_4_gram219_leftRows.map Grid.ofRows
private theorem box36647_4_gram219_left_eq : splitChild? row36647Orientation.signs box36647_4_gram219_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram219_left := by decide +kernel

private def box36647_4_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram219_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram219_right : Option (Grid 11) := box36647_4_gram219_rightRows.map Grid.ofRows
private theorem box36647_4_gram219_right_eq : splitChild? row36647Orientation.signs box36647_4_gram219_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram219_right := by decide +kernel

private def box36647_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram219_left.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a6426561949154615285a642a621a6a4968694619498649564))).map Grid.toRows)
private def box36647_4_gram220_run0 : Option (Grid 11) := box36647_4_gram220_run0Rows.map Grid.ofRows
private theorem box36647_4_gram220_run0_eq : (box36647_4_gram219_left.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a6426561949154615285a642a621a6a4968694619498649564)) = box36647_4_gram220_run0 := by decide +kernel

private def box36647_4_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram220_run0.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a64265619491546152))).map Grid.toRows)
private def box36647_4_gram220_run8 : Option (Grid 11) := box36647_4_gram220_run8Rows.map Grid.ofRows
private theorem box36647_4_gram220_run8_eq : (box36647_4_gram220_run0.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a64265619491546152)) = box36647_4_gram220_run8 := by decide +kernel

private def box36647_4_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram220_run8.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a9))).map Grid.toRows)
private def box36647_4_gram220_run16 : Option (Grid 11) := box36647_4_gram220_run16Rows.map Grid.ofRows
private theorem box36647_4_gram220_run16_eq : (box36647_4_gram220_run8.bind (run row36647Orientation.signs 8 0x85a66184815486a585a686a56152a05240518541502181a9)) = box36647_4_gram220_run16 := by decide +kernel

private def box36647_4_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram220_run16.bind (run row36647Orientation.signs 4 0x85a66184815486a5))).map Grid.toRows)
private def box36647_4_gram220_run24 : Option (Grid 11) := box36647_4_gram220_run24Rows.map Grid.ofRows
private theorem box36647_4_gram220_run24_eq : (box36647_4_gram220_run16.bind (run row36647Orientation.signs 4 0x85a66184815486a5)) = box36647_4_gram220_run24 := by decide +kernel

private theorem box36647_4_gram220_run : box36647_4_gram219_left.bind (run row36647Orientation.signs 28 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a6426561949154615285a642a621a6a4968694619498649564) = box36647_4_gram220_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a6426561949154615285a642a621a6a4968694619498649564 box36647_4_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a64265619491546152 box36647_4_gram220_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a66184815486a585a686a56152a05240518541502181a9 box36647_4_gram220_run16_eq (box36647_4_gram220_run24_eq)))

private def box36647_4_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram220_run24 0 0 5 6 (132287420100097) false).map Grid.toRows)
private def box36647_4_gram220_left : Option (Grid 11) := box36647_4_gram220_leftRows.map Grid.ofRows
private theorem box36647_4_gram220_left_eq : splitChild? row36647Orientation.signs box36647_4_gram220_run24 0 0 5 6 (132287420100097) false = box36647_4_gram220_left := by decide +kernel

private def box36647_4_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram220_run24 0 0 5 6 (132287420100097) true).map Grid.toRows)
private def box36647_4_gram220_right : Option (Grid 11) := box36647_4_gram220_rightRows.map Grid.ofRows
private theorem box36647_4_gram220_right_eq : splitChild? row36647Orientation.signs box36647_4_gram220_run24 0 0 5 6 (132287420100097) true = box36647_4_gram220_right := by decide +kernel

private def box36647_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram220_left.bind (run row36647Orientation.signs 8 0x40a8a498a08480544081a96140518041a021502181a6a465a265a16521656154))).map Grid.toRows)
private def box36647_4_gram221_run0 : Option (Grid 11) := box36647_4_gram221_run0Rows.map Grid.ofRows
private theorem box36647_4_gram221_run0_eq : (box36647_4_gram220_left.bind (run row36647Orientation.signs 8 0x40a8a498a08480544081a96140518041a021502181a6a465a265a16521656154)) = box36647_4_gram221_run0 := by decide +kernel

private def box36647_4_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram221_run0.bind (run row36647Orientation.signs 8 0x40a8a498a08480544081a96140518041))).map Grid.toRows)
private def box36647_4_gram221_run8 : Option (Grid 11) := box36647_4_gram221_run8Rows.map Grid.ofRows
private theorem box36647_4_gram221_run8_eq : (box36647_4_gram221_run0.bind (run row36647Orientation.signs 8 0x40a8a498a08480544081a96140518041)) = box36647_4_gram221_run8 := by decide +kernel

private theorem box36647_4_gram221_run : box36647_4_gram220_left.bind (run row36647Orientation.signs 16 0x40a8a498a08480544081a96140518041a021502181a6a465a265a16521656154) = box36647_4_gram221_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x40a8a498a08480544081a96140518041a021502181a6a465a265a16521656154 box36647_4_gram221_run0_eq (box36647_4_gram221_run8_eq)

def box36647_4_gram221 : Tree 11 := .close 16 0x40a8a498a08480544081a96140518041a021502181a6a465a265a16521656154
private theorem box36647_4_gram221_checked : box36647_4_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram221_run (by decide +kernel)

private def box36647_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram220_right.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a986a5a465a2654265956498546152a961))).map Grid.toRows)
private def box36647_4_gram222_run0 : Option (Grid 11) := box36647_4_gram222_run0Rows.map Grid.ofRows
private theorem box36647_4_gram222_run0_eq : (box36647_4_gram220_right.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a986a5a465a2654265956498546152a961)) = box36647_4_gram222_run0 := by decide +kernel

private def box36647_4_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram222_run0.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a9))).map Grid.toRows)
private def box36647_4_gram222_run8 : Option (Grid 11) := box36647_4_gram222_run8Rows.map Grid.ofRows
private theorem box36647_4_gram222_run8_eq : (box36647_4_gram222_run0.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a9)) = box36647_4_gram222_run8 := by decide +kernel

private def box36647_4_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram222_run8.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a0215021))).map Grid.toRows)
private def box36647_4_gram222_run16 : Option (Grid 11) := box36647_4_gram222_run16Rows.map Grid.ofRows
private theorem box36647_4_gram222_run16_eq : (box36647_4_gram222_run8.bind (run row36647Orientation.signs 8 0x5042504140a84296408580544081a061506140518041a0215021)) = box36647_4_gram222_run16 := by decide +kernel

private def box36647_4_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram222_run16.bind (run row36647Orientation.signs 5 0x5042504140a842964085))).map Grid.toRows)
private def box36647_4_gram222_run24 : Option (Grid 11) := box36647_4_gram222_run24Rows.map Grid.ofRows
private theorem box36647_4_gram222_run24_eq : (box36647_4_gram222_run16.bind (run row36647Orientation.signs 5 0x5042504140a842964085)) = box36647_4_gram222_run24 := by decide +kernel

private theorem box36647_4_gram222_run : box36647_4_gram220_right.bind (run row36647Orientation.signs 29 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a986a5a465a2654265956498546152a961) = box36647_4_gram222_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a986a5a465a2654265956498546152a961 box36647_4_gram222_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a9 box36647_4_gram222_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5042504140a84296408580544081a061506140518041a0215021 box36647_4_gram222_run16_eq (box36647_4_gram222_run24_eq)))

def box36647_4_gram222 : Tree 11 := .close 29 0x5042504140a84296408580544081a061506140518041a021502185a961849854925481542154a96185a986a5a465a2654265956498546152a961
private theorem box36647_4_gram222_checked : box36647_4_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram220_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram222_run (by decide +kernel)

def box36647_4_gram220 : Tree 11 := .split 28 0x85a66184815486a585a686a56152a05240518541502181a92154a961425121a6426561949154615285a642a621a6a4968694619498649564 5 6 (132287420100097) box36647_4_gram221 box36647_4_gram222
private theorem box36647_4_gram220_checked : box36647_4_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram220_run box36647_4_gram220_left_eq box36647_4_gram220_right_eq box36647_4_gram221_checked box36647_4_gram222_checked

private def box36647_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram219_right.bind (run row36647Orientation.signs 6 0x52646542425121a642656194))).map Grid.toRows)
private def box36647_4_gram223_run0 : Option (Grid 11) := box36647_4_gram223_run0Rows.map Grid.ofRows
private theorem box36647_4_gram223_run0_eq : (box36647_4_gram219_right.bind (run row36647Orientation.signs 6 0x52646542425121a642656194)) = box36647_4_gram223_run0 := by decide +kernel

private theorem box36647_4_gram223_run : box36647_4_gram219_right.bind (run row36647Orientation.signs 6 0x52646542425121a642656194) = box36647_4_gram223_run0 :=
  box36647_4_gram223_run0_eq

def box36647_4_gram223 : Tree 11 := .close 6 0x52646542425121a642656194
private theorem box36647_4_gram223_checked : box36647_4_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram223_run (by decide +kernel)

def box36647_4_gram219 : Tree 11 := .split 2 0x91549564 4 6 (-183551131428282) box36647_4_gram220 box36647_4_gram223
private theorem box36647_4_gram219_checked : box36647_4_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram219_run box36647_4_gram219_left_eq box36647_4_gram219_right_eq box36647_4_gram220_checked box36647_4_gram223_checked

private def box36647_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram218_right.bind (run row36647Orientation.signs 8 0x85a64296854181a992a1a961615242512154425121a9429692a1a961615221a9a961619491549564))).map Grid.toRows)
private def box36647_4_gram224_run0 : Option (Grid 11) := box36647_4_gram224_run0Rows.map Grid.ofRows
private theorem box36647_4_gram224_run0_eq : (box36647_4_gram218_right.bind (run row36647Orientation.signs 8 0x85a64296854181a992a1a961615242512154425121a9429692a1a961615221a9a961619491549564)) = box36647_4_gram224_run0 := by decide +kernel

private def box36647_4_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram224_run0.bind (run row36647Orientation.signs 8 0x85a64296854181a992a1a961615242512154425121a94296))).map Grid.toRows)
private def box36647_4_gram224_run8 : Option (Grid 11) := box36647_4_gram224_run8Rows.map Grid.ofRows
private theorem box36647_4_gram224_run8_eq : (box36647_4_gram224_run0.bind (run row36647Orientation.signs 8 0x85a64296854181a992a1a961615242512154425121a94296)) = box36647_4_gram224_run8 := by decide +kernel

private def box36647_4_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram224_run8.bind (run row36647Orientation.signs 4 0x85a64296854181a9))).map Grid.toRows)
private def box36647_4_gram224_run16 : Option (Grid 11) := box36647_4_gram224_run16Rows.map Grid.ofRows
private theorem box36647_4_gram224_run16_eq : (box36647_4_gram224_run8.bind (run row36647Orientation.signs 4 0x85a64296854181a9)) = box36647_4_gram224_run16 := by decide +kernel

private theorem box36647_4_gram224_run : box36647_4_gram218_right.bind (run row36647Orientation.signs 20 0x85a64296854181a992a1a961615242512154425121a9429692a1a961615221a9a961619491549564) = box36647_4_gram224_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a64296854181a992a1a961615242512154425121a9429692a1a961615221a9a961619491549564 box36647_4_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a64296854181a992a1a961615242512154425121a94296 box36647_4_gram224_run8_eq (box36647_4_gram224_run16_eq))

private def box36647_4_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram224_run16 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram224_left : Option (Grid 11) := box36647_4_gram224_leftRows.map Grid.ofRows
private theorem box36647_4_gram224_left_eq : splitChild? row36647Orientation.signs box36647_4_gram224_run16 0 0 4 6 (-183551131428282) false = box36647_4_gram224_left := by decide +kernel

private def box36647_4_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram224_run16 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram224_right : Option (Grid 11) := box36647_4_gram224_rightRows.map Grid.ofRows
private theorem box36647_4_gram224_right_eq : splitChild? row36647Orientation.signs box36647_4_gram224_run16 0 0 4 6 (-183551131428282) true = box36647_4_gram224_right := by decide +kernel

private def box36647_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram224_left.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154615285a682a6a49686a5869495642154))).map Grid.toRows)
private def box36647_4_gram225_run0 : Option (Grid 11) := box36647_4_gram225_run0Rows.map Grid.ofRows
private theorem box36647_4_gram225_run0_eq : (box36647_4_gram224_left.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154615285a682a6a49686a5869495642154)) = box36647_4_gram225_run0 := by decide +kernel

private def box36647_4_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run0.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154))).map Grid.toRows)
private def box36647_4_gram225_run8 : Option (Grid 11) := box36647_4_gram225_run8Rows.map Grid.ofRows
private theorem box36647_4_gram225_run8_eq : (box36647_4_gram225_run0.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154)) = box36647_4_gram225_run8 := by decide +kernel

private def box36647_4_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run8.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021))).map Grid.toRows)
private def box36647_4_gram225_run16 : Option (Grid 11) := box36647_4_gram225_run16Rows.map Grid.ofRows
private theorem box36647_4_gram225_run16_eq : (box36647_4_gram225_run8.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021)) = box36647_4_gram225_run16 := by decide +kernel

private def box36647_4_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run16.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5))).map Grid.toRows)
private def box36647_4_gram225_run24 : Option (Grid 11) := box36647_4_gram225_run24Rows.map Grid.ofRows
private theorem box36647_4_gram225_run24_eq : (box36647_4_gram225_run16.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5)) = box36647_4_gram225_run24 := by decide +kernel

private def box36647_4_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run24.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a961))).map Grid.toRows)
private def box36647_4_gram225_run32 : Option (Grid 11) := box36647_4_gram225_run32Rows.map Grid.ofRows
private theorem box36647_4_gram225_run32_eq : (box36647_4_gram225_run24.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a961)) = box36647_4_gram225_run32 := by decide +kernel

private def box36647_4_gram225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run32.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a942966184))).map Grid.toRows)
private def box36647_4_gram225_run40 : Option (Grid 11) := box36647_4_gram225_run40Rows.map Grid.ofRows
private theorem box36647_4_gram225_run40_eq : (box36647_4_gram225_run32.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a942966184)) = box36647_4_gram225_run40 := by decide +kernel

private def box36647_4_gram225_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run40.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a3929382))).map Grid.toRows)
private def box36647_4_gram225_run48 : Option (Grid 11) := box36647_4_gram225_run48Rows.map Grid.ofRows
private theorem box36647_4_gram225_run48_eq : (box36647_4_gram225_run40.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a3929382)) = box36647_4_gram225_run48 := by decide +kernel

private def box36647_4_gram225_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run48.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a9))).map Grid.toRows)
private def box36647_4_gram225_run56 : Option (Grid 11) := box36647_4_gram225_run56Rows.map Grid.ofRows
private theorem box36647_4_gram225_run56_eq : (box36647_4_gram225_run48.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a9)) = box36647_4_gram225_run56 := by decide +kernel

private def box36647_4_gram225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run56.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382))).map Grid.toRows)
private def box36647_4_gram225_run64 : Option (Grid 11) := box36647_4_gram225_run64Rows.map Grid.ofRows
private theorem box36647_4_gram225_run64_eq : (box36647_4_gram225_run56.bind (run row36647Orientation.signs 8 0xa120a065a0836052a34250413240408580544382)) = box36647_4_gram225_run64 := by decide +kernel

private def box36647_4_gram225_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram225_run64.bind (run row36647Orientation.signs 2 0xa120a065))).map Grid.toRows)
private def box36647_4_gram225_run72 : Option (Grid 11) := box36647_4_gram225_run72Rows.map Grid.ofRows
private theorem box36647_4_gram225_run72_eq : (box36647_4_gram225_run64.bind (run row36647Orientation.signs 2 0xa120a065)) = box36647_4_gram225_run72 := by decide +kernel

private theorem box36647_4_gram225_run : box36647_4_gram224_left.bind (run row36647Orientation.signs 74 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154615285a682a6a49686a5869495642154) = box36647_4_gram225_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154615285a682a6a49686a5869495642154 box36647_4_gram225_run0_eq (run_from_eq row36647Orientation.signs 8 58 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154 box36647_4_gram225_run8_eq (run_from_eq row36647Orientation.signs 8 50 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021 box36647_4_gram225_run16_eq (run_from_eq row36647Orientation.signs 8 42 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5 box36647_4_gram225_run24_eq (run_from_eq row36647Orientation.signs 8 34 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a961 box36647_4_gram225_run32_eq (run_from_eq row36647Orientation.signs 8 26 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a942966184 box36647_4_gram225_run40_eq (run_from_eq row36647Orientation.signs 8 18 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a3929382 box36647_4_gram225_run48_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a9 box36647_4_gram225_run56_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a065a0836052a34250413240408580544382 box36647_4_gram225_run64_eq (box36647_4_gram225_run72_eq)))))))))

def box36647_4_gram225 : Tree 11 := .close 74 0xa120a065a0836052a34250413240408580544382a4524051504150218210321085a982a943a831849854815421548054a39293824081a9618210321085a982a9429661849854815480546152954292a14081a9614051804150213120321085a9429686a5618498648154215492a1a96140515021312085a6429686a56184925491548154615285a682a6a49686a5869495642154
private theorem box36647_4_gram225_checked : box36647_4_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram224_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram225_run (by decide +kernel)

private def box36647_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram224_right.bind (run row36647Orientation.signs 4 0x5264645265424265))).map Grid.toRows)
private def box36647_4_gram226_run0 : Option (Grid 11) := box36647_4_gram226_run0Rows.map Grid.ofRows
private theorem box36647_4_gram226_run0_eq : (box36647_4_gram224_right.bind (run row36647Orientation.signs 4 0x5264645265424265)) = box36647_4_gram226_run0 := by decide +kernel

private theorem box36647_4_gram226_run : box36647_4_gram224_right.bind (run row36647Orientation.signs 4 0x5264645265424265) = box36647_4_gram226_run0 :=
  box36647_4_gram226_run0_eq

def box36647_4_gram226 : Tree 11 := .close 4 0x5264645265424265
private theorem box36647_4_gram226_checked : box36647_4_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram224_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram226_run (by decide +kernel)

def box36647_4_gram224 : Tree 11 := .split 20 0x85a64296854181a992a1a961615242512154425121a9429692a1a961615221a9a961619491549564 4 6 (-183551131428282) box36647_4_gram225 box36647_4_gram226
private theorem box36647_4_gram224_checked : box36647_4_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram218_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram224_run box36647_4_gram224_left_eq box36647_4_gram224_right_eq box36647_4_gram225_checked box36647_4_gram226_checked

def box36647_4_gram218 : Tree 11 := .split 6 0x615242a6927621a5a2657652 4 5 (55391853107820) box36647_4_gram219 box36647_4_gram224
private theorem box36647_4_gram218_checked : box36647_4_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram212_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram218_run box36647_4_gram218_left_eq box36647_4_gram218_right_eq box36647_4_gram219_checked box36647_4_gram224_checked

def box36647_4_gram212 : Tree 11 := .split 4 0xa9649864a4968694 5 6 (119471492268051) box36647_4_gram213 box36647_4_gram218
private theorem box36647_4_gram212_checked : box36647_4_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram211_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram212_run box36647_4_gram212_left_eq box36647_4_gram212_right_eq box36647_4_gram213_checked box36647_4_gram218_checked

private def box36647_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram211_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_4_gram227_run0 : Option (Grid 11) := box36647_4_gram227_run0Rows.map Grid.ofRows
private theorem box36647_4_gram227_run0_eq : (box36647_4_gram211_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_4_gram227_run0 := by decide +kernel

private theorem box36647_4_gram227_run : box36647_4_gram211_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_4_gram227_run0 :=
  box36647_4_gram227_run0_eq

private def box36647_4_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram227_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram227_left : Option (Grid 11) := box36647_4_gram227_leftRows.map Grid.ofRows
private theorem box36647_4_gram227_left_eq : splitChild? row36647Orientation.signs box36647_4_gram227_run0 0 0 5 6 (119471492268051) false = box36647_4_gram227_left := by decide +kernel

private def box36647_4_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram227_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram227_right : Option (Grid 11) := box36647_4_gram227_rightRows.map Grid.ofRows
private theorem box36647_4_gram227_right_eq : splitChild? row36647Orientation.signs box36647_4_gram227_run0 0 0 5 6 (119471492268051) true = box36647_4_gram227_right := by decide +kernel

private def box36647_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram227_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152))).map Grid.toRows)
private def box36647_4_gram228_run0 : Option (Grid 11) := box36647_4_gram228_run0Rows.map Grid.ofRows
private theorem box36647_4_gram228_run0_eq : (box36647_4_gram227_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152)) = box36647_4_gram228_run0 := by decide +kernel

private theorem box36647_4_gram228_run : box36647_4_gram227_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152) = box36647_4_gram228_run0 :=
  box36647_4_gram228_run0_eq

def box36647_4_gram228 : Tree 11 := .close 6 0x6542425142a621a6a2656152
private theorem box36647_4_gram228_checked : box36647_4_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram227_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram228_run (by decide +kernel)

private def box36647_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram227_right.bind (run row36647Orientation.signs 7 0x21a661949154615242a6a2659564))).map Grid.toRows)
private def box36647_4_gram229_run0 : Option (Grid 11) := box36647_4_gram229_run0Rows.map Grid.ofRows
private theorem box36647_4_gram229_run0_eq : (box36647_4_gram227_right.bind (run row36647Orientation.signs 7 0x21a661949154615242a6a2659564)) = box36647_4_gram229_run0 := by decide +kernel

private theorem box36647_4_gram229_run : box36647_4_gram227_right.bind (run row36647Orientation.signs 7 0x21a661949154615242a6a2659564) = box36647_4_gram229_run0 :=
  box36647_4_gram229_run0_eq

private def box36647_4_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram229_run0 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram229_left : Option (Grid 11) := box36647_4_gram229_leftRows.map Grid.ofRows
private theorem box36647_4_gram229_left_eq : splitChild? row36647Orientation.signs box36647_4_gram229_run0 0 0 4 5 (55391853107820) false = box36647_4_gram229_left := by decide +kernel

private def box36647_4_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram229_run0 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram229_right : Option (Grid 11) := box36647_4_gram229_rightRows.map Grid.ofRows
private theorem box36647_4_gram229_right_eq : splitChild? row36647Orientation.signs box36647_4_gram229_run0 0 0 4 5 (55391853107820) true = box36647_4_gram229_right := by decide +kernel

private def box36647_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram229_left.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_4_gram230_run0 : Option (Grid 11) := box36647_4_gram230_run0Rows.map Grid.ofRows
private theorem box36647_4_gram230_run0_eq : (box36647_4_gram229_left.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_4_gram230_run0 := by decide +kernel

private theorem box36647_4_gram230_run : box36647_4_gram229_left.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_4_gram230_run0 :=
  box36647_4_gram230_run0_eq

def box36647_4_gram230 : Tree 11 := .close 3 0x654242514265
private theorem box36647_4_gram230_checked : box36647_4_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram229_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram230_run (by decide +kernel)

private def box36647_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram229_right.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_4_gram231_run0 : Option (Grid 11) := box36647_4_gram231_run0Rows.map Grid.ofRows
private theorem box36647_4_gram231_run0_eq : (box36647_4_gram229_right.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_4_gram231_run0 := by decide +kernel

private theorem box36647_4_gram231_run : box36647_4_gram229_right.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_4_gram231_run0 :=
  box36647_4_gram231_run0_eq

def box36647_4_gram231 : Tree 11 := .close 3 0x654242514265
private theorem box36647_4_gram231_checked : box36647_4_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram231_run (by decide +kernel)

def box36647_4_gram229 : Tree 11 := .split 7 0x21a661949154615242a6a2659564 4 5 (55391853107820) box36647_4_gram230 box36647_4_gram231
private theorem box36647_4_gram229_checked : box36647_4_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram227_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram229_run box36647_4_gram229_left_eq box36647_4_gram229_right_eq box36647_4_gram230_checked box36647_4_gram231_checked

def box36647_4_gram227 : Tree 11 := .split 3 0x619491549564 5 6 (119471492268051) box36647_4_gram228 box36647_4_gram229
private theorem box36647_4_gram227_checked : box36647_4_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram227_run box36647_4_gram227_left_eq box36647_4_gram227_right_eq box36647_4_gram228_checked box36647_4_gram229_checked

def box36647_4_gram211 : Tree 11 := .split 0 0x0 4 6 (-170735203596236) box36647_4_gram212 box36647_4_gram227
theorem box36647_4_gram211_checked : box36647_4_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram210_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram211_run box36647_4_gram211_left_eq box36647_4_gram211_right_eq box36647_4_gram212_checked box36647_4_gram227_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
