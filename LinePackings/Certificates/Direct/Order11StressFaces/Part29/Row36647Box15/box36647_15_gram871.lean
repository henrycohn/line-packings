module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram871_run : box36647_15_gram849_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram849_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram849_right

private def box36647_15_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram849_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram871_left : Option (Grid 11) := box36647_15_gram871_leftRows.map Grid.ofRows
private theorem box36647_15_gram871_left_eq : splitChild? row36647Orientation.signs box36647_15_gram849_right 0 0 4 6 (-188816934543098) false = box36647_15_gram871_left := by decide +kernel

private def box36647_15_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram849_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram871_right : Option (Grid 11) := box36647_15_gram871_rightRows.map Grid.ofRows
private theorem box36647_15_gram871_right_eq : splitChild? row36647Orientation.signs box36647_15_gram849_right 0 0 4 6 (-188816934543098) true = box36647_15_gram871_right := by decide +kernel

private def box36647_15_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram871_left.bind (run row36647Orientation.signs 5 0xa9649154a496a4659564))).map Grid.toRows)
private def box36647_15_gram872_run0 : Option (Grid 11) := box36647_15_gram872_run0Rows.map Grid.ofRows
private theorem box36647_15_gram872_run0_eq : (box36647_15_gram871_left.bind (run row36647Orientation.signs 5 0xa9649154a496a4659564)) = box36647_15_gram872_run0 := by decide +kernel

private theorem box36647_15_gram872_run : box36647_15_gram871_left.bind (run row36647Orientation.signs 5 0xa9649154a496a4659564) = box36647_15_gram872_run0 :=
  box36647_15_gram872_run0_eq

private def box36647_15_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram872_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram872_left : Option (Grid 11) := box36647_15_gram872_leftRows.map Grid.ofRows
private theorem box36647_15_gram872_left_eq : splitChild? row36647Orientation.signs box36647_15_gram872_run0 0 0 5 6 (115145091884018) false = box36647_15_gram872_left := by decide +kernel

private def box36647_15_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram872_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram872_right : Option (Grid 11) := box36647_15_gram872_rightRows.map Grid.ofRows
private theorem box36647_15_gram872_right_eq : splitChild? row36647Orientation.signs box36647_15_gram872_run0 0 0 5 6 (115145091884018) true = box36647_15_gram872_right := by decide +kernel

private def box36647_15_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram872_left.bind (run row36647Orientation.signs 8 0x716590726152a0525021215421a942a6a4657465a265))).map Grid.toRows)
private def box36647_15_gram873_run0 : Option (Grid 11) := box36647_15_gram873_run0Rows.map Grid.ofRows
private theorem box36647_15_gram873_run0_eq : (box36647_15_gram872_left.bind (run row36647Orientation.signs 8 0x716590726152a0525021215421a942a6a4657465a265)) = box36647_15_gram873_run0 := by decide +kernel

private def box36647_15_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram873_run0.bind (run row36647Orientation.signs 3 0x716590726152))).map Grid.toRows)
private def box36647_15_gram873_run8 : Option (Grid 11) := box36647_15_gram873_run8Rows.map Grid.ofRows
private theorem box36647_15_gram873_run8_eq : (box36647_15_gram873_run0.bind (run row36647Orientation.signs 3 0x716590726152)) = box36647_15_gram873_run8 := by decide +kernel

private theorem box36647_15_gram873_run : box36647_15_gram872_left.bind (run row36647Orientation.signs 11 0x716590726152a0525021215421a942a6a4657465a265) = box36647_15_gram873_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x716590726152a0525021215421a942a6a4657465a265 box36647_15_gram873_run0_eq (box36647_15_gram873_run8_eq)

private def box36647_15_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram873_run8 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram873_left : Option (Grid 11) := box36647_15_gram873_leftRows.map Grid.ofRows
private theorem box36647_15_gram873_left_eq : splitChild? row36647Orientation.signs box36647_15_gram873_run8 0 0 4 5 (72169850332888) false = box36647_15_gram873_left := by decide +kernel

private def box36647_15_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram873_run8 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram873_right : Option (Grid 11) := box36647_15_gram873_rightRows.map Grid.ofRows
private theorem box36647_15_gram873_right_eq : splitChild? row36647Orientation.signs box36647_15_gram873_run8 0 0 4 5 (72169850332888) true = box36647_15_gram873_right := by decide +kernel

private def box36647_15_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram873_left.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495a465a165956482548154615485424251))).map Grid.toRows)
private def box36647_15_gram874_run0 : Option (Grid 11) := box36647_15_gram874_run0Rows.map Grid.ofRows
private theorem box36647_15_gram874_run0_eq : (box36647_15_gram873_left.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495a465a165956482548154615485424251)) = box36647_15_gram874_run0 := by decide +kernel

private def box36647_15_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram874_run0.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495))).map Grid.toRows)
private def box36647_15_gram874_run8 : Option (Grid 11) := box36647_15_gram874_run8Rows.map Grid.ofRows
private theorem box36647_15_gram874_run8_eq : (box36647_15_gram874_run0.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495)) = box36647_15_gram874_run8 := by decide +kernel

private def box36647_15_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram874_run8.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961))).map Grid.toRows)
private def box36647_15_gram874_run16 : Option (Grid 11) := box36647_15_gram874_run16Rows.map Grid.ofRows
private theorem box36647_15_gram874_run16_eq : (box36647_15_gram874_run8.bind (run row36647Orientation.signs 8 0x40516052506172a56052a7917691a961)) = box36647_15_gram874_run16 := by decide +kernel

private theorem box36647_15_gram874_run : box36647_15_gram873_left.bind (run row36647Orientation.signs 24 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495a465a165956482548154615485424251) = box36647_15_gram874_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495a465a165956482548154615485424251 box36647_15_gram874_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495 box36647_15_gram874_run8_eq (box36647_15_gram874_run16_eq))

private def box36647_15_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram874_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram874_left : Option (Grid 11) := box36647_15_gram874_leftRows.map Grid.ofRows
private theorem box36647_15_gram874_left_eq : splitChild? row36647Orientation.signs box36647_15_gram874_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram874_left := by decide +kernel

private def box36647_15_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram874_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram874_right : Option (Grid 11) := box36647_15_gram874_rightRows.map Grid.ofRows
private theorem box36647_15_gram874_right_eq : splitChild? row36647Orientation.signs box36647_15_gram874_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram874_right := by decide +kernel

private def box36647_15_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram874_left.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a67495a4657465a1659864956486546154))).map Grid.toRows)
private def box36647_15_gram875_run0 : Option (Grid 11) := box36647_15_gram875_run0Rows.map Grid.ofRows
private theorem box36647_15_gram875_run0_eq : (box36647_15_gram874_left.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a67495a4657465a1659864956486546154)) = box36647_15_gram875_run0 := by decide +kernel

private def box36647_15_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram875_run0.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a6))).map Grid.toRows)
private def box36647_15_gram875_run8 : Option (Grid 11) := box36647_15_gram875_run8Rows.map Grid.ofRows
private theorem box36647_15_gram875_run8_eq : (box36647_15_gram875_run0.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a6)) = box36647_15_gram875_run8 := by decide +kernel

private def box36647_15_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram875_run8.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a992769854))).map Grid.toRows)
private def box36647_15_gram875_run16 : Option (Grid 11) := box36647_15_gram875_run16Rows.map Grid.ofRows
private theorem box36647_15_gram875_run16_eq : (box36647_15_gram875_run8.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a992769854)) = box36647_15_gram875_run16 := by decide +kernel

private def box36647_15_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram875_run16.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a765985470838073))).map Grid.toRows)
private def box36647_15_gram875_run24 : Option (Grid 11) := box36647_15_gram875_run24Rows.map Grid.ofRows
private theorem box36647_15_gram875_run24_eq : (box36647_15_gram875_run16.bind (run row36647Orientation.signs 8 0x721072a5a76576947154708380738072874270617451712082a972a5a765985470838073)) = box36647_15_gram875_run24 := by decide +kernel

private def box36647_15_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram875_run24.bind (run row36647Orientation.signs 8 0x721072a5a7657694715470838073807287427061))).map Grid.toRows)
private def box36647_15_gram875_run32 : Option (Grid 11) := box36647_15_gram875_run32Rows.map Grid.ofRows
private theorem box36647_15_gram875_run32_eq : (box36647_15_gram875_run24.bind (run row36647Orientation.signs 8 0x721072a5a7657694715470838073807287427061)) = box36647_15_gram875_run32 := by decide +kernel

private def box36647_15_gram875_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram875_run32.bind (run row36647Orientation.signs 2 0x721072a5))).map Grid.toRows)
private def box36647_15_gram875_run40 : Option (Grid 11) := box36647_15_gram875_run40Rows.map Grid.ofRows
private theorem box36647_15_gram875_run40_eq : (box36647_15_gram875_run32.bind (run row36647Orientation.signs 2 0x721072a5)) = box36647_15_gram875_run40 := by decide +kernel

private theorem box36647_15_gram875_run : box36647_15_gram874_left.bind (run row36647Orientation.signs 42 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a67495a4657465a1659864956486546154) = box36647_15_gram875_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a67495a4657465a1659864956486546154 box36647_15_gram875_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a6 box36647_15_gram875_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a992769854 box36647_15_gram875_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x721072a5a76576947154708380738072874270617451712082a972a5a765985470838073 box36647_15_gram875_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x721072a5a7657694715470838073807287427061 box36647_15_gram875_run32_eq (box36647_15_gram875_run40_eq)))))

def box36647_15_gram875 : Tree 11 := .close 42 0x721072a5a76576947154708380738072874270617451712082a972a5a7659854708380737691a9617061804185a981a99276985487547654925482549154715485a942a67495a4657465a1659864956486546154
private theorem box36647_15_gram875_checked : box36647_15_gram875.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram874_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram875_run (by decide +kernel)

private def box36647_15_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram874_right.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a674957195a465a16521659864956486546154))).map Grid.toRows)
private def box36647_15_gram876_run0 : Option (Grid 11) := box36647_15_gram876_run0Rows.map Grid.ofRows
private theorem box36647_15_gram876_run0_eq : (box36647_15_gram874_right.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a674957195a465a16521659864956486546154)) = box36647_15_gram876_run0 := by decide +kernel

private def box36647_15_gram876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram876_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a67495))).map Grid.toRows)
private def box36647_15_gram876_run8 : Option (Grid 11) := box36647_15_gram876_run8Rows.map Grid.ofRows
private theorem box36647_15_gram876_run8_eq : (box36647_15_gram876_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a67495)) = box36647_15_gram876_run8 := by decide +kernel

private def box36647_15_gram876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram876_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961))).map Grid.toRows)
private def box36647_15_gram876_run16 : Option (Grid 11) := box36647_15_gram876_run16Rows.map Grid.ofRows
private theorem box36647_15_gram876_run16_eq : (box36647_15_gram876_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961)) = box36647_15_gram876_run16 := by decide +kernel

private def box36647_15_gram876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram876_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a084))).map Grid.toRows)
private def box36647_15_gram876_run24 : Option (Grid 11) := box36647_15_gram876_run24Rows.map Grid.ofRows
private theorem box36647_15_gram876_run24_eq : (box36647_15_gram876_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a990a8a09872a5a795a084)) = box36647_15_gram876_run24 := by decide +kernel

private def box36647_15_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram876_run24.bind (run row36647Orientation.signs 4 0x7280827087308720))).map Grid.toRows)
private def box36647_15_gram876_run32 : Option (Grid 11) := box36647_15_gram876_run32Rows.map Grid.ofRows
private theorem box36647_15_gram876_run32_eq : (box36647_15_gram876_run24.bind (run row36647Orientation.signs 4 0x7280827087308720)) = box36647_15_gram876_run32 := by decide +kernel

private theorem box36647_15_gram876_run : box36647_15_gram874_right.bind (run row36647Orientation.signs 36 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a674957195a465a16521659864956486546154) = box36647_15_gram876_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a674957195a465a16521659864956486546154 box36647_15_gram876_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a67495 box36647_15_gram876_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961 box36647_15_gram876_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x7280827087308720821082a980a990a8a09872a5a795a084 box36647_15_gram876_run24_eq (box36647_15_gram876_run32_eq))))

def box36647_15_gram876 : Tree 11 := .close 36 0x7280827087308720821082a980a990a8a09872a5a795a0849854925470838073a742874290a1a961a06170618041a02185a981a942a674957195a465a16521659864956486546154
private theorem box36647_15_gram876_checked : box36647_15_gram876.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram874_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram876_run (by decide +kernel)

def box36647_15_gram874 : Tree 11 := .split 24 0x40516052506172a56052a7917691a961502186a4915471542154765142a67495a465a165956482548154615485424251 4 6 (-194956254764688) box36647_15_gram875 box36647_15_gram876
private theorem box36647_15_gram874_checked : box36647_15_gram874.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram873_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram874_run box36647_15_gram874_left_eq box36647_15_gram874_right_eq box36647_15_gram875_checked box36647_15_gram876_checked

private def box36647_15_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram873_right.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a4657465a165986495648254615485424251))).map Grid.toRows)
private def box36647_15_gram877_run0 : Option (Grid 11) := box36647_15_gram877_run0Rows.map Grid.ofRows
private theorem box36647_15_gram877_run0_eq : (box36647_15_gram873_right.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a4657465a165986495648254615485424251)) = box36647_15_gram877_run0 := by decide +kernel

private def box36647_15_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run0.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a465))).map Grid.toRows)
private def box36647_15_gram877_run8 : Option (Grid 11) := box36647_15_gram877_run8Rows.map Grid.ofRows
private theorem box36647_15_gram877_run8_eq : (box36647_15_gram877_run0.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a465)) = box36647_15_gram877_run8 := by decide +kernel

private def box36647_15_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run8.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a96150213120))).map Grid.toRows)
private def box36647_15_gram877_run16 : Option (Grid 11) := box36647_15_gram877_run16Rows.map Grid.ofRows
private theorem box36647_15_gram877_run16_eq : (box36647_15_gram877_run8.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a96150213120)) = box36647_15_gram877_run16 := by decide +kernel

private def box36647_15_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run16.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a791769140517154))).map Grid.toRows)
private def box36647_15_gram877_run24 : Option (Grid 11) := box36647_15_gram877_run24Rows.map Grid.ofRows
private theorem box36647_15_gram877_run24_eq : (box36647_15_gram877_run16.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a791769140517154)) = box36647_15_gram877_run24 := by decide +kernel

private def box36647_15_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run24.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a97154))).map Grid.toRows)
private def box36647_15_gram877_run32 : Option (Grid 11) := box36647_15_gram877_run32Rows.map Grid.ofRows
private theorem box36647_15_gram877_run32_eq : (box36647_15_gram877_run24.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a97154)) = box36647_15_gram877_run32 := by decide +kernel

private def box36647_15_gram877_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run32.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a791))).map Grid.toRows)
private def box36647_15_gram877_run40 : Option (Grid 11) := box36647_15_gram877_run40Rows.map Grid.ofRows
private theorem box36647_15_gram877_run40_eq : (box36647_15_gram877_run32.bind (run row36647Orientation.signs 8 0x715474926372927672a5a79176917154749272a5a791)) = box36647_15_gram877_run40 := by decide +kernel

private def box36647_15_gram877_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_run40.bind (run row36647Orientation.signs 3 0x715474926372))).map Grid.toRows)
private def box36647_15_gram877_run48 : Option (Grid 11) := box36647_15_gram877_run48Rows.map Grid.ofRows
private theorem box36647_15_gram877_run48_eq : (box36647_15_gram877_run40.bind (run row36647Orientation.signs 3 0x715474926372)) = box36647_15_gram877_run48 := by decide +kernel

private theorem box36647_15_gram877_run : box36647_15_gram873_right.bind (run row36647Orientation.signs 51 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a4657465a165986495648254615485424251) = box36647_15_gram877_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a4657465a165986495648254615485424251 box36647_15_gram877_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a465 box36647_15_gram877_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a96150213120 box36647_15_gram877_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a791769140517154 box36647_15_gram877_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a97154 box36647_15_gram877_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x715474926372927672a5a79176917154749272a5a791 box36647_15_gram877_run40_eq (box36647_15_gram877_run48_eq))))))

private def box36647_15_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram877_run48 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram877_left : Option (Grid 11) := box36647_15_gram877_leftRows.map Grid.ofRows
private theorem box36647_15_gram877_left_eq : splitChild? row36647Orientation.signs box36647_15_gram877_run48 0 0 4 6 (-194956254764688) false = box36647_15_gram877_left := by decide +kernel

private def box36647_15_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram877_run48 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram877_right : Option (Grid 11) := box36647_15_gram877_rightRows.map Grid.ofRows
private theorem box36647_15_gram877_right_eq : splitChild? row36647Orientation.signs box36647_15_gram877_run48 0 0 4 6 (-194956254764688) true = box36647_15_gram877_right := by decide +kernel

private def box36647_15_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_left.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465a16598649564865463546154a7917691))).map Grid.toRows)
private def box36647_15_gram878_run0 : Option (Grid 11) := box36647_15_gram878_run0Rows.map Grid.ofRows
private theorem box36647_15_gram878_run0_eq : (box36647_15_gram877_left.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465a16598649564865463546154a7917691)) = box36647_15_gram878_run0 := by decide +kernel

private def box36647_15_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run0.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465))).map Grid.toRows)
private def box36647_15_gram878_run8 : Option (Grid 11) := box36647_15_gram878_run8Rows.map Grid.ofRows
private theorem box36647_15_gram878_run8_eq : (box36647_15_gram878_run0.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465)) = box36647_15_gram878_run8 := by decide +kernel

private def box36647_15_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run8.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361))).map Grid.toRows)
private def box36647_15_gram878_run16 : Option (Grid 11) := box36647_15_gram878_run16Rows.map Grid.ofRows
private theorem box36647_15_gram878_run16_eq : (box36647_15_gram878_run8.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361)) = box36647_15_gram878_run16 := by decide +kernel

private def box36647_15_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run16.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a9))).map Grid.toRows)
private def box36647_15_gram878_run24 : Option (Grid 11) := box36647_15_gram878_run24Rows.map Grid.ofRows
private theorem box36647_15_gram878_run24_eq : (box36647_15_gram878_run16.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a9)) = box36647_15_gram878_run24 := by decide +kernel

private def box36647_15_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run24.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5))).map Grid.toRows)
private def box36647_15_gram878_run32 : Option (Grid 11) := box36647_15_gram878_run32Rows.map Grid.ofRows
private theorem box36647_15_gram878_run32_eq : (box36647_15_gram878_run24.bind (run row36647Orientation.signs 8 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5)) = box36647_15_gram878_run32 := by decide +kernel

private def box36647_15_gram878_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run32.bind (run row36647Orientation.signs 8 0x854343725342321085a943a853973197985471547492))).map Grid.toRows)
private def box36647_15_gram878_run40 : Option (Grid 11) := box36647_15_gram878_run40Rows.map Grid.ofRows
private theorem box36647_15_gram878_run40_eq : (box36647_15_gram878_run32.bind (run row36647Orientation.signs 8 0x854343725342321085a943a853973197985471547492)) = box36647_15_gram878_run40 := by decide +kernel

private def box36647_15_gram878_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram878_run40.bind (run row36647Orientation.signs 3 0x854343725342))).map Grid.toRows)
private def box36647_15_gram878_run48 : Option (Grid 11) := box36647_15_gram878_run48Rows.map Grid.ofRows
private theorem box36647_15_gram878_run48_eq : (box36647_15_gram878_run40.bind (run row36647Orientation.signs 3 0x854343725342)) = box36647_15_gram878_run48 := by decide +kernel

private theorem box36647_15_gram878_run : box36647_15_gram877_left.bind (run row36647Orientation.signs 51 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465a16598649564865463546154a7917691) = box36647_15_gram878_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465a16598649564865463546154a7917691 box36647_15_gram878_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465 box36647_15_gram878_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361 box36647_15_gram878_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a9 box36647_15_gram878_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5 box36647_15_gram878_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x854343725342321085a943a853973197985471547492 box36647_15_gram878_run40_eq (box36647_15_gram878_run48_eq))))))

def box36647_15_gram878 : Tree 11 := .close 51 0x854343725342321085a943a8539731979854715474929372a342327085a993a843a8927672a5a7659854a3427691a9617061327085a943a898549154715470838742a961a361804185a981a942a672a57495a4657465a16598649564865463546154a7917691
private theorem box36647_15_gram878_checked : box36647_15_gram878.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram877_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram878_run (by decide +kernel)

private def box36647_15_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram877_right.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465a16521659864956486546154a7917691))).map Grid.toRows)
private def box36647_15_gram879_run0 : Option (Grid 11) := box36647_15_gram879_run0Rows.map Grid.ofRows
private theorem box36647_15_gram879_run0_eq : (box36647_15_gram877_right.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465a16521659864956486546154a7917691)) = box36647_15_gram879_run0 := by decide +kernel

private def box36647_15_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run0.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465))).map Grid.toRows)
private def box36647_15_gram879_run8 : Option (Grid 11) := box36647_15_gram879_run8Rows.map Grid.ofRows
private theorem box36647_15_gram879_run8_eq : (box36647_15_gram879_run0.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465)) = box36647_15_gram879_run8 := by decide +kernel

private def box36647_15_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run8.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021))).map Grid.toRows)
private def box36647_15_gram879_run16 : Option (Grid 11) := box36647_15_gram879_run16Rows.map Grid.ofRows
private theorem box36647_15_gram879_run16_eq : (box36647_15_gram879_run8.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021)) = box36647_15_gram879_run16 := by decide +kernel

private def box36647_15_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run16.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1))).map Grid.toRows)
private def box36647_15_gram879_run24 : Option (Grid 11) := box36647_15_gram879_run24Rows.map Grid.ofRows
private theorem box36647_15_gram879_run24_eq : (box36647_15_gram879_run16.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1)) = box36647_15_gram879_run24 := by decide +kernel

private def box36647_15_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run24.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a0849854915481547154))).map Grid.toRows)
private def box36647_15_gram879_run32 : Option (Grid 11) := box36647_15_gram879_run32Rows.map Grid.ofRows
private theorem box36647_15_gram879_run32_eq : (box36647_15_gram879_run24.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a990a872a5a795a0849854915481547154)) = box36647_15_gram879_run32 := by decide +kernel

private def box36647_15_gram879_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run32.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a9))).map Grid.toRows)
private def box36647_15_gram879_run40 : Option (Grid 11) := box36647_15_gram879_run40Rows.map Grid.ofRows
private theorem box36647_15_gram879_run40_eq : (box36647_15_gram879_run32.bind (run row36647Orientation.signs 8 0x8054807340728742408170615021821085a981a980a9)) = box36647_15_gram879_run40 := by decide +kernel

private def box36647_15_gram879_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram879_run40.bind (run row36647Orientation.signs 3 0x805480734072))).map Grid.toRows)
private def box36647_15_gram879_run48 : Option (Grid 11) := box36647_15_gram879_run48Rows.map Grid.ofRows
private theorem box36647_15_gram879_run48_eq : (box36647_15_gram879_run40.bind (run row36647Orientation.signs 3 0x805480734072)) = box36647_15_gram879_run48 := by decide +kernel

private theorem box36647_15_gram879_run : box36647_15_gram877_right.bind (run row36647Orientation.signs 51 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465a16521659864956486546154a7917691) = box36647_15_gram879_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465a16521659864956486546154a7917691 box36647_15_gram879_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465 box36647_15_gram879_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021 box36647_15_gram879_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1 box36647_15_gram879_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x8054807340728742408170615021821085a981a980a990a872a5a795a0849854915481547154 box36647_15_gram879_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x8054807340728742408170615021821085a981a980a9 box36647_15_gram879_run40_eq (box36647_15_gram879_run48_eq))))))

def box36647_15_gram879 : Tree 11 := .close 51 0x8054807340728742408170615021821085a981a980a990a872a5a795a08498549154815471542154805470838073a4526052874290a1a7917691a9617061506140518041a021502185a981a942a672a574957195a465a16521659864956486546154a7917691
private theorem box36647_15_gram879_checked : box36647_15_gram879.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram877_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram879_run (by decide +kernel)

def box36647_15_gram877 : Tree 11 := .split 51 0x715474926372927672a5a79176917154749272a5a79171547492927672a5a791769185a971547492927672a59054a79176914051715460525061749660527691a961502131207654925491547154215442a67495a4657465a165986495648254615485424251 4 6 (-194956254764688) box36647_15_gram878 box36647_15_gram879
private theorem box36647_15_gram877_checked : box36647_15_gram877.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram873_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram877_run box36647_15_gram877_left_eq box36647_15_gram877_right_eq box36647_15_gram878_checked box36647_15_gram879_checked

def box36647_15_gram873 : Tree 11 := .split 11 0x716590726152a0525021215421a942a6a4657465a265 4 5 (72169850332888) box36647_15_gram874 box36647_15_gram877
private theorem box36647_15_gram873_checked : box36647_15_gram873.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram872_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram873_run box36647_15_gram873_left_eq box36647_15_gram873_right_eq box36647_15_gram874_checked box36647_15_gram877_checked

private def box36647_15_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram872_right.bind (run row36647Orientation.signs 7 0x71652154615221a942a6a465a265))).map Grid.toRows)
private def box36647_15_gram880_run0 : Option (Grid 11) := box36647_15_gram880_run0Rows.map Grid.ofRows
private theorem box36647_15_gram880_run0_eq : (box36647_15_gram872_right.bind (run row36647Orientation.signs 7 0x71652154615221a942a6a465a265)) = box36647_15_gram880_run0 := by decide +kernel

private theorem box36647_15_gram880_run : box36647_15_gram872_right.bind (run row36647Orientation.signs 7 0x71652154615221a942a6a465a265) = box36647_15_gram880_run0 :=
  box36647_15_gram880_run0_eq

private def box36647_15_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram880_run0 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram880_left : Option (Grid 11) := box36647_15_gram880_leftRows.map Grid.ofRows
private theorem box36647_15_gram880_left_eq : splitChild? row36647Orientation.signs box36647_15_gram880_run0 0 0 4 5 (72169850332888) false = box36647_15_gram880_left := by decide +kernel

private def box36647_15_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram880_run0 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram880_right : Option (Grid 11) := box36647_15_gram880_rightRows.map Grid.ofRows
private theorem box36647_15_gram880_right_eq : splitChild? row36647Orientation.signs box36647_15_gram880_run0 0 0 4 5 (72169850332888) true = box36647_15_gram880_right := by decide +kernel

private def box36647_15_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram880_left.bind (run row36647Orientation.signs 8 0xa961a361312081a9a16521656154615261949154986495646354))).map Grid.toRows)
private def box36647_15_gram881_run0 : Option (Grid 11) := box36647_15_gram881_run0Rows.map Grid.ofRows
private theorem box36647_15_gram881_run0_eq : (box36647_15_gram880_left.bind (run row36647Orientation.signs 8 0xa961a361312081a9a16521656154615261949154986495646354)) = box36647_15_gram881_run0 := by decide +kernel

private def box36647_15_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram881_run0.bind (run row36647Orientation.signs 5 0xa961a361312081a9a165))).map Grid.toRows)
private def box36647_15_gram881_run8 : Option (Grid 11) := box36647_15_gram881_run8Rows.map Grid.ofRows
private theorem box36647_15_gram881_run8_eq : (box36647_15_gram881_run0.bind (run row36647Orientation.signs 5 0xa961a361312081a9a165)) = box36647_15_gram881_run8 := by decide +kernel

private theorem box36647_15_gram881_run : box36647_15_gram880_left.bind (run row36647Orientation.signs 13 0xa961a361312081a9a16521656154615261949154986495646354) = box36647_15_gram881_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa961a361312081a9a16521656154615261949154986495646354 box36647_15_gram881_run0_eq (box36647_15_gram881_run8_eq)

private def box36647_15_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram881_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram881_left : Option (Grid 11) := box36647_15_gram881_leftRows.map Grid.ofRows
private theorem box36647_15_gram881_left_eq : splitChild? row36647Orientation.signs box36647_15_gram881_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram881_left := by decide +kernel

private def box36647_15_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram881_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram881_right : Option (Grid 11) := box36647_15_gram881_rightRows.map Grid.ofRows
private theorem box36647_15_gram881_right_eq : splitChild? row36647Orientation.signs box36647_15_gram881_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram881_right := by decide +kernel

private def box36647_15_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram881_left.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495a4657465a16598649564865463546154))).map Grid.toRows)
private def box36647_15_gram882_run0 : Option (Grid 11) := box36647_15_gram882_run0Rows.map Grid.ofRows
private theorem box36647_15_gram882_run0_eq : (box36647_15_gram881_left.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495a4657465a16598649564865463546154)) = box36647_15_gram882_run0 := by decide +kernel

private def box36647_15_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run0.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495))).map Grid.toRows)
private def box36647_15_gram882_run8 : Option (Grid 11) := box36647_15_gram882_run8Rows.map Grid.ofRows
private theorem box36647_15_gram882_run8_eq : (box36647_15_gram882_run0.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495)) = box36647_15_gram882_run8 := by decide +kernel

private def box36647_15_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run8.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154))).map Grid.toRows)
private def box36647_15_gram882_run16 : Option (Grid 11) := box36647_15_gram882_run16Rows.map Grid.ofRows
private theorem box36647_15_gram882_run16_eq : (box36647_15_gram882_run8.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154)) = box36647_15_gram882_run16 := by decide +kernel

private def box36647_15_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run16.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a8))).map Grid.toRows)
private def box36647_15_gram882_run24 : Option (Grid 11) := box36647_15_gram882_run24Rows.map Grid.ofRows
private theorem box36647_15_gram882_run24_eq : (box36647_15_gram882_run16.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a8)) = box36647_15_gram882_run24 := by decide +kernel

private def box36647_15_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run24.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a831849854925491548154))).map Grid.toRows)
private def box36647_15_gram882_run32 : Option (Grid 11) := box36647_15_gram882_run32Rows.map Grid.ofRows
private theorem box36647_15_gram882_run32_eq : (box36647_15_gram882_run24.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a831849854925491548154)) = box36647_15_gram882_run32 := by decide +kernel

private def box36647_15_gram882_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run32.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791))).map Grid.toRows)
private def box36647_15_gram882_run40 : Option (Grid 11) := box36647_15_gram882_run40Rows.map Grid.ofRows
private theorem box36647_15_gram882_run40_eq : (box36647_15_gram882_run32.bind (run row36647Orientation.signs 8 0x32103254315421543120321043a8539732974296927672a59562a342a791)) = box36647_15_gram882_run40 := by decide +kernel

private def box36647_15_gram882_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram882_run40.bind (run row36647Orientation.signs 7 0x32103254315421543120321043a8))).map Grid.toRows)
private def box36647_15_gram882_run48 : Option (Grid 11) := box36647_15_gram882_run48Rows.map Grid.ofRows
private theorem box36647_15_gram882_run48_eq : (box36647_15_gram882_run40.bind (run row36647Orientation.signs 7 0x32103254315421543120321043a8)) = box36647_15_gram882_run48 := by decide +kernel

private theorem box36647_15_gram882_run : box36647_15_gram881_left.bind (run row36647Orientation.signs 55 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495a4657465a16598649564865463546154) = box36647_15_gram882_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495a4657465a16598649564865463546154 box36647_15_gram882_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495 box36647_15_gram882_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154 box36647_15_gram882_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a8 box36647_15_gram882_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a831849854925491548154 box36647_15_gram882_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x32103254315421543120321043a8539732974296927672a59562a342a791 box36647_15_gram882_run40_eq (box36647_15_gram882_run48_eq))))))

def box36647_15_gram882 : Tree 11 := .close 55 0x32103254315421543120321043a8539732974296927672a59562a342a791769193a843a8318498549254915481547154215443829562a342a96185a943a874964296927676949854925482549154a342a961a36185a982a943a842a67495a4657465a16598649564865463546154
private theorem box36647_15_gram882_checked : box36647_15_gram882.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram881_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram882_run (by decide +kernel)

private def box36647_15_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram881_right.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a674957195a465a16521659864956486546154))).map Grid.toRows)
private def box36647_15_gram883_run0 : Option (Grid 11) := box36647_15_gram883_run0Rows.map Grid.ofRows
private theorem box36647_15_gram883_run0_eq : (box36647_15_gram881_right.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a674957195a465a16521659864956486546154)) = box36647_15_gram883_run0 := by decide +kernel

private def box36647_15_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run0.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a67495))).map Grid.toRows)
private def box36647_15_gram883_run8 : Option (Grid 11) := box36647_15_gram883_run8Rows.map Grid.ofRows
private theorem box36647_15_gram883_run8_eq : (box36647_15_gram883_run0.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a67495)) = box36647_15_gram883_run8 := by decide +kernel

private def box36647_15_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run8.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961))).map Grid.toRows)
private def box36647_15_gram883_run16 : Option (Grid 11) := box36647_15_gram883_run16Rows.map Grid.ofRows
private theorem box36647_15_gram883_run16_eq : (box36647_15_gram883_run8.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961)) = box36647_15_gram883_run16 := by decide +kernel

private def box36647_15_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run16.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a8985487549154))).map Grid.toRows)
private def box36647_15_gram883_run24 : Option (Grid 11) := box36647_15_gram883_run24Rows.map Grid.ofRows
private theorem box36647_15_gram883_run24_eq : (box36647_15_gram883_run16.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a8985487549154)) = box36647_15_gram883_run24 := by decide +kernel

private def box36647_15_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run24.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a96170615061))).map Grid.toRows)
private def box36647_15_gram883_run32 : Option (Grid 11) := box36647_15_gram883_run32Rows.map Grid.ofRows
private theorem box36647_15_gram883_run32_eq : (box36647_15_gram883_run24.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a96170615061)) = box36647_15_gram883_run32 := by decide +kernel

private def box36647_15_gram883_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run32.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a54085985486547083))).map Grid.toRows)
private def box36647_15_gram883_run40 : Option (Grid 11) := box36647_15_gram883_run40Rows.map Grid.ofRows
private theorem box36647_15_gram883_run40_eq : (box36647_15_gram883_run32.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a863a843a8927672a54085985486547083)) = box36647_15_gram883_run40 := by decide +kernel

private def box36647_15_gram883_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run40.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a8))).map Grid.toRows)
private def box36647_15_gram883_run48 : Option (Grid 11) := box36647_15_gram883_run48Rows.map Grid.ofRows
private theorem box36647_15_gram883_run48_eq : (box36647_15_gram883_run40.bind (run row36647Orientation.signs 8 0x3210329731979276769471549372743231603240712093a8)) = box36647_15_gram883_run48 := by decide +kernel

private def box36647_15_gram883_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram883_run48.bind (run row36647Orientation.signs 4 0x3210329731979276))).map Grid.toRows)
private def box36647_15_gram883_run56 : Option (Grid 11) := box36647_15_gram883_run56Rows.map Grid.ofRows
private theorem box36647_15_gram883_run56_eq : (box36647_15_gram883_run48.bind (run row36647Orientation.signs 4 0x3210329731979276)) = box36647_15_gram883_run56 := by decide +kernel

private theorem box36647_15_gram883_run : box36647_15_gram881_right.bind (run row36647Orientation.signs 60 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a674957195a465a16521659864956486546154) = box36647_15_gram883_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a674957195a465a16521659864956486546154 box36647_15_gram883_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a67495 box36647_15_gram883_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961 box36647_15_gram883_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a8985487549154 box36647_15_gram883_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a96170615061 box36647_15_gram883_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x3210329731979276769471549372743231603240712093a863a843a8927672a54085985486547083 box36647_15_gram883_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x3210329731979276769471549372743231603240712093a8 box36647_15_gram883_run48_eq (box36647_15_gram883_run56_eq)))))))

def box36647_15_gram883 : Tree 11 := .close 60 0x3210329731979276769471549372743231603240712093a863a843a8927672a540859854865470836052a342a79176914081a9617061506180415021327085a943a898548754915481547154215470626052a3427691a961506176514051502185a943a842a674957195a465a16521659864956486546154
private theorem box36647_15_gram883_checked : box36647_15_gram883.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram881_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram883_run (by decide +kernel)

def box36647_15_gram881 : Tree 11 := .split 13 0xa961a361312081a9a16521656154615261949154986495646354 4 6 (-194956254764688) box36647_15_gram882 box36647_15_gram883
private theorem box36647_15_gram881_checked : box36647_15_gram881.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram880_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram881_run box36647_15_gram881_left_eq box36647_15_gram881_right_eq box36647_15_gram882_checked box36647_15_gram883_checked

private def box36647_15_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram880_right.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a46574654265986495648654765485424251))).map Grid.toRows)
private def box36647_15_gram884_run0 : Option (Grid 11) := box36647_15_gram884_run0Rows.map Grid.ofRows
private theorem box36647_15_gram884_run0_eq : (box36647_15_gram880_right.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a46574654265986495648654765485424251)) = box36647_15_gram884_run0 := by decide +kernel

private def box36647_15_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run0.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a465))).map Grid.toRows)
private def box36647_15_gram884_run8 : Option (Grid 11) := box36647_15_gram884_run8Rows.map Grid.ofRows
private theorem box36647_15_gram884_run8_eq : (box36647_15_gram884_run0.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a465)) = box36647_15_gram884_run8 := by decide +kernel

private def box36647_15_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run8.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a3427496429692767694749676949254215474964296927676949254))).map Grid.toRows)
private def box36647_15_gram884_run16 : Option (Grid 11) := box36647_15_gram884_run16Rows.map Grid.ofRows
private theorem box36647_15_gram884_run16_eq : (box36647_15_gram884_run8.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a3427496429692767694749676949254215474964296927676949254)) = box36647_15_gram884_run16 := by decide +kernel

private def box36647_15_gram884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run16.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496))).map Grid.toRows)
private def box36647_15_gram884_run24 : Option (Grid 11) := box36647_15_gram884_run24Rows.map Grid.ofRows
private theorem box36647_15_gram884_run24_eq : (box36647_15_gram884_run16.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496)) = box36647_15_gram884_run24 := by decide +kernel

private def box36647_15_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run24.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a874967694925491542154))).map Grid.toRows)
private def box36647_15_gram884_run32 : Option (Grid 11) := box36647_15_gram884_run32Rows.map Grid.ofRows
private theorem box36647_15_gram884_run32_eq : (box36647_15_gram884_run24.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a874967694925491542154)) = box36647_15_gram884_run32 := by decide +kernel

private def box36647_15_gram884_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run32.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694))).map Grid.toRows)
private def box36647_15_gram884_run40 : Option (Grid 11) := box36647_15_gram884_run40Rows.map Grid.ofRows
private theorem box36647_15_gram884_run40_eq : (box36647_15_gram884_run32.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694)) = box36647_15_gram884_run40 := by decide +kernel

private def box36647_15_gram884_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run40.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a874964296927676949854925421549562))).map Grid.toRows)
private def box36647_15_gram884_run48 : Option (Grid 11) := box36647_15_gram884_run48Rows.map Grid.ofRows
private theorem box36647_15_gram884_run48_eq : (box36647_15_gram884_run40.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a874964296927676949854925421549562)) = box36647_15_gram884_run48 := by decide +kernel

private def box36647_15_gram884_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run48.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8))).map Grid.toRows)
private def box36647_15_gram884_run56 : Option (Grid 11) := box36647_15_gram884_run56Rows.map Grid.ofRows
private theorem box36647_15_gram884_run56_eq : (box36647_15_gram884_run48.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8)) = box36647_15_gram884_run56 := by decide +kernel

private def box36647_15_gram884_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run56.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562))).map Grid.toRows)
private def box36647_15_gram884_run64 : Option (Grid 11) := box36647_15_gram884_run64Rows.map Grid.ofRows
private theorem box36647_15_gram884_run64_eq : (box36647_15_gram884_run56.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562)) = box36647_15_gram884_run64 := by decide +kernel

private def box36647_15_gram884_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run64.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a8))).map Grid.toRows)
private def box36647_15_gram884_run72 : Option (Grid 11) := box36647_15_gram884_run72Rows.map Grid.ofRows
private theorem box36647_15_gram884_run72_eq : (box36647_15_gram884_run64.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a8)) = box36647_15_gram884_run72 := by decide +kernel

private def box36647_15_gram884_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run72.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154))).map Grid.toRows)
private def box36647_15_gram884_run80 : Option (Grid 11) := box36647_15_gram884_run80Rows.map Grid.ofRows
private theorem box36647_15_gram884_run80_eq : (box36647_15_gram884_run72.bind (run row36647Orientation.signs 8 0x82a993a843a87496429692767694985492549154)) = box36647_15_gram884_run80 := by decide +kernel

private def box36647_15_gram884_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_run80.bind (run row36647Orientation.signs 2 0x82a993a8))).map Grid.toRows)
private def box36647_15_gram884_run88 : Option (Grid 11) := box36647_15_gram884_run88Rows.map Grid.ofRows
private theorem box36647_15_gram884_run88_eq : (box36647_15_gram884_run80.bind (run row36647Orientation.signs 2 0x82a993a8)) = box36647_15_gram884_run88 := by decide +kernel

private theorem box36647_15_gram884_run : box36647_15_gram880_right.bind (run row36647Orientation.signs 90 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a46574654265986495648654765485424251) = box36647_15_gram884_run88 :=
  run_from_eq row36647Orientation.signs 8 82 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a46574654265986495648654765485424251 box36647_15_gram884_run0_eq (run_from_eq row36647Orientation.signs 8 74 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a465 box36647_15_gram884_run8_eq (run_from_eq row36647Orientation.signs 8 66 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a3427496429692767694749676949254215474964296927676949254 box36647_15_gram884_run16_eq (run_from_eq row36647Orientation.signs 8 58 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496 box36647_15_gram884_run24_eq (run_from_eq row36647Orientation.signs 8 50 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a874967694925491542154 box36647_15_gram884_run32_eq (run_from_eq row36647Orientation.signs 8 42 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694 box36647_15_gram884_run40_eq (run_from_eq row36647Orientation.signs 8 34 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a874964296927676949854925421549562 box36647_15_gram884_run48_eq (run_from_eq row36647Orientation.signs 8 26 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8 box36647_15_gram884_run56_eq (run_from_eq row36647Orientation.signs 8 18 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562 box36647_15_gram884_run64_eq (run_from_eq row36647Orientation.signs 8 10 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a8 box36647_15_gram884_run72_eq (run_from_eq row36647Orientation.signs 8 2 0x82a993a843a87496429692767694985492549154 box36647_15_gram884_run80_eq (box36647_15_gram884_run88_eq)))))))))))

private def box36647_15_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram884_run88 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram884_left : Option (Grid 11) := box36647_15_gram884_leftRows.map Grid.ofRows
private theorem box36647_15_gram884_left_eq : splitChild? row36647Orientation.signs box36647_15_gram884_run88 0 0 4 6 (-194956254764688) false = box36647_15_gram884_left := by decide +kernel

private def box36647_15_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram884_run88 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram884_right : Option (Grid 11) := box36647_15_gram884_rightRows.map Grid.ofRows
private theorem box36647_15_gram884_right_eq : splitChild? row36647Orientation.signs box36647_15_gram884_run88 0 0 4 6 (-194956254764688) true = box36647_15_gram884_right := by decide +kernel

private def box36647_15_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_left.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a16576949864956463549254915461542154956286526052a342a9615021))).map Grid.toRows)
private def box36647_15_gram885_run0 : Option (Grid 11) := box36647_15_gram885_run0Rows.map Grid.ofRows
private theorem box36647_15_gram885_run0_eq : (box36647_15_gram884_left.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a16576949864956463549254915461542154956286526052a342a9615021)) = box36647_15_gram885_run0 := by decide +kernel

private def box36647_15_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run0.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a165769498649564635492549154))).map Grid.toRows)
private def box36647_15_gram885_run8 : Option (Grid 11) := box36647_15_gram885_run8Rows.map Grid.ofRows
private theorem box36647_15_gram885_run8_eq : (box36647_15_gram885_run0.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a165769498649564635492549154)) = box36647_15_gram885_run8 := by decide +kernel

private def box36647_15_gram885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run8.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a465))).map Grid.toRows)
private def box36647_15_gram885_run16 : Option (Grid 11) := box36647_15_gram885_run16Rows.map Grid.ofRows
private theorem box36647_15_gram885_run16_eq : (box36647_15_gram885_run8.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a465)) = box36647_15_gram885_run16 := by decide +kernel

private def box36647_15_gram885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run16.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961))).map Grid.toRows)
private def box36647_15_gram885_run24 : Option (Grid 11) := box36647_15_gram885_run24Rows.map Grid.ofRows
private theorem box36647_15_gram885_run24_eq : (box36647_15_gram885_run16.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961)) = box36647_15_gram885_run24 := by decide +kernel

private def box36647_15_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run24.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a8639774964296927676949854))).map Grid.toRows)
private def box36647_15_gram885_run32 : Option (Grid 11) := box36647_15_gram885_run32Rows.map Grid.ofRows
private theorem box36647_15_gram885_run32_eq : (box36647_15_gram885_run24.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a8639774964296927676949854)) = box36647_15_gram885_run32 := by decide +kernel

private def box36647_15_gram885_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run32.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160))).map Grid.toRows)
private def box36647_15_gram885_run40 : Option (Grid 11) := box36647_15_gram885_run40Rows.map Grid.ofRows
private theorem box36647_15_gram885_run40_eq : (box36647_15_gram885_run32.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160)) = box36647_15_gram885_run40 := by decide +kernel

private def box36647_15_gram885_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run40.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a5))).map Grid.toRows)
private def box36647_15_gram885_run48 : Option (Grid 11) := box36647_15_gram885_run48Rows.map Grid.ofRows
private theorem box36647_15_gram885_run48_eq : (box36647_15_gram885_run40.bind (run row36647Orientation.signs 8 0x9743937274324351312032105397329731977496927672a5)) = box36647_15_gram885_run48 := by decide +kernel

private def box36647_15_gram885_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram885_run48.bind (run row36647Orientation.signs 4 0x9743937274324351))).map Grid.toRows)
private def box36647_15_gram885_run56 : Option (Grid 11) := box36647_15_gram885_run56Rows.map Grid.ofRows
private theorem box36647_15_gram885_run56_eq : (box36647_15_gram885_run48.bind (run row36647Orientation.signs 4 0x9743937274324351)) = box36647_15_gram885_run56 := by decide +kernel

private theorem box36647_15_gram885_run : box36647_15_gram884_left.bind (run row36647Orientation.signs 60 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a16576949864956463549254915461542154956286526052a342a9615021) = box36647_15_gram885_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a16576949864956463549254915461542154956286526052a342a9615021 box36647_15_gram885_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a165769498649564635492549154 box36647_15_gram885_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a465 box36647_15_gram885_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961 box36647_15_gram885_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a8639774964296927676949854 box36647_15_gram885_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160 box36647_15_gram885_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x9743937274324351312032105397329731977496927672a5 box36647_15_gram885_run48_eq (box36647_15_gram885_run56_eq)))))))

def box36647_15_gram885 : Tree 11 := .close 60 0x9743937274324351312032105397329731977496927672a576949154715421549562a791a9613160312093a863977496429692767694985492549154715495626052a34292a1a961506185a993a842a6749642969276a4657465a16576949864956463549254915461542154956286526052a342a9615021
private theorem box36647_15_gram885_checked : box36647_15_gram885.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram884_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram885_run (by decide +kernel)

private def box36647_15_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram884_right.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a8539742a67195a465a165216595646154a342))).map Grid.toRows)
private def box36647_15_gram886_run0 : Option (Grid 11) := box36647_15_gram886_run0Rows.map Grid.ofRows
private theorem box36647_15_gram886_run0_eq : (box36647_15_gram884_right.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a8539742a67195a465a165216595646154a342)) = box36647_15_gram886_run0 := by decide +kernel

private def box36647_15_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram886_run0.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a85397))).map Grid.toRows)
private def box36647_15_gram886_run8 : Option (Grid 11) := box36647_15_gram886_run8Rows.map Grid.ofRows
private theorem box36647_15_gram886_run8_eq : (box36647_15_gram886_run0.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a85397)) = box36647_15_gram886_run8 := by decide +kernel

private def box36647_15_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram886_run8.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5))).map Grid.toRows)
private def box36647_15_gram886_run16 : Option (Grid 11) := box36647_15_gram886_run16Rows.map Grid.ofRows
private theorem box36647_15_gram886_run16_eq : (box36647_15_gram886_run8.bind (run row36647Orientation.signs 8 0x754374925342743243514251213031203210539772a5)) = box36647_15_gram886_run16 := by decide +kernel

private def box36647_15_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram886_run16.bind (run row36647Orientation.signs 3 0x754374925342))).map Grid.toRows)
private def box36647_15_gram886_run24 : Option (Grid 11) := box36647_15_gram886_run24Rows.map Grid.ofRows
private theorem box36647_15_gram886_run24_eq : (box36647_15_gram886_run16.bind (run row36647Orientation.signs 3 0x754374925342)) = box36647_15_gram886_run24 := by decide +kernel

private theorem box36647_15_gram886_run : box36647_15_gram884_right.bind (run row36647Orientation.signs 27 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a8539742a67195a465a165216595646154a342) = box36647_15_gram886_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a8539742a67195a465a165216595646154a342 box36647_15_gram886_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a85397 box36647_15_gram886_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x754374925342743243514251213031203210539772a5 box36647_15_gram886_run16_eq (box36647_15_gram886_run24_eq)))

def box36647_15_gram886 : Tree 11 := .close 27 0x754374925342743243514251213031203210539772a5935432543154a791a961312043a8539742a67195a465a165216595646154a342
private theorem box36647_15_gram886_checked : box36647_15_gram886.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram884_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram886_run (by decide +kernel)

def box36647_15_gram884 : Tree 11 := .split 90 0x82a993a843a87496429692767694985492549154215495626152a342a961327085a943a874964296927676949854925421549562706261526052a342a961506185a943a8749642969276769498549254215495626152a34285a943a87496429692767694a342a96143a87496769492549154215495626152a34274964296927676947496769492542154749642969276769492547496429692767694925443727496a46574654265986495648654765485424251 4 6 (-194956254764688) box36647_15_gram885 box36647_15_gram886
private theorem box36647_15_gram884_checked : box36647_15_gram884.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram880_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram884_run box36647_15_gram884_left_eq box36647_15_gram884_right_eq box36647_15_gram885_checked box36647_15_gram886_checked

def box36647_15_gram880 : Tree 11 := .split 7 0x71652154615221a942a6a465a265 4 5 (72169850332888) box36647_15_gram881 box36647_15_gram884
private theorem box36647_15_gram880_checked : box36647_15_gram880.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram872_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram880_run box36647_15_gram880_left_eq box36647_15_gram880_right_eq box36647_15_gram881_checked box36647_15_gram884_checked

def box36647_15_gram872 : Tree 11 := .split 5 0xa9649154a496a4659564 5 6 (115145091884018) box36647_15_gram873 box36647_15_gram880
private theorem box36647_15_gram872_checked : box36647_15_gram872.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram871_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram872_run box36647_15_gram872_left_eq box36647_15_gram872_right_eq box36647_15_gram873_checked box36647_15_gram880_checked

private def box36647_15_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram871_right.bind (run row36647Orientation.signs 8 0xa05285425042425142a621a661949154a4659564))).map Grid.toRows)
private def box36647_15_gram887_run0 : Option (Grid 11) := box36647_15_gram887_run0Rows.map Grid.ofRows
private theorem box36647_15_gram887_run0_eq : (box36647_15_gram871_right.bind (run row36647Orientation.signs 8 0xa05285425042425142a621a661949154a4659564)) = box36647_15_gram887_run0 := by decide +kernel

private def box36647_15_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram887_run0.bind (run row36647Orientation.signs 2 0xa0528542))).map Grid.toRows)
private def box36647_15_gram887_run8 : Option (Grid 11) := box36647_15_gram887_run8Rows.map Grid.ofRows
private theorem box36647_15_gram887_run8_eq : (box36647_15_gram887_run0.bind (run row36647Orientation.signs 2 0xa0528542)) = box36647_15_gram887_run8 := by decide +kernel

private theorem box36647_15_gram887_run : box36647_15_gram871_right.bind (run row36647Orientation.signs 10 0xa05285425042425142a621a661949154a4659564) = box36647_15_gram887_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa05285425042425142a621a661949154a4659564 box36647_15_gram887_run0_eq (box36647_15_gram887_run8_eq)

private def box36647_15_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram887_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram887_left : Option (Grid 11) := box36647_15_gram887_leftRows.map Grid.ofRows
private theorem box36647_15_gram887_left_eq : splitChild? row36647Orientation.signs box36647_15_gram887_run8 0 0 5 6 (115145091884018) false = box36647_15_gram887_left := by decide +kernel

private def box36647_15_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram887_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram887_right : Option (Grid 11) := box36647_15_gram887_rightRows.map Grid.ofRows
private theorem box36647_15_gram887_right_eq : splitChild? row36647Orientation.signs box36647_15_gram887_run8 0 0 5 6 (115145091884018) true = box36647_15_gram887_right := by decide +kernel

private def box36647_15_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram887_left.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a4526052502142a6a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram888_run0 : Option (Grid 11) := box36647_15_gram888_run0Rows.map Grid.ofRows
private theorem box36647_15_gram888_run0_eq : (box36647_15_gram887_left.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a4526052502142a6a465a265a1652165956461546152)) = box36647_15_gram888_run0 := by decide +kernel

private def box36647_15_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram888_run0.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a45260525021))).map Grid.toRows)
private def box36647_15_gram888_run8 : Option (Grid 11) := box36647_15_gram888_run8Rows.map Grid.ofRows
private theorem box36647_15_gram888_run8_eq : (box36647_15_gram888_run0.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a45260525021)) = box36647_15_gram888_run8 := by decide +kernel

private def box36647_15_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram888_run8.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a42154))).map Grid.toRows)
private def box36647_15_gram888_run16 : Option (Grid 11) := box36647_15_gram888_run16Rows.map Grid.ofRows
private theorem box36647_15_gram888_run16_eq : (box36647_15_gram888_run8.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a42154)) = box36647_15_gram888_run16 := by decide +kernel

private def box36647_15_gram888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram888_run16.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052))).map Grid.toRows)
private def box36647_15_gram888_run24 : Option (Grid 11) := box36647_15_gram888_run24Rows.map Grid.ofRows
private theorem box36647_15_gram888_run24_eq : (box36647_15_gram888_run16.bind (run row36647Orientation.signs 8 0x543043a853974051502193a8a3425061324043a898642154a4526052)) = box36647_15_gram888_run24 := by decide +kernel

private def box36647_15_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram888_run24.bind (run row36647Orientation.signs 6 0x543043a853974051502193a8))).map Grid.toRows)
private def box36647_15_gram888_run32 : Option (Grid 11) := box36647_15_gram888_run32Rows.map Grid.ofRows
private theorem box36647_15_gram888_run32_eq : (box36647_15_gram888_run24.bind (run row36647Orientation.signs 6 0x543043a853974051502193a8)) = box36647_15_gram888_run32 := by decide +kernel

private theorem box36647_15_gram888_run : box36647_15_gram887_left.bind (run row36647Orientation.signs 38 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a4526052502142a6a465a265a1652165956461546152) = box36647_15_gram888_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a4526052502142a6a465a265a1652165956461546152 box36647_15_gram888_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a45260525021 box36647_15_gram888_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a42154 box36647_15_gram888_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x543043a853974051502193a8a3425061324043a898642154a4526052 box36647_15_gram888_run24_eq (box36647_15_gram888_run32_eq))))

def box36647_15_gram888 : Tree 11 := .close 38 0x543043a853974051502193a8a3425061324043a898642154a4526052a34240515021327043a842a686a421547062a452a961506142a6a4526052502142a6a465a265a1652165956461546152
private theorem box36647_15_gram888_checked : box36647_15_gram888.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram887_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram888_run (by decide +kernel)

private def box36647_15_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram887_right.bind (run row36647Orientation.signs 8 0xa96150616052502142a6a4657465a265a16521659864956461546152))).map Grid.toRows)
private def box36647_15_gram889_run0 : Option (Grid 11) := box36647_15_gram889_run0Rows.map Grid.ofRows
private theorem box36647_15_gram889_run0_eq : (box36647_15_gram887_right.bind (run row36647Orientation.signs 8 0xa96150616052502142a6a4657465a265a16521659864956461546152)) = box36647_15_gram889_run0 := by decide +kernel

private def box36647_15_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram889_run0.bind (run row36647Orientation.signs 6 0xa96150616052502142a6a465))).map Grid.toRows)
private def box36647_15_gram889_run8 : Option (Grid 11) := box36647_15_gram889_run8Rows.map Grid.ofRows
private theorem box36647_15_gram889_run8_eq : (box36647_15_gram889_run0.bind (run row36647Orientation.signs 6 0xa96150616052502142a6a465)) = box36647_15_gram889_run8 := by decide +kernel

private theorem box36647_15_gram889_run : box36647_15_gram887_right.bind (run row36647Orientation.signs 14 0xa96150616052502142a6a4657465a265a16521659864956461546152) = box36647_15_gram889_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa96150616052502142a6a4657465a265a16521659864956461546152 box36647_15_gram889_run0_eq (box36647_15_gram889_run8_eq)

private def box36647_15_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram889_run8 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram889_left : Option (Grid 11) := box36647_15_gram889_leftRows.map Grid.ofRows
private theorem box36647_15_gram889_left_eq : splitChild? row36647Orientation.signs box36647_15_gram889_run8 0 0 4 5 (72169850332888) false = box36647_15_gram889_left := by decide +kernel

private def box36647_15_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram889_run8 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram889_right : Option (Grid 11) := box36647_15_gram889_rightRows.map Grid.ofRows
private theorem box36647_15_gram889_right_eq : splitChild? row36647Orientation.signs box36647_15_gram889_run8 0 0 4 5 (72169850332888) true = box36647_15_gram889_right := by decide +kernel

private def box36647_15_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram889_left.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465a1659564635491546154a45242514051))).map Grid.toRows)
private def box36647_15_gram890_run0 : Option (Grid 11) := box36647_15_gram890_run0Rows.map Grid.ofRows
private theorem box36647_15_gram890_run0_eq : (box36647_15_gram889_left.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465a1659564635491546154a45242514051)) = box36647_15_gram890_run0 := by decide +kernel

private def box36647_15_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram890_run0.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465))).map Grid.toRows)
private def box36647_15_gram890_run8 : Option (Grid 11) := box36647_15_gram890_run8Rows.map Grid.ofRows
private theorem box36647_15_gram890_run8_eq : (box36647_15_gram890_run0.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465)) = box36647_15_gram890_run8 := by decide +kernel

private def box36647_15_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram890_run8.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342))).map Grid.toRows)
private def box36647_15_gram890_run16 : Option (Grid 11) := box36647_15_gram890_run16Rows.map Grid.ofRows
private theorem box36647_15_gram890_run16_eq : (box36647_15_gram890_run8.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342)) = box36647_15_gram890_run16 := by decide +kernel

private def box36647_15_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram890_run16.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a9))).map Grid.toRows)
private def box36647_15_gram890_run24 : Option (Grid 11) := box36647_15_gram890_run24Rows.map Grid.ofRows
private theorem box36647_15_gram890_run24_eq : (box36647_15_gram890_run16.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a9)) = box36647_15_gram890_run24 := by decide +kernel

private def box36647_15_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram890_run24.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791))).map Grid.toRows)
private def box36647_15_gram890_run32 : Option (Grid 11) := box36647_15_gram890_run32Rows.map Grid.ofRows
private theorem box36647_15_gram890_run32_eq : (box36647_15_gram890_run24.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791)) = box36647_15_gram890_run32 := by decide +kernel

private def box36647_15_gram890_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram890_run32.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a8))).map Grid.toRows)
private def box36647_15_gram890_run40 : Option (Grid 11) := box36647_15_gram890_run40Rows.map Grid.ofRows
private theorem box36647_15_gram890_run40_eq : (box36647_15_gram890_run32.bind (run row36647Orientation.signs 8 0xa384a354a4834372a3425342324043a8)) = box36647_15_gram890_run40 := by decide +kernel

private theorem box36647_15_gram890_run : box36647_15_gram889_left.bind (run row36647Orientation.signs 48 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465a1659564635491546154a45242514051) = box36647_15_gram890_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465a1659564635491546154a45242514051 box36647_15_gram890_run0_eq (run_from_eq row36647Orientation.signs 8 32 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465 box36647_15_gram890_run8_eq (run_from_eq row36647Orientation.signs 8 24 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342 box36647_15_gram890_run16_eq (run_from_eq row36647Orientation.signs 8 16 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a9 box36647_15_gram890_run24_eq (run_from_eq row36647Orientation.signs 8 8 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791 box36647_15_gram890_run32_eq (box36647_15_gram890_run40_eq)))))

def box36647_15_gram890 : Tree 11 := .close 48 0xa384a354a4834372a3425342324043a840a8539772a540858054a083a342a791a96140518041a0215021324085a981a993a843a89854915471542154a452a342a961a361312085a943a842a67495a465a1659564635491546154a45242514051
private theorem box36647_15_gram890_checked : box36647_15_gram890.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram889_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram890_run (by decide +kernel)

private def box36647_15_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram889_right.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564635482549154615421544372a4524251))).map Grid.toRows)
private def box36647_15_gram891_run0 : Option (Grid 11) := box36647_15_gram891_run0Rows.map Grid.ofRows
private theorem box36647_15_gram891_run0_eq : (box36647_15_gram889_right.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564635482549154615421544372a4524251)) = box36647_15_gram891_run0 := by decide +kernel

private def box36647_15_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram891_run0.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564))).map Grid.toRows)
private def box36647_15_gram891_run8 : Option (Grid 11) := box36647_15_gram891_run8Rows.map Grid.ofRows
private theorem box36647_15_gram891_run8_eq : (box36647_15_gram891_run0.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564)) = box36647_15_gram891_run8 := by decide +kernel

private def box36647_15_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram891_run8.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342))).map Grid.toRows)
private def box36647_15_gram891_run16 : Option (Grid 11) := box36647_15_gram891_run16Rows.map Grid.ofRows
private theorem box36647_15_gram891_run16_eq : (box36647_15_gram891_run8.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342)) = box36647_15_gram891_run16 := by decide +kernel

private def box36647_15_gram891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram891_run16.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052))).map Grid.toRows)
private def box36647_15_gram891_run24 : Option (Grid 11) := box36647_15_gram891_run24Rows.map Grid.ofRows
private theorem box36647_15_gram891_run24_eq : (box36647_15_gram891_run16.bind (run row36647Orientation.signs 8 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052)) = box36647_15_gram891_run24 := by decide +kernel

private def box36647_15_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram891_run24.bind (run row36647Orientation.signs 7 0x543043a85397408580545062a342))).map Grid.toRows)
private def box36647_15_gram891_run32 : Option (Grid 11) := box36647_15_gram891_run32Rows.map Grid.ofRows
private theorem box36647_15_gram891_run32_eq : (box36647_15_gram891_run24.bind (run row36647Orientation.signs 7 0x543043a85397408580545062a342)) = box36647_15_gram891_run32 := by decide +kernel

private theorem box36647_15_gram891_run : box36647_15_gram889_right.bind (run row36647Orientation.signs 39 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564635482549154615421544372a4524251) = box36647_15_gram891_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564635482549154615421544372a4524251 box36647_15_gram891_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564 box36647_15_gram891_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342 box36647_15_gram891_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052 box36647_15_gram891_run24_eq (box36647_15_gram891_run32_eq))))

def box36647_15_gram891 : Tree 11 := .close 39 0x543043a85397408580545062a34260a1a06185a993a89854a08343826052a3428041324085a982a981a943a8a342a961a361405150213120a465a1659564635482549154615421544372a4524251
private theorem box36647_15_gram891_checked : box36647_15_gram891.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram889_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram891_run (by decide +kernel)

def box36647_15_gram889 : Tree 11 := .split 14 0xa96150616052502142a6a4657465a265a16521659864956461546152 4 5 (72169850332888) box36647_15_gram890 box36647_15_gram891
private theorem box36647_15_gram889_checked : box36647_15_gram889.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram887_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram889_run box36647_15_gram889_left_eq box36647_15_gram889_right_eq box36647_15_gram890_checked box36647_15_gram891_checked

def box36647_15_gram887 : Tree 11 := .split 10 0xa05285425042425142a621a661949154a4659564 5 6 (115145091884018) box36647_15_gram888 box36647_15_gram889
private theorem box36647_15_gram887_checked : box36647_15_gram887.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram871_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram887_run box36647_15_gram887_left_eq box36647_15_gram887_right_eq box36647_15_gram888_checked box36647_15_gram889_checked

def box36647_15_gram871 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram872 box36647_15_gram887
theorem box36647_15_gram871_checked : box36647_15_gram871.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram849_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram871_run box36647_15_gram871_left_eq box36647_15_gram871_right_eq box36647_15_gram872_checked box36647_15_gram887_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
