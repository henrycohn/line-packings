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
private def box36647_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram28_right.bind (run row36647Orientation.signs 3 0x42a621a66194))).map Grid.toRows)
private def box36647_14_gram50_run0 : Option (Grid 11) := box36647_14_gram50_run0Rows.map Grid.ofRows
private theorem box36647_14_gram50_run0_eq : (box36647_14_gram28_right.bind (run row36647Orientation.signs 3 0x42a621a66194)) = box36647_14_gram50_run0 := by decide +kernel

private theorem box36647_14_gram50_run : box36647_14_gram28_right.bind (run row36647Orientation.signs 3 0x42a621a66194) = box36647_14_gram50_run0 :=
  box36647_14_gram50_run0_eq

private def box36647_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram50_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram50_left : Option (Grid 11) := box36647_14_gram50_leftRows.map Grid.ofRows
private theorem box36647_14_gram50_left_eq : splitChild? row36647Orientation.signs box36647_14_gram50_run0 0 0 5 6 (77382656350752) false = box36647_14_gram50_left := by decide +kernel

private def box36647_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram50_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram50_right : Option (Grid 11) := box36647_14_gram50_rightRows.map Grid.ofRows
private theorem box36647_14_gram50_right_eq : splitChild? row36647Orientation.signs box36647_14_gram50_run0 0 0 5 6 (77382656350752) true = box36647_14_gram50_right := by decide +kernel

private def box36647_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram50_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram51_run0 : Option (Grid 11) := box36647_14_gram51_run0Rows.map Grid.ofRows
private theorem box36647_14_gram51_run0_eq : (box36647_14_gram50_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram51_run0 := by decide +kernel

private theorem box36647_14_gram51_run : box36647_14_gram50_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram51_run0 :=
  box36647_14_gram51_run0_eq

private def box36647_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram51_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram51_left : Option (Grid 11) := box36647_14_gram51_leftRows.map Grid.ofRows
private theorem box36647_14_gram51_left_eq : splitChild? row36647Orientation.signs box36647_14_gram51_run0 0 0 4 5 (15741129565987) false = box36647_14_gram51_left := by decide +kernel

private def box36647_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram51_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram51_right : Option (Grid 11) := box36647_14_gram51_rightRows.map Grid.ofRows
private theorem box36647_14_gram51_right_eq : splitChild? row36647Orientation.signs box36647_14_gram51_run0 0 0 4 5 (15741129565987) true = box36647_14_gram51_right := by decide +kernel

private def box36647_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram51_left.bind (run row36647Orientation.signs 8 0x725432707495954191547054a465426595645041))).map Grid.toRows)
private def box36647_14_gram52_run0 : Option (Grid 11) := box36647_14_gram52_run0Rows.map Grid.ofRows
private theorem box36647_14_gram52_run0_eq : (box36647_14_gram51_left.bind (run row36647Orientation.signs 8 0x725432707495954191547054a465426595645041)) = box36647_14_gram52_run0 := by decide +kernel

private def box36647_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram52_run0.bind (run row36647Orientation.signs 2 0x72543270))).map Grid.toRows)
private def box36647_14_gram52_run8 : Option (Grid 11) := box36647_14_gram52_run8Rows.map Grid.ofRows
private theorem box36647_14_gram52_run8_eq : (box36647_14_gram52_run0.bind (run row36647Orientation.signs 2 0x72543270)) = box36647_14_gram52_run8 := by decide +kernel

private theorem box36647_14_gram52_run : box36647_14_gram51_left.bind (run row36647Orientation.signs 10 0x725432707495954191547054a465426595645041) = box36647_14_gram52_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x725432707495954191547054a465426595645041 box36647_14_gram52_run0_eq (box36647_14_gram52_run8_eq)

private def box36647_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram52_run8 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram52_left : Option (Grid 11) := box36647_14_gram52_leftRows.map Grid.ofRows
private theorem box36647_14_gram52_left_eq : splitChild? row36647Orientation.signs box36647_14_gram52_run8 0 0 4 6 (-163680793849423) false = box36647_14_gram52_left := by decide +kernel

private def box36647_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram52_run8 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram52_right : Option (Grid 11) := box36647_14_gram52_rightRows.map Grid.ofRows
private theorem box36647_14_gram52_right_eq : splitChild? row36647Orientation.signs box36647_14_gram52_run8 0 0 4 6 (-163680793849423) true = box36647_14_gram52_right := by decide +kernel

private def box36647_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram52_left.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265216586a4869461949564856491646154))).map Grid.toRows)
private def box36647_14_gram53_run0 : Option (Grid 11) := box36647_14_gram53_run0Rows.map Grid.ofRows
private theorem box36647_14_gram53_run0_eq : (box36647_14_gram52_left.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265216586a4869461949564856491646154)) = box36647_14_gram53_run0 := by decide +kernel

private def box36647_14_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run0.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265))).map Grid.toRows)
private def box36647_14_gram53_run8 : Option (Grid 11) := box36647_14_gram53_run8Rows.map Grid.ofRows
private theorem box36647_14_gram53_run8_eq : (box36647_14_gram53_run0.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265)) = box36647_14_gram53_run8 := by decide +kernel

private def box36647_14_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run8.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a964986492547254915482738742))).map Grid.toRows)
private def box36647_14_gram53_run16 : Option (Grid 11) := box36647_14_gram53_run16Rows.map Grid.ofRows
private theorem box36647_14_gram53_run16_eq : (box36647_14_gram53_run8.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a964986492547254915482738742)) = box36647_14_gram53_run16 := by decide +kernel

private def box36647_14_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run16.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4))).map Grid.toRows)
private def box36647_14_gram53_run24 : Option (Grid 11) := box36647_14_gram53_run24Rows.map Grid.ofRows
private theorem box36647_14_gram53_run24_eq : (box36647_14_gram53_run16.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4)) = box36647_14_gram53_run24 := by decide +kernel

private def box36647_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run24.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a95097749598647254708382738073))).map Grid.toRows)
private def box36647_14_gram53_run32 : Option (Grid 11) := box36647_14_gram53_run32Rows.map Grid.ofRows
private theorem box36647_14_gram53_run32_eq : (box36647_14_gram53_run24.bind (run row36647Orientation.signs 8 0x2051215050977083807380929072506287429051605182a95097749598647254708382738073)) = box36647_14_gram53_run32 := by decide +kernel

private def box36647_14_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run32.bind (run row36647Orientation.signs 8 0x20512150509770838073809290725062874290516051))).map Grid.toRows)
private def box36647_14_gram53_run40 : Option (Grid 11) := box36647_14_gram53_run40Rows.map Grid.ofRows
private theorem box36647_14_gram53_run40_eq : (box36647_14_gram53_run32.bind (run row36647Orientation.signs 8 0x20512150509770838073809290725062874290516051)) = box36647_14_gram53_run40 := by decide +kernel

private def box36647_14_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram53_run40.bind (run row36647Orientation.signs 3 0x205121505097))).map Grid.toRows)
private def box36647_14_gram53_run48 : Option (Grid 11) := box36647_14_gram53_run48Rows.map Grid.ofRows
private theorem box36647_14_gram53_run48_eq : (box36647_14_gram53_run40.bind (run row36647Orientation.signs 3 0x205121505097)) = box36647_14_gram53_run48 := by decide +kernel

private theorem box36647_14_gram53_run : box36647_14_gram52_left.bind (run row36647Orientation.signs 51 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265216586a4869461949564856491646154) = box36647_14_gram53_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265216586a4869461949564856491646154 box36647_14_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265 box36647_14_gram53_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a964986492547254915482738742 box36647_14_gram53_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4 box36647_14_gram53_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x2051215050977083807380929072506287429051605182a95097749598647254708382738073 box36647_14_gram53_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x20512150509770838073809290725062874290516051 box36647_14_gram53_run40_eq (box36647_14_gram53_run48_eq))))))

def box36647_14_gram53 : Tree 11 := .close 51 0x2051215050977083807380929072506287429051605182a950977495986472547083827380737492809287429541904182a9749586a4a984a96498649254725491548273874240519541502182a682a57495a4654265216586a4869461949564856491646154
private theorem box36647_14_gram53_checked : box36647_14_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram53_run (by decide +kernel)

private def box36647_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram52_right.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a57495a4654265216586a4619495648564))).map Grid.toRows)
private def box36647_14_gram54_run0 : Option (Grid 11) := box36647_14_gram54_run0Rows.map Grid.ofRows
private theorem box36647_14_gram54_run0_eq : (box36647_14_gram52_right.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a57495a4654265216586a4619495648564)) = box36647_14_gram54_run0 := by decide +kernel

private def box36647_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram54_run0.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a5))).map Grid.toRows)
private def box36647_14_gram54_run8 : Option (Grid 11) := box36647_14_gram54_run8Rows.map Grid.ofRows
private theorem box36647_14_gram54_run8_eq : (box36647_14_gram54_run0.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a5)) = box36647_14_gram54_run8 := by decide +kernel

private def box36647_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram54_run8.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964))).map Grid.toRows)
private def box36647_14_gram54_run16 : Option (Grid 11) := box36647_14_gram54_run16Rows.map Grid.ofRows
private theorem box36647_14_gram54_run16_eq : (box36647_14_gram54_run8.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964)) = box36647_14_gram54_run16 := by decide +kernel

private def box36647_14_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram54_run16.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a0528742509774967083))).map Grid.toRows)
private def box36647_14_gram54_run24 : Option (Grid 11) := box36647_14_gram54_run24Rows.map Grid.ofRows
private theorem box36647_14_gram54_run24_eq : (box36647_14_gram54_run16.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097708380929072a0528742509774967083)) = box36647_14_gram54_run24 := by decide +kernel

private def box36647_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram54_run24.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097))).map Grid.toRows)
private def box36647_14_gram54_run32 : Option (Grid 11) := box36647_14_gram54_run32Rows.map Grid.ofRows
private theorem box36647_14_gram54_run32_eq : (box36647_14_gram54_run24.bind (run row36647Orientation.signs 8 0x90757083807350629051605180a9a0985097)) = box36647_14_gram54_run32 := by decide +kernel

private def box36647_14_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram54_run32.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_14_gram54_run40 : Option (Grid 11) := box36647_14_gram54_run40Rows.map Grid.ofRows
private theorem box36647_14_gram54_run40_eq : (box36647_14_gram54_run32.bind (run row36647Orientation.signs 1 0x9075)) = box36647_14_gram54_run40 := by decide +kernel

private theorem box36647_14_gram54_run : box36647_14_gram52_right.bind (run row36647Orientation.signs 41 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a57495a4654265216586a4619495648564) = box36647_14_gram54_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a57495a4654265216586a4619495648564 box36647_14_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a5 box36647_14_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964 box36647_14_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x90757083807350629051605180a9a0985097708380929072a0528742509774967083 box36647_14_gram54_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x90757083807350629051605180a9a0985097 box36647_14_gram54_run32_eq (box36647_14_gram54_run40_eq)))))

def box36647_14_gram54 : Tree 11 := .close 41 0x90757083807350629051605180a9a0985097708380929072a052874250977496708382738073769280928742904182a9a964986476549254725491544051502182a57495a4654265216586a4619495648564
private theorem box36647_14_gram54_checked : box36647_14_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram54_run (by decide +kernel)

def box36647_14_gram52 : Tree 11 := .split 10 0x725432707495954191547054a465426595645041 4 6 (-163680793849423) box36647_14_gram53 box36647_14_gram54
private theorem box36647_14_gram52_checked : box36647_14_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram52_run box36647_14_gram52_left_eq box36647_14_gram52_right_eq box36647_14_gram53_checked box36647_14_gram54_checked

private def box36647_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram51_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_14_gram55_run0 : Option (Grid 11) := box36647_14_gram55_run0Rows.map Grid.ofRows
private theorem box36647_14_gram55_run0_eq : (box36647_14_gram51_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_14_gram55_run0 := by decide +kernel

private theorem box36647_14_gram55_run : box36647_14_gram51_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_14_gram55_run0 :=
  box36647_14_gram55_run0_eq

private def box36647_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram55_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram55_left : Option (Grid 11) := box36647_14_gram55_leftRows.map Grid.ofRows
private theorem box36647_14_gram55_left_eq : splitChild? row36647Orientation.signs box36647_14_gram55_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram55_left := by decide +kernel

private def box36647_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram55_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram55_right : Option (Grid 11) := box36647_14_gram55_rightRows.map Grid.ofRows
private theorem box36647_14_gram55_right_eq : splitChild? row36647Orientation.signs box36647_14_gram55_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram55_right := by decide +kernel

private def box36647_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram55_left.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a5986472547492904186a4a96485649254915440515021a46542652165869461949564))).map Grid.toRows)
private def box36647_14_gram56_run0 : Option (Grid 11) := box36647_14_gram56_run0Rows.map Grid.ofRows
private theorem box36647_14_gram56_run0_eq : (box36647_14_gram55_left.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a5986472547492904186a4a96485649254915440515021a46542652165869461949564)) = box36647_14_gram56_run0 := by decide +kernel

private def box36647_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram56_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a5986472547492904186a4a964856492549154))).map Grid.toRows)
private def box36647_14_gram56_run8 : Option (Grid 11) := box36647_14_gram56_run8Rows.map Grid.ofRows
private theorem box36647_14_gram56_run8_eq : (box36647_14_gram56_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a5986472547492904186a4a964856492549154)) = box36647_14_gram56_run8 := by decide +kernel

private def box36647_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram56_run8.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a59864))).map Grid.toRows)
private def box36647_14_gram56_run16 : Option (Grid 11) := box36647_14_gram56_run16Rows.map Grid.ofRows
private theorem box36647_14_gram56_run16_eq : (box36647_14_gram56_run8.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a982a59864)) = box36647_14_gram56_run16 := by decide +kernel

private def box36647_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram56_run16.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_14_gram56_run24 : Option (Grid 11) := box36647_14_gram56_run24Rows.map Grid.ofRows
private theorem box36647_14_gram56_run24_eq : (box36647_14_gram56_run16.bind (run row36647Orientation.signs 1 0x7254)) = box36647_14_gram56_run24 := by decide +kernel

private theorem box36647_14_gram56_run : box36647_14_gram55_left.bind (run row36647Orientation.signs 25 0x72548273749287427254749282a982a5986472547492904186a4a96485649254915440515021a46542652165869461949564) = box36647_14_gram56_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x72548273749287427254749282a982a5986472547492904186a4a96485649254915440515021a46542652165869461949564 box36647_14_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x72548273749287427254749282a982a5986472547492904186a4a964856492549154 box36647_14_gram56_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x72548273749287427254749282a982a59864 box36647_14_gram56_run16_eq (box36647_14_gram56_run24_eq)))

private def box36647_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram56_run24 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram56_left : Option (Grid 11) := box36647_14_gram56_leftRows.map Grid.ofRows
private theorem box36647_14_gram56_left_eq : splitChild? row36647Orientation.signs box36647_14_gram56_run24 0 0 5 6 (65054350993799) false = box36647_14_gram56_left := by decide +kernel

private def box36647_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram56_run24 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram56_right : Option (Grid 11) := box36647_14_gram56_rightRows.map Grid.ofRows
private theorem box36647_14_gram56_right_eq : splitChild? row36647Orientation.signs box36647_14_gram56_run24 0 0 5 6 (65054350993799) true = box36647_14_gram56_right := by decide +kernel

private def box36647_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram56_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a4654265216595648564765472548273769274928742))).map Grid.toRows)
private def box36647_14_gram57_run0 : Option (Grid 11) := box36647_14_gram57_run0Rows.map Grid.ofRows
private theorem box36647_14_gram57_run0_eq : (box36647_14_gram56_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a4654265216595648564765472548273769274928742)) = box36647_14_gram57_run0 := by decide +kernel

private def box36647_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram57_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a46542652165))).map Grid.toRows)
private def box36647_14_gram57_run8 : Option (Grid 11) := box36647_14_gram57_run8Rows.map Grid.ofRows
private theorem box36647_14_gram57_run8_eq : (box36647_14_gram57_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a46542652165)) = box36647_14_gram57_run8 := by decide +kernel

private def box36647_14_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram57_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092))).map Grid.toRows)
private def box36647_14_gram57_run16 : Option (Grid 11) := box36647_14_gram57_run16Rows.map Grid.ofRows
private theorem box36647_14_gram57_run16_eq : (box36647_14_gram57_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092)) = box36647_14_gram57_run16 := by decide +kernel

private def box36647_14_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram57_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a9649864))).map Grid.toRows)
private def box36647_14_gram57_run24 : Option (Grid 11) := box36647_14_gram57_run24Rows.map Grid.ofRows
private theorem box36647_14_gram57_run24_eq : (box36647_14_gram57_run16.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a97496a9849574a9649864)) = box36647_14_gram57_run24 := by decide +kernel

private def box36647_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram57_run24.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842))).map Grid.toRows)
private def box36647_14_gram57_run32 : Option (Grid 11) := box36647_14_gram57_run32Rows.map Grid.ofRows
private theorem box36647_14_gram57_run32_eq : (box36647_14_gram57_run24.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842)) = box36647_14_gram57_run32 := by decide +kernel

private theorem box36647_14_gram57_run : box36647_14_gram56_left.bind (run row36647Orientation.signs 39 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a4654265216595648564765472548273769274928742) = box36647_14_gram57_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a4654265216595648564765472548273769274928742 box36647_14_gram57_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a46542652165 box36647_14_gram57_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092 box36647_14_gram57_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x52105097708380738092907298428742904182a97496a9849574a9649864 box36647_14_gram57_run24_eq (box36647_14_gram57_run32_eq))))

def box36647_14_gram57 : Tree 11 := .close 39 0x52105097708380738092907298428742904182a97496a9849574a964986476549254725491547083827374928092874240515021749686a5a4654265216595648564765472548273769274928742
private theorem box36647_14_gram57_checked : box36647_14_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram57_run (by decide +kernel)

private def box36647_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram56_right.bind (run row36647Orientation.signs 8 0x72107154708380737492809290729842874282a9a984a964925472547083827374928092874282a9a465a2654265))).map Grid.toRows)
private def box36647_14_gram58_run0 : Option (Grid 11) := box36647_14_gram58_run0Rows.map Grid.ofRows
private theorem box36647_14_gram58_run0_eq : (box36647_14_gram56_right.bind (run row36647Orientation.signs 8 0x72107154708380737492809290729842874282a9a984a964925472547083827374928092874282a9a465a2654265)) = box36647_14_gram58_run0 := by decide +kernel

private def box36647_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram58_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809290729842874282a9a984a964925472547083))).map Grid.toRows)
private def box36647_14_gram58_run8 : Option (Grid 11) := box36647_14_gram58_run8Rows.map Grid.ofRows
private theorem box36647_14_gram58_run8_eq : (box36647_14_gram58_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809290729842874282a9a984a964925472547083)) = box36647_14_gram58_run8 := by decide +kernel

private def box36647_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram58_run8.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072))).map Grid.toRows)
private def box36647_14_gram58_run16 : Option (Grid 11) := box36647_14_gram58_run16Rows.map Grid.ofRows
private theorem box36647_14_gram58_run16_eq : (box36647_14_gram58_run8.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072)) = box36647_14_gram58_run16 := by decide +kernel

private theorem box36647_14_gram58_run : box36647_14_gram56_right.bind (run row36647Orientation.signs 23 0x72107154708380737492809290729842874282a9a984a964925472547083827374928092874282a9a465a2654265) = box36647_14_gram58_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72107154708380737492809290729842874282a9a984a964925472547083827374928092874282a9a465a2654265 box36647_14_gram58_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72107154708380737492809290729842874282a9a984a964925472547083 box36647_14_gram58_run8_eq (box36647_14_gram58_run16_eq))

def box36647_14_gram58 : Tree 11 := .close 23 0x72107154708380737492809290729842874282a9a984a964925472547083827374928092874282a9a465a2654265
private theorem box36647_14_gram58_checked : box36647_14_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram58_run (by decide +kernel)

def box36647_14_gram56 : Tree 11 := .split 25 0x72548273749287427254749282a982a5986472547492904186a4a96485649254915440515021a46542652165869461949564 5 6 (65054350993799) box36647_14_gram57 box36647_14_gram58
private theorem box36647_14_gram56_checked : box36647_14_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram56_run box36647_14_gram56_left_eq box36647_14_gram56_right_eq box36647_14_gram57_checked box36647_14_gram58_checked

private def box36647_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram55_right.bind (run row36647Orientation.signs 8 0x82a974969864765472547692749286a4a9649254725491544051502182a57495a46542652165619495648564))).map Grid.toRows)
private def box36647_14_gram59_run0 : Option (Grid 11) := box36647_14_gram59_run0Rows.map Grid.ofRows
private theorem box36647_14_gram59_run0_eq : (box36647_14_gram55_right.bind (run row36647Orientation.signs 8 0x82a974969864765472547692749286a4a9649254725491544051502182a57495a46542652165619495648564)) = box36647_14_gram59_run0 := by decide +kernel

private def box36647_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram59_run0.bind (run row36647Orientation.signs 8 0x82a974969864765472547692749286a4a96492547254915440515021))).map Grid.toRows)
private def box36647_14_gram59_run8 : Option (Grid 11) := box36647_14_gram59_run8Rows.map Grid.ofRows
private theorem box36647_14_gram59_run8_eq : (box36647_14_gram59_run0.bind (run row36647Orientation.signs 8 0x82a974969864765472547692749286a4a96492547254915440515021)) = box36647_14_gram59_run8 := by decide +kernel

private def box36647_14_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram59_run8.bind (run row36647Orientation.signs 6 0x82a974969864765472547692))).map Grid.toRows)
private def box36647_14_gram59_run16 : Option (Grid 11) := box36647_14_gram59_run16Rows.map Grid.ofRows
private theorem box36647_14_gram59_run16_eq : (box36647_14_gram59_run8.bind (run row36647Orientation.signs 6 0x82a974969864765472547692)) = box36647_14_gram59_run16 := by decide +kernel

private theorem box36647_14_gram59_run : box36647_14_gram55_right.bind (run row36647Orientation.signs 22 0x82a974969864765472547692749286a4a9649254725491544051502182a57495a46542652165619495648564) = box36647_14_gram59_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x82a974969864765472547692749286a4a9649254725491544051502182a57495a46542652165619495648564 box36647_14_gram59_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x82a974969864765472547692749286a4a96492547254915440515021 box36647_14_gram59_run8_eq (box36647_14_gram59_run16_eq))

private def box36647_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram59_run16 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram59_left : Option (Grid 11) := box36647_14_gram59_leftRows.map Grid.ofRows
private theorem box36647_14_gram59_left_eq : splitChild? row36647Orientation.signs box36647_14_gram59_run16 0 0 5 6 (65054350993799) false = box36647_14_gram59_left := by decide +kernel

private def box36647_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram59_run16 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram59_right : Option (Grid 11) := box36647_14_gram59_rightRows.map Grid.ofRows
private theorem box36647_14_gram59_right_eq : splitChild? row36647Orientation.signs box36647_14_gram59_run16 0 0 5 6 (65054350993799) true = box36647_14_gram59_right := by decide +kernel

private def box36647_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram59_left.bind (run row36647Orientation.signs 8 0x5210509770838073809298428742904182a97496a96476549254915482738742405150217496a4654265216595647654))).map Grid.toRows)
private def box36647_14_gram60_run0 : Option (Grid 11) := box36647_14_gram60_run0Rows.map Grid.ofRows
private theorem box36647_14_gram60_run0_eq : (box36647_14_gram59_left.bind (run row36647Orientation.signs 8 0x5210509770838073809298428742904182a97496a96476549254915482738742405150217496a4654265216595647654)) = box36647_14_gram60_run0 := by decide +kernel

private def box36647_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram60_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809298428742904182a97496a96476549254915482738742))).map Grid.toRows)
private def box36647_14_gram60_run8 : Option (Grid 11) := box36647_14_gram60_run8Rows.map Grid.ofRows
private theorem box36647_14_gram60_run8_eq : (box36647_14_gram60_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809298428742904182a97496a96476549254915482738742)) = box36647_14_gram60_run8 := by decide +kernel

private def box36647_14_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram60_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092984287429041))).map Grid.toRows)
private def box36647_14_gram60_run16 : Option (Grid 11) := box36647_14_gram60_run16Rows.map Grid.ofRows
private theorem box36647_14_gram60_run16_eq : (box36647_14_gram60_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092984287429041)) = box36647_14_gram60_run16 := by decide +kernel

private theorem box36647_14_gram60_run : box36647_14_gram59_left.bind (run row36647Orientation.signs 24 0x5210509770838073809298428742904182a97496a96476549254915482738742405150217496a4654265216595647654) = box36647_14_gram60_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x5210509770838073809298428742904182a97496a96476549254915482738742405150217496a4654265216595647654 box36647_14_gram60_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x5210509770838073809298428742904182a97496a96476549254915482738742 box36647_14_gram60_run8_eq (box36647_14_gram60_run16_eq))

def box36647_14_gram60 : Tree 11 := .close 24 0x5210509770838073809298428742904182a97496a96476549254915482738742405150217496a4654265216595647654
private theorem box36647_14_gram60_checked : box36647_14_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram60_run (by decide +kernel)

private def box36647_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram59_right.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a97496a465a26542652165765482738742))).map Grid.toRows)
private def box36647_14_gram61_run0 : Option (Grid 11) := box36647_14_gram61_run0Rows.map Grid.ofRows
private theorem box36647_14_gram61_run0_eq : (box36647_14_gram59_right.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a97496a465a26542652165765482738742)) = box36647_14_gram61_run0 := by decide +kernel

private def box36647_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram61_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a9))).map Grid.toRows)
private def box36647_14_gram61_run8 : Option (Grid 11) := box36647_14_gram61_run8Rows.map Grid.ofRows
private theorem box36647_14_gram61_run8_eq : (box36647_14_gram61_run0.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a9)) = box36647_14_gram61_run8 := by decide +kernel

private def box36647_14_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram61_run8.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254))).map Grid.toRows)
private def box36647_14_gram61_run16 : Option (Grid 11) := box36647_14_gram61_run16Rows.map Grid.ofRows
private theorem box36647_14_gram61_run16_eq : (box36647_14_gram61_run8.bind (run row36647Orientation.signs 8 0x5210509770838073809290728742904182a97496a964765492547254)) = box36647_14_gram61_run16 := by decide +kernel

private def box36647_14_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram61_run16.bind (run row36647Orientation.signs 6 0x521050977083807380929072))).map Grid.toRows)
private def box36647_14_gram61_run24 : Option (Grid 11) := box36647_14_gram61_run24Rows.map Grid.ofRows
private theorem box36647_14_gram61_run24_eq : (box36647_14_gram61_run16.bind (run row36647Orientation.signs 6 0x521050977083807380929072)) = box36647_14_gram61_run24 := by decide +kernel

private theorem box36647_14_gram61_run : box36647_14_gram59_right.bind (run row36647Orientation.signs 30 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a97496a465a26542652165765482738742) = box36647_14_gram61_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a97496a465a26542652165765482738742 box36647_14_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a9 box36647_14_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x5210509770838073809290728742904182a97496a964765492547254 box36647_14_gram61_run16_eq (box36647_14_gram61_run24_eq)))

def box36647_14_gram61 : Tree 11 := .close 30 0x5210509770838073809290728742904182a97496a964765492547254708382738092874240519041502182a97496a465a26542652165765482738742
private theorem box36647_14_gram61_checked : box36647_14_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram61_run (by decide +kernel)

def box36647_14_gram59 : Tree 11 := .split 22 0x82a974969864765472547692749286a4a9649254725491544051502182a57495a46542652165619495648564 5 6 (65054350993799) box36647_14_gram60 box36647_14_gram61
private theorem box36647_14_gram59_checked : box36647_14_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram59_run box36647_14_gram59_left_eq box36647_14_gram59_right_eq box36647_14_gram60_checked box36647_14_gram61_checked

def box36647_14_gram55 : Tree 11 := .split 2 0x91549564 4 6 (-163680793849423) box36647_14_gram56 box36647_14_gram59
private theorem box36647_14_gram55_checked : box36647_14_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram55_run box36647_14_gram55_left_eq box36647_14_gram55_right_eq box36647_14_gram56_checked box36647_14_gram59_checked

def box36647_14_gram51 : Tree 11 := .split 1 0xa265 4 5 (15741129565987) box36647_14_gram52 box36647_14_gram55
private theorem box36647_14_gram51_checked : box36647_14_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram51_run box36647_14_gram51_left_eq box36647_14_gram51_right_eq box36647_14_gram52_checked box36647_14_gram55_checked

private def box36647_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram50_right.bind (run row36647Orientation.signs 3 0x43a8a465a265))).map Grid.toRows)
private def box36647_14_gram62_run0 : Option (Grid 11) := box36647_14_gram62_run0Rows.map Grid.ofRows
private theorem box36647_14_gram62_run0_eq : (box36647_14_gram50_right.bind (run row36647Orientation.signs 3 0x43a8a465a265)) = box36647_14_gram62_run0 := by decide +kernel

private theorem box36647_14_gram62_run : box36647_14_gram50_right.bind (run row36647Orientation.signs 3 0x43a8a465a265) = box36647_14_gram62_run0 :=
  box36647_14_gram62_run0_eq

private def box36647_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram62_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram62_left : Option (Grid 11) := box36647_14_gram62_leftRows.map Grid.ofRows
private theorem box36647_14_gram62_left_eq : splitChild? row36647Orientation.signs box36647_14_gram62_run0 0 0 4 5 (15741129565987) false = box36647_14_gram62_left := by decide +kernel

private def box36647_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram62_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram62_right : Option (Grid 11) := box36647_14_gram62_rightRows.map Grid.ofRows
private theorem box36647_14_gram62_right_eq : splitChild? row36647Orientation.signs box36647_14_gram62_run0 0 0 4 5 (15741129565987) true = box36647_14_gram62_right := by decide +kernel

private def box36647_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram62_left.bind (run row36647Orientation.signs 2 0x91545041))).map Grid.toRows)
private def box36647_14_gram63_run0 : Option (Grid 11) := box36647_14_gram63_run0Rows.map Grid.ofRows
private theorem box36647_14_gram63_run0_eq : (box36647_14_gram62_left.bind (run row36647Orientation.signs 2 0x91545041)) = box36647_14_gram63_run0 := by decide +kernel

private theorem box36647_14_gram63_run : box36647_14_gram62_left.bind (run row36647Orientation.signs 2 0x91545041) = box36647_14_gram63_run0 :=
  box36647_14_gram63_run0_eq

private def box36647_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram63_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram63_left : Option (Grid 11) := box36647_14_gram63_leftRows.map Grid.ofRows
private theorem box36647_14_gram63_left_eq : splitChild? row36647Orientation.signs box36647_14_gram63_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram63_left := by decide +kernel

private def box36647_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram63_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram63_right : Option (Grid 11) := box36647_14_gram63_rightRows.map Grid.ofRows
private theorem box36647_14_gram63_right_eq : splitChild? row36647Orientation.signs box36647_14_gram63_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram63_right := by decide +kernel

private def box36647_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram63_left.bind (run row36647Orientation.signs 8 0x72547495954186a48564a4654265869461949564))).map Grid.toRows)
private def box36647_14_gram64_run0 : Option (Grid 11) := box36647_14_gram64_run0Rows.map Grid.ofRows
private theorem box36647_14_gram64_run0_eq : (box36647_14_gram63_left.bind (run row36647Orientation.signs 8 0x72547495954186a48564a4654265869461949564)) = box36647_14_gram64_run0 := by decide +kernel

private def box36647_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram64_run0.bind (run row36647Orientation.signs 2 0x72547495))).map Grid.toRows)
private def box36647_14_gram64_run8 : Option (Grid 11) := box36647_14_gram64_run8Rows.map Grid.ofRows
private theorem box36647_14_gram64_run8_eq : (box36647_14_gram64_run0.bind (run row36647Orientation.signs 2 0x72547495)) = box36647_14_gram64_run8 := by decide +kernel

private theorem box36647_14_gram64_run : box36647_14_gram63_left.bind (run row36647Orientation.signs 10 0x72547495954186a48564a4654265869461949564) = box36647_14_gram64_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x72547495954186a48564a4654265869461949564 box36647_14_gram64_run0_eq (box36647_14_gram64_run8_eq)

private def box36647_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram64_run8 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram64_left : Option (Grid 11) := box36647_14_gram64_leftRows.map Grid.ofRows
private theorem box36647_14_gram64_left_eq : splitChild? row36647Orientation.signs box36647_14_gram64_run8 0 0 5 6 (89710961707705) false = box36647_14_gram64_left := by decide +kernel

private def box36647_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram64_run8 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram64_right : Option (Grid 11) := box36647_14_gram64_rightRows.map Grid.ofRows
private theorem box36647_14_gram64_right_eq : splitChild? row36647Orientation.signs box36647_14_gram64_run8 0 0 5 6 (89710961707705) true = box36647_14_gram64_right := by decide +kernel

private def box36647_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram64_left.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984a964986472549154827387424051502182a57495a465a2654265216595648564))).map Grid.toRows)
private def box36647_14_gram65_run0 : Option (Grid 11) := box36647_14_gram65_run0Rows.map Grid.ofRows
private theorem box36647_14_gram65_run0_eq : (box36647_14_gram64_left.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984a964986472549154827387424051502182a57495a465a2654265216595648564)) = box36647_14_gram65_run0 := by decide +kernel

private def box36647_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram65_run0.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984a9649864725491548273874240515021))).map Grid.toRows)
private def box36647_14_gram65_run8 : Option (Grid 11) := box36647_14_gram65_run8Rows.map Grid.ofRows
private theorem box36647_14_gram65_run8_eq : (box36647_14_gram65_run0.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984a9649864725491548273874240515021)) = box36647_14_gram65_run8 := by decide +kernel

private def box36647_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram65_run8.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984))).map Grid.toRows)
private def box36647_14_gram65_run16 : Option (Grid 11) := box36647_14_gram65_run16Rows.map Grid.ofRows
private theorem box36647_14_gram65_run16_eq : (box36647_14_gram65_run8.bind (run row36647Orientation.signs 8 0x5210509770838073879280929842904182a992a6a984)) = box36647_14_gram65_run16 := by decide +kernel

private def box36647_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram65_run16.bind (run row36647Orientation.signs 3 0x521050977083))).map Grid.toRows)
private def box36647_14_gram65_run24 : Option (Grid 11) := box36647_14_gram65_run24Rows.map Grid.ofRows
private theorem box36647_14_gram65_run24_eq : (box36647_14_gram65_run16.bind (run row36647Orientation.signs 3 0x521050977083)) = box36647_14_gram65_run24 := by decide +kernel

private theorem box36647_14_gram65_run : box36647_14_gram64_left.bind (run row36647Orientation.signs 27 0x5210509770838073879280929842904182a992a6a984a964986472549154827387424051502182a57495a465a2654265216595648564) = box36647_14_gram65_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x5210509770838073879280929842904182a992a6a984a964986472549154827387424051502182a57495a465a2654265216595648564 box36647_14_gram65_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x5210509770838073879280929842904182a992a6a984a9649864725491548273874240515021 box36647_14_gram65_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x5210509770838073879280929842904182a992a6a984 box36647_14_gram65_run16_eq (box36647_14_gram65_run24_eq)))

def box36647_14_gram65 : Tree 11 := .close 27 0x5210509770838073879280929842904182a992a6a984a964986472549154827387424051502182a57495a465a2654265216595648564
private theorem box36647_14_gram65_checked : box36647_14_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram65_run (by decide +kernel)

private def box36647_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram64_right.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a964986472548273437287424051502182a682a57495a465a265426521659564))).map Grid.toRows)
private def box36647_14_gram66_run0 : Option (Grid 11) := box36647_14_gram66_run0Rows.map Grid.ofRows
private theorem box36647_14_gram66_run0_eq : (box36647_14_gram64_right.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a964986472548273437287424051502182a682a57495a465a265426521659564)) = box36647_14_gram66_run0 := by decide +kernel

private def box36647_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram66_run0.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a9649864725482734372874240515021))).map Grid.toRows)
private def box36647_14_gram66_run8 : Option (Grid 11) := box36647_14_gram66_run8Rows.map Grid.ofRows
private theorem box36647_14_gram66_run8_eq : (box36647_14_gram66_run0.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a9649864725482734372874240515021)) = box36647_14_gram66_run8 := by decide +kernel

private def box36647_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram66_run8.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384))).map Grid.toRows)
private def box36647_14_gram66_run16 : Option (Grid 11) := box36647_14_gram66_run16Rows.map Grid.ofRows
private theorem box36647_14_gram66_run16_eq : (box36647_14_gram66_run8.bind (run row36647Orientation.signs 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384)) = box36647_14_gram66_run16 := by decide +kernel

private def box36647_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram66_run16.bind (run row36647Orientation.signs 8 0x87428732327082303274725470837492))).map Grid.toRows)
private def box36647_14_gram66_run24 : Option (Grid 11) := box36647_14_gram66_run24Rows.map Grid.ofRows
private theorem box36647_14_gram66_run24_eq : (box36647_14_gram66_run16.bind (run row36647Orientation.signs 8 0x87428732327082303274725470837492)) = box36647_14_gram66_run24 := by decide +kernel

private theorem box36647_14_gram66_run : box36647_14_gram64_right.bind (run row36647Orientation.signs 32 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a964986472548273437287424051502182a682a57495a465a265426521659564) = box36647_14_gram66_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a964986472548273437287424051502182a682a57495a465a265426521659564 box36647_14_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a9649864725482734372874240515021 box36647_14_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x8742873232708230327472547083749280924382904182a943a892a6a984a384 box36647_14_gram66_run16_eq (box36647_14_gram66_run24_eq)))

def box36647_14_gram66 : Tree 11 := .close 32 0x8742873232708230327472547083749280924382904182a943a892a6a984a384a964986472548273437287424051502182a682a57495a465a265426521659564
private theorem box36647_14_gram66_checked : box36647_14_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram66_run (by decide +kernel)

def box36647_14_gram64 : Tree 11 := .split 10 0x72547495954186a48564a4654265869461949564 5 6 (89710961707705) box36647_14_gram65 box36647_14_gram66
private theorem box36647_14_gram64_checked : box36647_14_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram64_run box36647_14_gram64_left_eq box36647_14_gram64_right_eq box36647_14_gram65_checked box36647_14_gram66_checked

private def box36647_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram63_right.bind (run row36647Orientation.signs 8 0x98649041327086a48194a9649254725491547054405150217495a46542652165619498649564))).map Grid.toRows)
private def box36647_14_gram67_run0 : Option (Grid 11) := box36647_14_gram67_run0Rows.map Grid.ofRows
private theorem box36647_14_gram67_run0_eq : (box36647_14_gram63_right.bind (run row36647Orientation.signs 8 0x98649041327086a48194a9649254725491547054405150217495a46542652165619498649564)) = box36647_14_gram67_run0 := by decide +kernel

private def box36647_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram67_run0.bind (run row36647Orientation.signs 8 0x98649041327086a48194a96492547254915470544051))).map Grid.toRows)
private def box36647_14_gram67_run8 : Option (Grid 11) := box36647_14_gram67_run8Rows.map Grid.ofRows
private theorem box36647_14_gram67_run8_eq : (box36647_14_gram67_run0.bind (run row36647Orientation.signs 8 0x98649041327086a48194a96492547254915470544051)) = box36647_14_gram67_run8 := by decide +kernel

private def box36647_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram67_run8.bind (run row36647Orientation.signs 3 0x986490413270))).map Grid.toRows)
private def box36647_14_gram67_run16 : Option (Grid 11) := box36647_14_gram67_run16Rows.map Grid.ofRows
private theorem box36647_14_gram67_run16_eq : (box36647_14_gram67_run8.bind (run row36647Orientation.signs 3 0x986490413270)) = box36647_14_gram67_run16 := by decide +kernel

private theorem box36647_14_gram67_run : box36647_14_gram63_right.bind (run row36647Orientation.signs 19 0x98649041327086a48194a9649254725491547054405150217495a46542652165619498649564) = box36647_14_gram67_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x98649041327086a48194a9649254725491547054405150217495a46542652165619498649564 box36647_14_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x98649041327086a48194a96492547254915470544051 box36647_14_gram67_run8_eq (box36647_14_gram67_run16_eq))

private def box36647_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram67_run16 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram67_left : Option (Grid 11) := box36647_14_gram67_leftRows.map Grid.ofRows
private theorem box36647_14_gram67_left_eq : splitChild? row36647Orientation.signs box36647_14_gram67_run16 0 0 5 6 (89710961707705) false = box36647_14_gram67_left := by decide +kernel

private def box36647_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram67_run16 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram67_right : Option (Grid 11) := box36647_14_gram67_rightRows.map Grid.ofRows
private theorem box36647_14_gram67_right_eq : splitChild? row36647Orientation.signs box36647_14_gram67_run16 0 0 5 6 (89710961707705) true = box36647_14_gram67_right := by decide +kernel

private def box36647_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram67_left.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a982a57495a465a2654265216595648564))).map Grid.toRows)
private def box36647_14_gram68_run0 : Option (Grid 11) := box36647_14_gram68_run0Rows.map Grid.ofRows
private theorem box36647_14_gram68_run0_eq : (box36647_14_gram67_left.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a982a57495a465a2654265216595648564)) = box36647_14_gram68_run0 := by decide +kernel

private def box36647_14_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram68_run0.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a9))).map Grid.toRows)
private def box36647_14_gram68_run8 : Option (Grid 11) := box36647_14_gram68_run8Rows.map Grid.ofRows
private theorem box36647_14_gram68_run8_eq : (box36647_14_gram68_run0.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a9)) = box36647_14_gram68_run8 := by decide +kernel

private def box36647_14_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram68_run8.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6))).map Grid.toRows)
private def box36647_14_gram68_run16 : Option (Grid 11) := box36647_14_gram68_run16Rows.map Grid.ofRows
private theorem box36647_14_gram68_run16_eq : (box36647_14_gram68_run8.bind (run row36647Orientation.signs 8 0x50212150509770838073809287429041829082a992a6)) = box36647_14_gram68_run16 := by decide +kernel

private def box36647_14_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram68_run16.bind (run row36647Orientation.signs 3 0x502121505097))).map Grid.toRows)
private def box36647_14_gram68_run24 : Option (Grid 11) := box36647_14_gram68_run24Rows.map Grid.ofRows
private theorem box36647_14_gram68_run24_eq : (box36647_14_gram68_run16.bind (run row36647Orientation.signs 3 0x502121505097)) = box36647_14_gram68_run24 := by decide +kernel

private theorem box36647_14_gram68_run : box36647_14_gram67_left.bind (run row36647Orientation.signs 27 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a982a57495a465a2654265216595648564) = box36647_14_gram68_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a982a57495a465a2654265216595648564 box36647_14_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a9 box36647_14_gram68_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x50212150509770838073809287429041829082a992a6 box36647_14_gram68_run16_eq (box36647_14_gram68_run24_eq)))

def box36647_14_gram68 : Tree 11 := .close 27 0x50212150509770838073809287429041829082a992a6a98472549154827380928742502182a982a57495a465a2654265216595648564
private theorem box36647_14_gram68_checked : box36647_14_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram68_run (by decide +kernel)

private def box36647_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram67_right.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465a2654265a16521659564856461526052))).map Grid.toRows)
private def box36647_14_gram69_run0 : Option (Grid 11) := box36647_14_gram69_run0Rows.map Grid.ofRows
private theorem box36647_14_gram69_run0_eq : (box36647_14_gram67_right.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465a2654265a16521659564856461526052)) = box36647_14_gram69_run0 := by decide +kernel

private def box36647_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram69_run0.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465))).map Grid.toRows)
private def box36647_14_gram69_run8 : Option (Grid 11) := box36647_14_gram69_run8Rows.map Grid.ofRows
private theorem box36647_14_gram69_run8_eq : (box36647_14_gram69_run0.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465)) = box36647_14_gram69_run8 := by decide +kernel

private def box36647_14_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram69_run8.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273))).map Grid.toRows)
private def box36647_14_gram69_run16 : Option (Grid 11) := box36647_14_gram69_run16Rows.map Grid.ofRows
private theorem box36647_14_gram69_run16_eq : (box36647_14_gram69_run8.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273)) = box36647_14_gram69_run16 := by decide +kernel

private def box36647_14_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram69_run16.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742))).map Grid.toRows)
private def box36647_14_gram69_run24 : Option (Grid 11) := box36647_14_gram69_run24Rows.map Grid.ofRows
private theorem box36647_14_gram69_run24_eq : (box36647_14_gram69_run16.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742)) = box36647_14_gram69_run24 := by decide +kernel

private def box36647_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram69_run24.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a0529842))).map Grid.toRows)
private def box36647_14_gram69_run32 : Option (Grid 11) := box36647_14_gram69_run32Rows.map Grid.ofRows
private theorem box36647_14_gram69_run32_eq : (box36647_14_gram69_run24.bind (run row36647Orientation.signs 8 0x502121a02150a09850977083807380929072a0529842)) = box36647_14_gram69_run32 := by decide +kernel

private def box36647_14_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram69_run32.bind (run row36647Orientation.signs 3 0x502121a02150))).map Grid.toRows)
private def box36647_14_gram69_run40 : Option (Grid 11) := box36647_14_gram69_run40Rows.map Grid.ofRows
private theorem box36647_14_gram69_run40_eq : (box36647_14_gram69_run32.bind (run row36647Orientation.signs 3 0x502121a02150)) = box36647_14_gram69_run40 := by decide +kernel

private theorem box36647_14_gram69_run : box36647_14_gram67_right.bind (run row36647Orientation.signs 43 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465a2654265a16521659564856461526052) = box36647_14_gram69_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465a2654265a16521659564856461526052 box36647_14_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465 box36647_14_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273 box36647_14_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742 box36647_14_gram69_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x502121a02150a09850977083807380929072a0529842 box36647_14_gram69_run32_eq (box36647_14_gram69_run40_eq)))))

def box36647_14_gram69 : Tree 11 := .close 43 0x502121a02150a09850977083807380929072a052984287425097725470838273749280928742327082a992a6a984a964725470838273809287428061502182a982a57495a465a2654265a16521659564856461526052
private theorem box36647_14_gram69_checked : box36647_14_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram69_run (by decide +kernel)

def box36647_14_gram67 : Tree 11 := .split 19 0x98649041327086a48194a9649254725491547054405150217495a46542652165619498649564 5 6 (89710961707705) box36647_14_gram68 box36647_14_gram69
private theorem box36647_14_gram67_checked : box36647_14_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram67_run box36647_14_gram67_left_eq box36647_14_gram67_right_eq box36647_14_gram68_checked box36647_14_gram69_checked

def box36647_14_gram63 : Tree 11 := .split 2 0x91545041 4 6 (-163680793849423) box36647_14_gram64 box36647_14_gram67
private theorem box36647_14_gram63_checked : box36647_14_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram63_run box36647_14_gram63_left_eq box36647_14_gram63_right_eq box36647_14_gram64_checked box36647_14_gram67_checked

private def box36647_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram62_right.bind (run row36647Orientation.signs 6 0x502121544265216561544251))).map Grid.toRows)
private def box36647_14_gram70_run0 : Option (Grid 11) := box36647_14_gram70_run0Rows.map Grid.ofRows
private theorem box36647_14_gram70_run0_eq : (box36647_14_gram62_right.bind (run row36647Orientation.signs 6 0x502121544265216561544251)) = box36647_14_gram70_run0 := by decide +kernel

private theorem box36647_14_gram70_run : box36647_14_gram62_right.bind (run row36647Orientation.signs 6 0x502121544265216561544251) = box36647_14_gram70_run0 :=
  box36647_14_gram70_run0_eq

private def box36647_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram70_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram70_left : Option (Grid 11) := box36647_14_gram70_leftRows.map Grid.ofRows
private theorem box36647_14_gram70_left_eq : splitChild? row36647Orientation.signs box36647_14_gram70_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram70_left := by decide +kernel

private def box36647_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram70_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram70_right : Option (Grid 11) := box36647_14_gram70_rightRows.map Grid.ofRows
private theorem box36647_14_gram70_right_eq : splitChild? row36647Orientation.signs box36647_14_gram70_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram70_right := by decide +kernel

private def box36647_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram70_left.bind (run row36647Orientation.signs 7 0x986486a485649154a46586949564))).map Grid.toRows)
private def box36647_14_gram71_run0 : Option (Grid 11) := box36647_14_gram71_run0Rows.map Grid.ofRows
private theorem box36647_14_gram71_run0_eq : (box36647_14_gram70_left.bind (run row36647Orientation.signs 7 0x986486a485649154a46586949564)) = box36647_14_gram71_run0 := by decide +kernel

private theorem box36647_14_gram71_run : box36647_14_gram70_left.bind (run row36647Orientation.signs 7 0x986486a485649154a46586949564) = box36647_14_gram71_run0 :=
  box36647_14_gram71_run0_eq

private def box36647_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram71_run0 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram71_left : Option (Grid 11) := box36647_14_gram71_leftRows.map Grid.ofRows
private theorem box36647_14_gram71_left_eq : splitChild? row36647Orientation.signs box36647_14_gram71_run0 0 0 5 6 (89710961707705) false = box36647_14_gram71_left := by decide +kernel

private def box36647_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram71_run0 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram71_right : Option (Grid 11) := box36647_14_gram71_rightRows.map Grid.ofRows
private theorem box36647_14_gram71_right_eq : splitChild? row36647Orientation.signs box36647_14_gram71_run0 0 0 5 6 (89710961707705) true = box36647_14_gram71_right := by decide +kernel

private def box36647_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram71_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465a2654265216595648564615461526052))).map Grid.toRows)
private def box36647_14_gram72_run0 : Option (Grid 11) := box36647_14_gram72_run0Rows.map Grid.ofRows
private theorem box36647_14_gram72_run0_eq : (box36647_14_gram71_left.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465a2654265216595648564615461526052)) = box36647_14_gram72_run0 := by decide +kernel

private def box36647_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram72_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465))).map Grid.toRows)
private def box36647_14_gram72_run8 : Option (Grid 11) := box36647_14_gram72_run8Rows.map Grid.ofRows
private theorem box36647_14_gram72_run8_eq : (box36647_14_gram72_run0.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465)) = box36647_14_gram72_run8 := by decide +kernel

private def box36647_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram72_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a96492547254))).map Grid.toRows)
private def box36647_14_gram72_run16 : Option (Grid 11) := box36647_14_gram72_run16Rows.map Grid.ofRows
private theorem box36647_14_gram72_run16_eq : (box36647_14_gram72_run8.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a96492547254)) = box36647_14_gram72_run16 := by decide +kernel

private def box36647_14_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram72_run16.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742))).map Grid.toRows)
private def box36647_14_gram72_run24 : Option (Grid 11) := box36647_14_gram72_run24Rows.map Grid.ofRows
private theorem box36647_14_gram72_run24_eq : (box36647_14_gram72_run16.bind (run row36647Orientation.signs 8 0x217021505097715470838073749280929072874282a99864725470838273749280928742)) = box36647_14_gram72_run24 := by decide +kernel

private def box36647_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram72_run24.bind (run row36647Orientation.signs 8 0x2170215050977154708380737492809290728742))).map Grid.toRows)
private def box36647_14_gram72_run32 : Option (Grid 11) := box36647_14_gram72_run32Rows.map Grid.ofRows
private theorem box36647_14_gram72_run32_eq : (box36647_14_gram72_run24.bind (run row36647Orientation.signs 8 0x2170215050977154708380737492809290728742)) = box36647_14_gram72_run32 := by decide +kernel

private def box36647_14_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram72_run32.bind (run row36647Orientation.signs 2 0x21702150))).map Grid.toRows)
private def box36647_14_gram72_run40 : Option (Grid 11) := box36647_14_gram72_run40Rows.map Grid.ofRows
private theorem box36647_14_gram72_run40_eq : (box36647_14_gram72_run32.bind (run row36647Orientation.signs 2 0x21702150)) = box36647_14_gram72_run40 := by decide +kernel

private theorem box36647_14_gram72_run : box36647_14_gram71_left.bind (run row36647Orientation.signs 42 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465a2654265216595648564615461526052) = box36647_14_gram72_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465a2654265216595648564615461526052 box36647_14_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465 box36647_14_gram72_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a96492547254 box36647_14_gram72_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x217021505097715470838073749280929072874282a99864725470838273749280928742 box36647_14_gram72_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x2170215050977154708380737492809290728742 box36647_14_gram72_run32_eq (box36647_14_gram72_run40_eq)))))

def box36647_14_gram72 : Tree 11 := .close 42 0x217021505097715470838073749280929072874282a99864725470838273749280928742904182a682a5806586a4a964925472549154605250614051502185a67495a465a2654265216595648564615461526052
private theorem box36647_14_gram72_checked : box36647_14_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram72_run (by decide +kernel)

private def box36647_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram71_right.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a57495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_14_gram73_run0 : Option (Grid 11) := box36647_14_gram73_run0Rows.map Grid.ofRows
private theorem box36647_14_gram73_run0_eq : (box36647_14_gram71_right.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a57495a465a26542652165956461546152)) = box36647_14_gram73_run0 := by decide +kernel

private def box36647_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run0.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a5))).map Grid.toRows)
private def box36647_14_gram73_run8 : Option (Grid 11) := box36647_14_gram73_run8Rows.map Grid.ofRows
private theorem box36647_14_gram73_run8_eq : (box36647_14_gram73_run0.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a5)) = box36647_14_gram73_run8 := by decide +kernel

private def box36647_14_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run8.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a964))).map Grid.toRows)
private def box36647_14_gram73_run16 : Option (Grid 11) := box36647_14_gram73_run16Rows.map Grid.ofRows
private theorem box36647_14_gram73_run16_eq : (box36647_14_gram73_run8.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a964)) = box36647_14_gram73_run16 := by decide +kernel

private def box36647_14_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run16.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a99864725470838273))).map Grid.toRows)
private def box36647_14_gram73_run24 : Option (Grid 11) := box36647_14_gram73_run24Rows.map Grid.ofRows
private theorem box36647_14_gram73_run24_eq : (box36647_14_gram73_run16.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a99864725470838273)) = box36647_14_gram73_run24 := by decide +kernel

private def box36647_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run24.bind (run row36647Orientation.signs 8 0x107661756075716576947654708380738072874274518230712050973284327471547083827343824372807287427254708382737492))).map Grid.toRows)
private def box36647_14_gram73_run32 : Option (Grid 11) := box36647_14_gram73_run32Rows.map Grid.ofRows
private theorem box36647_14_gram73_run32_eq : (box36647_14_gram73_run24.bind (run row36647Orientation.signs 8 0x107661756075716576947654708380738072874274518230712050973284327471547083827343824372807287427254708382737492)) = box36647_14_gram73_run32 := by decide +kernel

private def box36647_14_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run32.bind (run row36647Orientation.signs 8 0x1076617560757165769476547083807380728742745182307120509732843274715470838273))).map Grid.toRows)
private def box36647_14_gram73_run40 : Option (Grid 11) := box36647_14_gram73_run40Rows.map Grid.ofRows
private theorem box36647_14_gram73_run40_eq : (box36647_14_gram73_run32.bind (run row36647Orientation.signs 8 0x1076617560757165769476547083807380728742745182307120509732843274715470838273)) = box36647_14_gram73_run40 := by decide +kernel

private def box36647_14_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run40.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451))).map Grid.toRows)
private def box36647_14_gram73_run48 : Option (Grid 11) := box36647_14_gram73_run48Rows.map Grid.ofRows
private theorem box36647_14_gram73_run48_eq : (box36647_14_gram73_run40.bind (run row36647Orientation.signs 8 0x10766175607571657694765470838073807287427451)) = box36647_14_gram73_run48 := by decide +kernel

private def box36647_14_gram73_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram73_run48.bind (run row36647Orientation.signs 3 0x107661756075))).map Grid.toRows)
private def box36647_14_gram73_run56 : Option (Grid 11) := box36647_14_gram73_run56Rows.map Grid.ofRows
private theorem box36647_14_gram73_run56_eq : (box36647_14_gram73_run48.bind (run row36647Orientation.signs 3 0x107661756075)) = box36647_14_gram73_run56 := by decide +kernel

private theorem box36647_14_gram73_run : box36647_14_gram71_right.bind (run row36647Orientation.signs 59 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a57495a465a26542652165956461546152) = box36647_14_gram73_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a57495a465a26542652165956461546152 box36647_14_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a5 box36647_14_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a964 box36647_14_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a99864725470838273 box36647_14_gram73_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x107661756075716576947654708380738072874274518230712050973284327471547083827343824372807287427254708382737492 box36647_14_gram73_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x1076617560757165769476547083807380728742745182307120509732843274715470838273 box36647_14_gram73_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x10766175607571657694765470838073807287427451 box36647_14_gram73_run48_eq (box36647_14_gram73_run56_eq)))))))

def box36647_14_gram73 : Tree 11 := .close 59 0x10766175607571657694765470838073807287427451823071205097328432747154708382734382437280728742725470838273749280928742327082a9986472547083827374928742904182a9806586a4a984a96492547254605250614051502185a682a57495a465a26542652165956461546152
private theorem box36647_14_gram73_checked : box36647_14_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram73_run (by decide +kernel)

def box36647_14_gram71 : Tree 11 := .split 7 0x986486a485649154a46586949564 5 6 (89710961707705) box36647_14_gram72 box36647_14_gram73
private theorem box36647_14_gram71_checked : box36647_14_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram71_run box36647_14_gram71_left_eq box36647_14_gram71_right_eq box36647_14_gram72_checked box36647_14_gram73_checked

private def box36647_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram70_right.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a964925472547154215482a57495a465426595648564))).map Grid.toRows)
private def box36647_14_gram74_run0 : Option (Grid 11) := box36647_14_gram74_run0Rows.map Grid.ofRows
private theorem box36647_14_gram74_run0_eq : (box36647_14_gram70_right.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a964925472547154215482a57495a465426595648564)) = box36647_14_gram74_run0 := by decide +kernel

private def box36647_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run0.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a96492547254))).map Grid.toRows)
private def box36647_14_gram74_run8 : Option (Grid 11) := box36647_14_gram74_run8Rows.map Grid.ofRows
private theorem box36647_14_gram74_run8_eq : (box36647_14_gram74_run0.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a96492547254)) = box36647_14_gram74_run8 := by decide +kernel

private def box36647_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run8.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254))).map Grid.toRows)
private def box36647_14_gram74_run16 : Option (Grid 11) := box36647_14_gram74_run16Rows.map Grid.ofRows
private theorem box36647_14_gram74_run16_eq : (box36647_14_gram74_run8.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254)) = box36647_14_gram74_run16 := by decide +kernel

private def box36647_14_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run16.bind (run row36647Orientation.signs 8 0x827387427254827374928742827387427254827374928742725482737492874232707254827374928742704132707254715482737492))).map Grid.toRows)
private def box36647_14_gram74_run24 : Option (Grid 11) := box36647_14_gram74_run24Rows.map Grid.ofRows
private theorem box36647_14_gram74_run24_eq : (box36647_14_gram74_run16.bind (run row36647Orientation.signs 8 0x827387427254827374928742827387427254827374928742725482737492874232707254827374928742704132707254715482737492)) = box36647_14_gram74_run24 := by decide +kernel

private def box36647_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run24.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273))).map Grid.toRows)
private def box36647_14_gram74_run32 : Option (Grid 11) := box36647_14_gram74_run32Rows.map Grid.ofRows
private theorem box36647_14_gram74_run32_eq : (box36647_14_gram74_run24.bind (run row36647Orientation.signs 8 0x8273874272548273749287428273874272548273749287427254827374928742327072548273)) = box36647_14_gram74_run32 := by decide +kernel

private def box36647_14_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run32.bind (run row36647Orientation.signs 8 0x82738742725482737492874282738742725482737492))).map Grid.toRows)
private def box36647_14_gram74_run40 : Option (Grid 11) := box36647_14_gram74_run40Rows.map Grid.ofRows
private theorem box36647_14_gram74_run40_eq : (box36647_14_gram74_run32.bind (run row36647Orientation.signs 8 0x82738742725482737492874282738742725482737492)) = box36647_14_gram74_run40 := by decide +kernel

private def box36647_14_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_run40.bind (run row36647Orientation.signs 3 0x827387427254))).map Grid.toRows)
private def box36647_14_gram74_run48 : Option (Grid 11) := box36647_14_gram74_run48Rows.map Grid.ofRows
private theorem box36647_14_gram74_run48_eq : (box36647_14_gram74_run40.bind (run row36647Orientation.signs 3 0x827387427254)) = box36647_14_gram74_run48 := by decide +kernel

private theorem box36647_14_gram74_run : box36647_14_gram70_right.bind (run row36647Orientation.signs 51 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a964925472547154215482a57495a465426595648564) = box36647_14_gram74_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a964925472547154215482a57495a465426595648564 box36647_14_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a96492547254 box36647_14_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254 box36647_14_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x827387427254827374928742827387427254827374928742725482737492874232707254827374928742704132707254715482737492 box36647_14_gram74_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x8273874272548273749287428273874272548273749287427254827374928742327072548273 box36647_14_gram74_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x82738742725482737492874282738742725482737492 box36647_14_gram74_run40_eq (box36647_14_gram74_run48_eq))))))

private def box36647_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram74_run48 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram74_left : Option (Grid 11) := box36647_14_gram74_leftRows.map Grid.ofRows
private theorem box36647_14_gram74_left_eq : splitChild? row36647Orientation.signs box36647_14_gram74_run48 0 0 5 6 (89710961707705) false = box36647_14_gram74_left := by decide +kernel

private def box36647_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram74_run48 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram74_right : Option (Grid 11) := box36647_14_gram74_rightRows.map Grid.ofRows
private theorem box36647_14_gram74_right_eq : splitChild? row36647Orientation.signs box36647_14_gram74_run48 0 0 5 6 (89710961707705) true = box36647_14_gram74_right := by decide +kernel

private def box36647_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a26542652165956491646154827361528742))).map Grid.toRows)
private def box36647_14_gram75_run0 : Option (Grid 11) := box36647_14_gram75_run0Rows.map Grid.ofRows
private theorem box36647_14_gram75_run0_eq : (box36647_14_gram74_left.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a26542652165956491646154827361528742)) = box36647_14_gram75_run0 := by decide +kernel

private def box36647_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram75_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a265))).map Grid.toRows)
private def box36647_14_gram75_run8 : Option (Grid 11) := box36647_14_gram75_run8Rows.map Grid.ofRows
private theorem box36647_14_gram75_run8_eq : (box36647_14_gram75_run0.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a265)) = box36647_14_gram75_run8 := by decide +kernel

private def box36647_14_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram75_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273))).map Grid.toRows)
private def box36647_14_gram75_run16 : Option (Grid 11) := box36647_14_gram75_run16Rows.map Grid.ofRows
private theorem box36647_14_gram75_run16_eq : (box36647_14_gram75_run8.bind (run row36647Orientation.signs 8 0x52105097708380738092907298428742904182a9a9649254725470838273)) = box36647_14_gram75_run16 := by decide +kernel

private def box36647_14_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram75_run16.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842))).map Grid.toRows)
private def box36647_14_gram75_run24 : Option (Grid 11) := box36647_14_gram75_run24Rows.map Grid.ofRows
private theorem box36647_14_gram75_run24_eq : (box36647_14_gram75_run16.bind (run row36647Orientation.signs 7 0x5210509770838073809290729842)) = box36647_14_gram75_run24 := by decide +kernel

private theorem box36647_14_gram75_run : box36647_14_gram74_left.bind (run row36647Orientation.signs 31 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a26542652165956491646154827361528742) = box36647_14_gram75_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a26542652165956491646154827361528742 box36647_14_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a265 box36647_14_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x52105097708380738092907298428742904182a9a9649254725470838273 box36647_14_gram75_run16_eq (box36647_14_gram75_run24_eq)))

def box36647_14_gram75 : Tree 11 := .close 31 0x52105097708380738092907298428742904182a9a9649254725470838273809287424051904150217495a465a26542652165956491646154827361528742
private theorem box36647_14_gram75_checked : box36647_14_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram75_run (by decide +kernel)

private def box36647_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram74_right.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a16521658194956491646154827361528742))).map Grid.toRows)
private def box36647_14_gram76_run0 : Option (Grid 11) := box36647_14_gram76_run0Rows.map Grid.ofRows
private theorem box36647_14_gram76_run0_eq : (box36647_14_gram74_right.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a16521658194956491646154827361528742)) = box36647_14_gram76_run0 := by decide +kernel

private def box36647_14_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram76_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a165))).map Grid.toRows)
private def box36647_14_gram76_run8 : Option (Grid 11) := box36647_14_gram76_run8Rows.map Grid.ofRows
private theorem box36647_14_gram76_run8_eq : (box36647_14_gram76_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a165)) = box36647_14_gram76_run8 := by decide +kernel

private def box36647_14_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram76_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a14051))).map Grid.toRows)
private def box36647_14_gram76_run16 : Option (Grid 11) := box36647_14_gram76_run16Rows.map Grid.ofRows
private theorem box36647_14_gram76_run16_eq : (box36647_14_gram76_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a14051)) = box36647_14_gram76_run16 := by decide +kernel

private def box36647_14_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram76_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a96498649254))).map Grid.toRows)
private def box36647_14_gram76_run24 : Option (Grid 11) := box36647_14_gram76_run24Rows.map Grid.ofRows
private theorem box36647_14_gram76_run24_eq : (box36647_14_gram76_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874274519041712082a9a96498649254)) = box36647_14_gram76_run24 := by decide +kernel

private def box36647_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram76_run24.bind (run row36647Orientation.signs 6 0x521050977083807380929072))).map Grid.toRows)
private def box36647_14_gram76_run32 : Option (Grid 11) := box36647_14_gram76_run32Rows.map Grid.ofRows
private theorem box36647_14_gram76_run32_eq : (box36647_14_gram76_run24.bind (run row36647Orientation.signs 6 0x521050977083807380929072)) = box36647_14_gram76_run32 := by decide +kernel

private theorem box36647_14_gram76_run : box36647_14_gram74_right.bind (run row36647Orientation.signs 38 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a16521658194956491646154827361528742) = box36647_14_gram76_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a16521658194956491646154827361528742 box36647_14_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a165 box36647_14_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a14051 box36647_14_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x521050977083807380929072874274519041712082a9a96498649254 box36647_14_gram76_run24_eq (box36647_14_gram76_run32_eq))))

def box36647_14_gram76 : Tree 11 := .close 38 0x521050977083807380929072874274519041712082a9a9649864925472547083827374928092874286a140519041502182a97495a465a2654265a16521658194956491646154827361528742
private theorem box36647_14_gram76_checked : box36647_14_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram76_run (by decide +kernel)

def box36647_14_gram74 : Tree 11 := .split 51 0x8273874272548273749287428273874272548273749287427254827374928742327072548273749287427041327072547154827374928742725474927254749282a998647254749240517041502186a4a964925472547154215482a57495a465426595648564 5 6 (89710961707705) box36647_14_gram75 box36647_14_gram76
private theorem box36647_14_gram74_checked : box36647_14_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram74_run box36647_14_gram74_left_eq box36647_14_gram74_right_eq box36647_14_gram75_checked box36647_14_gram76_checked

def box36647_14_gram70 : Tree 11 := .split 6 0x502121544265216561544251 4 6 (-163680793849423) box36647_14_gram71 box36647_14_gram74
private theorem box36647_14_gram70_checked : box36647_14_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram70_run box36647_14_gram70_left_eq box36647_14_gram70_right_eq box36647_14_gram71_checked box36647_14_gram74_checked

def box36647_14_gram62 : Tree 11 := .split 3 0x43a8a465a265 4 5 (15741129565987) box36647_14_gram63 box36647_14_gram70
private theorem box36647_14_gram62_checked : box36647_14_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram62_run box36647_14_gram62_left_eq box36647_14_gram62_right_eq box36647_14_gram63_checked box36647_14_gram70_checked

def box36647_14_gram50 : Tree 11 := .split 3 0x42a621a66194 5 6 (77382656350752) box36647_14_gram51 box36647_14_gram62
theorem box36647_14_gram50_checked : box36647_14_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram50_run box36647_14_gram50_left_eq box36647_14_gram50_right_eq box36647_14_gram51_checked box36647_14_gram62_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
