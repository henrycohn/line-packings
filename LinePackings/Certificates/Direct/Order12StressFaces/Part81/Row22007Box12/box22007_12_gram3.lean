module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.Bounds

/-! # Gram checks for row 22007 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
private def box22007_12_gram3_run0 : Option (Grid 12) := box22007_12_gram3_run0Rows.map Grid.ofRows
private theorem box22007_12_gram3_run0_eq : (box22007_12_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_12_gram3_run0 := by decide +kernel

private theorem box22007_12_gram3_run : box22007_12_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_12_gram3_run0 :=
  box22007_12_gram3_run0_eq

private def box22007_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram3_run0 0 0 1 2 (85844007696719) false).map Grid.toRows)
private def box22007_12_gram3_left : Option (Grid 12) := box22007_12_gram3_leftRows.map Grid.ofRows
private theorem box22007_12_gram3_left_eq : splitChild? row22007Orientation.signs box22007_12_gram3_run0 0 0 1 2 (85844007696719) false = box22007_12_gram3_left := by decide +kernel

private def box22007_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram3_run0 0 0 1 2 (85844007696719) true).map Grid.toRows)
private def box22007_12_gram3_right : Option (Grid 12) := box22007_12_gram3_rightRows.map Grid.ofRows
private theorem box22007_12_gram3_right_eq : splitChild? row22007Orientation.signs box22007_12_gram3_run0 0 0 1 2 (85844007696719) true = box22007_12_gram3_right := by decide +kernel

private def box22007_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram3_left.bind (run row22007Orientation.signs 26 0x21535432405132104276215354325431532143217460321042762153405154315321432150217460321021535432532143213210))).map Grid.toRows)
private def box22007_12_gram4_run0 : Option (Grid 12) := box22007_12_gram4_run0Rows.map Grid.ofRows
private theorem box22007_12_gram4_run0_eq : (box22007_12_gram3_left.bind (run row22007Orientation.signs 26 0x21535432405132104276215354325431532143217460321042762153405154315321432150217460321021535432532143213210)) = box22007_12_gram4_run0 := by decide +kernel

private theorem box22007_12_gram4_run : box22007_12_gram3_left.bind (run row22007Orientation.signs 26 0x21535432405132104276215354325431532143217460321042762153405154315321432150217460321021535432532143213210) = box22007_12_gram4_run0 :=
  box22007_12_gram4_run0_eq

private def box22007_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram4_run0 0 0 0 7 (148893427144586) false).map Grid.toRows)
private def box22007_12_gram4_left : Option (Grid 12) := box22007_12_gram4_leftRows.map Grid.ofRows
private theorem box22007_12_gram4_left_eq : splitChild? row22007Orientation.signs box22007_12_gram4_run0 0 0 0 7 (148893427144586) false = box22007_12_gram4_left := by decide +kernel

private def box22007_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram4_run0 0 0 0 7 (148893427144586) true).map Grid.toRows)
private def box22007_12_gram4_right : Option (Grid 12) := box22007_12_gram4_rightRows.map Grid.ofRows
private theorem box22007_12_gram4_right_eq : splitChild? row22007Orientation.signs box22007_12_gram4_run0 0 0 0 7 (148893427144586) true = box22007_12_gram4_right := by decide +kernel

private def box22007_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram4_left.bind (run row22007Orientation.signs 30 0x504154214260214054104276407621536072325140515041542153217460426021405410427670644051543154217460431042764076607240517460))).map Grid.toRows)
private def box22007_12_gram5_run0 : Option (Grid 12) := box22007_12_gram5_run0Rows.map Grid.ofRows
private theorem box22007_12_gram5_run0_eq : (box22007_12_gram4_left.bind (run row22007Orientation.signs 30 0x504154214260214054104276407621536072325140515041542153217460426021405410427670644051543154217460431042764076607240517460)) = box22007_12_gram5_run0 := by decide +kernel

private theorem box22007_12_gram5_run : box22007_12_gram4_left.bind (run row22007Orientation.signs 30 0x504154214260214054104276407621536072325140515041542153217460426021405410427670644051543154217460431042764076607240517460) = box22007_12_gram5_run0 :=
  box22007_12_gram5_run0_eq

def box22007_12_gram5 : Tree 12 := .close 30 0x504154214260214054104276407621536072325140515041542153217460426021405410427670644051543154217460431042764076607240517460
private theorem box22007_12_gram5_checked : box22007_12_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram5_run (by decide +kernel)

private def box22007_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram4_right.bind (run row22007Orientation.signs 4 0x8653632060726542))).map Grid.toRows)
private def box22007_12_gram6_run0 : Option (Grid 12) := box22007_12_gram6_run0Rows.map Grid.ofRows
private theorem box22007_12_gram6_run0_eq : (box22007_12_gram4_right.bind (run row22007Orientation.signs 4 0x8653632060726542)) = box22007_12_gram6_run0 := by decide +kernel

private theorem box22007_12_gram6_run : box22007_12_gram4_right.bind (run row22007Orientation.signs 4 0x8653632060726542) = box22007_12_gram6_run0 :=
  box22007_12_gram6_run0_eq

private def box22007_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram6_run0 0 0 1 2 (70784755453705) false).map Grid.toRows)
private def box22007_12_gram6_left : Option (Grid 12) := box22007_12_gram6_leftRows.map Grid.ofRows
private theorem box22007_12_gram6_left_eq : splitChild? row22007Orientation.signs box22007_12_gram6_run0 0 0 1 2 (70784755453705) false = box22007_12_gram6_left := by decide +kernel

private def box22007_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram6_run0 0 0 1 2 (70784755453705) true).map Grid.toRows)
private def box22007_12_gram6_right : Option (Grid 12) := box22007_12_gram6_rightRows.map Grid.ofRows
private theorem box22007_12_gram6_right_eq : splitChild? row22007Orientation.signs box22007_12_gram6_run0 0 0 1 2 (70784755453705) true = box22007_12_gram6_right := by decide +kernel

private def box22007_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram6_left.bind (run row22007Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box22007_12_gram7_run0 : Option (Grid 12) := box22007_12_gram7_run0Rows.map Grid.ofRows
private theorem box22007_12_gram7_run0_eq : (box22007_12_gram6_left.bind (run row22007Orientation.signs 2 0x10323251)) = box22007_12_gram7_run0 := by decide +kernel

private theorem box22007_12_gram7_run : box22007_12_gram6_left.bind (run row22007Orientation.signs 2 0x10323251) = box22007_12_gram7_run0 :=
  box22007_12_gram7_run0_eq

def box22007_12_gram7 : Tree 12 := .close 2 0x10323251
private theorem box22007_12_gram7_checked : box22007_12_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram7_run (by decide +kernel)

private def box22007_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram6_right.bind (run row22007Orientation.signs 12 0x42767460405154214276a674a76474604051542150213210))).map Grid.toRows)
private def box22007_12_gram8_run0 : Option (Grid 12) := box22007_12_gram8_run0Rows.map Grid.ofRows
private theorem box22007_12_gram8_run0_eq : (box22007_12_gram6_right.bind (run row22007Orientation.signs 12 0x42767460405154214276a674a76474604051542150213210)) = box22007_12_gram8_run0 := by decide +kernel

private theorem box22007_12_gram8_run : box22007_12_gram6_right.bind (run row22007Orientation.signs 12 0x42767460405154214276a674a76474604051542150213210) = box22007_12_gram8_run0 :=
  box22007_12_gram8_run0_eq

private def box22007_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram8_run0 0 0 0 7 (158842947608595) false).map Grid.toRows)
private def box22007_12_gram8_left : Option (Grid 12) := box22007_12_gram8_leftRows.map Grid.ofRows
private theorem box22007_12_gram8_left_eq : splitChild? row22007Orientation.signs box22007_12_gram8_run0 0 0 0 7 (158842947608595) false = box22007_12_gram8_left := by decide +kernel

private def box22007_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram8_run0 0 0 0 7 (158842947608595) true).map Grid.toRows)
private def box22007_12_gram8_right : Option (Grid 12) := box22007_12_gram8_rightRows.map Grid.ofRows
private theorem box22007_12_gram8_right_eq : splitChild? row22007Orientation.signs box22007_12_gram8_run0 0 0 0 7 (158842947608595) true = box22007_12_gram8_right := by decide +kernel

private def box22007_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram8_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a6404310a08642767164904340628032867182714051542143219460746065206120431042764076a674a7647164a064904361726072405154214321946074607120))).map Grid.toRows)
private def box22007_12_gram9_run0 : Option (Grid 12) := box22007_12_gram9_run0Rows.map Grid.ofRows
private theorem box22007_12_gram9_run0_eq : (box22007_12_gram8_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a6404310a08642767164904340628032867182714051542143219460746065206120431042764076a674a7647164a064904361726072405154214321946074607120)) = box22007_12_gram9_run0 := by decide +kernel

private def box22007_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram9_run0.bind (run row22007Orientation.signs 32 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a640))).map Grid.toRows)
private def box22007_12_gram9_run32 : Option (Grid 12) := box22007_12_gram9_run32Rows.map Grid.ofRows
private theorem box22007_12_gram9_run32_eq : (box22007_12_gram9_run0.bind (run row22007Orientation.signs 32 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a640)) = box22007_12_gram9_run32 := by decide +kernel

private def box22007_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram9_run32.bind (run row22007Orientation.signs 25 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9))).map Grid.toRows)
private def box22007_12_gram9_run64 : Option (Grid 12) := box22007_12_gram9_run64Rows.map Grid.ofRows
private theorem box22007_12_gram9_run64_eq : (box22007_12_gram9_run32.bind (run row22007Orientation.signs 25 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9)) = box22007_12_gram9_run64 := by decide +kernel

private theorem box22007_12_gram9_run : box22007_12_gram8_left.bind (run row22007Orientation.signs 89 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a6404310a08642767164904340628032867182714051542143219460746065206120431042764076a674a7647164a064904361726072405154214321946074607120) = box22007_12_gram9_run64 :=
  run_from_eq row22007Orientation.signs 32 57 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a6404310a08642767164904340628032867182714051542143219460746065206120431042764076a674a7647164a064904361726072405154214321946074607120 box22007_12_gram9_run0_eq (run_from_eq row22007Orientation.signs 32 25 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a640 box22007_12_gram9_run32_eq (box22007_12_gram9_run64_eq))

def box22007_12_gram9 : Tree 12 := .close 89 0xa0b9a086b065b690a940a6406540b065a0545410a5b9b096a586a086b695a0654051543154219560a940a64095104310a5b9a586a08642769143904386714051543154214321956094607460a940a64095104310a0864276914390436142853280328671827140515421432194607460a6404310a08642767164904340628032867182714051542143219460746065206120431042764076a674a7647164a064904361726072405154214321946074607120
private theorem box22007_12_gram9_checked : box22007_12_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram9_run (by decide +kernel)

private def box22007_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram8_right.bind (run row22007Orientation.signs 32 0xa0864276904394607460a640a08690434051542143219460a640a0864276904394607460a640a086a0428032867140515421a2874276a674a7647164746065206120617260728271405154217120))).map Grid.toRows)
private def box22007_12_gram10_run0 : Option (Grid 12) := box22007_12_gram10_run0Rows.map Grid.ofRows
private theorem box22007_12_gram10_run0_eq : (box22007_12_gram8_right.bind (run row22007Orientation.signs 32 0xa0864276904394607460a640a08690434051542143219460a640a0864276904394607460a640a086a0428032867140515421a2874276a674a7647164746065206120617260728271405154217120)) = box22007_12_gram10_run0 := by decide +kernel

private def box22007_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram10_run0.bind (run row22007Orientation.signs 7 0xa0864276904394607460a640a086))).map Grid.toRows)
private def box22007_12_gram10_run32 : Option (Grid 12) := box22007_12_gram10_run32Rows.map Grid.ofRows
private theorem box22007_12_gram10_run32_eq : (box22007_12_gram10_run0.bind (run row22007Orientation.signs 7 0xa0864276904394607460a640a086)) = box22007_12_gram10_run32 := by decide +kernel

private theorem box22007_12_gram10_run : box22007_12_gram8_right.bind (run row22007Orientation.signs 39 0xa0864276904394607460a640a08690434051542143219460a640a0864276904394607460a640a086a0428032867140515421a2874276a674a7647164746065206120617260728271405154217120) = box22007_12_gram10_run32 :=
  run_from_eq row22007Orientation.signs 32 7 0xa0864276904394607460a640a08690434051542143219460a640a0864276904394607460a640a086a0428032867140515421a2874276a674a7647164746065206120617260728271405154217120 box22007_12_gram10_run0_eq (box22007_12_gram10_run32_eq)

private def box22007_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram10_run32 0 0 1 2 (78314381575212) false).map Grid.toRows)
private def box22007_12_gram10_left : Option (Grid 12) := box22007_12_gram10_leftRows.map Grid.ofRows
private theorem box22007_12_gram10_left_eq : splitChild? row22007Orientation.signs box22007_12_gram10_run32 0 0 1 2 (78314381575212) false = box22007_12_gram10_left := by decide +kernel

private def box22007_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram10_run32 0 0 1 2 (78314381575212) true).map Grid.toRows)
private def box22007_12_gram10_right : Option (Grid 12) := box22007_12_gram10_rightRows.map Grid.ofRows
private theorem box22007_12_gram10_right_eq : splitChild? row22007Orientation.signs box22007_12_gram10_run32 0 0 1 2 (78314381575212) true = box22007_12_gram10_right := by decide +kernel

private def box22007_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram10_left.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b695867590438532813280328271405154219560946074604260a940a640752065209510a08686757164914390438532753281328032827140516541542173215321432150219460a640712061203210))).map Grid.toRows)
private def box22007_12_gram11_run0 : Option (Grid 12) := box22007_12_gram11_run0Rows.map Grid.ofRows
private theorem box22007_12_gram11_run0_eq : (box22007_12_gram10_left.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b695867590438532813280328271405154219560946074604260a940a640752065209510a08686757164914390438532753281328032827140516541542173215321432150219460a640712061203210)) = box22007_12_gram11_run0 := by decide +kernel

private def box22007_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram11_run0.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b6958675904385328132803282714051))).map Grid.toRows)
private def box22007_12_gram11_run32 : Option (Grid 12) := box22007_12_gram11_run32Rows.map Grid.ofRows
private theorem box22007_12_gram11_run32_eq : (box22007_12_gram11_run0.bind (run row22007Orientation.signs 32 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b6958675904385328132803282714051)) = box22007_12_gram11_run32 := by decide +kernel

private def box22007_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram11_run32.bind (run row22007Orientation.signs 8 0xb065b09490434321b4a0b690b4909460))).map Grid.toRows)
private def box22007_12_gram11_run64 : Option (Grid 12) := box22007_12_gram11_run64Rows.map Grid.ofRows
private theorem box22007_12_gram11_run64_eq : (box22007_12_gram11_run32.bind (run row22007Orientation.signs 8 0xb065b09490434321b4a0b690b4909460)) = box22007_12_gram11_run64 := by decide +kernel

private theorem box22007_12_gram11_run : box22007_12_gram10_left.bind (run row22007Orientation.signs 72 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b695867590438532813280328271405154219560946074604260a940a640752065209510a08686757164914390438532753281328032827140516541542173215321432150219460a640712061203210) = box22007_12_gram11_run64 :=
  run_from_eq row22007Orientation.signs 32 40 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b695867590438532813280328271405154219560946074604260a940a640752065209510a08686757164914390438532753281328032827140516541542173215321432150219460a640712061203210 box22007_12_gram11_run0_eq (run_from_eq row22007Orientation.signs 32 8 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b6958675904385328132803282714051 box22007_12_gram11_run32_eq (box22007_12_gram11_run64_eq))

def box22007_12_gram11 : Tree 12 := .close 72 0xb065b09490434321b4a0b690b4909460b0a9a0864276a9b58675b065a06595439043853280328271405154214321956094607460a940a640a5b9a586a0864276b695867590438532813280328271405154219560946074604260a940a640752065209510a08686757164914390438532753281328032827140516541542173215321432150219460a640712061203210
private theorem box22007_12_gram11_checked : box22007_12_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram11_run (by decide +kernel)

private def box22007_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram10_right.bind (run row22007Orientation.signs 32 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b265954385328132803286718271405154214321b6909560946074604260a940a6406520a086b065716490438132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_12_gram12_run0 : Option (Grid 12) := box22007_12_gram12_run0Rows.map Grid.ofRows
private theorem box22007_12_gram12_run0_eq : (box22007_12_gram10_right.bind (run row22007Orientation.signs 32 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b265954385328132803286718271405154214321b6909560946074604260a940a6406520a086b065716490438132803286718271405154215321432150219460712061203210)) = box22007_12_gram12_run0 := by decide +kernel

private def box22007_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram12_run0.bind (run row22007Orientation.signs 27 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b26595438532))).map Grid.toRows)
private def box22007_12_gram12_run32 : Option (Grid 12) := box22007_12_gram12_run32Rows.map Grid.ofRows
private theorem box22007_12_gram12_run32_eq : (box22007_12_gram12_run0.bind (run row22007Orientation.signs 27 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b26595438532)) = box22007_12_gram12_run32 := by decide +kernel

private theorem box22007_12_gram12_run : box22007_12_gram10_right.bind (run row22007Orientation.signs 59 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b265954385328132803286718271405154214321b6909560946074604260a940a6406520a086b065716490438132803286718271405154215321432150219460712061203210) = box22007_12_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 27 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b265954385328132803286718271405154214321b6909560946074604260a940a6406520a086b065716490438132803286718271405154215321432150219460712061203210 box22007_12_gram12_run0_eq (box22007_12_gram12_run32_eq)

def box22007_12_gram12 : Tree 12 := .close 59 0xa9b0a940a0b9a086b065b6909460a940a640a086b065a0549043b0528671405154214321a640a5b9a586a0864276b695b265954385328132803286718271405154214321b6909560946074604260a940a6406520a086b065716490438132803286718271405154215321432150219460712061203210
private theorem box22007_12_gram12_checked : box22007_12_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box22007_12_gram12_run (by decide +kernel)

def box22007_12_gram10 : Tree 12 := .split 39 0xa0864276904394607460a640a08690434051542143219460a640a0864276904394607460a640a086a0428032867140515421a2874276a674a7647164746065206120617260728271405154217120 1 2 (78314381575212) box22007_12_gram11 box22007_12_gram12
private theorem box22007_12_gram10_checked : box22007_12_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram10_run box22007_12_gram10_left_eq box22007_12_gram10_right_eq box22007_12_gram11_checked box22007_12_gram12_checked

def box22007_12_gram8 : Tree 12 := .split 12 0x42767460405154214276a674a76474604051542150213210 0 7 (158842947608595) box22007_12_gram9 box22007_12_gram10
private theorem box22007_12_gram8_checked : box22007_12_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram8_run box22007_12_gram8_left_eq box22007_12_gram8_right_eq box22007_12_gram9_checked box22007_12_gram10_checked

def box22007_12_gram6 : Tree 12 := .split 4 0x8653632060726542 1 2 (70784755453705) box22007_12_gram7 box22007_12_gram8
private theorem box22007_12_gram6_checked : box22007_12_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram6_run box22007_12_gram6_left_eq box22007_12_gram6_right_eq box22007_12_gram7_checked box22007_12_gram8_checked

def box22007_12_gram4 : Tree 12 := .split 26 0x21535432405132104276215354325431532143217460321042762153405154315321432150217460321021535432532143213210 0 7 (148893427144586) box22007_12_gram5 box22007_12_gram6
private theorem box22007_12_gram4_checked : box22007_12_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_12_gram4_run box22007_12_gram4_left_eq box22007_12_gram4_right_eq box22007_12_gram5_checked box22007_12_gram6_checked

private def box22007_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram3_right.bind (run row22007Orientation.signs 12 0x823150212130321042767460213032105432432121303210))).map Grid.toRows)
private def box22007_12_gram13_run0 : Option (Grid 12) := box22007_12_gram13_run0Rows.map Grid.ofRows
private theorem box22007_12_gram13_run0_eq : (box22007_12_gram3_right.bind (run row22007Orientation.signs 12 0x823150212130321042767460213032105432432121303210)) = box22007_12_gram13_run0 := by decide +kernel

private theorem box22007_12_gram13_run : box22007_12_gram3_right.bind (run row22007Orientation.signs 12 0x823150212130321042767460213032105432432121303210) = box22007_12_gram13_run0 :=
  box22007_12_gram13_run0_eq

private def box22007_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram13_run0 0 0 0 7 (148893427144586) false).map Grid.toRows)
private def box22007_12_gram13_left : Option (Grid 12) := box22007_12_gram13_leftRows.map Grid.ofRows
private theorem box22007_12_gram13_left_eq : splitChild? row22007Orientation.signs box22007_12_gram13_run0 0 0 0 7 (148893427144586) false = box22007_12_gram13_left := by decide +kernel

private def box22007_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram13_run0 0 0 0 7 (148893427144586) true).map Grid.toRows)
private def box22007_12_gram13_right : Option (Grid 12) := box22007_12_gram13_rightRows.map Grid.ofRows
private theorem box22007_12_gram13_right_eq : splitChild? row22007Orientation.signs box22007_12_gram13_run0 0 0 0 7 (148893427144586) true = box22007_12_gram13_right := by decide +kernel

private def box22007_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram13_left.bind (run row22007Orientation.signs 8 0x43212140431042104076607240515421))).map Grid.toRows)
private def box22007_12_gram14_run0 : Option (Grid 12) := box22007_12_gram14_run0Rows.map Grid.ofRows
private theorem box22007_12_gram14_run0_eq : (box22007_12_gram13_left.bind (run row22007Orientation.signs 8 0x43212140431042104076607240515421)) = box22007_12_gram14_run0 := by decide +kernel

private theorem box22007_12_gram14_run : box22007_12_gram13_left.bind (run row22007Orientation.signs 8 0x43212140431042104076607240515421) = box22007_12_gram14_run0 :=
  box22007_12_gram14_run0_eq

def box22007_12_gram14 : Tree 12 := .close 8 0x43212140431042104076607240515421
private theorem box22007_12_gram14_checked : box22007_12_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram14_run (by decide +kernel)

private def box22007_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram13_right.bind (run row22007Orientation.signs 17 0xa2874276a674a7648132946074608271405154214276746061726072405154217120))).map Grid.toRows)
private def box22007_12_gram15_run0 : Option (Grid 12) := box22007_12_gram15_run0Rows.map Grid.ofRows
private theorem box22007_12_gram15_run0_eq : (box22007_12_gram13_right.bind (run row22007Orientation.signs 17 0xa2874276a674a7648132946074608271405154214276746061726072405154217120)) = box22007_12_gram15_run0 := by decide +kernel

private theorem box22007_12_gram15_run : box22007_12_gram13_right.bind (run row22007Orientation.signs 17 0xa2874276a674a7648132946074608271405154214276746061726072405154217120) = box22007_12_gram15_run0 :=
  box22007_12_gram15_run0_eq

private def box22007_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram15_run0 0 0 1 2 (95883614731968) false).map Grid.toRows)
private def box22007_12_gram15_left : Option (Grid 12) := box22007_12_gram15_leftRows.map Grid.ofRows
private theorem box22007_12_gram15_left_eq : splitChild? row22007Orientation.signs box22007_12_gram15_run0 0 0 1 2 (95883614731968) false = box22007_12_gram15_left := by decide +kernel

private def box22007_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram15_run0 0 0 1 2 (95883614731968) true).map Grid.toRows)
private def box22007_12_gram15_right : Option (Grid 12) := box22007_12_gram15_rightRows.map Grid.ofRows
private theorem box22007_12_gram15_right_eq : splitChild? row22007Orientation.signs box22007_12_gram15_run0 0 0 1 2 (95883614731968) true = box22007_12_gram15_right := by decide +kernel

private def box22007_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram15_left.bind (run row22007Orientation.signs 32 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460a640a0864276867585326532813280328271405154214321746042606540652091736372a0427532813282714051853182315421732153215021712061203210))).map Grid.toRows)
private def box22007_12_gram16_run0 : Option (Grid 12) := box22007_12_gram16_run0Rows.map Grid.ofRows
private theorem box22007_12_gram16_run0_eq : (box22007_12_gram15_left.bind (run row22007Orientation.signs 32 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460a640a0864276867585326532813280328271405154214321746042606540652091736372a0427532813282714051853182315421732153215021712061203210)) = box22007_12_gram16_run0 := by decide +kernel

private def box22007_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram16_run0.bind (run row22007Orientation.signs 32 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460))).map Grid.toRows)
private def box22007_12_gram16_run32 : Option (Grid 12) := box22007_12_gram16_run32Rows.map Grid.ofRows
private theorem box22007_12_gram16_run32_eq : (box22007_12_gram16_run0.bind (run row22007Orientation.signs 32 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460)) = box22007_12_gram16_run32 := by decide +kernel

private def box22007_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram16_run32.bind (run row22007Orientation.signs 20 0xa086427690436142827140515421432194607460a640a08642768675853281328032827140515421))).map Grid.toRows)
private def box22007_12_gram16_run64 : Option (Grid 12) := box22007_12_gram16_run64Rows.map Grid.ofRows
private theorem box22007_12_gram16_run64_eq : (box22007_12_gram16_run32.bind (run row22007Orientation.signs 20 0xa086427690436142827140515421432194607460a640a08642768675853281328032827140515421)) = box22007_12_gram16_run64 := by decide +kernel

private theorem box22007_12_gram16_run : box22007_12_gram15_left.bind (run row22007Orientation.signs 84 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460a640a0864276867585326532813280328271405154214321746042606540652091736372a0427532813282714051853182315421732153215021712061203210) = box22007_12_gram16_run64 :=
  run_from_eq row22007Orientation.signs 32 52 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460a640a0864276867585326532813280328271405154214321746042606540652091736372a0427532813282714051853182315421732153215021712061203210 box22007_12_gram16_run0_eq (run_from_eq row22007Orientation.signs 32 20 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460 box22007_12_gram16_run32_eq (box22007_12_gram16_run64_eq))

private def box22007_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram16_run64 0 0 0 7 (158842947608595) false).map Grid.toRows)
private def box22007_12_gram16_left : Option (Grid 12) := box22007_12_gram16_leftRows.map Grid.ofRows
private theorem box22007_12_gram16_left_eq : splitChild? row22007Orientation.signs box22007_12_gram16_run64 0 0 0 7 (158842947608595) false = box22007_12_gram16_left := by decide +kernel

private def box22007_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram16_run64 0 0 0 7 (158842947608595) true).map Grid.toRows)
private def box22007_12_gram16_right : Option (Grid 12) := box22007_12_gram16_rightRows.map Grid.ofRows
private theorem box22007_12_gram16_right_eq : splitChild? row22007Orientation.signs box22007_12_gram16_run64 0 0 0 7 (158842947608595) true = box22007_12_gram16_right := by decide +kernel

private def box22007_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram16_left.bind (run row22007Orientation.signs 8 0x43212140431042104276407660727460))).map Grid.toRows)
private def box22007_12_gram17_run0 : Option (Grid 12) := box22007_12_gram17_run0Rows.map Grid.ofRows
private theorem box22007_12_gram17_run0_eq : (box22007_12_gram16_left.bind (run row22007Orientation.signs 8 0x43212140431042104276407660727460)) = box22007_12_gram17_run0 := by decide +kernel

private theorem box22007_12_gram17_run : box22007_12_gram16_left.bind (run row22007Orientation.signs 8 0x43212140431042104276407660727460) = box22007_12_gram17_run0 :=
  box22007_12_gram17_run0_eq

def box22007_12_gram17 : Tree 12 := .close 8 0x43212140431042104276407660727460
private theorem box22007_12_gram17_checked : box22007_12_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box22007_12_gram17_run (by decide +kernel)

private def box22007_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram16_right.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a6409540a5b9a08642769573904386714051542143219760946074604260a940a640652061209510a08690438072607286714051542143219460a6407120))).map Grid.toRows)
private def box22007_12_gram18_run0 : Option (Grid 12) := box22007_12_gram18_run0Rows.map Grid.ofRows
private theorem box22007_12_gram18_run0_eq : (box22007_12_gram16_right.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a6409540a5b9a08642769573904386714051542143219760946074604260a940a640652061209510a08690438072607286714051542143219460a6407120)) = box22007_12_gram18_run0 := by decide +kernel

private def box22007_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram18_run0.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460))).map Grid.toRows)
private def box22007_12_gram18_run32 : Option (Grid 12) := box22007_12_gram18_run32Rows.map Grid.ofRows
private theorem box22007_12_gram18_run32_eq : (box22007_12_gram18_run0.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460)) = box22007_12_gram18_run32 := by decide +kernel

private def box22007_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram18_run32.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460))).map Grid.toRows)
private def box22007_12_gram18_run64 : Option (Grid 12) := box22007_12_gram18_run64Rows.map Grid.ofRows
private theorem box22007_12_gram18_run64_eq : (box22007_12_gram18_run32.bind (run row22007Orientation.signs 32 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460)) = box22007_12_gram18_run64 := by decide +kernel

private def box22007_12_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram18_run64.bind (run row22007Orientation.signs 3 0xa6b5b6956593))).map Grid.toRows)
private def box22007_12_gram18_run96 : Option (Grid 12) := box22007_12_gram18_run96Rows.map Grid.ofRows
private theorem box22007_12_gram18_run96_eq : (box22007_12_gram18_run64.bind (run row22007Orientation.signs 3 0xa6b5b6956593)) = box22007_12_gram18_run96 := by decide +kernel

private theorem box22007_12_gram18_run : box22007_12_gram16_right.bind (run row22007Orientation.signs 99 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a6409540a5b9a08642769573904386714051542143219760946074604260a940a640652061209510a08690438072607286714051542143219460a6407120) = box22007_12_gram18_run96 :=
  run_from_eq row22007Orientation.signs 32 67 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a6409540a5b9a08642769573904386714051542143219760946074604260a940a640652061209510a08690438072607286714051542143219460a6407120 box22007_12_gram18_run0_eq (run_from_eq row22007Orientation.signs 32 35 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460 box22007_12_gram18_run32_eq (run_from_eq row22007Orientation.signs 32 3 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460 box22007_12_gram18_run64_eq (box22007_12_gram18_run96_eq)))

def box22007_12_gram18 : Tree 12 := .close 99 0xa6b5b6956593957397539760a560a64095baa5b9a086a9b5a0549573904343219760a560a940a64095baa5b9a0864276a9b5a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a64095baa5b9a0864276a054957390434051542143219760a56094607460a940a6409540a5b9a08642769573904386714051542143219760946074604260a940a640652061209510a08690438072607286714051542143219460a6407120
private theorem box22007_12_gram18_checked : box22007_12_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box22007_12_gram18_run (by decide +kernel)

def box22007_12_gram16 : Tree 12 := .split 84 0xa086427690436142827140515421432194607460a640a086427686758532813280328271405154217460a6406540a08642768675853281328271405154217460a6406540a0864276904381328271405154217460a640a08642768132827140515421a640a0867460a640a0864276867585326532813280328271405154214321746042606540652091736372a0427532813282714051853182315421732153215021712061203210 0 7 (158842947608595) box22007_12_gram17 box22007_12_gram18
private theorem box22007_12_gram16_checked : box22007_12_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box22007_12_gram16_run box22007_12_gram16_left_eq box22007_12_gram16_right_eq box22007_12_gram17_checked box22007_12_gram18_checked

private def box22007_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram15_right.bind (run row22007Orientation.signs 32 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b295738595738672637275326532813282714051853182315421732153215021976092604260a64065402130652071203210a08673858073904386726372a04275328132827140518531823154217321532143215021213071203210))).map Grid.toRows)
private def box22007_12_gram19_run0 : Option (Grid 12) := box22007_12_gram19_run0Rows.map Grid.ofRows
private theorem box22007_12_gram19_run0_eq : (box22007_12_gram15_right.bind (run row22007Orientation.signs 32 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b295738595738672637275326532813282714051853182315421732153215021976092604260a64065402130652071203210a08673858073904386726372a04275328132827140518531823154217321532143215021213071203210)) = box22007_12_gram19_run0 := by decide +kernel

private def box22007_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram19_run0.bind (run row22007Orientation.signs 32 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b2957385957386726372753265328132827140518531823154217321))).map Grid.toRows)
private def box22007_12_gram19_run32 : Option (Grid 12) := box22007_12_gram19_run32Rows.map Grid.ofRows
private theorem box22007_12_gram19_run32_eq : (box22007_12_gram19_run0.bind (run row22007Orientation.signs 32 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b2957385957386726372753265328132827140518531823154217321)) = box22007_12_gram19_run32 := by decide +kernel

private def box22007_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram19_run32.bind (run row22007Orientation.signs 16 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532))).map Grid.toRows)
private def box22007_12_gram19_run64 : Option (Grid 12) := box22007_12_gram19_run64Rows.map Grid.ofRows
private theorem box22007_12_gram19_run64_eq : (box22007_12_gram19_run32.bind (run row22007Orientation.signs 16 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532)) = box22007_12_gram19_run64 := by decide +kernel

private theorem box22007_12_gram19_run : box22007_12_gram15_right.bind (run row22007Orientation.signs 80 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b295738595738672637275326532813282714051853182315421732153215021976092604260a64065402130652071203210a08673858073904386726372a04275328132827140518531823154217321532143215021213071203210) = box22007_12_gram19_run64 :=
  run_from_eq row22007Orientation.signs 32 48 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b295738595738672637275326532813282714051853182315421732153215021976092604260a64065402130652071203210a08673858073904386726372a04275328132827140518531823154217321532143215021213071203210 box22007_12_gram19_run0_eq (run_from_eq row22007Orientation.signs 32 16 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b2957385957386726372753265328132827140518531823154217321 box22007_12_gram19_run32_eq (box22007_12_gram19_run64_eq))

def box22007_12_gram19 : Tree 12 := .close 80 0xb065b094904365324321b4a0b690b4909460a0864276b0659043867263726532b0328271405182318031542153214321502174604260a6402130652071203210a086b695b295738595738672637275326532813282714051853182315421732153215021976092604260a64065402130652071203210a08673858073904386726372a04275328132827140518531823154217321532143215021213071203210
private theorem box22007_12_gram19_checked : box22007_12_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box22007_12_gram19_run (by decide +kernel)

def box22007_12_gram15 : Tree 12 := .split 17 0xa2874276a674a7648132946074608271405154214276746061726072405154217120 1 2 (95883614731968) box22007_12_gram16 box22007_12_gram19
private theorem box22007_12_gram15_checked : box22007_12_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram15_run box22007_12_gram15_left_eq box22007_12_gram15_right_eq box22007_12_gram16_checked box22007_12_gram19_checked

def box22007_12_gram13 : Tree 12 := .split 12 0x823150212130321042767460213032105432432121303210 0 7 (148893427144586) box22007_12_gram14 box22007_12_gram15
private theorem box22007_12_gram13_checked : box22007_12_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram13_run box22007_12_gram13_left_eq box22007_12_gram13_right_eq box22007_12_gram14_checked box22007_12_gram15_checked

def box22007_12_gram3 : Tree 12 := .split 2 0x60727420 1 2 (85844007696719) box22007_12_gram4 box22007_12_gram13
theorem box22007_12_gram3_checked : box22007_12_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_12_gram3_run box22007_12_gram3_left_eq box22007_12_gram3_right_eq box22007_12_gram4_checked box22007_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
