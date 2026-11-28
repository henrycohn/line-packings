module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram176_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_11_gram177_run0 : Option (Grid 11) := box36647_11_gram177_run0Rows.map Grid.ofRows
private theorem box36647_11_gram177_run0_eq : (box36647_11_gram176_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_11_gram177_run0 := by decide +kernel

private theorem box36647_11_gram177_run : box36647_11_gram176_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_11_gram177_run0 :=
  box36647_11_gram177_run0_eq

private def box36647_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram177_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram177_left : Option (Grid 11) := box36647_11_gram177_leftRows.map Grid.ofRows
private theorem box36647_11_gram177_left_eq : splitChild? row36647Orientation.signs box36647_11_gram177_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram177_left := by decide +kernel

private def box36647_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram177_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram177_right : Option (Grid 11) := box36647_11_gram177_rightRows.map Grid.ofRows
private theorem box36647_11_gram177_right_eq : splitChild? row36647Orientation.signs box36647_11_gram177_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram177_right := by decide +kernel

private def box36647_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram177_left.bind (run row36647Orientation.signs 8 0x21a661546194915442a6a49686949564))).map Grid.toRows)
private def box36647_11_gram178_run0 : Option (Grid 11) := box36647_11_gram178_run0Rows.map Grid.ofRows
private theorem box36647_11_gram178_run0_eq : (box36647_11_gram177_left.bind (run row36647Orientation.signs 8 0x21a661546194915442a6a49686949564)) = box36647_11_gram178_run0 := by decide +kernel

private theorem box36647_11_gram178_run : box36647_11_gram177_left.bind (run row36647Orientation.signs 8 0x21a661546194915442a6a49686949564) = box36647_11_gram178_run0 :=
  box36647_11_gram178_run0_eq

private def box36647_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram178_run0 0 0 4 5 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram178_left : Option (Grid 11) := box36647_11_gram178_leftRows.map Grid.ofRows
private theorem box36647_11_gram178_left_eq : splitChild? row36647Orientation.signs box36647_11_gram178_run0 0 0 4 5 (87089276379343) false = box36647_11_gram178_left := by decide +kernel

private def box36647_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram178_run0 0 0 4 5 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram178_right : Option (Grid 11) := box36647_11_gram178_rightRows.map Grid.ofRows
private theorem box36647_11_gram178_right_eq : splitChild? row36647Orientation.signs box36647_11_gram178_run0 0 0 4 5 (87089276379343) true = box36647_11_gram178_right := by decide +kernel

private def box36647_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram178_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_11_gram179_run0 : Option (Grid 11) := box36647_11_gram179_run0Rows.map Grid.ofRows
private theorem box36647_11_gram179_run0_eq : (box36647_11_gram178_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_11_gram179_run0 := by decide +kernel

private theorem box36647_11_gram179_run : box36647_11_gram178_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_11_gram179_run0 :=
  box36647_11_gram179_run0_eq

private def box36647_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram179_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram179_left : Option (Grid 11) := box36647_11_gram179_leftRows.map Grid.ofRows
private theorem box36647_11_gram179_left_eq : splitChild? row36647Orientation.signs box36647_11_gram179_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram179_left := by decide +kernel

private def box36647_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram179_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram179_right : Option (Grid 11) := box36647_11_gram179_rightRows.map Grid.ofRows
private theorem box36647_11_gram179_right_eq : splitChild? row36647Orientation.signs box36647_11_gram179_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram179_right := by decide +kernel

private def box36647_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram179_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586949564))).map Grid.toRows)
private def box36647_11_gram180_run0 : Option (Grid 11) := box36647_11_gram180_run0Rows.map Grid.ofRows
private theorem box36647_11_gram180_run0_eq : (box36647_11_gram179_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586949564)) = box36647_11_gram180_run0 := by decide +kernel

private theorem box36647_11_gram180_run : box36647_11_gram179_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586949564) = box36647_11_gram180_run0 :=
  box36647_11_gram180_run0_eq

private def box36647_11_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram180_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram180_left : Option (Grid 11) := box36647_11_gram180_leftRows.map Grid.ofRows
private theorem box36647_11_gram180_left_eq : splitChild? row36647Orientation.signs box36647_11_gram180_run0 0 0 5 6 (62136645636465) false = box36647_11_gram180_left := by decide +kernel

private def box36647_11_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram180_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram180_right : Option (Grid 11) := box36647_11_gram180_rightRows.map Grid.ofRows
private theorem box36647_11_gram180_right_eq : splitChild? row36647Orientation.signs box36647_11_gram180_run0 0 0 5 6 (62136645636465) true = box36647_11_gram180_right := by decide +kernel

private def box36647_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram180_left.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_11_gram181_run0 : Option (Grid 11) := box36647_11_gram181_run0Rows.map Grid.ofRows
private theorem box36647_11_gram181_run0_eq : (box36647_11_gram180_left.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495a465a2654265a1652165956461546152)) = box36647_11_gram181_run0 := by decide +kernel

private def box36647_11_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run0.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495))).map Grid.toRows)
private def box36647_11_gram181_run8 : Option (Grid 11) := box36647_11_gram181_run8Rows.map Grid.ofRows
private theorem box36647_11_gram181_run8_eq : (box36647_11_gram181_run0.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495)) = box36647_11_gram181_run8 := by decide +kernel

private def box36647_11_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run8.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a964))).map Grid.toRows)
private def box36647_11_gram181_run16 : Option (Grid 11) := box36647_11_gram181_run16Rows.map Grid.ofRows
private theorem box36647_11_gram181_run16_eq : (box36647_11_gram181_run8.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a964)) = box36647_11_gram181_run16 := by decide +kernel

private def box36647_11_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run16.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9))).map Grid.toRows)
private def box36647_11_gram181_run24 : Option (Grid 11) := box36647_11_gram181_run24Rows.map Grid.ofRows
private theorem box36647_11_gram181_run24_eq : (box36647_11_gram181_run16.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9)) = box36647_11_gram181_run24 := by decide +kernel

private def box36647_11_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run24.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a098725470838073907287427451))).map Grid.toRows)
private def box36647_11_gram181_run32 : Option (Grid 11) := box36647_11_gram181_run32Rows.map Grid.ofRows
private theorem box36647_11_gram181_run32_eq : (box36647_11_gram181_run24.bind (run row36647Orientation.signs 8 0x72107165769472547083749287427451712080a9a098725470838073907287427451)) = box36647_11_gram181_run32 := by decide +kernel

private def box36647_11_gram181_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run32.bind (run row36647Orientation.signs 8 0x721071657694725470837492874274517120))).map Grid.toRows)
private def box36647_11_gram181_run40 : Option (Grid 11) := box36647_11_gram181_run40Rows.map Grid.ofRows
private theorem box36647_11_gram181_run40_eq : (box36647_11_gram181_run32.bind (run row36647Orientation.signs 8 0x721071657694725470837492874274517120)) = box36647_11_gram181_run40 := by decide +kernel

private def box36647_11_gram181_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram181_run40.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_11_gram181_run48 : Option (Grid 11) := box36647_11_gram181_run48Rows.map Grid.ofRows
private theorem box36647_11_gram181_run48_eq : (box36647_11_gram181_run40.bind (run row36647Orientation.signs 1 0x7210)) = box36647_11_gram181_run48 := by decide +kernel

private theorem box36647_11_gram181_run : box36647_11_gram180_left.bind (run row36647Orientation.signs 49 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495a465a2654265a1652165956461546152) = box36647_11_gram181_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495a465a2654265a1652165956461546152 box36647_11_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495 box36647_11_gram181_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a964 box36647_11_gram181_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9 box36647_11_gram181_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x72107165769472547083749287427451712080a9a098725470838073907287427451 box36647_11_gram181_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x721071657694725470837492874274517120 box36647_11_gram181_run40_eq (box36647_11_gram181_run48_eq))))))

def box36647_11_gram181 : Tree 11 := .close 49 0x72107165769472547083749287427451712080a9a09872547083807390728742745170217120708374928742702182a980a9986472547154749290a182a686a4a96492549154a06260525042405150217495a465a2654265a1652165956461546152
private theorem box36647_11_gram181_checked : box36647_11_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram180_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram181_run (by decide +kernel)

private def box36647_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram180_right.bind (run row36647Orientation.signs 8 0x986482a686a4a9649254502142a67495a465a2652165956461546152))).map Grid.toRows)
private def box36647_11_gram182_run0 : Option (Grid 11) := box36647_11_gram182_run0Rows.map Grid.ofRows
private theorem box36647_11_gram182_run0_eq : (box36647_11_gram180_right.bind (run row36647Orientation.signs 8 0x986482a686a4a9649254502142a67495a465a2652165956461546152)) = box36647_11_gram182_run0 := by decide +kernel

private def box36647_11_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram182_run0.bind (run row36647Orientation.signs 6 0x986482a686a4a96492545021))).map Grid.toRows)
private def box36647_11_gram182_run8 : Option (Grid 11) := box36647_11_gram182_run8Rows.map Grid.ofRows
private theorem box36647_11_gram182_run8_eq : (box36647_11_gram182_run0.bind (run row36647Orientation.signs 6 0x986482a686a4a96492545021)) = box36647_11_gram182_run8 := by decide +kernel

private theorem box36647_11_gram182_run : box36647_11_gram180_right.bind (run row36647Orientation.signs 14 0x986482a686a4a9649254502142a67495a465a2652165956461546152) = box36647_11_gram182_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x986482a686a4a9649254502142a67495a465a2652165956461546152 box36647_11_gram182_run0_eq (box36647_11_gram182_run8_eq)

private def box36647_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram182_run8 0 0 4 5 (80851118693623) false).map Grid.toRows)
private def box36647_11_gram182_left : Option (Grid 11) := box36647_11_gram182_leftRows.map Grid.ofRows
private theorem box36647_11_gram182_left_eq : splitChild? row36647Orientation.signs box36647_11_gram182_run8 0 0 4 5 (80851118693623) false = box36647_11_gram182_left := by decide +kernel

private def box36647_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram182_run8 0 0 4 5 (80851118693623) true).map Grid.toRows)
private def box36647_11_gram182_right : Option (Grid 11) := box36647_11_gram182_rightRows.map Grid.ofRows
private theorem box36647_11_gram182_right_eq : splitChild? row36647Orientation.signs box36647_11_gram182_run8 0 0 4 5 (80851118693623) true = box36647_11_gram182_right := by decide +kernel

private def box36647_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram182_left.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a165216595649254725461547492504242514051))).map Grid.toRows)
private def box36647_11_gram183_run0 : Option (Grid 11) := box36647_11_gram183_run0Rows.map Grid.ofRows
private theorem box36647_11_gram183_run0_eq : (box36647_11_gram182_left.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a165216595649254725461547492504242514051)) = box36647_11_gram183_run0 := by decide +kernel

private def box36647_11_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram183_run0.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a1652165))).map Grid.toRows)
private def box36647_11_gram183_run8 : Option (Grid 11) := box36647_11_gram183_run8Rows.map Grid.ofRows
private theorem box36647_11_gram183_run8_eq : (box36647_11_gram183_run0.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a1652165)) = box36647_11_gram183_run8 := by decide +kernel

private def box36647_11_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram183_run8.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041))).map Grid.toRows)
private def box36647_11_gram183_run16 : Option (Grid 11) := box36647_11_gram183_run16Rows.map Grid.ofRows
private theorem box36647_11_gram183_run16_eq : (box36647_11_gram183_run8.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041)) = box36647_11_gram183_run16 := by decide +kernel

private def box36647_11_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram183_run16.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a9649254725491547154))).map Grid.toRows)
private def box36647_11_gram183_run24 : Option (Grid 11) := box36647_11_gram183_run24Rows.map Grid.ofRows
private theorem box36647_11_gram183_run24_eq : (box36647_11_gram183_run16.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021712082a981a9a9649254725491547154)) = box36647_11_gram183_run24 := by decide +kernel

private def box36647_11_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram183_run24.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021))).map Grid.toRows)
private def box36647_11_gram183_run32 : Option (Grid 11) := box36647_11_gram183_run32Rows.map Grid.ofRows
private theorem box36647_11_gram183_run32_eq : (box36647_11_gram183_run24.bind (run row36647Orientation.signs 8 0x40a8a475807374928742a791a9617451405180417021)) = box36647_11_gram183_run32 := by decide +kernel

private def box36647_11_gram183_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram183_run32.bind (run row36647Orientation.signs 3 0x40a8a4758073))).map Grid.toRows)
private def box36647_11_gram183_run40 : Option (Grid 11) := box36647_11_gram183_run40Rows.map Grid.ofRows
private theorem box36647_11_gram183_run40_eq : (box36647_11_gram183_run32.bind (run row36647Orientation.signs 3 0x40a8a4758073)) = box36647_11_gram183_run40 := by decide +kernel

private theorem box36647_11_gram183_run : box36647_11_gram182_left.bind (run row36647Orientation.signs 43 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a165216595649254725461547492504242514051) = box36647_11_gram183_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a165216595649254725461547492504242514051 box36647_11_gram183_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a1652165 box36647_11_gram183_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041 box36647_11_gram183_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8a475807374928742a791a9617451405180417021712082a981a9a9649254725491547154 box36647_11_gram183_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a475807374928742a791a9617451405180417021 box36647_11_gram183_run32_eq (box36647_11_gram183_run40_eq)))))

def box36647_11_gram183 : Tree 11 := .close 43 0x40a8a475807374928742a791a9617451405180417021712082a981a9a964925472549154715470547083a06260528742504240518041502182a981a67495a4654265a165216595649254725461547492504242514051
private theorem box36647_11_gram183_checked : box36647_11_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram183_run (by decide +kernel)

private def box36647_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram182_right.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a1652165956491546154a052504242514051))).map Grid.toRows)
private def box36647_11_gram184_run0 : Option (Grid 11) := box36647_11_gram184_run0Rows.map Grid.ofRows
private theorem box36647_11_gram184_run0_eq : (box36647_11_gram182_right.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a1652165956491546154a052504242514051)) = box36647_11_gram184_run0 := by decide +kernel

private def box36647_11_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram184_run0.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a165))).map Grid.toRows)
private def box36647_11_gram184_run8 : Option (Grid 11) := box36647_11_gram184_run8Rows.map Grid.ofRows
private theorem box36647_11_gram184_run8_eq : (box36647_11_gram184_run0.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a165)) = box36647_11_gram184_run8 := by decide +kernel

private def box36647_11_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram184_run8.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a06260525042))).map Grid.toRows)
private def box36647_11_gram184_run16 : Option (Grid 11) := box36647_11_gram184_run16Rows.map Grid.ofRows
private theorem box36647_11_gram184_run16_eq : (box36647_11_gram184_run8.bind (run row36647Orientation.signs 8 0x40a880738742405182a980a97054a06260525042)) = box36647_11_gram184_run16 := by decide +kernel

private def box36647_11_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram184_run16.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_11_gram184_run24 : Option (Grid 11) := box36647_11_gram184_run24Rows.map Grid.ofRows
private theorem box36647_11_gram184_run24_eq : (box36647_11_gram184_run16.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_11_gram184_run24 := by decide +kernel

private theorem box36647_11_gram184_run : box36647_11_gram182_right.bind (run row36647Orientation.signs 26 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a1652165956491546154a052504242514051) = box36647_11_gram184_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a1652165956491546154a052504242514051 box36647_11_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a165 box36647_11_gram184_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880738742405182a980a97054a06260525042 box36647_11_gram184_run16_eq (box36647_11_gram184_run24_eq)))

def box36647_11_gram184 : Tree 11 := .close 26 0x40a880738742405182a980a97054a0626052504290a1a961405150217495a4654265a1652165956491546154a052504242514051
private theorem box36647_11_gram184_checked : box36647_11_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram184_run (by decide +kernel)

def box36647_11_gram182 : Tree 11 := .split 14 0x986482a686a4a9649254502142a67495a465a2652165956461546152 4 5 (80851118693623) box36647_11_gram183 box36647_11_gram184
private theorem box36647_11_gram182_checked : box36647_11_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram180_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram182_run box36647_11_gram182_left_eq box36647_11_gram182_right_eq box36647_11_gram183_checked box36647_11_gram184_checked

def box36647_11_gram180 : Tree 11 := .split 7 0x9041915440515021216586949564 5 6 (62136645636465) box36647_11_gram181 box36647_11_gram182
private theorem box36647_11_gram180_checked : box36647_11_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram179_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram180_run box36647_11_gram180_left_eq box36647_11_gram180_right_eq box36647_11_gram181_checked box36647_11_gram182_checked

private def box36647_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram179_right.bind (run row36647Orientation.signs 8 0x216586a4925472547492a462a26542659564925465427495a46542659564))).map Grid.toRows)
private def box36647_11_gram185_run0 : Option (Grid 11) := box36647_11_gram185_run0Rows.map Grid.ofRows
private theorem box36647_11_gram185_run0_eq : (box36647_11_gram179_right.bind (run row36647Orientation.signs 8 0x216586a4925472547492a462a26542659564925465427495a46542659564)) = box36647_11_gram185_run0 := by decide +kernel

private def box36647_11_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram185_run0.bind (run row36647Orientation.signs 7 0x216586a4925472547492a462a265))).map Grid.toRows)
private def box36647_11_gram185_run8 : Option (Grid 11) := box36647_11_gram185_run8Rows.map Grid.ofRows
private theorem box36647_11_gram185_run8_eq : (box36647_11_gram185_run0.bind (run row36647Orientation.signs 7 0x216586a4925472547492a462a265)) = box36647_11_gram185_run8 := by decide +kernel

private theorem box36647_11_gram185_run : box36647_11_gram179_right.bind (run row36647Orientation.signs 15 0x216586a4925472547492a462a26542659564925465427495a46542659564) = box36647_11_gram185_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x216586a4925472547492a462a26542659564925465427495a46542659564 box36647_11_gram185_run0_eq (box36647_11_gram185_run8_eq)

private def box36647_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram185_run8 0 0 5 6 (61637842474344) false).map Grid.toRows)
private def box36647_11_gram185_left : Option (Grid 11) := box36647_11_gram185_leftRows.map Grid.ofRows
private theorem box36647_11_gram185_left_eq : splitChild? row36647Orientation.signs box36647_11_gram185_run8 0 0 5 6 (61637842474344) false = box36647_11_gram185_left := by decide +kernel

private def box36647_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram185_run8 0 0 5 6 (61637842474344) true).map Grid.toRows)
private def box36647_11_gram185_right : Option (Grid 11) := box36647_11_gram185_rightRows.map Grid.ofRows
private theorem box36647_11_gram185_right_eq : splitChild? row36647Orientation.signs box36647_11_gram185_run8 0 0 5 6 (61637842474344) true = box36647_11_gram185_right := by decide +kernel

private def box36647_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram185_left.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a964986495647254915461547492a062615260525021))).map Grid.toRows)
private def box36647_11_gram186_run0 : Option (Grid 11) := box36647_11_gram186_run0Rows.map Grid.ofRows
private theorem box36647_11_gram186_run0_eq : (box36647_11_gram185_left.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a964986495647254915461547492a062615260525021)) = box36647_11_gram186_run0 := by decide +kernel

private def box36647_11_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram186_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a96498649564))).map Grid.toRows)
private def box36647_11_gram186_run8 : Option (Grid 11) := box36647_11_gram186_run8Rows.map Grid.ofRows
private theorem box36647_11_gram186_run8_eq : (box36647_11_gram186_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a96498649564)) = box36647_11_gram186_run8 := by decide +kernel

private def box36647_11_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram186_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6))).map Grid.toRows)
private def box36647_11_gram186_run16 : Option (Grid 11) := box36647_11_gram186_run16Rows.map Grid.ofRows
private theorem box36647_11_gram186_run16_eq : (box36647_11_gram186_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6)) = box36647_11_gram186_run16 := by decide +kernel

private def box36647_11_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram186_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542))).map Grid.toRows)
private def box36647_11_gram186_run24 : Option (Grid 11) := box36647_11_gram186_run24Rows.map Grid.ofRows
private theorem box36647_11_gram186_run24_eq : (box36647_11_gram186_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542)) = box36647_11_gram186_run24 := by decide +kernel

private def box36647_11_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram186_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964))).map Grid.toRows)
private def box36647_11_gram186_run32 : Option (Grid 11) := box36647_11_gram186_run32Rows.map Grid.ofRows
private theorem box36647_11_gram186_run32_eq : (box36647_11_gram186_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8806586a4a084a964)) = box36647_11_gram186_run32 := by decide +kernel

private def box36647_11_gram186_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram186_run32.bind (run row36647Orientation.signs 2 0x81408120))).map Grid.toRows)
private def box36647_11_gram186_run40 : Option (Grid 11) := box36647_11_gram186_run40Rows.map Grid.ofRows
private theorem box36647_11_gram186_run40_eq : (box36647_11_gram186_run32.bind (run row36647Orientation.signs 2 0x81408120)) = box36647_11_gram186_run40 := by decide +kernel

private theorem box36647_11_gram186_run : box36647_11_gram185_left.bind (run row36647Orientation.signs 42 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a964986495647254915461547492a062615260525021) = box36647_11_gram186_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a964986495647254915461547492a062615260525021 box36647_11_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a96498649564 box36647_11_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6 box36647_11_gram186_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542 box36647_11_gram186_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x8140812082a980a990a840a8806586a4a084a964 box36647_11_gram186_run32_eq (box36647_11_gram186_run40_eq)))))

def box36647_11_gram186 : Tree 11 := .close 42 0x8140812082a980a990a840a8806586a4a084a964926492548073a462a062605287428542704290a190514051a021502182a982a6a465a2654265a1652165a964986495647254915461547492a062615260525021
private theorem box36647_11_gram186_checked : box36647_11_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram186_run (by decide +kernel)

private def box36647_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram185_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_11_gram187_run0 : Option (Grid 11) := box36647_11_gram187_run0Rows.map Grid.ofRows
private theorem box36647_11_gram187_run0_eq : (box36647_11_gram185_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_11_gram187_run0 := by decide +kernel

private theorem box36647_11_gram187_run : box36647_11_gram185_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_11_gram187_run0 :=
  box36647_11_gram187_run0_eq

def box36647_11_gram187 : Tree 11 := .close 1 0x5462
private theorem box36647_11_gram187_checked : box36647_11_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram185_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram187_run (by decide +kernel)

def box36647_11_gram185 : Tree 11 := .split 15 0x216586a4925472547492a462a26542659564925465427495a46542659564 5 6 (61637842474344) box36647_11_gram186 box36647_11_gram187
private theorem box36647_11_gram185_checked : box36647_11_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram179_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram185_run box36647_11_gram185_left_eq box36647_11_gram185_right_eq box36647_11_gram186_checked box36647_11_gram187_checked

def box36647_11_gram179 : Tree 11 := .split 1 0x4251 4 6 (-186899799350857) box36647_11_gram180 box36647_11_gram185
private theorem box36647_11_gram179_checked : box36647_11_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram179_run box36647_11_gram179_left_eq box36647_11_gram179_right_eq box36647_11_gram180_checked box36647_11_gram185_checked

private def box36647_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram178_right.bind (run row36647Orientation.signs 5 0x90515021216591544251))).map Grid.toRows)
private def box36647_11_gram188_run0 : Option (Grid 11) := box36647_11_gram188_run0Rows.map Grid.ofRows
private theorem box36647_11_gram188_run0_eq : (box36647_11_gram178_right.bind (run row36647Orientation.signs 5 0x90515021216591544251)) = box36647_11_gram188_run0 := by decide +kernel

private theorem box36647_11_gram188_run : box36647_11_gram178_right.bind (run row36647Orientation.signs 5 0x90515021216591544251) = box36647_11_gram188_run0 :=
  box36647_11_gram188_run0_eq

private def box36647_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram188_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram188_left : Option (Grid 11) := box36647_11_gram188_leftRows.map Grid.ofRows
private theorem box36647_11_gram188_left_eq : splitChild? row36647Orientation.signs box36647_11_gram188_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram188_left := by decide +kernel

private def box36647_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram188_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram188_right : Option (Grid 11) := box36647_11_gram188_rightRows.map Grid.ofRows
private theorem box36647_11_gram188_right_eq : splitChild? row36647Orientation.signs box36647_11_gram188_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram188_right := by decide +kernel

private theorem box36647_11_gram189_run : box36647_11_gram188_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram188_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram188_left

private def box36647_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram188_left 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram189_left : Option (Grid 11) := box36647_11_gram189_leftRows.map Grid.ofRows
private theorem box36647_11_gram189_left_eq : splitChild? row36647Orientation.signs box36647_11_gram188_left 0 0 5 6 (62136645636465) false = box36647_11_gram189_left := by decide +kernel

private def box36647_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram188_left 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram189_right : Option (Grid 11) := box36647_11_gram189_rightRows.map Grid.ofRows
private theorem box36647_11_gram189_right_eq : splitChild? row36647Orientation.signs box36647_11_gram188_left 0 0 5 6 (62136645636465) true = box36647_11_gram189_right := by decide +kernel

private def box36647_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram189_left.bind (run row36647Orientation.signs 8 0x986490a186a4a9649154a062605250424051502182a6a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_11_gram190_run0 : Option (Grid 11) := box36647_11_gram190_run0Rows.map Grid.ofRows
private theorem box36647_11_gram190_run0_eq : (box36647_11_gram189_left.bind (run row36647Orientation.signs 8 0x986490a186a4a9649154a062605250424051502182a6a465a2654265a165216595646154)) = box36647_11_gram190_run0 := by decide +kernel

private def box36647_11_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram190_run0.bind (run row36647Orientation.signs 8 0x986490a186a4a9649154a0626052504240515021))).map Grid.toRows)
private def box36647_11_gram190_run8 : Option (Grid 11) := box36647_11_gram190_run8Rows.map Grid.ofRows
private theorem box36647_11_gram190_run8_eq : (box36647_11_gram190_run0.bind (run row36647Orientation.signs 8 0x986490a186a4a9649154a0626052504240515021)) = box36647_11_gram190_run8 := by decide +kernel

private def box36647_11_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram190_run8.bind (run row36647Orientation.signs 2 0x986490a1))).map Grid.toRows)
private def box36647_11_gram190_run16 : Option (Grid 11) := box36647_11_gram190_run16Rows.map Grid.ofRows
private theorem box36647_11_gram190_run16_eq : (box36647_11_gram190_run8.bind (run row36647Orientation.signs 2 0x986490a1)) = box36647_11_gram190_run16 := by decide +kernel

private theorem box36647_11_gram190_run : box36647_11_gram189_left.bind (run row36647Orientation.signs 18 0x986490a186a4a9649154a062605250424051502182a6a465a2654265a165216595646154) = box36647_11_gram190_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x986490a186a4a9649154a062605250424051502182a6a465a2654265a165216595646154 box36647_11_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x986490a186a4a9649154a0626052504240515021 box36647_11_gram190_run8_eq (box36647_11_gram190_run16_eq))

private def box36647_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram190_run16 0 0 4 5 (93327434065063) false).map Grid.toRows)
private def box36647_11_gram190_left : Option (Grid 11) := box36647_11_gram190_leftRows.map Grid.ofRows
private theorem box36647_11_gram190_left_eq : splitChild? row36647Orientation.signs box36647_11_gram190_run16 0 0 4 5 (93327434065063) false = box36647_11_gram190_left := by decide +kernel

private def box36647_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram190_run16 0 0 4 5 (93327434065063) true).map Grid.toRows)
private def box36647_11_gram190_right : Option (Grid 11) := box36647_11_gram190_rightRows.map Grid.ofRows
private theorem box36647_11_gram190_right_eq : splitChild? row36647Orientation.signs box36647_11_gram190_run16 0 0 4 5 (93327434065063) true = box36647_11_gram190_right := by decide +kernel

private def box36647_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram190_left.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a46542652165956492546154504242514051))).map Grid.toRows)
private def box36647_11_gram191_run0 : Option (Grid 11) := box36647_11_gram191_run0Rows.map Grid.ofRows
private theorem box36647_11_gram191_run0_eq : (box36647_11_gram190_left.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a46542652165956492546154504242514051)) = box36647_11_gram191_run0 := by decide +kernel

private def box36647_11_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram191_run0.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a465))).map Grid.toRows)
private def box36647_11_gram191_run8 : Option (Grid 11) := box36647_11_gram191_run8Rows.map Grid.ofRows
private theorem box36647_11_gram191_run8_eq : (box36647_11_gram191_run0.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a465)) = box36647_11_gram191_run8 := by decide +kernel

private def box36647_11_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram191_run8.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742))).map Grid.toRows)
private def box36647_11_gram191_run16 : Option (Grid 11) := box36647_11_gram191_run16Rows.map Grid.ofRows
private theorem box36647_11_gram191_run16_eq : (box36647_11_gram191_run8.bind (run row36647Orientation.signs 8 0x814081a940a880a4a084a9648073a06260528742)) = box36647_11_gram191_run16 := by decide +kernel

private def box36647_11_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram191_run16.bind (run row36647Orientation.signs 2 0x814081a9))).map Grid.toRows)
private def box36647_11_gram191_run24 : Option (Grid 11) := box36647_11_gram191_run24Rows.map Grid.ofRows
private theorem box36647_11_gram191_run24_eq : (box36647_11_gram191_run16.bind (run row36647Orientation.signs 2 0x814081a9)) = box36647_11_gram191_run24 := by decide +kernel

private theorem box36647_11_gram191_run : box36647_11_gram190_left.bind (run row36647Orientation.signs 26 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a46542652165956492546154504242514051) = box36647_11_gram191_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a46542652165956492546154504242514051 box36647_11_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a465 box36647_11_gram191_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x814081a940a880a4a084a9648073a06260528742 box36647_11_gram191_run16_eq (box36647_11_gram191_run24_eq)))

def box36647_11_gram191 : Tree 11 := .close 26 0x814081a940a880a4a084a9648073a06260528742704250424051502182a980a97495a46542652165956492546154504242514051
private theorem box36647_11_gram191_checked : box36647_11_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram191_run (by decide +kernel)

private def box36647_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram190_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a062605287427042405182a980a97495a46542659564925450424251))).map Grid.toRows)
private def box36647_11_gram192_run0 : Option (Grid 11) := box36647_11_gram192_run0Rows.map Grid.ofRows
private theorem box36647_11_gram192_run0_eq : (box36647_11_gram190_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a062605287427042405182a980a97495a46542659564925450424251)) = box36647_11_gram192_run0 := by decide +kernel

private def box36647_11_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram192_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a062605287427042405182a9))).map Grid.toRows)
private def box36647_11_gram192_run8 : Option (Grid 11) := box36647_11_gram192_run8Rows.map Grid.ofRows
private theorem box36647_11_gram192_run8_eq : (box36647_11_gram192_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a062605287427042405182a9)) = box36647_11_gram192_run8 := by decide +kernel

private def box36647_11_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram192_run8.bind (run row36647Orientation.signs 2 0x40a880a4))).map Grid.toRows)
private def box36647_11_gram192_run16 : Option (Grid 11) := box36647_11_gram192_run16Rows.map Grid.ofRows
private theorem box36647_11_gram192_run16_eq : (box36647_11_gram192_run8.bind (run row36647Orientation.signs 2 0x40a880a4)) = box36647_11_gram192_run16 := by decide +kernel

private theorem box36647_11_gram192_run : box36647_11_gram190_right.bind (run row36647Orientation.signs 18 0x40a880a4a0848073a062605287427042405182a980a97495a46542659564925450424251) = box36647_11_gram192_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a880a4a0848073a062605287427042405182a980a97495a46542659564925450424251 box36647_11_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880a4a0848073a062605287427042405182a9 box36647_11_gram192_run8_eq (box36647_11_gram192_run16_eq))

def box36647_11_gram192 : Tree 11 := .close 18 0x40a880a4a0848073a062605287427042405182a980a97495a46542659564925450424251
private theorem box36647_11_gram192_checked : box36647_11_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram192_run (by decide +kernel)

def box36647_11_gram190 : Tree 11 := .split 18 0x986490a186a4a9649154a062605250424051502182a6a465a2654265a165216595646154 4 5 (93327434065063) box36647_11_gram191 box36647_11_gram192
private theorem box36647_11_gram190_checked : box36647_11_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram190_run box36647_11_gram190_left_eq box36647_11_gram190_right_eq box36647_11_gram191_checked box36647_11_gram192_checked

private def box36647_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram189_right.bind (run row36647Orientation.signs 8 0x72a5a765a761804182a981a992a698647691a9617654915471544051502182a67495a2652165956461546152))).map Grid.toRows)
private def box36647_11_gram193_run0 : Option (Grid 11) := box36647_11_gram193_run0Rows.map Grid.ofRows
private theorem box36647_11_gram193_run0_eq : (box36647_11_gram189_right.bind (run row36647Orientation.signs 8 0x72a5a765a761804182a981a992a698647691a9617654915471544051502182a67495a2652165956461546152)) = box36647_11_gram193_run0 := by decide +kernel

private def box36647_11_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram193_run0.bind (run row36647Orientation.signs 8 0x72a5a765a761804182a981a992a698647691a9617654915471544051))).map Grid.toRows)
private def box36647_11_gram193_run8 : Option (Grid 11) := box36647_11_gram193_run8Rows.map Grid.ofRows
private theorem box36647_11_gram193_run8_eq : (box36647_11_gram193_run0.bind (run row36647Orientation.signs 8 0x72a5a765a761804182a981a992a698647691a9617654915471544051)) = box36647_11_gram193_run8 := by decide +kernel

private def box36647_11_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram193_run8.bind (run row36647Orientation.signs 6 0x72a5a765a761804182a981a9))).map Grid.toRows)
private def box36647_11_gram193_run16 : Option (Grid 11) := box36647_11_gram193_run16Rows.map Grid.ofRows
private theorem box36647_11_gram193_run16_eq : (box36647_11_gram193_run8.bind (run row36647Orientation.signs 6 0x72a5a765a761804182a981a9)) = box36647_11_gram193_run16 := by decide +kernel

private theorem box36647_11_gram193_run : box36647_11_gram189_right.bind (run row36647Orientation.signs 22 0x72a5a765a761804182a981a992a698647691a9617654915471544051502182a67495a2652165956461546152) = box36647_11_gram193_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x72a5a765a761804182a981a992a698647691a9617654915471544051502182a67495a2652165956461546152 box36647_11_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x72a5a765a761804182a981a992a698647691a9617654915471544051 box36647_11_gram193_run8_eq (box36647_11_gram193_run16_eq))

private def box36647_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram193_run16 0 0 4 5 (93327434065063) false).map Grid.toRows)
private def box36647_11_gram193_left : Option (Grid 11) := box36647_11_gram193_leftRows.map Grid.ofRows
private theorem box36647_11_gram193_left_eq : splitChild? row36647Orientation.signs box36647_11_gram193_run16 0 0 4 5 (93327434065063) false = box36647_11_gram193_left := by decide +kernel

private def box36647_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram193_run16 0 0 4 5 (93327434065063) true).map Grid.toRows)
private def box36647_11_gram193_right : Option (Grid 11) := box36647_11_gram193_rightRows.map Grid.ofRows
private theorem box36647_11_gram193_right_eq : splitChild? row36647Orientation.signs box36647_11_gram193_run16 0 0 4 5 (93327434065063) true = box36647_11_gram193_right := by decide +kernel

private def box36647_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram193_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265a1652165956491546154504242514051))).map Grid.toRows)
private def box36647_11_gram194_run0 : Option (Grid 11) := box36647_11_gram194_run0Rows.map Grid.ofRows
private theorem box36647_11_gram194_run0_eq : (box36647_11_gram193_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265a1652165956491546154504242514051)) = box36647_11_gram194_run0 := by decide +kernel

private def box36647_11_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram194_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265))).map Grid.toRows)
private def box36647_11_gram194_run8 : Option (Grid 11) := box36647_11_gram194_run8Rows.map Grid.ofRows
private theorem box36647_11_gram194_run8_eq : (box36647_11_gram194_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265)) = box36647_11_gram194_run8 := by decide +kernel

private def box36647_11_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram194_run8.bind (run row36647Orientation.signs 7 0x40a880a4a0848073a05287427042))).map Grid.toRows)
private def box36647_11_gram194_run16 : Option (Grid 11) := box36647_11_gram194_run16Rows.map Grid.ofRows
private theorem box36647_11_gram194_run16_eq : (box36647_11_gram194_run8.bind (run row36647Orientation.signs 7 0x40a880a4a0848073a05287427042)) = box36647_11_gram194_run16 := by decide +kernel

private theorem box36647_11_gram194_run : box36647_11_gram193_left.bind (run row36647Orientation.signs 23 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265a1652165956491546154504242514051) = box36647_11_gram194_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265a1652165956491546154504242514051 box36647_11_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265 box36647_11_gram194_run8_eq (box36647_11_gram194_run16_eq))

def box36647_11_gram194 : Tree 11 := .close 23 0x40a880a4a0848073a05287427042504240518041502181a97495a4654265a1652165956491546154504242514051
private theorem box36647_11_gram194_checked : box36647_11_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram193_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram194_run (by decide +kernel)

private def box36647_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram193_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042405150217495a4654265216595648254615450424251))).map Grid.toRows)
private def box36647_11_gram195_run0 : Option (Grid 11) := box36647_11_gram195_run0Rows.map Grid.ofRows
private theorem box36647_11_gram195_run0_eq : (box36647_11_gram193_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042405150217495a4654265216595648254615450424251)) = box36647_11_gram195_run0 := by decide +kernel

private def box36647_11_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram195_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042405150217495))).map Grid.toRows)
private def box36647_11_gram195_run8 : Option (Grid 11) := box36647_11_gram195_run8Rows.map Grid.ofRows
private theorem box36647_11_gram195_run8_eq : (box36647_11_gram195_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a05287427042405150217495)) = box36647_11_gram195_run8 := by decide +kernel

private def box36647_11_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram195_run8.bind (run row36647Orientation.signs 2 0x40a880a4))).map Grid.toRows)
private def box36647_11_gram195_run16 : Option (Grid 11) := box36647_11_gram195_run16Rows.map Grid.ofRows
private theorem box36647_11_gram195_run16_eq : (box36647_11_gram195_run8.bind (run row36647Orientation.signs 2 0x40a880a4)) = box36647_11_gram195_run16 := by decide +kernel

private theorem box36647_11_gram195_run : box36647_11_gram193_right.bind (run row36647Orientation.signs 18 0x40a880a4a0848073a05287427042405150217495a4654265216595648254615450424251) = box36647_11_gram195_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a880a4a0848073a05287427042405150217495a4654265216595648254615450424251 box36647_11_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880a4a0848073a05287427042405150217495 box36647_11_gram195_run8_eq (box36647_11_gram195_run16_eq))

def box36647_11_gram195 : Tree 11 := .close 18 0x40a880a4a0848073a05287427042405150217495a4654265216595648254615450424251
private theorem box36647_11_gram195_checked : box36647_11_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram193_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram195_run (by decide +kernel)

def box36647_11_gram193 : Tree 11 := .split 22 0x72a5a765a761804182a981a992a698647691a9617654915471544051502182a67495a2652165956461546152 4 5 (93327434065063) box36647_11_gram194 box36647_11_gram195
private theorem box36647_11_gram193_checked : box36647_11_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram193_run box36647_11_gram193_left_eq box36647_11_gram193_right_eq box36647_11_gram194_checked box36647_11_gram195_checked

def box36647_11_gram189 : Tree 11 := .split 0 0x0 5 6 (62136645636465) box36647_11_gram190 box36647_11_gram193
private theorem box36647_11_gram189_checked : box36647_11_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram188_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram189_run box36647_11_gram189_left_eq box36647_11_gram189_right_eq box36647_11_gram190_checked box36647_11_gram193_checked

private def box36647_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram188_right.bind (run row36647Orientation.signs 5 0x54624251546265424265))).map Grid.toRows)
private def box36647_11_gram196_run0 : Option (Grid 11) := box36647_11_gram196_run0Rows.map Grid.ofRows
private theorem box36647_11_gram196_run0_eq : (box36647_11_gram188_right.bind (run row36647Orientation.signs 5 0x54624251546265424265)) = box36647_11_gram196_run0 := by decide +kernel

private theorem box36647_11_gram196_run : box36647_11_gram188_right.bind (run row36647Orientation.signs 5 0x54624251546265424265) = box36647_11_gram196_run0 :=
  box36647_11_gram196_run0_eq

def box36647_11_gram196 : Tree 11 := .close 5 0x54624251546265424265
private theorem box36647_11_gram196_checked : box36647_11_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram196_run (by decide +kernel)

def box36647_11_gram188 : Tree 11 := .split 5 0x90515021216591544251 4 6 (-186899799350857) box36647_11_gram189 box36647_11_gram196
private theorem box36647_11_gram188_checked : box36647_11_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram188_run box36647_11_gram188_left_eq box36647_11_gram188_right_eq box36647_11_gram189_checked box36647_11_gram196_checked

def box36647_11_gram178 : Tree 11 := .split 8 0x21a661546194915442a6a49686949564 4 5 (87089276379343) box36647_11_gram179 box36647_11_gram188
private theorem box36647_11_gram178_checked : box36647_11_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram177_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram178_run box36647_11_gram178_left_eq box36647_11_gram178_right_eq box36647_11_gram179_checked box36647_11_gram188_checked

private def box36647_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram177_right.bind (run row36647Orientation.signs 8 0x5462425121a64265615442a6a4656194))).map Grid.toRows)
private def box36647_11_gram197_run0 : Option (Grid 11) := box36647_11_gram197_run0Rows.map Grid.ofRows
private theorem box36647_11_gram197_run0_eq : (box36647_11_gram177_right.bind (run row36647Orientation.signs 8 0x5462425121a64265615442a6a4656194)) = box36647_11_gram197_run0 := by decide +kernel

private theorem box36647_11_gram197_run : box36647_11_gram177_right.bind (run row36647Orientation.signs 8 0x5462425121a64265615442a6a4656194) = box36647_11_gram197_run0 :=
  box36647_11_gram197_run0_eq

def box36647_11_gram197 : Tree 11 := .close 8 0x5462425121a64265615442a6a4656194
private theorem box36647_11_gram197_checked : box36647_11_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram177_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram197_run (by decide +kernel)

def box36647_11_gram177 : Tree 11 := .split 2 0x91549564 4 6 (-174423483979418) box36647_11_gram178 box36647_11_gram197
theorem box36647_11_gram177_checked : box36647_11_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram176_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram177_run box36647_11_gram177_left_eq box36647_11_gram177_right_eq box36647_11_gram178_checked box36647_11_gram197_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
