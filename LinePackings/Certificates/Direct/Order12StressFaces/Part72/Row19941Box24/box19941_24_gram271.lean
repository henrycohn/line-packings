module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_24_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram270_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_24_gram271_run0 : Option (Grid 12) := box19941_24_gram271_run0Rows.map Grid.ofRows
private theorem box19941_24_gram271_run0_eq : (box19941_24_gram270_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_24_gram271_run0 := by decide +kernel

private theorem box19941_24_gram271_run : box19941_24_gram270_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_24_gram271_run0 :=
  box19941_24_gram271_run0_eq

private def box19941_24_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram271_run0 0 0 1 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram271_left : Option (Grid 12) := box19941_24_gram271_leftRows.map Grid.ofRows
private theorem box19941_24_gram271_left_eq : splitChild? row19941Orientation.signs box19941_24_gram271_run0 0 0 1 11 (83406183512805) false = box19941_24_gram271_left := by decide +kernel

private def box19941_24_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram271_run0 0 0 1 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram271_right : Option (Grid 12) := box19941_24_gram271_rightRows.map Grid.ofRows
private theorem box19941_24_gram271_right_eq : splitChild? row19941Orientation.signs box19941_24_gram271_run0 0 0 1 11 (83406183512805) true = box19941_24_gram271_right := by decide +kernel

private def box19941_24_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram271_left.bind (run row19941Orientation.signs 6 0xb0414351a2b5a5b454b1b051))).map Grid.toRows)
private def box19941_24_gram272_run0 : Option (Grid 12) := box19941_24_gram272_run0Rows.map Grid.ofRows
private theorem box19941_24_gram272_run0_eq : (box19941_24_gram271_left.bind (run row19941Orientation.signs 6 0xb0414351a2b5a5b454b1b051)) = box19941_24_gram272_run0 := by decide +kernel

private theorem box19941_24_gram272_run : box19941_24_gram271_left.bind (run row19941Orientation.signs 6 0xb0414351a2b5a5b454b1b051) = box19941_24_gram272_run0 :=
  box19941_24_gram272_run0_eq

private def box19941_24_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram272_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram272_left : Option (Grid 12) := box19941_24_gram272_leftRows.map Grid.ofRows
private theorem box19941_24_gram272_left_eq : splitChild? row19941Orientation.signs box19941_24_gram272_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram272_left := by decide +kernel

private def box19941_24_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram272_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram272_right : Option (Grid 12) := box19941_24_gram272_rightRows.map Grid.ofRows
private theorem box19941_24_gram272_right_eq : splitChild? row19941Orientation.signs box19941_24_gram272_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram272_right := by decide +kernel

private def box19941_24_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram272_left.bind (run row19941Orientation.signs 14 0x605250b1657161208173b073605270815041403187b3a1b381b3b731))).map Grid.toRows)
private def box19941_24_gram273_run0 : Option (Grid 12) := box19941_24_gram273_run0Rows.map Grid.ofRows
private theorem box19941_24_gram273_run0_eq : (box19941_24_gram272_left.bind (run row19941Orientation.signs 14 0x605250b1657161208173b073605270815041403187b3a1b381b3b731)) = box19941_24_gram273_run0 := by decide +kernel

private theorem box19941_24_gram273_run : box19941_24_gram272_left.bind (run row19941Orientation.signs 14 0x605250b1657161208173b073605270815041403187b3a1b381b3b731) = box19941_24_gram273_run0 :=
  box19941_24_gram273_run0_eq

private def box19941_24_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram273_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram273_left : Option (Grid 12) := box19941_24_gram273_leftRows.map Grid.ofRows
private theorem box19941_24_gram273_left_eq : splitChild? row19941Orientation.signs box19941_24_gram273_run0 0 0 4 11 (37951765890127) false = box19941_24_gram273_left := by decide +kernel

private def box19941_24_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram273_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram273_right : Option (Grid 12) := box19941_24_gram273_rightRows.map Grid.ofRows
private theorem box19941_24_gram273_right_eq : splitChild? row19941Orientation.signs box19941_24_gram273_run0 0 0 4 11 (37951765890127) true = box19941_24_gram273_right := by decide +kernel

private def box19941_24_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram273_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320321043bab6a793849184a8b3a5b384b3a0b3b7a32153b043a0436052a6714351a0519541a34153415041403143baa9b4a5b4a3b4a1b46152653254b184b06320))).map Grid.toRows)
private def box19941_24_gram274_run0 : Option (Grid 12) := box19941_24_gram274_run0Rows.map Grid.ofRows
private theorem box19941_24_gram274_run0_eq : (box19941_24_gram273_left.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320321043bab6a793849184a8b3a5b384b3a0b3b7a32153b043a0436052a6714351a0519541a34153415041403143baa9b4a5b4a3b4a1b46152653254b184b06320)) = box19941_24_gram274_run0 := by decide +kernel

private def box19941_24_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram274_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320))).map Grid.toRows)
private def box19941_24_gram274_run32 : Option (Grid 12) := box19941_24_gram274_run32Rows.map Grid.ofRows
private theorem box19941_24_gram274_run32_eq : (box19941_24_gram274_run0.bind (run row19941Orientation.signs 32 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320)) = box19941_24_gram274_run32 := by decide +kernel

private def box19941_24_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram274_run32.bind (run row19941Orientation.signs 4 0x9064906260526532))).map Grid.toRows)
private def box19941_24_gram274_run64 : Option (Grid 12) := box19941_24_gram274_run64Rows.map Grid.ofRows
private theorem box19941_24_gram274_run64_eq : (box19941_24_gram274_run32.bind (run row19941Orientation.signs 4 0x9064906260526532)) = box19941_24_gram274_run64 := by decide +kernel

private theorem box19941_24_gram274_run : box19941_24_gram273_left.bind (run row19941Orientation.signs 68 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320321043bab6a793849184a8b3a5b384b3a0b3b7a32153b043a0436052a6714351a0519541a34153415041403143baa9b4a5b4a3b4a1b46152653254b184b06320) = box19941_24_gram274_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320321043bab6a793849184a8b3a5b384b3a0b3b7a32153b043a0436052a6714351a0519541a34153415041403143baa9b4a5b4a3b4a1b46152653254b184b06320 box19941_24_gram274_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320 box19941_24_gram274_run32_eq (box19941_24_gram274_run64_eq))

def box19941_24_gram274 : Tree 12 := .close 68 0x906490626052653264b063a092a0a940b63063203210b6a79076a0b460b49084b7a392a380a39753a253215395436052653250b1b671a3419041b031403184b064b0a63021306320321043bab6a793849184a8b3a5b384b3a0b3b7a32153b043a0436052a6714351a0519541a34153415041403143baa9b4a5b4a3b4a1b46152653254b184b06320
private theorem box19941_24_gram274_checked : box19941_24_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram273_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram274_run (by decide +kernel)

private def box19941_24_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram273_right.bind (run row19941Orientation.signs 32 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0b730213063206120321080a3a25321536052653250b1a0517051534150414031632075baa8b3a5b3a0b3b04343b14351a0519541a341534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram275_run0 : Option (Grid 12) := box19941_24_gram275_run0Rows.map Grid.ofRows
private theorem box19941_24_gram275_run0_eq : (box19941_24_gram273_right.bind (run row19941Orientation.signs 32 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0b730213063206120321080a3a25321536052653250b1a0517051534150414031632075baa8b3a5b3a0b3b04343b14351a0519541a341534143baa5b4a1b454b1)) = box19941_24_gram275_run0 := by decide +kernel

private def box19941_24_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram275_run0.bind (run row19941Orientation.signs 32 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0))).map Grid.toRows)
private def box19941_24_gram275_run32 : Option (Grid 12) := box19941_24_gram275_run32Rows.map Grid.ofRows
private theorem box19941_24_gram275_run32_eq : (box19941_24_gram275_run0.bind (run row19941Orientation.signs 32 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0)) = box19941_24_gram275_run32 := by decide +kernel

private def box19941_24_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram275_run32.bind (run row19941Orientation.signs 7 0x8094906292a09286907686949084))).map Grid.toRows)
private def box19941_24_gram275_run64 : Option (Grid 12) := box19941_24_gram275_run64Rows.map Grid.ofRows
private theorem box19941_24_gram275_run64_eq : (box19941_24_gram275_run32.bind (run row19941Orientation.signs 7 0x8094906292a09286907686949084)) = box19941_24_gram275_run64 := by decide +kernel

private theorem box19941_24_gram275_run : box19941_24_gram273_right.bind (run row19941Orientation.signs 71 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0b730213063206120321080a3a25321536052653250b1a0517051534150414031632075baa8b3a5b3a0b3b04343b14351a0519541a341534143baa5b4a1b454b1) = box19941_24_gram275_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0b730213063206120321080a3a25321536052653250b1a0517051534150414031632075baa8b3a5b3a0b3b04343b14351a0519541a341534143baa5b4a1b454b1 box19941_24_gram275_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0 box19941_24_gram275_run32_eq (box19941_24_gram275_run64_eq))

def box19941_24_gram275 : Tree 12 := .close 71 0x8094906292a09286907686949084a96482a3a26364b063b0b63060b4b65497536052653264b0b680632032108694954360526532904164b0213063203210b6a7938491842153a632b671503184b0b730213063206120321080a3a25321536052653250b1a0517051534150414031632075baa8b3a5b3a0b3b04343b14351a0519541a341534143baa5b4a1b454b1
private theorem box19941_24_gram275_checked : box19941_24_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram275_run (by decide +kernel)

def box19941_24_gram273 : Tree 12 := .split 14 0x605250b1657161208173b073605270815041403187b3a1b381b3b731 4 11 (37951765890127) box19941_24_gram274 box19941_24_gram275
private theorem box19941_24_gram273_checked : box19941_24_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram273_run box19941_24_gram273_left_eq box19941_24_gram273_right_eq box19941_24_gram274_checked box19941_24_gram275_checked

private def box19941_24_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram272_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_24_gram276_run0 : Option (Grid 12) := box19941_24_gram276_run0Rows.map Grid.ofRows
private theorem box19941_24_gram276_run0_eq : (box19941_24_gram272_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_24_gram276_run0 := by decide +kernel

private theorem box19941_24_gram276_run : box19941_24_gram272_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_24_gram276_run0 :=
  box19941_24_gram276_run0_eq

def box19941_24_gram276 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_24_gram276_checked : box19941_24_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram272_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram276_run (by decide +kernel)

def box19941_24_gram272 : Tree 12 := .split 6 0xb0414351a2b5a5b454b1b051 3 11 (-106133392324147) box19941_24_gram273 box19941_24_gram276
private theorem box19941_24_gram272_checked : box19941_24_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram272_run box19941_24_gram272_left_eq box19941_24_gram272_right_eq box19941_24_gram273_checked box19941_24_gram276_checked

private def box19941_24_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram271_right.bind (run row19941Orientation.signs 17 0xa0436052a341b0415041403165714351a0516120a5b4a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_24_gram277_run0 : Option (Grid 12) := box19941_24_gram277_run0Rows.map Grid.ofRows
private theorem box19941_24_gram277_run0_eq : (box19941_24_gram271_right.bind (run row19941Orientation.signs 17 0xa0436052a341b0415041403165714351a0516120a5b4a1b4605254b150b1b051b041)) = box19941_24_gram277_run0 := by decide +kernel

private theorem box19941_24_gram277_run : box19941_24_gram271_right.bind (run row19941Orientation.signs 17 0xa0436052a341b0415041403165714351a0516120a5b4a1b4605254b150b1b051b041) = box19941_24_gram277_run0 :=
  box19941_24_gram277_run0_eq

private def box19941_24_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram277_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram277_left : Option (Grid 12) := box19941_24_gram277_leftRows.map Grid.ofRows
private theorem box19941_24_gram277_left_eq : splitChild? row19941Orientation.signs box19941_24_gram277_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram277_left := by decide +kernel

private def box19941_24_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram277_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram277_right : Option (Grid 12) := box19941_24_gram277_rightRows.map Grid.ofRows
private theorem box19941_24_gram277_right_eq : splitChild? row19941Orientation.signs box19941_24_gram277_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram277_right := by decide +kernel

private def box19941_24_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram277_left.bind (run row19941Orientation.signs 32 0x8694215364b021303210b6a7a630632060b42153605250b1b67184b064b06120b6a7a5b380a38173b07360526532a5b17081b671a0519541534150414031a630632043baa8b387b3a1b381b3a0b3b7a3a671))).map Grid.toRows)
private def box19941_24_gram278_run0 : Option (Grid 12) := box19941_24_gram278_run0Rows.map Grid.ofRows
private theorem box19941_24_gram278_run0_eq : (box19941_24_gram277_left.bind (run row19941Orientation.signs 32 0x8694215364b021303210b6a7a630632060b42153605250b1b67184b064b06120b6a7a5b380a38173b07360526532a5b17081b671a0519541534150414031a630632043baa8b387b3a1b381b3a0b3b7a3a671)) = box19941_24_gram278_run0 := by decide +kernel

private def box19941_24_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram278_run0.bind (run row19941Orientation.signs 9 0x8694215364b021303210b6a7a630632060b4))).map Grid.toRows)
private def box19941_24_gram278_run32 : Option (Grid 12) := box19941_24_gram278_run32Rows.map Grid.ofRows
private theorem box19941_24_gram278_run32_eq : (box19941_24_gram278_run0.bind (run row19941Orientation.signs 9 0x8694215364b021303210b6a7a630632060b4)) = box19941_24_gram278_run32 := by decide +kernel

private theorem box19941_24_gram278_run : box19941_24_gram277_left.bind (run row19941Orientation.signs 41 0x8694215364b021303210b6a7a630632060b42153605250b1b67184b064b06120b6a7a5b380a38173b07360526532a5b17081b671a0519541534150414031a630632043baa8b387b3a1b381b3a0b3b7a3a671) = box19941_24_gram278_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8694215364b021303210b6a7a630632060b42153605250b1b67184b064b06120b6a7a5b380a38173b07360526532a5b17081b671a0519541534150414031a630632043baa8b387b3a1b381b3a0b3b7a3a671 box19941_24_gram278_run0_eq (box19941_24_gram278_run32_eq)

private def box19941_24_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram278_run32 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram278_left : Option (Grid 12) := box19941_24_gram278_leftRows.map Grid.ofRows
private theorem box19941_24_gram278_left_eq : splitChild? row19941Orientation.signs box19941_24_gram278_run32 0 0 4 11 (37951765890127) false = box19941_24_gram278_left := by decide +kernel

private def box19941_24_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram278_run32 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram278_right : Option (Grid 12) := box19941_24_gram278_rightRows.map Grid.ofRows
private theorem box19941_24_gram278_right_eq : splitChild? row19941Orientation.signs box19941_24_gram278_run32 0 0 4 11 (37951765890127) true = box19941_24_gram278_right := by decide +kernel

private def box19941_24_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram278_left.bind (run row19941Orientation.signs 32 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b14351b341a3415341a5315431a031403164b0b680a13075ba74ba43baa5b4a3b4a1b4a0b460b48694b6546052653254b143b150b1b04184b064b0b68063203210))).map Grid.toRows)
private def box19941_24_gram279_run0 : Option (Grid 12) := box19941_24_gram279_run0Rows.map Grid.ofRows
private theorem box19941_24_gram279_run0_eq : (box19941_24_gram278_left.bind (run row19941Orientation.signs 32 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b14351b341a3415341a5315431a031403164b0b680a13075ba74ba43baa5b4a3b4a1b4a0b460b48694b6546052653254b143b150b1b04184b064b0b68063203210)) = box19941_24_gram279_run0 := by decide +kernel

private def box19941_24_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram279_run0.bind (run row19941Orientation.signs 16 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b1))).map Grid.toRows)
private def box19941_24_gram279_run32 : Option (Grid 12) := box19941_24_gram279_run32Rows.map Grid.ofRows
private theorem box19941_24_gram279_run32_eq : (box19941_24_gram279_run0.bind (run row19941Orientation.signs 16 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b1)) = box19941_24_gram279_run32 := by decide +kernel

private theorem box19941_24_gram279_run : box19941_24_gram278_left.bind (run row19941Orientation.signs 48 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b14351b341a3415341a5315431a031403164b0b680a13075ba74ba43baa5b4a3b4a1b4a0b460b48694b6546052653254b143b150b1b04184b064b0b68063203210) = box19941_24_gram279_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b14351b341a3415341a5315431a031403164b0b680a13075ba74ba43baa5b4a3b4a1b4a0b460b48694b6546052653254b143b150b1b04184b064b0b68063203210 box19941_24_gram279_run0_eq (box19941_24_gram279_run32_eq)

def box19941_24_gram279 : Tree 12 := .close 48 0x54204296928550b495749764b05485b385a375a374a382a3b0a3a253506240b14351b341a3415341a5315431a031403164b0b680a13075ba74ba43baa5b4a3b4a1b4a0b460b48694b6546052653254b143b150b1b04184b064b0b68063203210
private theorem box19941_24_gram279_checked : box19941_24_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram278_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram279_run (by decide +kernel)

private def box19941_24_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram278_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041403184b064b021306520321043bab6a760b4b7a3b0a380a3215360524351a051a341534150414031b680a63043baa5b4a1b460b48694653254b184b064b0b680))).map Grid.toRows)
private def box19941_24_gram280_run0 : Option (Grid 12) := box19941_24_gram280_run0Rows.map Grid.ofRows
private theorem box19941_24_gram280_run0_eq : (box19941_24_gram278_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041403184b064b021306520321043bab6a760b4b7a3b0a380a3215360524351a051a341534150414031b680a63043baa5b4a1b460b48694653254b184b064b0b680)) = box19941_24_gram280_run0 := by decide +kernel

private def box19941_24_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram280_run0.bind (run row19941Orientation.signs 30 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041))).map Grid.toRows)
private def box19941_24_gram280_run32 : Option (Grid 12) := box19941_24_gram280_run32Rows.map Grid.ofRows
private theorem box19941_24_gram280_run32_eq : (box19941_24_gram280_run0.bind (run row19941Orientation.signs 30 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041)) = box19941_24_gram280_run32 := by decide +kernel

private theorem box19941_24_gram280_run : box19941_24_gram278_right.bind (run row19941Orientation.signs 62 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041403184b064b021306520321043bab6a760b4b7a3b0a380a3215360524351a051a341534150414031b680a63043baa5b4a1b460b48694653254b184b064b0b680) = box19941_24_gram280_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041403184b064b021306520321043bab6a760b4b7a3b0a380a3215360524351a051a341534150414031b680a63043baa5b4a1b460b48694653254b184b064b0b680 box19941_24_gram280_run0_eq (box19941_24_gram280_run32_eq)

def box19941_24_gram280 : Tree 12 := .close 62 0x809480a3a063a65390626052653240b1b051534150419231403184b063b02130321043ba60b493849184b654b054a8b3215350626052a34153415041403184b064b021306520321043bab6a760b4b7a3b0a380a3215360524351a051a341534150414031b680a63043baa5b4a1b460b48694653254b184b064b0b680
private theorem box19941_24_gram280_checked : box19941_24_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram280_run (by decide +kernel)

def box19941_24_gram278 : Tree 12 := .split 41 0x8694215364b021303210b6a7a630632060b42153605250b1b67184b064b06120b6a7a5b380a38173b07360526532a5b17081b671a0519541534150414031a630632043baa8b387b3a1b381b3a0b3b7a3a671 4 11 (37951765890127) box19941_24_gram279 box19941_24_gram280
private theorem box19941_24_gram278_checked : box19941_24_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram277_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram278_run box19941_24_gram278_left_eq box19941_24_gram278_right_eq box19941_24_gram279_checked box19941_24_gram280_checked

private def box19941_24_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram277_right.bind (run row19941Orientation.signs 19 0x41baa1b5b4a5b1a5a5b354b353626532a5b15341321054baa1b521b5a5b3b253534143bab251))).map Grid.toRows)
private def box19941_24_gram281_run0 : Option (Grid 12) := box19941_24_gram281_run0Rows.map Grid.ofRows
private theorem box19941_24_gram281_run0_eq : (box19941_24_gram277_right.bind (run row19941Orientation.signs 19 0x41baa1b5b4a5b1a5a5b354b353626532a5b15341321054baa1b521b5a5b3b253534143bab251)) = box19941_24_gram281_run0 := by decide +kernel

private theorem box19941_24_gram281_run : box19941_24_gram277_right.bind (run row19941Orientation.signs 19 0x41baa1b5b4a5b1a5a5b354b353626532a5b15341321054baa1b521b5a5b3b253534143bab251) = box19941_24_gram281_run0 :=
  box19941_24_gram281_run0_eq

def box19941_24_gram281 : Tree 12 := .close 19 0x41baa1b5b4a5b1a5a5b354b353626532a5b15341321054baa1b521b5a5b3b253534143bab251
private theorem box19941_24_gram281_checked : box19941_24_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram277_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram281_run (by decide +kernel)

def box19941_24_gram277 : Tree 12 := .split 17 0xa0436052a341b0415041403165714351a0516120a5b4a1b4605254b150b1b051b041 3 11 (-106133392324147) box19941_24_gram278 box19941_24_gram281
private theorem box19941_24_gram277_checked : box19941_24_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram277_run box19941_24_gram277_left_eq box19941_24_gram277_right_eq box19941_24_gram278_checked box19941_24_gram281_checked

def box19941_24_gram271 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (83406183512805) box19941_24_gram272 box19941_24_gram277
theorem box19941_24_gram271_checked : box19941_24_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram271_run box19941_24_gram271_left_eq box19941_24_gram271_right_eq box19941_24_gram272_checked box19941_24_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
