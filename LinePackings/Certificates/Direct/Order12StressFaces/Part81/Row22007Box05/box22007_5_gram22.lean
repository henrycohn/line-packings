module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box05.Bounds

/-! # Gram checks for row 22007 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram4_right.bind (run row22007Orientation.signs 14 0x50212130742032102130321021306320321065425432432121303210))).map Grid.toRows)
private def box22007_5_gram22_run0 : Option (Grid 12) := box22007_5_gram22_run0Rows.map Grid.ofRows
private theorem box22007_5_gram22_run0_eq : (box22007_5_gram4_right.bind (run row22007Orientation.signs 14 0x50212130742032102130321021306320321065425432432121303210)) = box22007_5_gram22_run0 := by decide +kernel

private theorem box22007_5_gram22_run : box22007_5_gram4_right.bind (run row22007Orientation.signs 14 0x50212130742032102130321021306320321065425432432121303210) = box22007_5_gram22_run0 :=
  box22007_5_gram22_run0_eq

private def box22007_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram22_run0 0 0 0 7 (178630717342192) false).map Grid.toRows)
private def box22007_5_gram22_left : Option (Grid 12) := box22007_5_gram22_leftRows.map Grid.ofRows
private theorem box22007_5_gram22_left_eq : splitChild? row22007Orientation.signs box22007_5_gram22_run0 0 0 0 7 (178630717342192) false = box22007_5_gram22_left := by decide +kernel

private def box22007_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram22_run0 0 0 0 7 (178630717342192) true).map Grid.toRows)
private def box22007_5_gram22_right : Option (Grid 12) := box22007_5_gram22_rightRows.map Grid.ofRows
private theorem box22007_5_gram22_right_eq : splitChild? row22007Orientation.signs box22007_5_gram22_run0 0 0 0 7 (178630717342192) true = box22007_5_gram22_right := by decide +kernel

private def box22007_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_5_gram23_run0 : Option (Grid 12) := box22007_5_gram23_run0Rows.map Grid.ofRows
private theorem box22007_5_gram23_run0_eq : (box22007_5_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_5_gram23_run0 := by decide +kernel

private theorem box22007_5_gram23_run : box22007_5_gram22_left.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_5_gram23_run0 :=
  box22007_5_gram23_run0_eq

private def box22007_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram23_run0 0 0 0 7 (164943826723233) false).map Grid.toRows)
private def box22007_5_gram23_left : Option (Grid 12) := box22007_5_gram23_leftRows.map Grid.ofRows
private theorem box22007_5_gram23_left_eq : splitChild? row22007Orientation.signs box22007_5_gram23_run0 0 0 0 7 (164943826723233) false = box22007_5_gram23_left := by decide +kernel

private def box22007_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram23_run0 0 0 0 7 (164943826723233) true).map Grid.toRows)
private def box22007_5_gram23_right : Option (Grid 12) := box22007_5_gram23_rightRows.map Grid.ofRows
private theorem box22007_5_gram23_right_eq : splitChild? row22007Orientation.signs box22007_5_gram23_run0 0 0 0 7 (164943826723233) true = box22007_5_gram23_right := by decide +kernel

private def box22007_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram23_left.bind (run row22007Orientation.signs 8 0x42104062405154214260607240515421))).map Grid.toRows)
private def box22007_5_gram24_run0 : Option (Grid 12) := box22007_5_gram24_run0Rows.map Grid.ofRows
private theorem box22007_5_gram24_run0_eq : (box22007_5_gram23_left.bind (run row22007Orientation.signs 8 0x42104062405154214260607240515421)) = box22007_5_gram24_run0 := by decide +kernel

private theorem box22007_5_gram24_run : box22007_5_gram23_left.bind (run row22007Orientation.signs 8 0x42104062405154214260607240515421) = box22007_5_gram24_run0 :=
  box22007_5_gram24_run0_eq

def box22007_5_gram24 : Tree 12 := .close 8 0x42104062405154214260607240515421
private theorem box22007_5_gram24_checked : box22007_5_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram24_run (by decide +kernel)

private def box22007_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram23_right.bind (run row22007Orientation.signs 25 0x4276a674a7649460746091439043405154214321427694607460405154214276746063726072813282714051542173207120))).map Grid.toRows)
private def box22007_5_gram25_run0 : Option (Grid 12) := box22007_5_gram25_run0Rows.map Grid.ofRows
private theorem box22007_5_gram25_run0_eq : (box22007_5_gram23_right.bind (run row22007Orientation.signs 25 0x4276a674a7649460746091439043405154214321427694607460405154214276746063726072813282714051542173207120)) = box22007_5_gram25_run0 := by decide +kernel

private theorem box22007_5_gram25_run : box22007_5_gram23_right.bind (run row22007Orientation.signs 25 0x4276a674a7649460746091439043405154214321427694607460405154214276746063726072813282714051542173207120) = box22007_5_gram25_run0 :=
  box22007_5_gram25_run0_eq

private def box22007_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram25_run0 0 0 1 2 (90662951706337) false).map Grid.toRows)
private def box22007_5_gram25_left : Option (Grid 12) := box22007_5_gram25_leftRows.map Grid.ofRows
private theorem box22007_5_gram25_left_eq : splitChild? row22007Orientation.signs box22007_5_gram25_run0 0 0 1 2 (90662951706337) false = box22007_5_gram25_left := by decide +kernel

private def box22007_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram25_run0 0 0 1 2 (90662951706337) true).map Grid.toRows)
private def box22007_5_gram25_right : Option (Grid 12) := box22007_5_gram25_rightRows.map Grid.ofRows
private theorem box22007_5_gram25_right_eq : splitChild? row22007Orientation.signs box22007_5_gram25_run0 0 0 1 2 (90662951706337) true = box22007_5_gram25_right := by decide +kernel

private def box22007_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram25_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b5a5609560a940a640a086a68484939043a0428532843280329871867182714051954154214321946042606520a2877164914390438132827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_5_gram26_run0 : Option (Grid 12) := box22007_5_gram26_run0Rows.map Grid.ofRows
private theorem box22007_5_gram26_run0_eq : (box22007_5_gram25_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b5a5609560a940a640a086a68484939043a0428532843280329871867182714051954154214321946042606520a2877164914390438132827140515421532143215021712061203210)) = box22007_5_gram26_run0 := by decide +kernel

private def box22007_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram26_run0.bind (run row22007Orientation.signs 9 0x659095baa5b9a586a9b5a5609560a940a640))).map Grid.toRows)
private def box22007_5_gram26_run32 : Option (Grid 12) := box22007_5_gram26_run32Rows.map Grid.ofRows
private theorem box22007_5_gram26_run32_eq : (box22007_5_gram26_run0.bind (run row22007Orientation.signs 9 0x659095baa5b9a586a9b5a5609560a940a640)) = box22007_5_gram26_run32 := by decide +kernel

private theorem box22007_5_gram26_run : box22007_5_gram25_left.bind (run row22007Orientation.signs 41 0x659095baa5b9a586a9b5a5609560a940a640a086a68484939043a0428532843280329871867182714051954154214321946042606520a2877164914390438132827140515421532143215021712061203210) = box22007_5_gram26_run32 :=
  run_from_eq row22007Orientation.signs 32 9 0x659095baa5b9a586a9b5a5609560a940a640a086a68484939043a0428532843280329871867182714051954154214321946042606520a2877164914390438132827140515421532143215021712061203210 box22007_5_gram26_run0_eq (box22007_5_gram26_run32_eq)

def box22007_5_gram26 : Tree 12 := .close 41 0x659095baa5b9a586a9b5a5609560a940a640a086a68484939043a0428532843280329871867182714051954154214321946042606520a2877164914390438132827140515421532143215021712061203210
private theorem box22007_5_gram26_checked : box22007_5_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram26_run (by decide +kernel)

private def box22007_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram25_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a6402130652071203210a0868675a684a06484938073904365726372853275326532843281329871867182714051853182315421732153214321502121306320712061203210))).map Grid.toRows)
private def box22007_5_gram27_run0 : Option (Grid 12) := box22007_5_gram27_run0Rows.map Grid.ofRows
private theorem box22007_5_gram27_run0_eq : (box22007_5_gram25_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a6402130652071203210a0868675a684a06484938073904365726372853275326532843281329871867182714051853182315421732153214321502121306320712061203210)) = box22007_5_gram27_run0 := by decide +kernel

private def box22007_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram27_run0.bind (run row22007Orientation.signs 23 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a64021306520))).map Grid.toRows)
private def box22007_5_gram27_run32 : Option (Grid 12) := box22007_5_gram27_run32Rows.map Grid.ofRows
private theorem box22007_5_gram27_run32_eq : (box22007_5_gram27_run0.bind (run row22007Orientation.signs 23 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a64021306520)) = box22007_5_gram27_run32 := by decide +kernel

private theorem box22007_5_gram27_run : box22007_5_gram25_right.bind (run row22007Orientation.signs 55 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a6402130652071203210a0868675a684a06484938073904365726372853275326532843281329871867182714051853182315421732153214321502121306320712061203210) = box22007_5_gram27_run32 :=
  run_from_eq row22007Orientation.signs 32 23 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a6402130652071203210a0868675a684a06484938073904365726372853275326532843281329871867182714051853182315421732153214321502121306320712061203210 box22007_5_gram27_run0_eq (box22007_5_gram27_run32_eq)

def box22007_5_gram27 : Tree 12 := .close 55 0x95baa5b9a586a9b5867595738532753265328571827195415421732153219760a56094604260a940a6402130652071203210a0868675a684a06484938073904365726372853275326532843281329871867182714051853182315421732153214321502121306320712061203210
private theorem box22007_5_gram27_checked : box22007_5_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram27_run (by decide +kernel)

def box22007_5_gram25 : Tree 12 := .split 25 0x4276a674a7649460746091439043405154214321427694607460405154214276746063726072813282714051542173207120 1 2 (90662951706337) box22007_5_gram26 box22007_5_gram27
private theorem box22007_5_gram25_checked : box22007_5_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram25_run box22007_5_gram25_left_eq box22007_5_gram25_right_eq box22007_5_gram26_checked box22007_5_gram27_checked

def box22007_5_gram23 : Tree 12 := .split 3 0x867282717120 0 7 (164943826723233) box22007_5_gram24 box22007_5_gram25
private theorem box22007_5_gram23_checked : box22007_5_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box22007_5_gram23_run box22007_5_gram23_left_eq box22007_5_gram23_right_eq box22007_5_gram24_checked box22007_5_gram25_checked

private def box22007_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_5_gram28_run0 : Option (Grid 12) := box22007_5_gram28_run0Rows.map Grid.ofRows
private theorem box22007_5_gram28_run0_eq : (box22007_5_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_5_gram28_run0 := by decide +kernel

private theorem box22007_5_gram28_run : box22007_5_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_5_gram28_run0 :=
  box22007_5_gram28_run0_eq

private def box22007_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram28_run0 0 0 0 7 (192317607961151) false).map Grid.toRows)
private def box22007_5_gram28_left : Option (Grid 12) := box22007_5_gram28_leftRows.map Grid.ofRows
private theorem box22007_5_gram28_left_eq : splitChild? row22007Orientation.signs box22007_5_gram28_run0 0 0 0 7 (192317607961151) false = box22007_5_gram28_left := by decide +kernel

private def box22007_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram28_run0 0 0 0 7 (192317607961151) true).map Grid.toRows)
private def box22007_5_gram28_right : Option (Grid 12) := box22007_5_gram28_rightRows.map Grid.ofRows
private theorem box22007_5_gram28_right_eq : splitChild? row22007Orientation.signs box22007_5_gram28_run0 0 0 0 7 (192317607961151) true = box22007_5_gram28_right := by decide +kernel

private def box22007_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram28_left.bind (run row22007Orientation.signs 7 0x4276746040515421637260727320))).map Grid.toRows)
private def box22007_5_gram29_run0 : Option (Grid 12) := box22007_5_gram29_run0Rows.map Grid.ofRows
private theorem box22007_5_gram29_run0_eq : (box22007_5_gram28_left.bind (run row22007Orientation.signs 7 0x4276746040515421637260727320)) = box22007_5_gram29_run0 := by decide +kernel

private theorem box22007_5_gram29_run : box22007_5_gram28_left.bind (run row22007Orientation.signs 7 0x4276746040515421637260727320) = box22007_5_gram29_run0 :=
  box22007_5_gram29_run0_eq

private def box22007_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram29_run0 0 0 1 2 (90662951706337) false).map Grid.toRows)
private def box22007_5_gram29_left : Option (Grid 12) := box22007_5_gram29_leftRows.map Grid.ofRows
private theorem box22007_5_gram29_left_eq : splitChild? row22007Orientation.signs box22007_5_gram29_run0 0 0 1 2 (90662951706337) false = box22007_5_gram29_left := by decide +kernel

private def box22007_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram29_run0 0 0 1 2 (90662951706337) true).map Grid.toRows)
private def box22007_5_gram29_right : Option (Grid 12) := box22007_5_gram29_rightRows.map Grid.ofRows
private theorem box22007_5_gram29_right_eq : splitChild? row22007Orientation.signs box22007_5_gram29_run0 0 0 1 2 (90662951706337) true = box22007_5_gram29_right := by decide +kernel

private def box22007_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram29_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684a064904385328432813280328671827140515421432180219460746042606520a684904361728432813286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_5_gram30_run0 : Option (Grid 12) := box22007_5_gram30_run0Rows.map Grid.ofRows
private theorem box22007_5_gram30_run0_eq : (box22007_5_gram29_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684a064904385328432813280328671827140515421432180219460746042606520a684904361728432813286718271405154215321432150219460712061203210)) = box22007_5_gram30_run0 := by decide +kernel

private def box22007_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram30_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684))).map Grid.toRows)
private def box22007_5_gram30_run32 : Option (Grid 12) := box22007_5_gram30_run32Rows.map Grid.ofRows
private theorem box22007_5_gram30_run32_eq : (box22007_5_gram30_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684)) = box22007_5_gram30_run32 := by decide +kernel

private theorem box22007_5_gram30_run : box22007_5_gram29_left.bind (run row22007Orientation.signs 56 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684a064904385328432813280328671827140515421432180219460746042606520a684904361728432813286718271405154215321432150219460712061203210) = box22007_5_gram30_run32 :=
  run_from_eq row22007Orientation.signs 32 24 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684a064904385328432813280328671827140515421432180219460746042606520a684904361728432813286718271405154215321432150219460712061203210 box22007_5_gram30_run0_eq (box22007_5_gram30_run32_eq)

def box22007_5_gram30 : Tree 12 := .close 56 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a0659043432195609460a940a640a586a0864276a684a064904385328432813280328671827140515421432180219460746042606520a684904361728432813286718271405154215321432150219460712061203210
private theorem box22007_5_gram30_checked : box22007_5_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram30_run (by decide +kernel)

private def box22007_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram29_right.bind (run row22007Orientation.signs 32 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321432180215021946042602130712061203210a586a186a68491739043637261726532843281328671857182714051542173214321502194602130712061203210))).map Grid.toRows)
private def box22007_5_gram31_run0 : Option (Grid 12) := box22007_5_gram31_run0Rows.map Grid.ofRows
private theorem box22007_5_gram31_run0_eq : (box22007_5_gram29_right.bind (run row22007Orientation.signs 32 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321432180215021946042602130712061203210a586a186a68491739043637261726532843281328671857182714051542173214321502194602130712061203210)) = box22007_5_gram31_run0 := by decide +kernel

private def box22007_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram31_run0.bind (run row22007Orientation.signs 32 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321))).map Grid.toRows)
private def box22007_5_gram31_run32 : Option (Grid 12) := box22007_5_gram31_run32Rows.map Grid.ofRows
private theorem box22007_5_gram31_run32_eq : (box22007_5_gram31_run0.bind (run row22007Orientation.signs 32 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321)) = box22007_5_gram31_run32 := by decide +kernel

private def box22007_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram31_run32.bind (run row22007Orientation.signs 7 0x6590652095baa5b9a586a9b59043))).map Grid.toRows)
private def box22007_5_gram31_run64 : Option (Grid 12) := box22007_5_gram31_run64Rows.map Grid.ofRows
private theorem box22007_5_gram31_run64_eq : (box22007_5_gram31_run32.bind (run row22007Orientation.signs 7 0x6590652095baa5b9a586a9b59043)) = box22007_5_gram31_run64 := by decide +kernel

private theorem box22007_5_gram31_run : box22007_5_gram29_right.bind (run row22007Orientation.signs 71 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321432180215021946042602130712061203210a586a186a68491739043637261726532843281328671857182714051542173214321502194602130712061203210) = box22007_5_gram31_run64 :=
  run_from_eq row22007Orientation.signs 32 39 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321432180215021946042602130712061203210a586a186a68491739043637261726532843281328671857182714051542173214321502194602130712061203210 box22007_5_gram31_run0_eq (run_from_eq row22007Orientation.signs 32 7 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321 box22007_5_gram31_run32_eq (box22007_5_gram31_run64_eq))

def box22007_5_gram31 : Tree 12 := .close 71 0x6590652095baa5b9a586a9b59043853265328671827143215021a56095604260a940a64095402130652071203210a086a6848493904363726172653284328132987186718271a051405154215321432180215021946042602130712061203210a586a186a68491739043637261726532843281328671857182714051542173214321502194602130712061203210
private theorem box22007_5_gram31_checked : box22007_5_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram31_run (by decide +kernel)

def box22007_5_gram29 : Tree 12 := .split 7 0x4276746040515421637260727320 1 2 (90662951706337) box22007_5_gram30 box22007_5_gram31
private theorem box22007_5_gram29_checked : box22007_5_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box22007_5_gram29_run box22007_5_gram29_left_eq box22007_5_gram29_right_eq box22007_5_gram30_checked box22007_5_gram31_checked

private def box22007_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram28_right.bind (run row22007Orientation.signs 32 0x90439460904394609043946090439460427690434321746042764051946074605476753265325371405154767532653254325371432175325371753253717532537174606372607273207120))).map Grid.toRows)
private def box22007_5_gram32_run0 : Option (Grid 12) := box22007_5_gram32_run0Rows.map Grid.ofRows
private theorem box22007_5_gram32_run0_eq : (box22007_5_gram28_right.bind (run row22007Orientation.signs 32 0x90439460904394609043946090439460427690434321746042764051946074605476753265325371405154767532653254325371432175325371753253717532537174606372607273207120)) = box22007_5_gram32_run0 := by decide +kernel

private def box22007_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram32_run0.bind (run row22007Orientation.signs 6 0x904394609043946090439460))).map Grid.toRows)
private def box22007_5_gram32_run32 : Option (Grid 12) := box22007_5_gram32_run32Rows.map Grid.ofRows
private theorem box22007_5_gram32_run32_eq : (box22007_5_gram32_run0.bind (run row22007Orientation.signs 6 0x904394609043946090439460)) = box22007_5_gram32_run32 := by decide +kernel

private theorem box22007_5_gram32_run : box22007_5_gram28_right.bind (run row22007Orientation.signs 38 0x90439460904394609043946090439460427690434321746042764051946074605476753265325371405154767532653254325371432175325371753253717532537174606372607273207120) = box22007_5_gram32_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x90439460904394609043946090439460427690434321746042764051946074605476753265325371405154767532653254325371432175325371753253717532537174606372607273207120 box22007_5_gram32_run0_eq (box22007_5_gram32_run32_eq)

private def box22007_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram32_run32 0 0 1 2 (90662951706337) false).map Grid.toRows)
private def box22007_5_gram32_left : Option (Grid 12) := box22007_5_gram32_leftRows.map Grid.ofRows
private theorem box22007_5_gram32_left_eq : splitChild? row22007Orientation.signs box22007_5_gram32_run32 0 0 1 2 (90662951706337) false = box22007_5_gram32_left := by decide +kernel

private def box22007_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_5_gram32_run32 0 0 1 2 (90662951706337) true).map Grid.toRows)
private def box22007_5_gram32_right : Option (Grid 12) := box22007_5_gram32_rightRows.map Grid.ofRows
private theorem box22007_5_gram32_right_eq : splitChild? row22007Orientation.signs box22007_5_gram32_run32 0 0 1 2 (90662951706337) true = box22007_5_gram32_right := by decide +kernel

private def box22007_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram32_left.bind (run row22007Orientation.signs 32 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460a640a586a186a086a684a064a1549043853284328132803286718271802194606520a68490436172843281328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_5_gram33_run0 : Option (Grid 12) := box22007_5_gram33_run0Rows.map Grid.ofRows
private theorem box22007_5_gram33_run0_eq : (box22007_5_gram32_left.bind (run row22007Orientation.signs 32 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460a640a586a186a086a684a064a1549043853284328132803286718271802194606520a68490436172843281328671827140515421532143215021712061203210)) = box22007_5_gram33_run0 := by decide +kernel

private def box22007_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram33_run0.bind (run row22007Orientation.signs 20 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460))).map Grid.toRows)
private def box22007_5_gram33_run32 : Option (Grid 12) := box22007_5_gram33_run32Rows.map Grid.ofRows
private theorem box22007_5_gram33_run32_eq : (box22007_5_gram33_run0.bind (run row22007Orientation.signs 20 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460)) = box22007_5_gram33_run32 := by decide +kernel

private theorem box22007_5_gram33_run : box22007_5_gram32_left.bind (run row22007Orientation.signs 52 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460a640a586a186a086a684a064a1549043853284328132803286718271802194606520a68490436172843281328671827140515421532143215021712061203210) = box22007_5_gram33_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460a640a586a186a086a684a064a1549043853284328132803286718271802194606520a68490436172843281328671827140515421532143215021712061203210 box22007_5_gram33_run0_eq (box22007_5_gram33_run32_eq)

def box22007_5_gram33 : Tree 12 := .close 52 0x65a0659095baa5b9a586a086a9b5a065a5609560a940a640a086a0659043803286718271a0519460a640a586a186a086a684a064a1549043853284328132803286718271802194606520a68490436172843281328671827140515421532143215021712061203210
private theorem box22007_5_gram33_checked : box22007_5_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box22007_5_gram33_run (by decide +kernel)

private def box22007_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram32_right.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321432180215021946074604260213071203210a586a186a684a1549043637261728432813286718571827140517521542173214321502194602130712061203210))).map Grid.toRows)
private def box22007_5_gram34_run0 : Option (Grid 12) := box22007_5_gram34_run0Rows.map Grid.ofRows
private theorem box22007_5_gram34_run0_eq : (box22007_5_gram32_right.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321432180215021946074604260213071203210a586a186a684a1549043637261728432813286718571827140517521542173214321502194602130712061203210)) = box22007_5_gram34_run0 := by decide +kernel

private def box22007_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram34_run0.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321))).map Grid.toRows)
private def box22007_5_gram34_run32 : Option (Grid 12) := box22007_5_gram34_run32Rows.map Grid.ofRows
private theorem box22007_5_gram34_run32_eq : (box22007_5_gram34_run0.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321)) = box22007_5_gram34_run32 := by decide +kernel

private def box22007_5_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram34_run32.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b052853265328132803286718271405154217321))).map Grid.toRows)
private def box22007_5_gram34_run64 : Option (Grid 12) := box22007_5_gram34_run64Rows.map Grid.ofRows
private theorem box22007_5_gram34_run64_eq : (box22007_5_gram34_run32.bind (run row22007Orientation.signs 32 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b052853265328132803286718271405154217321)) = box22007_5_gram34_run64 := by decide +kernel

private def box22007_5_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_5_gram34_run64.bind (run row22007Orientation.signs 12 0xb094b05490839853803298718271405154215321502194b0))).map Grid.toRows)
private def box22007_5_gram34_run96 : Option (Grid 12) := box22007_5_gram34_run96Rows.map Grid.ofRows
private theorem box22007_5_gram34_run96_eq : (box22007_5_gram34_run64.bind (run row22007Orientation.signs 12 0xb094b05490839853803298718271405154215321502194b0)) = box22007_5_gram34_run96 := by decide +kernel

private theorem box22007_5_gram34_run : box22007_5_gram32_right.bind (run row22007Orientation.signs 108 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321432180215021946074604260213071203210a586a186a684a1549043637261728432813286718571827140517521542173214321502194602130712061203210) = box22007_5_gram34_run96 :=
  run_from_eq row22007Orientation.signs 32 76 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321432180215021946074604260213071203210a586a186a684a1549043637261728432813286718571827140517521542173214321502194602130712061203210 box22007_5_gram34_run0_eq (run_from_eq row22007Orientation.signs 32 44 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321 box22007_5_gram34_run32_eq (run_from_eq row22007Orientation.signs 32 12 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b052853265328132803286718271405154217321 box22007_5_gram34_run64_eq (box22007_5_gram34_run96_eq)))

def box22007_5_gram34 : Tree 12 := .close 108 0xb094b05490839853803298718271405154215321502194b0b4a0b4909460915021307120321095baa5b985a6a586a0864276a9b5b065a065b6939163904363726172b352b0528532653281328032867182714051542173215321432180215021956094607460a940a640213071203210a586a0864276b265a6849043637261728532653284328132803286718271a0514051542173215321432180215021946074604260213071203210a586a186a684a1549043637261728432813286718571827140517521542173214321502194602130712061203210
private theorem box22007_5_gram34_checked : box22007_5_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box22007_5_gram34_run (by decide +kernel)

def box22007_5_gram32 : Tree 12 := .split 38 0x90439460904394609043946090439460427690434321746042764051946074605476753265325371405154767532653254325371432175325371753253717532537174606372607273207120 1 2 (90662951706337) box22007_5_gram33 box22007_5_gram34
private theorem box22007_5_gram32_checked : box22007_5_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram32_run box22007_5_gram32_left_eq box22007_5_gram32_right_eq box22007_5_gram33_checked box22007_5_gram34_checked

def box22007_5_gram28 : Tree 12 := .split 3 0x863282717120 0 7 (192317607961151) box22007_5_gram29 box22007_5_gram32
private theorem box22007_5_gram28_checked : box22007_5_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram28_run box22007_5_gram28_left_eq box22007_5_gram28_right_eq box22007_5_gram29_checked box22007_5_gram32_checked

def box22007_5_gram22 : Tree 12 := .split 14 0x50212130742032102130321021306320321065425432432121303210 0 7 (178630717342192) box22007_5_gram23 box22007_5_gram28
theorem box22007_5_gram22_checked : box22007_5_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_5_gram22_run box22007_5_gram22_left_eq box22007_5_gram22_right_eq box22007_5_gram23_checked box22007_5_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
