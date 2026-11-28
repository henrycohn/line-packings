module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00.Bounds

/-! # Gram checks for row 27768 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_0_gram16_run : box27768_0_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_0_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_0_gram0_right

private def box27768_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram0_right 0 0 1 2 (81041265027343) false).map Grid.toRows)
private def box27768_0_gram16_left : Option (Grid 12) := box27768_0_gram16_leftRows.map Grid.ofRows
private theorem box27768_0_gram16_left_eq : splitChild? row27768Orientation.signs box27768_0_gram0_right 0 0 1 2 (81041265027343) false = box27768_0_gram16_left := by decide +kernel

private def box27768_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram0_right 0 0 1 2 (81041265027343) true).map Grid.toRows)
private def box27768_0_gram16_right : Option (Grid 12) := box27768_0_gram16_rightRows.map Grid.ofRows
private theorem box27768_0_gram16_right_eq : splitChild? row27768Orientation.signs box27768_0_gram0_right 0 0 1 2 (81041265027343) true = box27768_0_gram16_right := by decide +kernel

private def box27768_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram16_left.bind (run row27768Orientation.signs 6 0x827182a7925352a1a2713210))).map Grid.toRows)
private def box27768_0_gram17_run0 : Option (Grid 12) := box27768_0_gram17_run0Rows.map Grid.ofRows
private theorem box27768_0_gram17_run0_eq : (box27768_0_gram16_left.bind (run row27768Orientation.signs 6 0x827182a7925352a1a2713210)) = box27768_0_gram17_run0 := by decide +kernel

private theorem box27768_0_gram17_run : box27768_0_gram16_left.bind (run row27768Orientation.signs 6 0x827182a7925352a1a2713210) = box27768_0_gram17_run0 :=
  box27768_0_gram17_run0_eq

private def box27768_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram17_run0 0 0 0 5 (157739010438956) false).map Grid.toRows)
private def box27768_0_gram17_left : Option (Grid 12) := box27768_0_gram17_leftRows.map Grid.ofRows
private theorem box27768_0_gram17_left_eq : splitChild? row27768Orientation.signs box27768_0_gram17_run0 0 0 0 5 (157739010438956) false = box27768_0_gram17_left := by decide +kernel

private def box27768_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram17_run0 0 0 0 5 (157739010438956) true).map Grid.toRows)
private def box27768_0_gram17_right : Option (Grid 12) := box27768_0_gram17_rightRows.map Grid.ofRows
private theorem box27768_0_gram17_right_eq : splitChild? row27768Orientation.signs box27768_0_gram17_run0 0 0 0 5 (157739010438956) true = box27768_0_gram17_right := by decide +kernel

private def box27768_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram17_left.bind (run row27768Orientation.signs 4 0x4390435040515310))).map Grid.toRows)
private def box27768_0_gram18_run0 : Option (Grid 12) := box27768_0_gram18_run0Rows.map Grid.ofRows
private theorem box27768_0_gram18_run0_eq : (box27768_0_gram17_left.bind (run row27768Orientation.signs 4 0x4390435040515310)) = box27768_0_gram18_run0 := by decide +kernel

private theorem box27768_0_gram18_run : box27768_0_gram17_left.bind (run row27768Orientation.signs 4 0x4390435040515310) = box27768_0_gram18_run0 :=
  box27768_0_gram18_run0_eq

private def box27768_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram18_run0 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27768_0_gram18_left : Option (Grid 12) := box27768_0_gram18_leftRows.map Grid.ofRows
private theorem box27768_0_gram18_left_eq : splitChild? row27768Orientation.signs box27768_0_gram18_run0 0 0 1 2 (47325571550626) false = box27768_0_gram18_left := by decide +kernel

private def box27768_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram18_run0 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27768_0_gram18_right : Option (Grid 12) := box27768_0_gram18_rightRows.map Grid.ofRows
private theorem box27768_0_gram18_right_eq : splitChild? row27768Orientation.signs box27768_0_gram18_run0 0 0 1 2 (47325571550626) true = box27768_0_gram18_right := by decide +kernel

private def box27768_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram18_left.bind (run row27768Orientation.signs 32 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b684a5b26485934231a4908490a980864098306120a9536072764284323281a08170814231a321a02180218493a983a083983282a13281a2718271a32160219250))).map Grid.toRows)
private def box27768_0_gram19_run0 : Option (Grid 12) := box27768_0_gram19_run0Rows.map Grid.ofRows
private theorem box27768_0_gram19_run0_eq : (box27768_0_gram18_left.bind (run row27768Orientation.signs 32 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b684a5b26485934231a4908490a980864098306120a9536072764284323281a08170814231a321a02180218493a983a083983282a13281a2718271a32160219250)) = box27768_0_gram19_run0 := by decide +kernel

private def box27768_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram19_run0.bind (run row27768Orientation.signs 16 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b6))).map Grid.toRows)
private def box27768_0_gram19_run32 : Option (Grid 12) := box27768_0_gram19_run32Rows.map Grid.ofRows
private theorem box27768_0_gram19_run32_eq : (box27768_0_gram19_run0.bind (run row27768Orientation.signs 16 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b6)) = box27768_0_gram19_run32 := by decide +kernel

private theorem box27768_0_gram19_run : box27768_0_gram18_left.bind (run row27768Orientation.signs 48 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b684a5b26485934231a4908490a980864098306120a9536072764284323281a08170814231a321a02180218493a983a083983282a13281a2718271a32160219250) = box27768_0_gram19_run32 :=
  run_from_eq row27768Orientation.signs 32 16 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b684a5b26485934231a4908490a980864098306120a9536072764284323281a08170814231a321a02180218493a983a083983282a13281a2718271a32160219250 box27768_0_gram19_run0_eq (box27768_0_gram19_run32_eq)

private def box27768_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram19_run32 0 0 0 5 (134529856135711) false).map Grid.toRows)
private def box27768_0_gram19_left : Option (Grid 12) := box27768_0_gram19_leftRows.map Grid.ofRows
private theorem box27768_0_gram19_left_eq : splitChild? row27768Orientation.signs box27768_0_gram19_run32 0 0 0 5 (134529856135711) false = box27768_0_gram19_left := by decide +kernel

private def box27768_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram19_run32 0 0 0 5 (134529856135711) true).map Grid.toRows)
private def box27768_0_gram19_right : Option (Grid 12) := box27768_0_gram19_rightRows.map Grid.ofRows
private theorem box27768_0_gram19_right_eq : splitChild? row27768Orientation.signs box27768_0_gram19_run32 0 0 0 5 (134529856135711) true = box27768_0_gram19_right := by decide +kernel

private def box27768_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram19_left.bind (run row27768Orientation.signs 32 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b682b684a5b2648593905361826021a4809650984086409540421096b8618782b684a5b264a0548593905398324251405176216021925091506150954053105210))).map Grid.toRows)
private def box27768_0_gram20_run0 : Option (Grid 12) := box27768_0_gram20_run0Rows.map Grid.ofRows
private theorem box27768_0_gram20_run0_eq : (box27768_0_gram19_left.bind (run row27768Orientation.signs 32 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b682b684a5b2648593905361826021a4809650984086409540421096b8618782b684a5b264a0548593905398324251405176216021925091506150954053105210)) = box27768_0_gram20_run0 := by decide +kernel

private def box27768_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram20_run0.bind (run row27768Orientation.signs 28 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b6))).map Grid.toRows)
private def box27768_0_gram20_run32 : Option (Grid 12) := box27768_0_gram20_run32Rows.map Grid.ofRows
private theorem box27768_0_gram20_run32_eq : (box27768_0_gram20_run0.bind (run row27768Orientation.signs 28 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b6)) = box27768_0_gram20_run32 := by decide +kernel

private theorem box27768_0_gram20_run : box27768_0_gram19_left.bind (run row27768Orientation.signs 60 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b682b684a5b2648593905361826021a4809650984086409540421096b8618782b684a5b264a0548593905398324251405176216021925091506150954053105210) = box27768_0_gram20_run32 :=
  run_from_eq row27768Orientation.signs 32 28 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b682b684a5b2648593905361826021a4809650984086409540421096b8618782b684a5b264a0548593905398324251405176216021925091506150954053105210 box27768_0_gram20_run0_eq (box27768_0_gram20_run32_eq)

def box27768_0_gram20 : Tree 12 := .close 60 0x82b6b28686a5859382a1a6216150984086b996b898b6847686a560848593819361828472a62176218490965061509840954086b996b898b682b684a5b2648593905361826021a4809650984086409540421096b8618782b684a5b264a0548593905398324251405176216021925091506150954053105210
private theorem box27768_0_gram20_checked : box27768_0_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram20_run (by decide +kernel)

private def box27768_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram19_right.bind (run row27768Orientation.signs 24 0x98b696a586a58593a621a9806150984086b996b8618798b6847684a5a09585938671605176219650a450615095405310))).map Grid.toRows)
private def box27768_0_gram21_run0 : Option (Grid 12) := box27768_0_gram21_run0Rows.map Grid.ofRows
private theorem box27768_0_gram21_run0_eq : (box27768_0_gram19_right.bind (run row27768Orientation.signs 24 0x98b696a586a58593a621a9806150984086b996b8618798b6847684a5a09585938671605176219650a450615095405310)) = box27768_0_gram21_run0 := by decide +kernel

private theorem box27768_0_gram21_run : box27768_0_gram19_right.bind (run row27768Orientation.signs 24 0x98b696a586a58593a621a9806150984086b996b8618798b6847684a5a09585938671605176219650a450615095405310) = box27768_0_gram21_run0 :=
  box27768_0_gram21_run0_eq

def box27768_0_gram21 : Tree 12 := .close 24 0x98b696a586a58593a621a9806150984086b996b8618798b6847684a5a09585938671605176219650a450615095405310
private theorem box27768_0_gram21_checked : box27768_0_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram21_run (by decide +kernel)

def box27768_0_gram19 : Tree 12 := .split 48 0x61826021864096b882b684a561826021a480864082b684a56182a480864082b684a5b26485934231a4908490a980864098306120a9536072764284323281a08170814231a321a02180218493a983a083983282a13281a2718271a32160219250 0 5 (134529856135711) box27768_0_gram20 box27768_0_gram21
private theorem box27768_0_gram19_checked : box27768_0_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram19_run box27768_0_gram19_left_eq box27768_0_gram19_right_eq box27768_0_gram20_checked box27768_0_gram21_checked

private def box27768_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram18_right.bind (run row27768Orientation.signs 7 0xa321764252a1a271425163203210))).map Grid.toRows)
private def box27768_0_gram22_run0 : Option (Grid 12) := box27768_0_gram22_run0Rows.map Grid.ofRows
private theorem box27768_0_gram22_run0_eq : (box27768_0_gram18_right.bind (run row27768Orientation.signs 7 0xa321764252a1a271425163203210)) = box27768_0_gram22_run0 := by decide +kernel

private theorem box27768_0_gram22_run : box27768_0_gram18_right.bind (run row27768Orientation.signs 7 0xa321764252a1a271425163203210) = box27768_0_gram22_run0 :=
  box27768_0_gram22_run0_eq

private def box27768_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram22_run0 0 0 0 5 (134529856135711) false).map Grid.toRows)
private def box27768_0_gram22_left : Option (Grid 12) := box27768_0_gram22_leftRows.map Grid.ofRows
private theorem box27768_0_gram22_left_eq : splitChild? row27768Orientation.signs box27768_0_gram22_run0 0 0 0 5 (134529856135711) false = box27768_0_gram22_left := by decide +kernel

private def box27768_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram22_run0 0 0 0 5 (134529856135711) true).map Grid.toRows)
private def box27768_0_gram22_right : Option (Grid 12) := box27768_0_gram22_rightRows.map Grid.ofRows
private theorem box27768_0_gram22_right_eq : splitChild? row27768Orientation.signs box27768_0_gram22_run0 0 0 0 5 (134529856135711) true = box27768_0_gram22_right := by decide +kernel

private def box27768_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram22_left.bind (run row27768Orientation.signs 32 0x61876051762161506187605176216150618760517621615061879154905360517621615095406187905360517621615095406187905360517621615095406187905360517621615095406187605176216150618760517621618776216150905360524051915053105210))).map Grid.toRows)
private def box27768_0_gram23_run0 : Option (Grid 12) := box27768_0_gram23_run0Rows.map Grid.ofRows
private theorem box27768_0_gram23_run0_eq : (box27768_0_gram22_left.bind (run row27768Orientation.signs 32 0x61876051762161506187605176216150618760517621615061879154905360517621615095406187905360517621615095406187905360517621615095406187905360517621615095406187605176216150618760517621618776216150905360524051915053105210)) = box27768_0_gram23_run0 := by decide +kernel

private def box27768_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram23_run0.bind (run row27768Orientation.signs 21 0x618760517621615061876051762161506187605176216150618791549053605176216150954061879053))).map Grid.toRows)
private def box27768_0_gram23_run32 : Option (Grid 12) := box27768_0_gram23_run32Rows.map Grid.ofRows
private theorem box27768_0_gram23_run32_eq : (box27768_0_gram23_run0.bind (run row27768Orientation.signs 21 0x618760517621615061876051762161506187605176216150618791549053605176216150954061879053)) = box27768_0_gram23_run32 := by decide +kernel

private theorem box27768_0_gram23_run : box27768_0_gram22_left.bind (run row27768Orientation.signs 53 0x61876051762161506187605176216150618760517621615061879154905360517621615095406187905360517621615095406187905360517621615095406187905360517621615095406187605176216150618760517621618776216150905360524051915053105210) = box27768_0_gram23_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0x61876051762161506187605176216150618760517621615061879154905360517621615095406187905360517621615095406187905360517621615095406187905360517621615095406187605176216150618760517621618776216150905360524051915053105210 box27768_0_gram23_run0_eq (box27768_0_gram23_run32_eq)

private def box27768_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram23_run32 0 0 1 2 (64183418288984) false).map Grid.toRows)
private def box27768_0_gram23_left : Option (Grid 12) := box27768_0_gram23_leftRows.map Grid.ofRows
private theorem box27768_0_gram23_left_eq : splitChild? row27768Orientation.signs box27768_0_gram23_run32 0 0 1 2 (64183418288984) false = box27768_0_gram23_left := by decide +kernel

private def box27768_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram23_run32 0 0 1 2 (64183418288984) true).map Grid.toRows)
private def box27768_0_gram23_right : Option (Grid 12) := box27768_0_gram23_rightRows.map Grid.ofRows
private theorem box27768_0_gram23_right_eq : splitChild? row27768Orientation.signs box27768_0_gram23_run32 0 0 1 2 (64183418288984) true = box27768_0_gram23_right := by decide +kernel

private def box27768_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram23_left.bind (run row27768Orientation.signs 25 0x816281328261862186b996b8618798b682b686a5b26485936152983282a1a2719231a6217621965061509640521042103210))).map Grid.toRows)
private def box27768_0_gram24_run0 : Option (Grid 12) := box27768_0_gram24_run0Rows.map Grid.ofRows
private theorem box27768_0_gram24_run0_eq : (box27768_0_gram23_left.bind (run row27768Orientation.signs 25 0x816281328261862186b996b8618798b682b686a5b26485936152983282a1a2719231a6217621965061509640521042103210)) = box27768_0_gram24_run0 := by decide +kernel

private theorem box27768_0_gram24_run : box27768_0_gram23_left.bind (run row27768Orientation.signs 25 0x816281328261862186b996b8618798b682b686a5b26485936152983282a1a2719231a6217621965061509640521042103210) = box27768_0_gram24_run0 :=
  box27768_0_gram24_run0_eq

def box27768_0_gram24 : Tree 12 := .close 25 0x816281328261862186b996b8618798b682b686a5b26485936152983282a1a2719231a6217621965061509640521042103210
private theorem box27768_0_gram24_checked : box27768_0_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram24_run (by decide +kernel)

private def box27768_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram23_right.bind (run row27768Orientation.signs 18 0x409898b6847684a5a4758593753280328671762196506150604298324251923152103210))).map Grid.toRows)
private def box27768_0_gram25_run0 : Option (Grid 12) := box27768_0_gram25_run0Rows.map Grid.ofRows
private theorem box27768_0_gram25_run0_eq : (box27768_0_gram23_right.bind (run row27768Orientation.signs 18 0x409898b6847684a5a4758593753280328671762196506150604298324251923152103210)) = box27768_0_gram25_run0 := by decide +kernel

private theorem box27768_0_gram25_run : box27768_0_gram23_right.bind (run row27768Orientation.signs 18 0x409898b6847684a5a4758593753280328671762196506150604298324251923152103210) = box27768_0_gram25_run0 :=
  box27768_0_gram25_run0_eq

def box27768_0_gram25 : Tree 12 := .close 18 0x409898b6847684a5a4758593753280328671762196506150604298324251923152103210
private theorem box27768_0_gram25_checked : box27768_0_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram25_run (by decide +kernel)

def box27768_0_gram23 : Tree 12 := .split 53 0x61876051762161506187605176216150618760517621615061879154905360517621615095406187905360517621615095406187905360517621615095406187905360517621615095406187605176216150618760517621618776216150905360524051915053105210 1 2 (64183418288984) box27768_0_gram24 box27768_0_gram25
private theorem box27768_0_gram23_checked : box27768_0_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram23_run box27768_0_gram23_left_eq box27768_0_gram23_right_eq box27768_0_gram24_checked box27768_0_gram25_checked

private def box27768_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram22_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686717621964063404310905361526052983260514051923143509150954053105210))).map Grid.toRows)
private def box27768_0_gram26_run0 : Option (Grid 12) := box27768_0_gram26_run0Rows.map Grid.ofRows
private theorem box27768_0_gram26_run0_eq : (box27768_0_gram22_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686717621964063404310905361526052983260514051923143509150954053105210)) = box27768_0_gram26_run0 := by decide +kernel

private theorem box27768_0_gram26_run : box27768_0_gram22_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b686717621964063404310905361526052983260514051923143509150954053105210) = box27768_0_gram26_run0 :=
  box27768_0_gram26_run0_eq

def box27768_0_gram26 : Tree 12 := .close 22 0x63b996b8b3a8b39898b686717621964063404310905361526052983260514051923143509150954053105210
private theorem box27768_0_gram26_checked : box27768_0_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram26_run (by decide +kernel)

def box27768_0_gram22 : Tree 12 := .split 7 0xa321764252a1a271425163203210 0 5 (134529856135711) box27768_0_gram23 box27768_0_gram26
private theorem box27768_0_gram22_checked : box27768_0_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram22_run box27768_0_gram22_left_eq box27768_0_gram22_right_eq box27768_0_gram23_checked box27768_0_gram26_checked

def box27768_0_gram18 : Tree 12 := .split 4 0x4390435040515310 1 2 (47325571550626) box27768_0_gram19 box27768_0_gram22
private theorem box27768_0_gram18_checked : box27768_0_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram18_run box27768_0_gram18_left_eq box27768_0_gram18_right_eq box27768_0_gram19_checked box27768_0_gram22_checked

private def box27768_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram17_right.bind (run row27768Orientation.signs 3 0x4390a0514051))).map Grid.toRows)
private def box27768_0_gram27_run0 : Option (Grid 12) := box27768_0_gram27_run0Rows.map Grid.ofRows
private theorem box27768_0_gram27_run0_eq : (box27768_0_gram17_right.bind (run row27768Orientation.signs 3 0x4390a0514051)) = box27768_0_gram27_run0 := by decide +kernel

private theorem box27768_0_gram27_run : box27768_0_gram17_right.bind (run row27768Orientation.signs 3 0x4390a0514051) = box27768_0_gram27_run0 :=
  box27768_0_gram27_run0_eq

private def box27768_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram27_run0 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27768_0_gram27_left : Option (Grid 12) := box27768_0_gram27_leftRows.map Grid.ofRows
private theorem box27768_0_gram27_left_eq : splitChild? row27768Orientation.signs box27768_0_gram27_run0 0 0 1 2 (47325571550626) false = box27768_0_gram27_left := by decide +kernel

private def box27768_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_0_gram27_run0 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27768_0_gram27_right : Option (Grid 12) := box27768_0_gram27_rightRows.map Grid.ofRows
private theorem box27768_0_gram27_right_eq : splitChild? row27768Orientation.signs box27768_0_gram27_run0 0 0 1 2 (47325571550626) true = box27768_0_gram27_right := by decide +kernel

private def box27768_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram27_left.bind (run row27768Orientation.signs 32 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051762184a081a08490a980a180a45086409830612053108493607276429832843280a150a1a08170818021602192a0a983a083a953983282a1a2714231a3213210))).map Grid.toRows)
private def box27768_0_gram28_run0 : Option (Grid 12) := box27768_0_gram28_run0Rows.map Grid.ofRows
private theorem box27768_0_gram28_run0_eq : (box27768_0_gram27_left.bind (run row27768Orientation.signs 32 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051762184a081a08490a980a180a45086409830612053108493607276429832843280a150a1a08170818021602192a0a983a083a953983282a1a2714231a3213210)) = box27768_0_gram28_run0 := by decide +kernel

private def box27768_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram28_run0.bind (run row27768Orientation.signs 32 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051))).map Grid.toRows)
private def box27768_0_gram28_run32 : Option (Grid 12) := box27768_0_gram28_run32Rows.map Grid.ofRows
private theorem box27768_0_gram28_run32_eq : (box27768_0_gram28_run0.bind (run row27768Orientation.signs 32 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051)) = box27768_0_gram28_run32 := by decide +kernel

private def box27768_0_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram28_run32.bind (run row27768Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27768_0_gram28_run64 : Option (Grid 12) := box27768_0_gram28_run64Rows.map Grid.ofRows
private theorem box27768_0_gram28_run64_eq : (box27768_0_gram28_run32.bind (run row27768Orientation.signs 1 0x4098)) = box27768_0_gram28_run64 := by decide +kernel

private theorem box27768_0_gram28_run : box27768_0_gram27_left.bind (run row27768Orientation.signs 65 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051762184a081a08490a980a180a45086409830612053108493607276429832843280a150a1a08170818021602192a0a983a083a953983282a1a2714231a3213210) = box27768_0_gram28_run64 :=
  run_from_eq row27768Orientation.signs 32 33 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051762184a081a08490a980a180a45086409830612053108493607276429832843280a150a1a08170818021602192a0a983a083a953983282a1a2714231a3213210 box27768_0_gram28_run0_eq (run_from_eq row27768Orientation.signs 32 1 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051 box27768_0_gram28_run32_eq (box27768_0_gram28_run64_eq))

def box27768_0_gram28 : Tree 12 := .close 65 0x409898b6847696a58674876487a180a1a0514051a621762184a081a0a980a18061509830841096b850a86187a09560848593607287a180a1a0817081a271a0514051762184a081a08490a980a180a45086409830612053108493607276429832843280a150a1a08170818021602192a0a983a083a953983282a1a2714231a3213210
private theorem box27768_0_gram28_checked : box27768_0_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27768_0_gram28_run (by decide +kernel)

private def box27768_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram27_right.bind (run row27768Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27768_0_gram29_run0 : Option (Grid 12) := box27768_0_gram29_run0Rows.map Grid.ofRows
private theorem box27768_0_gram29_run0_eq : (box27768_0_gram27_right.bind (run row27768Orientation.signs 5 0x30414321425152103210)) = box27768_0_gram29_run0 := by decide +kernel

private theorem box27768_0_gram29_run : box27768_0_gram27_right.bind (run row27768Orientation.signs 5 0x30414321425152103210) = box27768_0_gram29_run0 :=
  box27768_0_gram29_run0_eq

def box27768_0_gram29 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27768_0_gram29_checked : box27768_0_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram29_run (by decide +kernel)

def box27768_0_gram27 : Tree 12 := .split 3 0x4390a0514051 1 2 (47325571550626) box27768_0_gram28 box27768_0_gram29
private theorem box27768_0_gram27_checked : box27768_0_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram27_run box27768_0_gram27_left_eq box27768_0_gram27_right_eq box27768_0_gram28_checked box27768_0_gram29_checked

def box27768_0_gram17 : Tree 12 := .split 6 0x827182a7925352a1a2713210 0 5 (157739010438956) box27768_0_gram18 box27768_0_gram27
private theorem box27768_0_gram17_checked : box27768_0_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27768_0_gram17_run box27768_0_gram17_left_eq box27768_0_gram17_right_eq box27768_0_gram18_checked box27768_0_gram27_checked

private def box27768_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_0_gram16_right.bind (run row27768Orientation.signs 32 0x6321321063b996b863b8b398618798b66152983282a152a18671a2517621964021305210321082a7925361527642604252a1a251425140515021213052103210))).map Grid.toRows)
private def box27768_0_gram30_run0 : Option (Grid 12) := box27768_0_gram30_run0Rows.map Grid.ofRows
private theorem box27768_0_gram30_run0_eq : (box27768_0_gram16_right.bind (run row27768Orientation.signs 32 0x6321321063b996b863b8b398618798b66152983282a152a18671a2517621964021305210321082a7925361527642604252a1a251425140515021213052103210)) = box27768_0_gram30_run0 := by decide +kernel

private theorem box27768_0_gram30_run : box27768_0_gram16_right.bind (run row27768Orientation.signs 32 0x6321321063b996b863b8b398618798b66152983282a152a18671a2517621964021305210321082a7925361527642604252a1a251425140515021213052103210) = box27768_0_gram30_run0 :=
  box27768_0_gram30_run0_eq

def box27768_0_gram30 : Tree 12 := .close 32 0x6321321063b996b863b8b398618798b66152983282a152a18671a2517621964021305210321082a7925361527642604252a1a251425140515021213052103210
private theorem box27768_0_gram30_checked : box27768_0_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27768_0_gram30_run (by decide +kernel)

def box27768_0_gram16 : Tree 12 := .split 0 0x0 1 2 (81041265027343) box27768_0_gram17 box27768_0_gram30
theorem box27768_0_gram16_checked : box27768_0_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_0_gram16_run box27768_0_gram16_left_eq box27768_0_gram16_right_eq box27768_0_gram17_checked box27768_0_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
