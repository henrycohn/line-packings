module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

/-! # Gram checks for row 27768 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_7_gram40_run : box27768_7_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram0_right

private def box27768_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_right 0 0 1 2 (86702370399419) false).map Grid.toRows)
private def box27768_7_gram40_left : Option (Grid 12) := box27768_7_gram40_leftRows.map Grid.ofRows
private theorem box27768_7_gram40_left_eq : splitChild? row27768Orientation.signs box27768_7_gram0_right 0 0 1 2 (86702370399419) false = box27768_7_gram40_left := by decide +kernel

private def box27768_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram0_right 0 0 1 2 (86702370399419) true).map Grid.toRows)
private def box27768_7_gram40_right : Option (Grid 12) := box27768_7_gram40_rightRows.map Grid.ofRows
private theorem box27768_7_gram40_right_eq : splitChild? row27768Orientation.signs box27768_7_gram0_right 0 0 1 2 (86702370399419) true = box27768_7_gram40_right := by decide +kernel

private theorem box27768_7_gram41_run : box27768_7_gram40_left.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram40_left :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram40_left

private def box27768_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram40_left 0 0 0 5 (161441581636485) false).map Grid.toRows)
private def box27768_7_gram41_left : Option (Grid 12) := box27768_7_gram41_leftRows.map Grid.ofRows
private theorem box27768_7_gram41_left_eq : splitChild? row27768Orientation.signs box27768_7_gram40_left 0 0 0 5 (161441581636485) false = box27768_7_gram41_left := by decide +kernel

private def box27768_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram40_left 0 0 0 5 (161441581636485) true).map Grid.toRows)
private def box27768_7_gram41_right : Option (Grid 12) := box27768_7_gram41_rightRows.map Grid.ofRows
private theorem box27768_7_gram41_right_eq : splitChild? row27768Orientation.signs box27768_7_gram40_left 0 0 0 5 (161441581636485) true = box27768_7_gram41_right := by decide +kernel

private def box27768_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram41_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_7_gram42_run0 : Option (Grid 12) := box27768_7_gram42_run0Rows.map Grid.ofRows
private theorem box27768_7_gram42_run0_eq : (box27768_7_gram41_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_7_gram42_run0 := by decide +kernel

private theorem box27768_7_gram42_run : box27768_7_gram41_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_7_gram42_run0 :=
  box27768_7_gram42_run0_eq

private def box27768_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram42_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27768_7_gram42_left : Option (Grid 12) := box27768_7_gram42_leftRows.map Grid.ofRows
private theorem box27768_7_gram42_left_eq : splitChild? row27768Orientation.signs box27768_7_gram42_run0 0 0 1 2 (53924485936099) false = box27768_7_gram42_left := by decide +kernel

private def box27768_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram42_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27768_7_gram42_right : Option (Grid 12) := box27768_7_gram42_rightRows.map Grid.ofRows
private theorem box27768_7_gram42_right_eq : splitChild? row27768Orientation.signs box27768_7_gram42_run0 0 0 1 2 (53924485936099) true = box27768_7_gram42_right := by decide +kernel

private def box27768_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram42_left.bind (run row27768Orientation.signs 3 0x82a182a7a271))).map Grid.toRows)
private def box27768_7_gram43_run0 : Option (Grid 12) := box27768_7_gram43_run0Rows.map Grid.ofRows
private theorem box27768_7_gram43_run0_eq : (box27768_7_gram42_left.bind (run row27768Orientation.signs 3 0x82a182a7a271)) = box27768_7_gram43_run0 := by decide +kernel

private theorem box27768_7_gram43_run : box27768_7_gram42_left.bind (run row27768Orientation.signs 3 0x82a182a7a271) = box27768_7_gram43_run0 :=
  box27768_7_gram43_run0_eq

private def box27768_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram43_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box27768_7_gram43_left : Option (Grid 12) := box27768_7_gram43_leftRows.map Grid.ofRows
private theorem box27768_7_gram43_left_eq : splitChild? row27768Orientation.signs box27768_7_gram43_run0 0 0 0 5 (138790687257739) false = box27768_7_gram43_left := by decide +kernel

private def box27768_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram43_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box27768_7_gram43_right : Option (Grid 12) := box27768_7_gram43_rightRows.map Grid.ofRows
private theorem box27768_7_gram43_right_eq : splitChild? row27768Orientation.signs box27768_7_gram43_run0 0 0 0 5 (138790687257739) true = box27768_7_gram43_right := by decide +kernel

private def box27768_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram43_left.bind (run row27768Orientation.signs 14 0xb5939253905395409053954073a240518431a3214350325053105210))).map Grid.toRows)
private def box27768_7_gram44_run0 : Option (Grid 12) := box27768_7_gram44_run0Rows.map Grid.ofRows
private theorem box27768_7_gram44_run0_eq : (box27768_7_gram43_left.bind (run row27768Orientation.signs 14 0xb5939253905395409053954073a240518431a3214350325053105210)) = box27768_7_gram44_run0 := by decide +kernel

private theorem box27768_7_gram44_run : box27768_7_gram43_left.bind (run row27768Orientation.signs 14 0xb5939253905395409053954073a240518431a3214350325053105210) = box27768_7_gram44_run0 :=
  box27768_7_gram44_run0_eq

private def box27768_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram44_run0 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27768_7_gram44_left : Option (Grid 12) := box27768_7_gram44_leftRows.map Grid.ofRows
private theorem box27768_7_gram44_left_eq : splitChild? row27768Orientation.signs box27768_7_gram44_run0 0 0 1 2 (37535543704439) false = box27768_7_gram44_left := by decide +kernel

private def box27768_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram44_run0 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27768_7_gram44_right : Option (Grid 12) := box27768_7_gram44_rightRows.map Grid.ofRows
private theorem box27768_7_gram44_right_eq : splitChild? row27768Orientation.signs box27768_7_gram44_run0 0 0 1 2 (37535543704439) true = box27768_7_gram44_right := by decide +kernel

private def box27768_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram44_left.bind (run row27768Orientation.signs 32 0xb490b480846086b996b8b098985385a284726072b06296408640983082b6b285708485a2847260727081872186218021849082b6b285b264859385a2647260529832813282a1a27142518621802192506120821052103210))).map Grid.toRows)
private def box27768_7_gram45_run0 : Option (Grid 12) := box27768_7_gram45_run0Rows.map Grid.ofRows
private theorem box27768_7_gram45_run0_eq : (box27768_7_gram44_left.bind (run row27768Orientation.signs 32 0xb490b480846086b996b8b098985385a284726072b06296408640983082b6b285708485a2847260727081872186218021849082b6b285b264859385a2647260529832813282a1a27142518621802192506120821052103210)) = box27768_7_gram45_run0 := by decide +kernel

private def box27768_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram45_run0.bind (run row27768Orientation.signs 12 0xb490b480846086b996b8b098985385a284726072b0629640))).map Grid.toRows)
private def box27768_7_gram45_run32 : Option (Grid 12) := box27768_7_gram45_run32Rows.map Grid.ofRows
private theorem box27768_7_gram45_run32_eq : (box27768_7_gram45_run0.bind (run row27768Orientation.signs 12 0xb490b480846086b996b8b098985385a284726072b0629640)) = box27768_7_gram45_run32 := by decide +kernel

private theorem box27768_7_gram45_run : box27768_7_gram44_left.bind (run row27768Orientation.signs 44 0xb490b480846086b996b8b098985385a284726072b06296408640983082b6b285708485a2847260727081872186218021849082b6b285b264859385a2647260529832813282a1a27142518621802192506120821052103210) = box27768_7_gram45_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0xb490b480846086b996b8b098985385a284726072b06296408640983082b6b285708485a2847260727081872186218021849082b6b285b264859385a2647260529832813282a1a27142518621802192506120821052103210 box27768_7_gram45_run0_eq (box27768_7_gram45_run32_eq)

def box27768_7_gram45 : Tree 12 := .close 44 0xb490b480846086b996b8b098985385a284726072b06296408640983082b6b285708485a2847260727081872186218021849082b6b285b264859385a2647260529832813282a1a27142518621802192506120821052103210
private theorem box27768_7_gram45_checked : box27768_7_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram45_run (by decide +kernel)

private def box27768_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram44_right.bind (run row27768Orientation.signs 10 0xb3a8b2646372764282a1a2714251a32173213210))).map Grid.toRows)
private def box27768_7_gram46_run0 : Option (Grid 12) := box27768_7_gram46_run0Rows.map Grid.ofRows
private theorem box27768_7_gram46_run0_eq : (box27768_7_gram44_right.bind (run row27768Orientation.signs 10 0xb3a8b2646372764282a1a2714251a32173213210)) = box27768_7_gram46_run0 := by decide +kernel

private theorem box27768_7_gram46_run : box27768_7_gram44_right.bind (run row27768Orientation.signs 10 0xb3a8b2646372764282a1a2714251a32173213210) = box27768_7_gram46_run0 :=
  box27768_7_gram46_run0_eq

private def box27768_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram46_run0 0 0 0 5 (127465240068366) false).map Grid.toRows)
private def box27768_7_gram46_left : Option (Grid 12) := box27768_7_gram46_leftRows.map Grid.ofRows
private theorem box27768_7_gram46_left_eq : splitChild? row27768Orientation.signs box27768_7_gram46_run0 0 0 0 5 (127465240068366) false = box27768_7_gram46_left := by decide +kernel

private def box27768_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram46_run0 0 0 0 5 (127465240068366) true).map Grid.toRows)
private def box27768_7_gram46_right : Option (Grid 12) := box27768_7_gram46_rightRows.map Grid.ofRows
private theorem box27768_7_gram46_right_eq : splitChild? row27768Orientation.signs box27768_7_gram46_run0 0 0 0 5 (127465240068366) true = box27768_7_gram46_right := by decide +kernel

private def box27768_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram46_left.bind (run row27768Orientation.signs 14 0x915496409540905391509540b2649053605242514051954053105210))).map Grid.toRows)
private def box27768_7_gram47_run0 : Option (Grid 12) := box27768_7_gram47_run0Rows.map Grid.ofRows
private theorem box27768_7_gram47_run0_eq : (box27768_7_gram46_left.bind (run row27768Orientation.signs 14 0x915496409540905391509540b2649053605242514051954053105210)) = box27768_7_gram47_run0 := by decide +kernel

private theorem box27768_7_gram47_run : box27768_7_gram46_left.bind (run row27768Orientation.signs 14 0x915496409540905391509540b2649053605242514051954053105210) = box27768_7_gram47_run0 :=
  box27768_7_gram47_run0_eq

private def box27768_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram47_run0 0 0 1 2 (45730014820269) false).map Grid.toRows)
private def box27768_7_gram47_left : Option (Grid 12) := box27768_7_gram47_leftRows.map Grid.ofRows
private theorem box27768_7_gram47_left_eq : splitChild? row27768Orientation.signs box27768_7_gram47_run0 0 0 1 2 (45730014820269) false = box27768_7_gram47_left := by decide +kernel

private def box27768_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram47_run0 0 0 1 2 (45730014820269) true).map Grid.toRows)
private def box27768_7_gram47_right : Option (Grid 12) := box27768_7_gram47_rightRows.map Grid.ofRows
private theorem box27768_7_gram47_right_eq : splitChild? row27768Orientation.signs box27768_7_gram47_run0 0 0 1 2 (45730014820269) true = box27768_7_gram47_right := by decide +kernel

private def box27768_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram47_left.bind (run row27768Orientation.signs 17 0xb3a8ba65b365b593b362b281a621a3216321b1626352615282a1a271821052103210))).map Grid.toRows)
private def box27768_7_gram48_run0 : Option (Grid 12) := box27768_7_gram48_run0Rows.map Grid.ofRows
private theorem box27768_7_gram48_run0_eq : (box27768_7_gram47_left.bind (run row27768Orientation.signs 17 0xb3a8ba65b365b593b362b281a621a3216321b1626352615282a1a271821052103210)) = box27768_7_gram48_run0 := by decide +kernel

private theorem box27768_7_gram48_run : box27768_7_gram47_left.bind (run row27768Orientation.signs 17 0xb3a8ba65b365b593b362b281a621a3216321b1626352615282a1a271821052103210) = box27768_7_gram48_run0 :=
  box27768_7_gram48_run0_eq

def box27768_7_gram48 : Tree 12 := .close 17 0xb3a8ba65b365b593b362b281a621a3216321b1626352615282a1a271821052103210
private theorem box27768_7_gram48_checked : box27768_7_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram48_run (by decide +kernel)

private def box27768_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram47_right.bind (run row27768Orientation.signs 32 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321b49084906450435086b996b898b682b686a571548593b083a6539653b492b162b0626352615260529832753282a1a27142519231a32173215321802152103210))).map Grid.toRows)
private def box27768_7_gram49_run0 : Option (Grid 12) := box27768_7_gram49_run0Rows.map Grid.ofRows
private theorem box27768_7_gram49_run0_eq : (box27768_7_gram47_right.bind (run row27768Orientation.signs 32 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321b49084906450435086b996b898b682b686a571548593b083a6539653b492b162b0626352615260529832753282a1a27142519231a32173215321802152103210)) = box27768_7_gram49_run0 := by decide +kernel

private def box27768_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram49_run0.bind (run row27768Orientation.signs 15 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321))).map Grid.toRows)
private def box27768_7_gram49_run32 : Option (Grid 12) := box27768_7_gram49_run32Rows.map Grid.ofRows
private theorem box27768_7_gram49_run32_eq : (box27768_7_gram49_run0.bind (run row27768Orientation.signs 15 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321)) = box27768_7_gram49_run32 := by decide +kernel

private theorem box27768_7_gram49_run : box27768_7_gram47_right.bind (run row27768Orientation.signs 47 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321b49084906450435086b996b898b682b686a571548593b083a6539653b492b162b0626352615260529832753282a1a27142519231a32173215321802152103210) = box27768_7_gram49_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321b49084906450435086b996b898b682b686a571548593b083a6539653b492b162b0626352615260529832753282a1a27142519231a32173215321802152103210 box27768_7_gram49_run0_eq (box27768_7_gram49_run32_eq)

def box27768_7_gram49 : Tree 12 := .close 47 0x326563b4b3846384b3648472b362b34287a182a1b281a271827182616321b49084906450435086b996b898b682b686a571548593b083a6539653b492b162b0626352615260529832753282a1a27142519231a32173215321802152103210
private theorem box27768_7_gram49_checked : box27768_7_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram49_run (by decide +kernel)

def box27768_7_gram47 : Tree 12 := .split 14 0x915496409540905391509540b2649053605242514051954053105210 1 2 (45730014820269) box27768_7_gram48 box27768_7_gram49
private theorem box27768_7_gram47_checked : box27768_7_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram47_run box27768_7_gram47_left_eq box27768_7_gram47_right_eq box27768_7_gram48_checked box27768_7_gram49_checked

private def box27768_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram46_right.bind (run row27768Orientation.signs 32 0x826186b996b8618798b686a585938193983287a182a1965086b996b898b6819390539832862196509250954096b898b682b686a5859390539832a6217621965092509150964095409053615260524051954053105210))).map Grid.toRows)
private def box27768_7_gram50_run0 : Option (Grid 12) := box27768_7_gram50_run0Rows.map Grid.ofRows
private theorem box27768_7_gram50_run0_eq : (box27768_7_gram46_right.bind (run row27768Orientation.signs 32 0x826186b996b8618798b686a585938193983287a182a1965086b996b898b6819390539832862196509250954096b898b682b686a5859390539832a6217621965092509150964095409053615260524051954053105210)) = box27768_7_gram50_run0 := by decide +kernel

private def box27768_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram50_run0.bind (run row27768Orientation.signs 11 0x826186b996b8618798b686a585938193983287a182a1))).map Grid.toRows)
private def box27768_7_gram50_run32 : Option (Grid 12) := box27768_7_gram50_run32Rows.map Grid.ofRows
private theorem box27768_7_gram50_run32_eq : (box27768_7_gram50_run0.bind (run row27768Orientation.signs 11 0x826186b996b8618798b686a585938193983287a182a1)) = box27768_7_gram50_run32 := by decide +kernel

private theorem box27768_7_gram50_run : box27768_7_gram46_right.bind (run row27768Orientation.signs 43 0x826186b996b8618798b686a585938193983287a182a1965086b996b898b6819390539832862196509250954096b898b682b686a5859390539832a6217621965092509150964095409053615260524051954053105210) = box27768_7_gram50_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x826186b996b8618798b686a585938193983287a182a1965086b996b898b6819390539832862196509250954096b898b682b686a5859390539832a6217621965092509150964095409053615260524051954053105210 box27768_7_gram50_run0_eq (box27768_7_gram50_run32_eq)

def box27768_7_gram50 : Tree 12 := .close 43 0x826186b996b8618798b686a585938193983287a182a1965086b996b898b6819390539832862196509250954096b898b682b686a5859390539832a6217621965092509150964095409053615260524051954053105210
private theorem box27768_7_gram50_checked : box27768_7_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram50_run (by decide +kernel)

def box27768_7_gram46 : Tree 12 := .split 10 0xb3a8b2646372764282a1a2714251a32173213210 0 5 (127465240068366) box27768_7_gram47 box27768_7_gram50
private theorem box27768_7_gram46_checked : box27768_7_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram46_run box27768_7_gram46_left_eq box27768_7_gram46_right_eq box27768_7_gram47_checked box27768_7_gram50_checked

def box27768_7_gram44 : Tree 12 := .split 14 0xb5939253905395409053954073a240518431a3214350325053105210 1 2 (37535543704439) box27768_7_gram45 box27768_7_gram46
private theorem box27768_7_gram44_checked : box27768_7_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram44_run box27768_7_gram44_left_eq box27768_7_gram44_right_eq box27768_7_gram45_checked box27768_7_gram46_checked

private def box27768_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram43_right.bind (run row27768Orientation.signs 32 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b264905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109043504353414031439090434390431090534051435095405310))).map Grid.toRows)
private def box27768_7_gram51_run0 : Option (Grid 12) := box27768_7_gram51_run0Rows.map Grid.ofRows
private theorem box27768_7_gram51_run0_eq : (box27768_7_gram43_right.bind (run row27768Orientation.signs 32 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b264905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109043504353414031439090434390431090534051435095405310)) = box27768_7_gram51_run0 := by decide +kernel

private def box27768_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram51_run0.bind (run row27768Orientation.signs 32 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b2649053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053))).map Grid.toRows)
private def box27768_7_gram51_run32 : Option (Grid 12) := box27768_7_gram51_run32Rows.map Grid.ofRows
private theorem box27768_7_gram51_run32_eq : (box27768_7_gram51_run0.bind (run row27768Orientation.signs 32 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b2649053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053)) = box27768_7_gram51_run32 := by decide +kernel

private def box27768_7_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram51_run32.bind (run row27768Orientation.signs 20 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341))).map Grid.toRows)
private def box27768_7_gram51_run64 : Option (Grid 12) := box27768_7_gram51_run64Rows.map Grid.ofRows
private theorem box27768_7_gram51_run64_eq : (box27768_7_gram51_run32.bind (run row27768Orientation.signs 20 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341)) = box27768_7_gram51_run64 := by decide +kernel

private theorem box27768_7_gram51_run : box27768_7_gram43_right.bind (run row27768Orientation.signs 84 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b264905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109043504353414031439090434390431090534051435095405310) = box27768_7_gram51_run64 :=
  run_from_eq row27768Orientation.signs 32 52 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b264905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109043504353414031439090434390431090534051435095405310 box27768_7_gram51_run0_eq (run_from_eq row27768Orientation.signs 32 20 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b2649053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053 box27768_7_gram51_run32_eq (box27768_7_gram51_run64_eq))

private def box27768_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram51_run64 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27768_7_gram51_left : Option (Grid 12) := box27768_7_gram51_leftRows.map Grid.ofRows
private theorem box27768_7_gram51_left_eq : splitChild? row27768Orientation.signs box27768_7_gram51_run64 0 0 1 2 (37535543704439) false = box27768_7_gram51_left := by decide +kernel

private def box27768_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram51_run64 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27768_7_gram51_right : Option (Grid 12) := box27768_7_gram51_rightRows.map Grid.ofRows
private theorem box27768_7_gram51_right_eq : splitChild? row27768Orientation.signs box27768_7_gram51_run64 0 0 1 2 (37535543704439) true = box27768_7_gram51_right := by decide +kernel

private def box27768_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram51_left.bind (run row27768Orientation.signs 32 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210421086b9b3a8b1945094b264905398439143b1626152605298328432813282a1a271405153418431a32143909650925032509540531043108210521042103210))).map Grid.toRows)
private def box27768_7_gram52_run0 : Option (Grid 12) := box27768_7_gram52_run0Rows.map Grid.ofRows
private theorem box27768_7_gram52_run0_eq : (box27768_7_gram51_left.bind (run row27768Orientation.signs 32 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210421086b9b3a8b1945094b264905398439143b1626152605298328432813282a1a271405153418431a32143909650925032509540531043108210521042103210)) = box27768_7_gram52_run0 := by decide +kernel

private def box27768_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram52_run0.bind (run row27768Orientation.signs 22 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210))).map Grid.toRows)
private def box27768_7_gram52_run32 : Option (Grid 12) := box27768_7_gram52_run32Rows.map Grid.ofRows
private theorem box27768_7_gram52_run32_eq : (box27768_7_gram52_run0.bind (run row27768Orientation.signs 22 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210)) = box27768_7_gram52_run32 := by decide +kernel

private theorem box27768_7_gram52_run : box27768_7_gram51_left.bind (run row27768Orientation.signs 54 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210421086b9b3a8b1945094b264905398439143b1626152605298328432813282a1a271405153418431a32143909650925032509540531043108210521042103210) = box27768_7_gram52_run32 :=
  run_from_eq row27768Orientation.signs 32 22 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210421086b9b3a8b1945094b264905398439143b1626152605298328432813282a1a271405153418431a32143909650925032509540531043108210521042103210 box27768_7_gram52_run0_eq (box27768_7_gram52_run32_eq)

def box27768_7_gram52 : Tree 12 := .close 54 0x92b8b29898b682b6b285b593859398438432b281534186215390439096509250325061509640954043105210421086b9b3a8b1945094b264905398439143b1626152605298328432813282a1a271405153418431a32143909650925032509540531043108210521042103210
private theorem box27768_7_gram52_checked : box27768_7_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram52_run (by decide +kernel)

private def box27768_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram51_right.bind (run row27768Orientation.signs 32 0x409898b686a584a5859384939843804390515341a62198a084a053904390965095404310a0955094a954a983a083a953905380436152605260429832a432843282a1a27142514051534184314231a3214390925095405310431052103210))).map Grid.toRows)
private def box27768_7_gram53_run0 : Option (Grid 12) := box27768_7_gram53_run0Rows.map Grid.ofRows
private theorem box27768_7_gram53_run0_eq : (box27768_7_gram51_right.bind (run row27768Orientation.signs 32 0x409898b686a584a5859384939843804390515341a62198a084a053904390965095404310a0955094a954a983a083a953905380436152605260429832a432843282a1a27142514051534184314231a3214390925095405310431052103210)) = box27768_7_gram53_run0 := by decide +kernel

private def box27768_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram53_run0.bind (run row27768Orientation.signs 15 0x409898b686a584a5859384939843804390515341a62198a084a053904390))).map Grid.toRows)
private def box27768_7_gram53_run32 : Option (Grid 12) := box27768_7_gram53_run32Rows.map Grid.ofRows
private theorem box27768_7_gram53_run32_eq : (box27768_7_gram53_run0.bind (run row27768Orientation.signs 15 0x409898b686a584a5859384939843804390515341a62198a084a053904390)) = box27768_7_gram53_run32 := by decide +kernel

private theorem box27768_7_gram53_run : box27768_7_gram51_right.bind (run row27768Orientation.signs 47 0x409898b686a584a5859384939843804390515341a62198a084a053904390965095404310a0955094a954a983a083a953905380436152605260429832a432843282a1a27142514051534184314231a3214390925095405310431052103210) = box27768_7_gram53_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x409898b686a584a5859384939843804390515341a62198a084a053904390965095404310a0955094a954a983a083a953905380436152605260429832a432843282a1a27142514051534184314231a3214390925095405310431052103210 box27768_7_gram53_run0_eq (box27768_7_gram53_run32_eq)

def box27768_7_gram53 : Tree 12 := .close 47 0x409898b686a584a5859384939843804390515341a62198a084a053904390965095404310a0955094a954a983a083a953905380436152605260429832a432843282a1a27142514051534184314231a3214390925095405310431052103210
private theorem box27768_7_gram53_checked : box27768_7_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram53_run (by decide +kernel)

def box27768_7_gram51 : Tree 12 := .split 84 0x50949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043105094b264905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109043504353414031439090434390431090534051435095405310 1 2 (37535543704439) box27768_7_gram52 box27768_7_gram53
private theorem box27768_7_gram51_checked : box27768_7_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram51_run box27768_7_gram51_left_eq box27768_7_gram51_right_eq box27768_7_gram52_checked box27768_7_gram53_checked

def box27768_7_gram43 : Tree 12 := .split 3 0x82a182a7a271 0 5 (138790687257739) box27768_7_gram44 box27768_7_gram51
private theorem box27768_7_gram43_checked : box27768_7_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram43_run box27768_7_gram43_left_eq box27768_7_gram43_right_eq box27768_7_gram44_checked box27768_7_gram51_checked

private def box27768_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram42_right.bind (run row27768Orientation.signs 13 0xa47563727532732173a2a32182a7764252a1a271a25152103210))).map Grid.toRows)
private def box27768_7_gram54_run0 : Option (Grid 12) := box27768_7_gram54_run0Rows.map Grid.ofRows
private theorem box27768_7_gram54_run0_eq : (box27768_7_gram42_right.bind (run row27768Orientation.signs 13 0xa47563727532732173a2a32182a7764252a1a271a25152103210)) = box27768_7_gram54_run0 := by decide +kernel

private theorem box27768_7_gram54_run : box27768_7_gram42_right.bind (run row27768Orientation.signs 13 0xa47563727532732173a2a32182a7764252a1a271a25152103210) = box27768_7_gram54_run0 :=
  box27768_7_gram54_run0_eq

private def box27768_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram54_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box27768_7_gram54_left : Option (Grid 12) := box27768_7_gram54_leftRows.map Grid.ofRows
private theorem box27768_7_gram54_left_eq : splitChild? row27768Orientation.signs box27768_7_gram54_run0 0 0 0 5 (138790687257739) false = box27768_7_gram54_left := by decide +kernel

private def box27768_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram54_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box27768_7_gram54_right : Option (Grid 12) := box27768_7_gram54_rightRows.map Grid.ofRows
private theorem box27768_7_gram54_right_eq : splitChild? row27768Orientation.signs box27768_7_gram54_run0 0 0 0 5 (138790687257739) true = box27768_7_gram54_right := by decide +kernel

private def box27768_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram54_left.bind (run row27768Orientation.signs 7 0x9253905395409053405191505310))).map Grid.toRows)
private def box27768_7_gram55_run0 : Option (Grid 12) := box27768_7_gram55_run0Rows.map Grid.ofRows
private theorem box27768_7_gram55_run0_eq : (box27768_7_gram54_left.bind (run row27768Orientation.signs 7 0x9253905395409053405191505310)) = box27768_7_gram55_run0 := by decide +kernel

private theorem box27768_7_gram55_run : box27768_7_gram54_left.bind (run row27768Orientation.signs 7 0x9253905395409053405191505310) = box27768_7_gram55_run0 :=
  box27768_7_gram55_run0_eq

private def box27768_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram55_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27768_7_gram55_left : Option (Grid 12) := box27768_7_gram55_leftRows.map Grid.ofRows
private theorem box27768_7_gram55_left_eq : splitChild? row27768Orientation.signs box27768_7_gram55_run0 0 0 1 2 (70313428167759) false = box27768_7_gram55_left := by decide +kernel

private def box27768_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram55_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27768_7_gram55_right : Option (Grid 12) := box27768_7_gram55_rightRows.map Grid.ofRows
private theorem box27768_7_gram55_right_eq : splitChild? row27768Orientation.signs box27768_7_gram55_run0 0 0 1 2 (70313428167759) true = box27768_7_gram55_right := by decide +kernel

private def box27768_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram55_left.bind (run row27768Orientation.signs 3 0x82a1a2713210))).map Grid.toRows)
private def box27768_7_gram56_run0 : Option (Grid 12) := box27768_7_gram56_run0Rows.map Grid.ofRows
private theorem box27768_7_gram56_run0_eq : (box27768_7_gram55_left.bind (run row27768Orientation.signs 3 0x82a1a2713210)) = box27768_7_gram56_run0 := by decide +kernel

private theorem box27768_7_gram56_run : box27768_7_gram55_left.bind (run row27768Orientation.signs 3 0x82a1a2713210) = box27768_7_gram56_run0 :=
  box27768_7_gram56_run0_eq

private def box27768_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram56_run0 0 0 0 5 (127465240068366) false).map Grid.toRows)
private def box27768_7_gram56_left : Option (Grid 12) := box27768_7_gram56_leftRows.map Grid.ofRows
private theorem box27768_7_gram56_left_eq : splitChild? row27768Orientation.signs box27768_7_gram56_run0 0 0 0 5 (127465240068366) false = box27768_7_gram56_left := by decide +kernel

private def box27768_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram56_run0 0 0 0 5 (127465240068366) true).map Grid.toRows)
private def box27768_7_gram56_right : Option (Grid 12) := box27768_7_gram56_rightRows.map Grid.ofRows
private theorem box27768_7_gram56_right_eq : splitChild? row27768Orientation.signs box27768_7_gram56_run0 0 0 0 5 (127465240068366) true = box27768_7_gram56_right := by decide +kernel

private def box27768_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram56_left.bind (run row27768Orientation.signs 19 0x81628132826186b996b898b682b698328671923176219650b264905361526052425153105210))).map Grid.toRows)
private def box27768_7_gram57_run0 : Option (Grid 12) := box27768_7_gram57_run0Rows.map Grid.ofRows
private theorem box27768_7_gram57_run0_eq : (box27768_7_gram56_left.bind (run row27768Orientation.signs 19 0x81628132826186b996b898b682b698328671923176219650b264905361526052425153105210)) = box27768_7_gram57_run0 := by decide +kernel

private theorem box27768_7_gram57_run : box27768_7_gram56_left.bind (run row27768Orientation.signs 19 0x81628132826186b996b898b682b698328671923176219650b264905361526052425153105210) = box27768_7_gram57_run0 :=
  box27768_7_gram57_run0_eq

def box27768_7_gram57 : Tree 12 := .close 19 0x81628132826186b996b898b682b698328671923176219650b264905361526052425153105210
private theorem box27768_7_gram57_checked : box27768_7_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram57_run (by decide +kernel)

private def box27768_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram56_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286719231762196509640905361526052954053105210))).map Grid.toRows)
private def box27768_7_gram58_run0 : Option (Grid 12) := box27768_7_gram58_run0Rows.map Grid.ofRows
private theorem box27768_7_gram58_run0_eq : (box27768_7_gram56_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286719231762196509640905361526052954053105210)) = box27768_7_gram58_run0 := by decide +kernel

private theorem box27768_7_gram58_run : box27768_7_gram56_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286719231762196509640905361526052954053105210) = box27768_7_gram58_run0 :=
  box27768_7_gram58_run0_eq

def box27768_7_gram58 : Tree 12 := .close 15 0x86b996b898b6983286719231762196509640905361526052954053105210
private theorem box27768_7_gram58_checked : box27768_7_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram58_run (by decide +kernel)

def box27768_7_gram56 : Tree 12 := .split 3 0x82a1a2713210 0 5 (127465240068366) box27768_7_gram57 box27768_7_gram58
private theorem box27768_7_gram56_checked : box27768_7_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram56_run box27768_7_gram56_left_eq box27768_7_gram56_right_eq box27768_7_gram57_checked box27768_7_gram58_checked

private def box27768_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram55_right.bind (run row27768Orientation.signs 32 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b6715482739832753287a175a1867176217321964096b898b6715482739832753287a175a18671827176217321602196407154635261526052753252a19231732152103210))).map Grid.toRows)
private def box27768_7_gram59_run0 : Option (Grid 12) := box27768_7_gram59_run0Rows.map Grid.ofRows
private theorem box27768_7_gram59_run0_eq : (box27768_7_gram55_right.bind (run row27768Orientation.signs 32 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b6715482739832753287a175a1867176217321964096b898b6715482739832753287a175a18671827176217321602196407154635261526052753252a19231732152103210)) = box27768_7_gram59_run0 := by decide +kernel

private def box27768_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram59_run0.bind (run row27768Orientation.signs 32 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b671548273))).map Grid.toRows)
private def box27768_7_gram59_run32 : Option (Grid 12) := box27768_7_gram59_run32Rows.map Grid.ofRows
private theorem box27768_7_gram59_run32_eq : (box27768_7_gram59_run0.bind (run row27768Orientation.signs 32 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b671548273)) = box27768_7_gram59_run32 := by decide +kernel

private theorem box27768_7_gram59_run : box27768_7_gram55_right.bind (run row27768Orientation.signs 64 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b6715482739832753287a175a1867176217321964096b898b6715482739832753287a175a18671827176217321602196407154635261526052753252a19231732152103210) = box27768_7_gram59_run32 :=
  run_from_eq row27768Orientation.signs 32 32 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b6715482739832753287a175a1867176217321964096b898b6715482739832753287a175a18671827176217321602196407154635261526052753252a19231732152103210 box27768_7_gram59_run0_eq (box27768_7_gram59_run32_eq)

def box27768_7_gram59 : Tree 12 := .close 64 0x105353626387763287a1732186b963b996b8b39898b686b996b898b698328671762196b898b6715482739832753287a175a186717621732196b898b6715482739832753287a175a1867176217321964096b898b6715482739832753287a175a18671827176217321602196407154635261526052753252a19231732152103210
private theorem box27768_7_gram59_checked : box27768_7_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram59_run (by decide +kernel)

def box27768_7_gram55 : Tree 12 := .split 7 0x9253905395409053405191505310 1 2 (70313428167759) box27768_7_gram56 box27768_7_gram59
private theorem box27768_7_gram55_checked : box27768_7_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram55_run box27768_7_gram55_left_eq box27768_7_gram55_right_eq box27768_7_gram56_checked box27768_7_gram59_checked

private def box27768_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram54_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a0439095404310a095a47590438043753240314390954084a5a974975473549543904385715341a02143904310a475a0427532a032803282a1a25142514051435053105210))).map Grid.toRows)
private def box27768_7_gram60_run0 : Option (Grid 12) := box27768_7_gram60_run0Rows.map Grid.ofRows
private theorem box27768_7_gram60_run0_eq : (box27768_7_gram54_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a0439095404310a095a47590438043753240314390954084a5a974975473549543904385715341a02143904310a475a0427532a032803282a1a25142514051435053105210)) = box27768_7_gram60_run0 := by decide +kernel

private def box27768_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram60_run0.bind (run row27768Orientation.signs 21 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a043909540))).map Grid.toRows)
private def box27768_7_gram60_run32 : Option (Grid 12) := box27768_7_gram60_run32Rows.map Grid.ofRows
private theorem box27768_7_gram60_run32_eq : (box27768_7_gram60_run0.bind (run row27768Orientation.signs 21 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a043909540)) = box27768_7_gram60_run32 := by decide +kernel

private theorem box27768_7_gram60_run : box27768_7_gram54_right.bind (run row27768Orientation.signs 53 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a0439095404310a095a47590438043753240314390954084a5a974975473549543904385715341a02143904310a475a0427532a032803282a1a25142514051435053105210) = box27768_7_gram60_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a0439095404310a095a47590438043753240314390954084a5a974975473549543904385715341a02143904310a475a0427532a032803282a1a25142514051435053105210 box27768_7_gram60_run0_eq (box27768_7_gram60_run32_eq)

def box27768_7_gram60 : Tree 12 := .close 53 0x86b996b898b698a0a9809650984096408640a0956084a95490538043504360525341843184a0439095404310a095a47590438043753240314390954084a5a974975473549543904385715341a02143904310a475a0427532a032803282a1a25142514051435053105210
private theorem box27768_7_gram60_checked : box27768_7_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram60_run (by decide +kernel)

def box27768_7_gram54 : Tree 12 := .split 13 0xa47563727532732173a2a32182a7764252a1a271a25152103210 0 5 (138790687257739) box27768_7_gram55 box27768_7_gram60
private theorem box27768_7_gram54_checked : box27768_7_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram54_run box27768_7_gram54_left_eq box27768_7_gram54_right_eq box27768_7_gram55_checked box27768_7_gram60_checked

def box27768_7_gram42 : Tree 12 := .split 1 0x4051 1 2 (53924485936099) box27768_7_gram43 box27768_7_gram54
private theorem box27768_7_gram42_checked : box27768_7_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram42_run box27768_7_gram42_left_eq box27768_7_gram42_right_eq box27768_7_gram43_checked box27768_7_gram54_checked

private def box27768_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram41_right.bind (run row27768Orientation.signs 3 0x4390a0514051))).map Grid.toRows)
private def box27768_7_gram61_run0 : Option (Grid 12) := box27768_7_gram61_run0Rows.map Grid.ofRows
private theorem box27768_7_gram61_run0_eq : (box27768_7_gram41_right.bind (run row27768Orientation.signs 3 0x4390a0514051)) = box27768_7_gram61_run0 := by decide +kernel

private theorem box27768_7_gram61_run : box27768_7_gram41_right.bind (run row27768Orientation.signs 3 0x4390a0514051) = box27768_7_gram61_run0 :=
  box27768_7_gram61_run0_eq

private def box27768_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram61_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27768_7_gram61_left : Option (Grid 12) := box27768_7_gram61_leftRows.map Grid.ofRows
private theorem box27768_7_gram61_left_eq : splitChild? row27768Orientation.signs box27768_7_gram61_run0 0 0 1 2 (53924485936099) false = box27768_7_gram61_left := by decide +kernel

private def box27768_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram61_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27768_7_gram61_right : Option (Grid 12) := box27768_7_gram61_rightRows.map Grid.ofRows
private theorem box27768_7_gram61_right_eq : splitChild? row27768Orientation.signs box27768_7_gram61_run0 0 0 1 2 (53924485936099) true = box27768_7_gram61_right := by decide +kernel

private theorem box27768_7_gram62_run : box27768_7_gram61_left.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram61_left :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram61_left

private def box27768_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram61_left 0 0 0 5 (184092476015230) false).map Grid.toRows)
private def box27768_7_gram62_left : Option (Grid 12) := box27768_7_gram62_leftRows.map Grid.ofRows
private theorem box27768_7_gram62_left_eq : splitChild? row27768Orientation.signs box27768_7_gram61_left 0 0 0 5 (184092476015230) false = box27768_7_gram62_left := by decide +kernel

private def box27768_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram61_left 0 0 0 5 (184092476015230) true).map Grid.toRows)
private def box27768_7_gram62_right : Option (Grid 12) := box27768_7_gram62_rightRows.map Grid.ofRows
private theorem box27768_7_gram62_right_eq : splitChild? row27768Orientation.signs box27768_7_gram61_left 0 0 0 5 (184092476015230) true = box27768_7_gram62_right := by decide +kernel

private def box27768_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_7_gram63_run0 : Option (Grid 12) := box27768_7_gram63_run0Rows.map Grid.ofRows
private theorem box27768_7_gram63_run0_eq : (box27768_7_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_7_gram63_run0 := by decide +kernel

private theorem box27768_7_gram63_run : box27768_7_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_7_gram63_run0 :=
  box27768_7_gram63_run0_eq

def box27768_7_gram63 : Tree 12 := .close 3 0x304143505310
private theorem box27768_7_gram63_checked : box27768_7_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram63_run (by decide +kernel)

private def box27768_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_7_gram64_run0 : Option (Grid 12) := box27768_7_gram64_run0Rows.map Grid.ofRows
private theorem box27768_7_gram64_run0_eq : (box27768_7_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_7_gram64_run0 := by decide +kernel

private theorem box27768_7_gram64_run : box27768_7_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_7_gram64_run0 :=
  box27768_7_gram64_run0_eq

def box27768_7_gram64 : Tree 12 := .close 3 0x543143505310
private theorem box27768_7_gram64_checked : box27768_7_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram64_run (by decide +kernel)

def box27768_7_gram62 : Tree 12 := .split 0 0x0 0 5 (184092476015230) box27768_7_gram63 box27768_7_gram64
private theorem box27768_7_gram62_checked : box27768_7_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram62_run box27768_7_gram62_left_eq box27768_7_gram62_right_eq box27768_7_gram63_checked box27768_7_gram64_checked

private def box27768_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram61_right.bind (run row27768Orientation.signs 11 0xa521a120a210521021a5a152a03252a1a25152103210))).map Grid.toRows)
private def box27768_7_gram65_run0 : Option (Grid 12) := box27768_7_gram65_run0Rows.map Grid.ofRows
private theorem box27768_7_gram65_run0_eq : (box27768_7_gram61_right.bind (run row27768Orientation.signs 11 0xa521a120a210521021a5a152a03252a1a25152103210)) = box27768_7_gram65_run0 := by decide +kernel

private theorem box27768_7_gram65_run : box27768_7_gram61_right.bind (run row27768Orientation.signs 11 0xa521a120a210521021a5a152a03252a1a25152103210) = box27768_7_gram65_run0 :=
  box27768_7_gram65_run0_eq

def box27768_7_gram65 : Tree 12 := .close 11 0xa521a120a210521021a5a152a03252a1a25152103210
private theorem box27768_7_gram65_checked : box27768_7_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram65_run (by decide +kernel)

def box27768_7_gram61 : Tree 12 := .split 3 0x4390a0514051 1 2 (53924485936099) box27768_7_gram62 box27768_7_gram65
private theorem box27768_7_gram61_checked : box27768_7_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram61_run box27768_7_gram61_left_eq box27768_7_gram61_right_eq box27768_7_gram62_checked box27768_7_gram65_checked

def box27768_7_gram41 : Tree 12 := .split 0 0x0 0 5 (161441581636485) box27768_7_gram42 box27768_7_gram61
private theorem box27768_7_gram41_checked : box27768_7_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram41_run box27768_7_gram41_left_eq box27768_7_gram41_right_eq box27768_7_gram42_checked box27768_7_gram61_checked

private def box27768_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram40_right.bind (run row27768Orientation.signs 32 0x6321321063b996b8b39898b663526152983282a152a18671a251923176219640213052103210a1757154914361526042753252a1425140517321532143215021213063205210321082a773a2764252a1a251425150219230213052103210))).map Grid.toRows)
private def box27768_7_gram66_run0 : Option (Grid 12) := box27768_7_gram66_run0Rows.map Grid.ofRows
private theorem box27768_7_gram66_run0_eq : (box27768_7_gram40_right.bind (run row27768Orientation.signs 32 0x6321321063b996b8b39898b663526152983282a152a18671a251923176219640213052103210a1757154914361526042753252a1425140517321532143215021213063205210321082a773a2764252a1a251425150219230213052103210)) = box27768_7_gram66_run0 := by decide +kernel

private def box27768_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram66_run0.bind (run row27768Orientation.signs 15 0x6321321063b996b8b39898b663526152983282a152a18671a25192317621))).map Grid.toRows)
private def box27768_7_gram66_run32 : Option (Grid 12) := box27768_7_gram66_run32Rows.map Grid.ofRows
private theorem box27768_7_gram66_run32_eq : (box27768_7_gram66_run0.bind (run row27768Orientation.signs 15 0x6321321063b996b8b39898b663526152983282a152a18671a25192317621)) = box27768_7_gram66_run32 := by decide +kernel

private theorem box27768_7_gram66_run : box27768_7_gram40_right.bind (run row27768Orientation.signs 47 0x6321321063b996b8b39898b663526152983282a152a18671a251923176219640213052103210a1757154914361526042753252a1425140517321532143215021213063205210321082a773a2764252a1a251425150219230213052103210) = box27768_7_gram66_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x6321321063b996b8b39898b663526152983282a152a18671a251923176219640213052103210a1757154914361526042753252a1425140517321532143215021213063205210321082a773a2764252a1a251425150219230213052103210 box27768_7_gram66_run0_eq (box27768_7_gram66_run32_eq)

def box27768_7_gram66 : Tree 12 := .close 47 0x6321321063b996b8b39898b663526152983282a152a18671a251923176219640213052103210a1757154914361526042753252a1425140517321532143215021213063205210321082a773a2764252a1a251425150219230213052103210
private theorem box27768_7_gram66_checked : box27768_7_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram66_run (by decide +kernel)

def box27768_7_gram40 : Tree 12 := .split 0 0x0 1 2 (86702370399419) box27768_7_gram41 box27768_7_gram66
theorem box27768_7_gram40_checked : box27768_7_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram40_run box27768_7_gram40_left_eq box27768_7_gram40_right_eq box27768_7_gram41_checked box27768_7_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
