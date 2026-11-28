module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram35_right.bind (run row18909Orientation.signs 2 0x91749351))).map Grid.toRows)
private def box18909_6_gram87_run0 : Option (Grid 12) := box18909_6_gram87_run0Rows.map Grid.ofRows
private theorem box18909_6_gram87_run0_eq : (box18909_6_gram35_right.bind (run row18909Orientation.signs 2 0x91749351)) = box18909_6_gram87_run0 := by decide +kernel

private theorem box18909_6_gram87_run : box18909_6_gram35_right.bind (run row18909Orientation.signs 2 0x91749351) = box18909_6_gram87_run0 :=
  box18909_6_gram87_run0_eq

private def box18909_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram87_run0 0 0 5 9 (26452327536879) false).map Grid.toRows)
private def box18909_6_gram87_left : Option (Grid 12) := box18909_6_gram87_leftRows.map Grid.ofRows
private theorem box18909_6_gram87_left_eq : splitChild? row18909Orientation.signs box18909_6_gram87_run0 0 0 5 9 (26452327536879) false = box18909_6_gram87_left := by decide +kernel

private def box18909_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram87_run0 0 0 5 9 (26452327536879) true).map Grid.toRows)
private def box18909_6_gram87_right : Option (Grid 12) := box18909_6_gram87_rightRows.map Grid.ofRows
private theorem box18909_6_gram87_right_eq : splitChild? row18909Orientation.signs box18909_6_gram87_run0 0 0 5 9 (26452327536879) true = box18909_6_gram87_right := by decide +kernel

private def box18909_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram87_left.bind (run row18909Orientation.signs 32 0x60326391326160316130213063103210219661946193926363526052639164716031321074957195659461947693659364936193635275915491639165946194659364936352659465936493639263902130321043959054925391532153609254915391903150314031213032104395905492539153215354915391403121303210639543959153215354915391915393519051))).map Grid.toRows)
private def box18909_6_gram88_run0 : Option (Grid 12) := box18909_6_gram88_run0Rows.map Grid.ofRows
private theorem box18909_6_gram88_run0_eq : (box18909_6_gram87_left.bind (run row18909Orientation.signs 32 0x60326391326160316130213063103210219661946193926363526052639164716031321074957195659461947693659364936193635275915491639165946194659364936352659465936493639263902130321043959054925391532153609254915391903150314031213032104395905492539153215354915391403121303210639543959153215354915391915393519051)) = box18909_6_gram88_run0 := by decide +kernel

private def box18909_6_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram88_run0.bind (run row18909Orientation.signs 32 0x603263913261603161302130631032102196619461939263635260526391647160313210749571956594619476936593649361936352759154916391659461946593649363526594659364936392639021303210))).map Grid.toRows)
private def box18909_6_gram88_run32 : Option (Grid 12) := box18909_6_gram88_run32Rows.map Grid.ofRows
private theorem box18909_6_gram88_run32_eq : (box18909_6_gram88_run0.bind (run row18909Orientation.signs 32 0x603263913261603161302130631032102196619461939263635260526391647160313210749571956594619476936593649361936352759154916391659461946593649363526594659364936392639021303210)) = box18909_6_gram88_run32 := by decide +kernel

private def box18909_6_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram88_run32.bind (run row18909Orientation.signs 10 0x6032639132616031613021306310321021966194))).map Grid.toRows)
private def box18909_6_gram88_run64 : Option (Grid 12) := box18909_6_gram88_run64Rows.map Grid.ofRows
private theorem box18909_6_gram88_run64_eq : (box18909_6_gram88_run32.bind (run row18909Orientation.signs 10 0x6032639132616031613021306310321021966194)) = box18909_6_gram88_run64 := by decide +kernel

private theorem box18909_6_gram88_run : box18909_6_gram87_left.bind (run row18909Orientation.signs 74 0x60326391326160316130213063103210219661946193926363526052639164716031321074957195659461947693659364936193635275915491639165946194659364936352659465936493639263902130321043959054925391532153609254915391903150314031213032104395905492539153215354915391403121303210639543959153215354915391915393519051) = box18909_6_gram88_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0x60326391326160316130213063103210219661946193926363526052639164716031321074957195659461947693659364936193635275915491639165946194659364936352659465936493639263902130321043959054925391532153609254915391903150314031213032104395905492539153215354915391403121303210639543959153215354915391915393519051 box18909_6_gram88_run0_eq (run_from_eq row18909Orientation.signs 32 10 0x603263913261603161302130631032102196619461939263635260526391647160313210749571956594619476936593649361936352759154916391659461946593649363526594659364936392639021303210 box18909_6_gram88_run32_eq (box18909_6_gram88_run64_eq))

def box18909_6_gram88 : Tree 12 := .close 74 0x60326391326160316130213063103210219661946193926363526052639164716031321074957195659461947693659364936193635275915491639165946194659364936352659465936493639263902130321043959054925391532153609254915391903150314031213032104395905492539153215354915391403121303210639543959153215354915391915393519051
private theorem box18909_6_gram88_checked : box18909_6_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram88_run (by decide +kernel)

private def box18909_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram87_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_6_gram89_run0 : Option (Grid 12) := box18909_6_gram89_run0Rows.map Grid.ofRows
private theorem box18909_6_gram89_run0_eq : (box18909_6_gram87_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_6_gram89_run0 := by decide +kernel

private theorem box18909_6_gram89_run : box18909_6_gram87_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_6_gram89_run0 :=
  box18909_6_gram89_run0_eq

private def box18909_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram89_run0 0 0 3 9 (-50484680227978) false).map Grid.toRows)
private def box18909_6_gram89_left : Option (Grid 12) := box18909_6_gram89_leftRows.map Grid.ofRows
private theorem box18909_6_gram89_left_eq : splitChild? row18909Orientation.signs box18909_6_gram89_run0 0 0 3 9 (-50484680227978) false = box18909_6_gram89_left := by decide +kernel

private def box18909_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram89_run0 0 0 3 9 (-50484680227978) true).map Grid.toRows)
private def box18909_6_gram89_right : Option (Grid 12) := box18909_6_gram89_rightRows.map Grid.ofRows
private theorem box18909_6_gram89_right_eq : splitChild? row18909Orientation.signs box18909_6_gram89_run0 0 0 3 9 (-50484680227978) true = box18909_6_gram89_right := by decide +kernel

private def box18909_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram89_left.bind (run row18909Orientation.signs 5 0x92532153503153919153))).map Grid.toRows)
private def box18909_6_gram90_run0 : Option (Grid 12) := box18909_6_gram90_run0Rows.map Grid.ofRows
private theorem box18909_6_gram90_run0_eq : (box18909_6_gram89_left.bind (run row18909Orientation.signs 5 0x92532153503153919153)) = box18909_6_gram90_run0 := by decide +kernel

private theorem box18909_6_gram90_run : box18909_6_gram89_left.bind (run row18909Orientation.signs 5 0x92532153503153919153) = box18909_6_gram90_run0 :=
  box18909_6_gram90_run0_eq

private def box18909_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram90_run0 0 0 1 9 (105237940522062) false).map Grid.toRows)
private def box18909_6_gram90_left : Option (Grid 12) := box18909_6_gram90_leftRows.map Grid.ofRows
private theorem box18909_6_gram90_left_eq : splitChild? row18909Orientation.signs box18909_6_gram90_run0 0 0 1 9 (105237940522062) false = box18909_6_gram90_left := by decide +kernel

private def box18909_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram90_run0 0 0 1 9 (105237940522062) true).map Grid.toRows)
private def box18909_6_gram90_right : Option (Grid 12) := box18909_6_gram90_rightRows.map Grid.ofRows
private theorem box18909_6_gram90_right_eq : splitChild? row18909Orientation.signs box18909_6_gram90_run0 0 0 1 9 (105237940522062) true = box18909_6_gram90_right := by decide +kernel

private def box18909_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram90_left.bind (run row18909Orientation.signs 25 0x6153536263526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210))).map Grid.toRows)
private def box18909_6_gram91_run0 : Option (Grid 12) := box18909_6_gram91_run0Rows.map Grid.ofRows
private theorem box18909_6_gram91_run0_eq : (box18909_6_gram90_left.bind (run row18909Orientation.signs 25 0x6153536263526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210)) = box18909_6_gram91_run0 := by decide +kernel

private theorem box18909_6_gram91_run : box18909_6_gram90_left.bind (run row18909Orientation.signs 25 0x6153536263526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210) = box18909_6_gram91_run0 :=
  box18909_6_gram91_run0_eq

def box18909_6_gram91 : Tree 12 := .close 25 0x6153536263526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210
private theorem box18909_6_gram91_checked : box18909_6_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram91_run (by decide +kernel)

private def box18909_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram90_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_6_gram92_run0 : Option (Grid 12) := box18909_6_gram92_run0Rows.map Grid.ofRows
private theorem box18909_6_gram92_run0_eq : (box18909_6_gram90_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_6_gram92_run0 := by decide +kernel

private theorem box18909_6_gram92_run : box18909_6_gram90_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_6_gram92_run0 :=
  box18909_6_gram92_run0_eq

def box18909_6_gram92 : Tree 12 := .close 1 0x9531
private theorem box18909_6_gram92_checked : box18909_6_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram92_run (by decide +kernel)

def box18909_6_gram90 : Tree 12 := .split 5 0x92532153503153919153 1 9 (105237940522062) box18909_6_gram91 box18909_6_gram92
private theorem box18909_6_gram90_checked : box18909_6_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram89_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram90_run box18909_6_gram90_left_eq box18909_6_gram90_right_eq box18909_6_gram91_checked box18909_6_gram92_checked

private def box18909_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram89_right.bind (run row18909Orientation.signs 4 0x4395905492535491))).map Grid.toRows)
private def box18909_6_gram93_run0 : Option (Grid 12) := box18909_6_gram93_run0Rows.map Grid.ofRows
private theorem box18909_6_gram93_run0_eq : (box18909_6_gram89_right.bind (run row18909Orientation.signs 4 0x4395905492535491)) = box18909_6_gram93_run0 := by decide +kernel

private theorem box18909_6_gram93_run : box18909_6_gram89_right.bind (run row18909Orientation.signs 4 0x4395905492535491) = box18909_6_gram93_run0 :=
  box18909_6_gram93_run0_eq

private def box18909_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram93_run0 0 0 1 9 (108388796194649) false).map Grid.toRows)
private def box18909_6_gram93_left : Option (Grid 12) := box18909_6_gram93_leftRows.map Grid.ofRows
private theorem box18909_6_gram93_left_eq : splitChild? row18909Orientation.signs box18909_6_gram93_run0 0 0 1 9 (108388796194649) false = box18909_6_gram93_left := by decide +kernel

private def box18909_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram93_run0 0 0 1 9 (108388796194649) true).map Grid.toRows)
private def box18909_6_gram93_right : Option (Grid 12) := box18909_6_gram93_rightRows.map Grid.ofRows
private theorem box18909_6_gram93_right_eq : splitChild? row18909Orientation.signs box18909_6_gram93_run0 0 0 1 9 (108388796194649) true = box18909_6_gram93_right := by decide +kernel

private def box18909_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram93_left.bind (run row18909Orientation.signs 28 0x3120219661956594619492636453615265326591639132106194659364936193215363926390213032109253215360925491539143919031))).map Grid.toRows)
private def box18909_6_gram94_run0 : Option (Grid 12) := box18909_6_gram94_run0Rows.map Grid.ofRows
private theorem box18909_6_gram94_run0_eq : (box18909_6_gram93_left.bind (run row18909Orientation.signs 28 0x3120219661956594619492636453615265326591639132106194659364936193215363926390213032109253215360925491539143919031)) = box18909_6_gram94_run0 := by decide +kernel

private theorem box18909_6_gram94_run : box18909_6_gram93_left.bind (run row18909Orientation.signs 28 0x3120219661956594619492636453615265326591639132106194659364936193215363926390213032109253215360925491539143919031) = box18909_6_gram94_run0 :=
  box18909_6_gram94_run0_eq

def box18909_6_gram94 : Tree 12 := .close 28 0x3120219661956594619492636453615265326591639132106194659364936193215363926390213032109253215360925491539143919031
private theorem box18909_6_gram94_checked : box18909_6_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram94_run (by decide +kernel)

private def box18909_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram93_right.bind (run row18909Orientation.signs 27 0x763176216321213032102196619491746493729361937253639263903210749543957194925321536092759154915391935195319031))).map Grid.toRows)
private def box18909_6_gram95_run0 : Option (Grid 12) := box18909_6_gram95_run0Rows.map Grid.ofRows
private theorem box18909_6_gram95_run0_eq : (box18909_6_gram93_right.bind (run row18909Orientation.signs 27 0x763176216321213032102196619491746493729361937253639263903210749543957194925321536092759154915391935195319031)) = box18909_6_gram95_run0 := by decide +kernel

private theorem box18909_6_gram95_run : box18909_6_gram93_right.bind (run row18909Orientation.signs 27 0x763176216321213032102196619491746493729361937253639263903210749543957194925321536092759154915391935195319031) = box18909_6_gram95_run0 :=
  box18909_6_gram95_run0_eq

def box18909_6_gram95 : Tree 12 := .close 27 0x763176216321213032102196619491746493729361937253639263903210749543957194925321536092759154915391935195319031
private theorem box18909_6_gram95_checked : box18909_6_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram95_run (by decide +kernel)

def box18909_6_gram93 : Tree 12 := .split 4 0x4395905492535491 1 9 (108388796194649) box18909_6_gram94 box18909_6_gram95
private theorem box18909_6_gram93_checked : box18909_6_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram93_run box18909_6_gram93_left_eq box18909_6_gram93_right_eq box18909_6_gram94_checked box18909_6_gram95_checked

def box18909_6_gram89 : Tree 12 := .split 1 0x9051 3 9 (-50484680227978) box18909_6_gram90 box18909_6_gram93
private theorem box18909_6_gram89_checked : box18909_6_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram89_run box18909_6_gram89_left_eq box18909_6_gram89_right_eq box18909_6_gram90_checked box18909_6_gram93_checked

def box18909_6_gram87 : Tree 12 := .split 2 0x91749351 5 9 (26452327536879) box18909_6_gram88 box18909_6_gram89
theorem box18909_6_gram87_checked : box18909_6_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram87_run box18909_6_gram87_left_eq box18909_6_gram87_right_eq box18909_6_gram88_checked box18909_6_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
