module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08.Bounds

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_8_gram38_run : box26365_8_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram2_right

private def box26365_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_right 0 0 2 4 (-143245745537621) false).map Grid.toRows)
private def box26365_8_gram38_left : Option (Grid 12) := box26365_8_gram38_leftRows.map Grid.ofRows
private theorem box26365_8_gram38_left_eq : splitChild? row26365Orientation.signs box26365_8_gram2_right 0 0 2 4 (-143245745537621) false = box26365_8_gram38_left := by decide +kernel

private def box26365_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_right 0 0 2 4 (-143245745537621) true).map Grid.toRows)
private def box26365_8_gram38_right : Option (Grid 12) := box26365_8_gram38_rightRows.map Grid.ofRows
private theorem box26365_8_gram38_right_eq : splitChild? row26365Orientation.signs box26365_8_gram2_right 0 0 2 4 (-143245745537621) true = box26365_8_gram38_right := by decide +kernel

private def box26365_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram38_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_8_gram39_run0 : Option (Grid 12) := box26365_8_gram39_run0Rows.map Grid.ofRows
private theorem box26365_8_gram39_run0_eq : (box26365_8_gram38_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_8_gram39_run0 := by decide +kernel

private theorem box26365_8_gram39_run : box26365_8_gram38_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_8_gram39_run0 :=
  box26365_8_gram39_run0_eq

def box26365_8_gram39 : Tree 12 := .close 1 0x4120
private theorem box26365_8_gram39_checked : box26365_8_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram39_run (by decide +kernel)

private def box26365_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram38_right.bind (run row26365Orientation.signs 7 0xa261a16565a1a186a821a165a261))).map Grid.toRows)
private def box26365_8_gram40_run0 : Option (Grid 12) := box26365_8_gram40_run0Rows.map Grid.ofRows
private theorem box26365_8_gram40_run0_eq : (box26365_8_gram38_right.bind (run row26365Orientation.signs 7 0xa261a16565a1a186a821a165a261)) = box26365_8_gram40_run0 := by decide +kernel

private theorem box26365_8_gram40_run : box26365_8_gram38_right.bind (run row26365Orientation.signs 7 0xa261a16565a1a186a821a165a261) = box26365_8_gram40_run0 :=
  box26365_8_gram40_run0_eq

private def box26365_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram40_run0 0 0 2 9 (-137782141837352) false).map Grid.toRows)
private def box26365_8_gram40_left : Option (Grid 12) := box26365_8_gram40_leftRows.map Grid.ofRows
private theorem box26365_8_gram40_left_eq : splitChild? row26365Orientation.signs box26365_8_gram40_run0 0 0 2 9 (-137782141837352) false = box26365_8_gram40_left := by decide +kernel

private def box26365_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram40_run0 0 0 2 9 (-137782141837352) true).map Grid.toRows)
private def box26365_8_gram40_right : Option (Grid 12) := box26365_8_gram40_rightRows.map Grid.ofRows
private theorem box26365_8_gram40_right_eq : splitChild? row26365Orientation.signs box26365_8_gram40_run0 0 0 2 9 (-137782141837352) true = box26365_8_gram40_right := by decide +kernel

private def box26365_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram40_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_8_gram41_run0 : Option (Grid 12) := box26365_8_gram41_run0Rows.map Grid.ofRows
private theorem box26365_8_gram41_run0_eq : (box26365_8_gram40_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_8_gram41_run0 := by decide +kernel

private theorem box26365_8_gram41_run : box26365_8_gram40_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_8_gram41_run0 :=
  box26365_8_gram41_run0_eq

private def box26365_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram41_run0 0 0 2 4 (-126075666209001) false).map Grid.toRows)
private def box26365_8_gram41_left : Option (Grid 12) := box26365_8_gram41_leftRows.map Grid.ofRows
private theorem box26365_8_gram41_left_eq : splitChild? row26365Orientation.signs box26365_8_gram41_run0 0 0 2 4 (-126075666209001) false = box26365_8_gram41_left := by decide +kernel

private def box26365_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram41_run0 0 0 2 4 (-126075666209001) true).map Grid.toRows)
private def box26365_8_gram41_right : Option (Grid 12) := box26365_8_gram41_rightRows.map Grid.ofRows
private theorem box26365_8_gram41_right_eq : splitChild? row26365Orientation.signs box26365_8_gram41_run0 0 0 2 4 (-126075666209001) true = box26365_8_gram41_right := by decide +kernel

private def box26365_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram41_left.bind (run row26365Orientation.signs 30 0xa251a297a1655293a95365a1a386a186a821a3215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140))).map Grid.toRows)
private def box26365_8_gram42_run0 : Option (Grid 12) := box26365_8_gram42_run0Rows.map Grid.ofRows
private theorem box26365_8_gram42_run0_eq : (box26365_8_gram41_left.bind (run row26365Orientation.signs 30 0xa251a297a1655293a95365a1a386a186a821a3215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140)) = box26365_8_gram42_run0 := by decide +kernel

private theorem box26365_8_gram42_run : box26365_8_gram41_left.bind (run row26365Orientation.signs 30 0xa251a297a1655293a95365a1a386a186a821a3215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140) = box26365_8_gram42_run0 :=
  box26365_8_gram42_run0_eq

private def box26365_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram42_run0 0 0 2 9 (-149337252581278) false).map Grid.toRows)
private def box26365_8_gram42_left : Option (Grid 12) := box26365_8_gram42_leftRows.map Grid.ofRows
private theorem box26365_8_gram42_left_eq : splitChild? row26365Orientation.signs box26365_8_gram42_run0 0 0 2 9 (-149337252581278) false = box26365_8_gram42_left := by decide +kernel

private def box26365_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram42_run0 0 0 2 9 (-149337252581278) true).map Grid.toRows)
private def box26365_8_gram42_right : Option (Grid 12) := box26365_8_gram42_rightRows.map Grid.ofRows
private theorem box26365_8_gram42_right_eq : splitChild? row26365Orientation.signs box26365_8_gram42_run0 0 0 2 9 (-149337252581278) true = box26365_8_gram42_right := by decide +kernel

private def box26365_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram42_left.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a8215321a297b28782a691a5529387b2a962a7428761a251a8215321a297b28782a671945293a7428761a251a82153219140a2977196719452937692749290729642))).map Grid.toRows)
private def box26365_8_gram43_run0 : Option (Grid 12) := box26365_8_gram43_run0Rows.map Grid.ofRows
private theorem box26365_8_gram43_run0_eq : (box26365_8_gram42_left.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a8215321a297b28782a691a5529387b2a962a7428761a251a8215321a297b28782a671945293a7428761a251a82153219140a2977196719452937692749290729642)) = box26365_8_gram43_run0 := by decide +kernel

private def box26365_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram43_run0.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a821))).map Grid.toRows)
private def box26365_8_gram43_run32 : Option (Grid 12) := box26365_8_gram43_run32Rows.map Grid.ofRows
private theorem box26365_8_gram43_run32_eq : (box26365_8_gram43_run0.bind (run row26365Orientation.signs 32 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a821)) = box26365_8_gram43_run32 := by decide +kernel

private def box26365_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram43_run32.bind (run row26365Orientation.signs 11 0x85bab532b28787b2b382b28782a687b28761a251a821))).map Grid.toRows)
private def box26365_8_gram43_run64 : Option (Grid 12) := box26365_8_gram43_run64Rows.map Grid.ofRows
private theorem box26365_8_gram43_run64_eq : (box26365_8_gram43_run32.bind (run row26365Orientation.signs 11 0x85bab532b28787b2b382b28782a687b28761a251a821)) = box26365_8_gram43_run64 := by decide +kernel

private theorem box26365_8_gram43_run : box26365_8_gram42_left.bind (run row26365Orientation.signs 75 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a8215321a297b28782a691a5529387b2a962a7428761a251a8215321a297b28782a671945293a7428761a251a82153219140a2977196719452937692749290729642) = box26365_8_gram43_run64 :=
  run_from_eq row26365Orientation.signs 32 43 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a8215321a297b28782a691a5529387b2a962a7428761a251a8215321a297b28782a671945293a7428761a251a82153219140a2977196719452937692749290729642 box26365_8_gram43_run0_eq (run_from_eq row26365Orientation.signs 32 11 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a821 box26365_8_gram43_run32_eq (box26365_8_gram43_run64_eq))

private def box26365_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram43_run64 0 0 2 4 (-134660705873311) false).map Grid.toRows)
private def box26365_8_gram43_left : Option (Grid 12) := box26365_8_gram43_leftRows.map Grid.ofRows
private theorem box26365_8_gram43_left_eq : splitChild? row26365Orientation.signs box26365_8_gram43_run64 0 0 2 4 (-134660705873311) false = box26365_8_gram43_left := by decide +kernel

private def box26365_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram43_run64 0 0 2 4 (-134660705873311) true).map Grid.toRows)
private def box26365_8_gram43_right : Option (Grid 12) := box26365_8_gram43_rightRows.map Grid.ofRows
private theorem box26365_8_gram43_right_eq : splitChild? row26365Orientation.signs box26365_8_gram43_run64 0 0 2 4 (-134660705873311) true = box26365_8_gram43_right := by decide +kernel

private def box26365_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram43_left.bind (run row26365Orientation.signs 5 0x52838261532132402140))).map Grid.toRows)
private def box26365_8_gram44_run0 : Option (Grid 12) := box26365_8_gram44_run0Rows.map Grid.ofRows
private theorem box26365_8_gram44_run0_eq : (box26365_8_gram43_left.bind (run row26365Orientation.signs 5 0x52838261532132402140)) = box26365_8_gram44_run0 := by decide +kernel

private theorem box26365_8_gram44_run : box26365_8_gram43_left.bind (run row26365Orientation.signs 5 0x52838261532132402140) = box26365_8_gram44_run0 :=
  box26365_8_gram44_run0_eq

def box26365_8_gram44 : Tree 12 := .close 5 0x52838261532132402140
private theorem box26365_8_gram44_checked : box26365_8_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram44_run (by decide +kernel)

private def box26365_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram43_right.bind (run row26365Orientation.signs 10 0xa195a962a261a251a18691a5a1956194a9629642))).map Grid.toRows)
private def box26365_8_gram45_run0 : Option (Grid 12) := box26365_8_gram45_run0Rows.map Grid.ofRows
private theorem box26365_8_gram45_run0_eq : (box26365_8_gram43_right.bind (run row26365Orientation.signs 10 0xa195a962a261a251a18691a5a1956194a9629642)) = box26365_8_gram45_run0 := by decide +kernel

private theorem box26365_8_gram45_run : box26365_8_gram43_right.bind (run row26365Orientation.signs 10 0xa195a962a261a251a18691a5a1956194a9629642) = box26365_8_gram45_run0 :=
  box26365_8_gram45_run0_eq

def box26365_8_gram45 : Tree 12 := .close 10 0xa195a962a261a251a18691a5a1956194a9629642
private theorem box26365_8_gram45_checked : box26365_8_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram45_run (by decide +kernel)

def box26365_8_gram43 : Tree 12 := .split 75 0x85bab532b28787b2b382b28782a687b28761a251a821a297b28782a6719691a57194529387b2a9628761a82153219140a297b28782a67196a7428761a2519041a821914082a6719691a5529387b2a962a2519041a8215321a297b28782a691a5529387b2a962a7428761a251a8215321a297b28782a671945293a7428761a251a82153219140a2977196719452937692749290729642 2 4 (-134660705873311) box26365_8_gram44 box26365_8_gram45
private theorem box26365_8_gram43_checked : box26365_8_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram43_run box26365_8_gram43_left_eq box26365_8_gram43_right_eq box26365_8_gram44_checked box26365_8_gram45_checked

private def box26365_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram42_right.bind (run row26365Orientation.signs 23 0x823132909340931082a681a6a29691a5a1952194a962a951a25193419041a8219140a29791a552939072a9629642))).map Grid.toRows)
private def box26365_8_gram46_run0 : Option (Grid 12) := box26365_8_gram46_run0Rows.map Grid.ofRows
private theorem box26365_8_gram46_run0_eq : (box26365_8_gram42_right.bind (run row26365Orientation.signs 23 0x823132909340931082a681a6a29691a5a1952194a962a951a25193419041a8219140a29791a552939072a9629642)) = box26365_8_gram46_run0 := by decide +kernel

private theorem box26365_8_gram46_run : box26365_8_gram42_right.bind (run row26365Orientation.signs 23 0x823132909340931082a681a6a29691a5a1952194a962a951a25193419041a8219140a29791a552939072a9629642) = box26365_8_gram46_run0 :=
  box26365_8_gram46_run0_eq

def box26365_8_gram46 : Tree 12 := .close 23 0x823132909340931082a681a6a29691a5a1952194a962a951a25193419041a8219140a29791a552939072a9629642
private theorem box26365_8_gram46_checked : box26365_8_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram46_run (by decide +kernel)

def box26365_8_gram42 : Tree 12 := .split 30 0xa251a297a1655293a95365a1a386a186a821a3215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140 2 9 (-149337252581278) box26365_8_gram43 box26365_8_gram46
private theorem box26365_8_gram42_checked : box26365_8_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram42_run box26365_8_gram42_left_eq box26365_8_gram42_right_eq box26365_8_gram43_checked box26365_8_gram46_checked

private def box26365_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram41_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_8_gram47_run0 : Option (Grid 12) := box26365_8_gram47_run0Rows.map Grid.ofRows
private theorem box26365_8_gram47_run0_eq : (box26365_8_gram41_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_8_gram47_run0 := by decide +kernel

private theorem box26365_8_gram47_run : box26365_8_gram41_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_8_gram47_run0 :=
  box26365_8_gram47_run0_eq

private def box26365_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram47_run0 0 0 2 9 (-149337252581278) false).map Grid.toRows)
private def box26365_8_gram47_left : Option (Grid 12) := box26365_8_gram47_leftRows.map Grid.ofRows
private theorem box26365_8_gram47_left_eq : splitChild? row26365Orientation.signs box26365_8_gram47_run0 0 0 2 9 (-149337252581278) false = box26365_8_gram47_left := by decide +kernel

private def box26365_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram47_run0 0 0 2 9 (-149337252581278) true).map Grid.toRows)
private def box26365_8_gram47_right : Option (Grid 12) := box26365_8_gram47_rightRows.map Grid.ofRows
private theorem box26365_8_gram47_right_eq : splitChild? row26365Orientation.signs box26365_8_gram47_run0 0 0 2 9 (-149337252581278) true = box26365_8_gram47_right := by decide +kernel

private def box26365_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram47_left.bind (run row26365Orientation.signs 20 0xa821a16565a1a297a165a74265a1a261a186619421949041a82191409130a2979072704274929642))).map Grid.toRows)
private def box26365_8_gram48_run0 : Option (Grid 12) := box26365_8_gram48_run0Rows.map Grid.ofRows
private theorem box26365_8_gram48_run0_eq : (box26365_8_gram47_left.bind (run row26365Orientation.signs 20 0xa821a16565a1a297a165a74265a1a261a186619421949041a82191409130a2979072704274929642)) = box26365_8_gram48_run0 := by decide +kernel

private theorem box26365_8_gram48_run : box26365_8_gram47_left.bind (run row26365Orientation.signs 20 0xa821a16565a1a297a165a74265a1a261a186619421949041a82191409130a2979072704274929642) = box26365_8_gram48_run0 :=
  box26365_8_gram48_run0_eq

private def box26365_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram48_run0 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram48_left : Option (Grid 12) := box26365_8_gram48_leftRows.map Grid.ofRows
private theorem box26365_8_gram48_left_eq : splitChild? row26365Orientation.signs box26365_8_gram48_run0 0 0 2 4 (-117490626544691) false = box26365_8_gram48_left := by decide +kernel

private def box26365_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram48_run0 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram48_right : Option (Grid 12) := box26365_8_gram48_rightRows.map Grid.ofRows
private theorem box26365_8_gram48_right_eq : splitChild? row26365Orientation.signs box26365_8_gram48_run0 0 0 2 4 (-117490626544691) true = box26365_8_gram48_right := by decide +kernel

private def box26365_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram48_left.bind (run row26365Orientation.signs 10 0xa2515293a1866194219491409072964270423240))).map Grid.toRows)
private def box26365_8_gram49_run0 : Option (Grid 12) := box26365_8_gram49_run0Rows.map Grid.ofRows
private theorem box26365_8_gram49_run0_eq : (box26365_8_gram48_left.bind (run row26365Orientation.signs 10 0xa2515293a1866194219491409072964270423240)) = box26365_8_gram49_run0 := by decide +kernel

private theorem box26365_8_gram49_run : box26365_8_gram48_left.bind (run row26365Orientation.signs 10 0xa2515293a1866194219491409072964270423240) = box26365_8_gram49_run0 :=
  box26365_8_gram49_run0_eq

private def box26365_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram49_run0 0 0 2 9 (-155114807953241) false).map Grid.toRows)
private def box26365_8_gram49_left : Option (Grid 12) := box26365_8_gram49_leftRows.map Grid.ofRows
private theorem box26365_8_gram49_left_eq : splitChild? row26365Orientation.signs box26365_8_gram49_run0 0 0 2 9 (-155114807953241) false = box26365_8_gram49_left := by decide +kernel

private def box26365_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram49_run0 0 0 2 9 (-155114807953241) true).map Grid.toRows)
private def box26365_8_gram49_right : Option (Grid 12) := box26365_8_gram49_rightRows.map Grid.ofRows
private theorem box26365_8_gram49_right_eq : splitChild? row26365Orientation.signs box26365_8_gram49_run0 0 0 2 9 (-155114807953241) true = box26365_8_gram49_right := by decide +kernel

private def box26365_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram49_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042))).map Grid.toRows)
private def box26365_8_gram50_run0 : Option (Grid 12) := box26365_8_gram50_run0Rows.map Grid.ofRows
private theorem box26365_8_gram50_run0_eq : (box26365_8_gram49_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042)) = box26365_8_gram50_run0 := by decide +kernel

private theorem box26365_8_gram50_run : box26365_8_gram49_left.bind (run row26365Orientation.signs 7 0x61a5659393406340609496429042) = box26365_8_gram50_run0 :=
  box26365_8_gram50_run0_eq

def box26365_8_gram50 : Tree 12 := .close 7 0x61a5659393406340609496429042
private theorem box26365_8_gram50_checked : box26365_8_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram50_run (by decide +kernel)

private def box26365_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram49_right.bind (run row26365Orientation.signs 6 0x9042904191a59072a9629642))).map Grid.toRows)
private def box26365_8_gram51_run0 : Option (Grid 12) := box26365_8_gram51_run0Rows.map Grid.ofRows
private theorem box26365_8_gram51_run0_eq : (box26365_8_gram49_right.bind (run row26365Orientation.signs 6 0x9042904191a59072a9629642)) = box26365_8_gram51_run0 := by decide +kernel

private theorem box26365_8_gram51_run : box26365_8_gram49_right.bind (run row26365Orientation.signs 6 0x9042904191a59072a9629642) = box26365_8_gram51_run0 :=
  box26365_8_gram51_run0_eq

def box26365_8_gram51 : Tree 12 := .close 6 0x9042904191a59072a9629642
private theorem box26365_8_gram51_checked : box26365_8_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram51_run (by decide +kernel)

def box26365_8_gram49 : Tree 12 := .split 10 0xa2515293a1866194219491409072964270423240 2 9 (-155114807953241) box26365_8_gram50 box26365_8_gram51
private theorem box26365_8_gram49_checked : box26365_8_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram49_run box26365_8_gram49_left_eq box26365_8_gram49_right_eq box26365_8_gram50_checked box26365_8_gram51_checked

private def box26365_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram48_right.bind (run row26365Orientation.signs 22 0x60a550a4a094609465935093964265a154915391a95193406340924091406140a18663946194609496429042))).map Grid.toRows)
private def box26365_8_gram52_run0 : Option (Grid 12) := box26365_8_gram52_run0Rows.map Grid.ofRows
private theorem box26365_8_gram52_run0_eq : (box26365_8_gram48_right.bind (run row26365Orientation.signs 22 0x60a550a4a094609465935093964265a154915391a95193406340924091406140a18663946194609496429042)) = box26365_8_gram52_run0 := by decide +kernel

private theorem box26365_8_gram52_run : box26365_8_gram48_right.bind (run row26365Orientation.signs 22 0x60a550a4a094609465935093964265a154915391a95193406340924091406140a18663946194609496429042) = box26365_8_gram52_run0 :=
  box26365_8_gram52_run0_eq

def box26365_8_gram52 : Tree 12 := .close 22 0x60a550a4a094609465935093964265a154915391a95193406340924091406140a18663946194609496429042
private theorem box26365_8_gram52_checked : box26365_8_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram52_run (by decide +kernel)

def box26365_8_gram48 : Tree 12 := .split 20 0xa821a16565a1a297a165a74265a1a261a186619421949041a82191409130a2979072704274929642 2 4 (-117490626544691) box26365_8_gram49 box26365_8_gram52
private theorem box26365_8_gram48_checked : box26365_8_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram48_run box26365_8_gram48_left_eq box26365_8_gram48_right_eq box26365_8_gram49_checked box26365_8_gram52_checked

private def box26365_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram47_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a951a821914090727042a26190419130a297a18674929072a821))).map Grid.toRows)
private def box26365_8_gram53_run0 : Option (Grid 12) := box26365_8_gram53_run0Rows.map Grid.ofRows
private theorem box26365_8_gram53_run0_eq : (box26365_8_gram47_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a951a821914090727042a26190419130a297a18674929072a821)) = box26365_8_gram53_run0 := by decide +kernel

private def box26365_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram53_run0.bind (run row26365Orientation.signs 20 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951))).map Grid.toRows)
private def box26365_8_gram53_run32 : Option (Grid 12) := box26365_8_gram53_run32Rows.map Grid.ofRows
private theorem box26365_8_gram53_run32_eq : (box26365_8_gram53_run0.bind (run row26365Orientation.signs 20 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951)) = box26365_8_gram53_run32 := by decide +kernel

private theorem box26365_8_gram53_run : box26365_8_gram47_right.bind (run row26365Orientation.signs 52 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a951a821914090727042a26190419130a297a18674929072a821) = box26365_8_gram53_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a951a821914090727042a26190419130a297a18674929072a821 box26365_8_gram53_run0_eq (box26365_8_gram53_run32_eq)

private def box26365_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram53_run32 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram53_left : Option (Grid 12) := box26365_8_gram53_leftRows.map Grid.ofRows
private theorem box26365_8_gram53_left_eq : splitChild? row26365Orientation.signs box26365_8_gram53_run32 0 0 2 4 (-117490626544691) false = box26365_8_gram53_left := by decide +kernel

private def box26365_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram53_run32 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram53_right : Option (Grid 12) := box26365_8_gram53_rightRows.map Grid.ofRows
private theorem box26365_8_gram53_right_eq : splitChild? row26365Orientation.signs box26365_8_gram53_run32 0 0 2 4 (-117490626544691) true = box26365_8_gram53_right := by decide +kernel

private def box26365_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram53_left.bind (run row26365Orientation.signs 32 0x8231329093409240214081a6a19561942194a9629042a2519041a297a18691a56194a962a951a2519140a297a186619421945293907296427042a951a82132402140))).map Grid.toRows)
private def box26365_8_gram54_run0 : Option (Grid 12) := box26365_8_gram54_run0Rows.map Grid.ofRows
private theorem box26365_8_gram54_run0_eq : (box26365_8_gram53_left.bind (run row26365Orientation.signs 32 0x8231329093409240214081a6a19561942194a9629042a2519041a297a18691a56194a962a951a2519140a297a186619421945293907296427042a951a82132402140)) = box26365_8_gram54_run0 := by decide +kernel

private def box26365_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram54_run0.bind (run row26365Orientation.signs 1 0x8231))).map Grid.toRows)
private def box26365_8_gram54_run32 : Option (Grid 12) := box26365_8_gram54_run32Rows.map Grid.ofRows
private theorem box26365_8_gram54_run32_eq : (box26365_8_gram54_run0.bind (run row26365Orientation.signs 1 0x8231)) = box26365_8_gram54_run32 := by decide +kernel

private theorem box26365_8_gram54_run : box26365_8_gram53_left.bind (run row26365Orientation.signs 33 0x8231329093409240214081a6a19561942194a9629042a2519041a297a18691a56194a962a951a2519140a297a186619421945293907296427042a951a82132402140) = box26365_8_gram54_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0x8231329093409240214081a6a19561942194a9629042a2519041a297a18691a56194a962a951a2519140a297a186619421945293907296427042a951a82132402140 box26365_8_gram54_run0_eq (box26365_8_gram54_run32_eq)

def box26365_8_gram54 : Tree 12 := .close 33 0x8231329093409240214081a6a19561942194a9629042a2519041a297a18691a56194a962a951a2519140a297a186619421945293907296427042a951a82132402140
private theorem box26365_8_gram54_checked : box26365_8_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram54_run (by decide +kernel)

private def box26365_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram53_right.bind (run row26365Orientation.signs 2 0x90429240))).map Grid.toRows)
private def box26365_8_gram55_run0 : Option (Grid 12) := box26365_8_gram55_run0Rows.map Grid.ofRows
private theorem box26365_8_gram55_run0_eq : (box26365_8_gram53_right.bind (run row26365Orientation.signs 2 0x90429240)) = box26365_8_gram55_run0 := by decide +kernel

private theorem box26365_8_gram55_run : box26365_8_gram53_right.bind (run row26365Orientation.signs 2 0x90429240) = box26365_8_gram55_run0 :=
  box26365_8_gram55_run0_eq

def box26365_8_gram55 : Tree 12 := .close 2 0x90429240
private theorem box26365_8_gram55_checked : box26365_8_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram55_run (by decide +kernel)

def box26365_8_gram53 : Tree 12 := .split 52 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a951a821914090727042a26190419130a297a18674929072a821 2 4 (-117490626544691) box26365_8_gram54 box26365_8_gram55
private theorem box26365_8_gram53_checked : box26365_8_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram53_run box26365_8_gram53_left_eq box26365_8_gram53_right_eq box26365_8_gram54_checked box26365_8_gram55_checked

def box26365_8_gram47 : Tree 12 := .split 2 0x70427492 2 9 (-149337252581278) box26365_8_gram48 box26365_8_gram53
private theorem box26365_8_gram47_checked : box26365_8_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram47_run box26365_8_gram47_left_eq box26365_8_gram47_right_eq box26365_8_gram48_checked box26365_8_gram53_checked

def box26365_8_gram41 : Tree 12 := .split 1 0xa297 2 4 (-126075666209001) box26365_8_gram42 box26365_8_gram47
private theorem box26365_8_gram41_checked : box26365_8_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram41_run box26365_8_gram41_left_eq box26365_8_gram41_right_eq box26365_8_gram42_checked box26365_8_gram47_checked

private def box26365_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram40_right.bind (run row26365Orientation.signs 1 0x9042))).map Grid.toRows)
private def box26365_8_gram56_run0 : Option (Grid 12) := box26365_8_gram56_run0Rows.map Grid.ofRows
private theorem box26365_8_gram56_run0_eq : (box26365_8_gram40_right.bind (run row26365Orientation.signs 1 0x9042)) = box26365_8_gram56_run0 := by decide +kernel

private theorem box26365_8_gram56_run : box26365_8_gram40_right.bind (run row26365Orientation.signs 1 0x9042) = box26365_8_gram56_run0 :=
  box26365_8_gram56_run0_eq

private def box26365_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram56_run0 0 0 2 4 (-126075666209001) false).map Grid.toRows)
private def box26365_8_gram56_left : Option (Grid 12) := box26365_8_gram56_leftRows.map Grid.ofRows
private theorem box26365_8_gram56_left_eq : splitChild? row26365Orientation.signs box26365_8_gram56_run0 0 0 2 4 (-126075666209001) false = box26365_8_gram56_left := by decide +kernel

private def box26365_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram56_run0 0 0 2 4 (-126075666209001) true).map Grid.toRows)
private def box26365_8_gram56_right : Option (Grid 12) := box26365_8_gram56_rightRows.map Grid.ofRows
private theorem box26365_8_gram56_right_eq : splitChild? row26365Orientation.signs box26365_8_gram56_run0 0 0 2 4 (-126075666209001) true = box26365_8_gram56_right := by decide +kernel

private def box26365_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram56_left.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a951a251a821a3219140a386a186a165907265a1a8216340a1657092907265a1a2517096a186639460945293769296429132a82132402140))).map Grid.toRows)
private def box26365_8_gram57_run0 : Option (Grid 12) := box26365_8_gram57_run0Rows.map Grid.ofRows
private theorem box26365_8_gram57_run0_eq : (box26365_8_gram56_left.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a951a251a821a3219140a386a186a165907265a1a8216340a1657092907265a1a2517096a186639460945293769296429132a82132402140)) = box26365_8_gram57_run0 := by decide +kernel

private def box26365_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram57_run0.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386))).map Grid.toRows)
private def box26365_8_gram57_run32 : Option (Grid 12) := box26365_8_gram57_run32Rows.map Grid.ofRows
private theorem box26365_8_gram57_run32_eq : (box26365_8_gram57_run0.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386)) = box26365_8_gram57_run32 := by decide +kernel

private def box26365_8_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram57_run32.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041))).map Grid.toRows)
private def box26365_8_gram57_run64 : Option (Grid 12) := box26365_8_gram57_run64Rows.map Grid.ofRows
private theorem box26365_8_gram57_run64_eq : (box26365_8_gram57_run32.bind (run row26365Orientation.signs 32 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041)) = box26365_8_gram57_run64 := by decide +kernel

private def box26365_8_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram57_run64.bind (run row26365Orientation.signs 2 0xa195a962))).map Grid.toRows)
private def box26365_8_gram57_run96 : Option (Grid 12) := box26365_8_gram57_run96Rows.map Grid.ofRows
private theorem box26365_8_gram57_run96_eq : (box26365_8_gram57_run64.bind (run row26365Orientation.signs 2 0xa195a962)) = box26365_8_gram57_run96 := by decide +kernel

private theorem box26365_8_gram57_run : box26365_8_gram56_left.bind (run row26365Orientation.signs 98 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a951a251a821a3219140a386a186a165907265a1a8216340a1657092907265a1a2517096a186639460945293769296429132a82132402140) = box26365_8_gram57_run96 :=
  run_from_eq row26365Orientation.signs 32 66 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a951a251a821a3219140a386a186a165907265a1a8216340a1657092907265a1a2517096a186639460945293769296429132a82132402140 box26365_8_gram57_run0_eq (run_from_eq row26365Orientation.signs 32 34 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386 box26365_8_gram57_run32_eq (run_from_eq row26365Orientation.signs 32 2 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041 box26365_8_gram57_run64_eq (box26365_8_gram57_run96_eq)))

def box26365_8_gram57 : Tree 12 := .close 98 0xa195a962a26196409140a29691a5a195a962a951a251904196409140a297a18691a5a19521946094a962a951a2519041a8219140a297a18691a5a195a962a951a2519041a821a297a18691a5a195a953a962a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a951a251a821a3219140a386a186a165907265a1a8216340a1657092907265a1a2517096a186639460945293769296429132a82132402140
private theorem box26365_8_gram57_checked : box26365_8_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram57_run (by decide +kernel)

private def box26365_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram56_right.bind (run row26365Orientation.signs 10 0xa1869041a821913090727096a264769260929642))).map Grid.toRows)
private def box26365_8_gram58_run0 : Option (Grid 12) := box26365_8_gram58_run0Rows.map Grid.ofRows
private theorem box26365_8_gram58_run0_eq : (box26365_8_gram56_right.bind (run row26365Orientation.signs 10 0xa1869041a821913090727096a264769260929642)) = box26365_8_gram58_run0 := by decide +kernel

private theorem box26365_8_gram58_run : box26365_8_gram56_right.bind (run row26365Orientation.signs 10 0xa1869041a821913090727096a264769260929642) = box26365_8_gram58_run0 :=
  box26365_8_gram58_run0_eq

private def box26365_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram58_run0 0 0 2 9 (-126227031093426) false).map Grid.toRows)
private def box26365_8_gram58_left : Option (Grid 12) := box26365_8_gram58_leftRows.map Grid.ofRows
private theorem box26365_8_gram58_left_eq : splitChild? row26365Orientation.signs box26365_8_gram58_run0 0 0 2 9 (-126227031093426) false = box26365_8_gram58_left := by decide +kernel

private def box26365_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram58_run0 0 0 2 9 (-126227031093426) true).map Grid.toRows)
private def box26365_8_gram58_right : Option (Grid 12) := box26365_8_gram58_rightRows.map Grid.ofRows
private theorem box26365_8_gram58_right_eq : splitChild? row26365Orientation.signs box26365_8_gram58_run0 0 0 2 9 (-126227031093426) true = box26365_8_gram58_right := by decide +kernel

private def box26365_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram58_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a186a16565a1a951a251a821a297a186a951a821a297a16565a1a951a186a821a297a16565a1a9512194529332909140907274927092))).map Grid.toRows)
private def box26365_8_gram59_run0 : Option (Grid 12) := box26365_8_gram59_run0Rows.map Grid.ofRows
private theorem box26365_8_gram59_run0_eq : (box26365_8_gram58_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a186a16565a1a951a251a821a297a186a951a821a297a16565a1a951a186a821a297a16565a1a9512194529332909140907274927092)) = box26365_8_gram59_run0 := by decide +kernel

private def box26365_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram59_run0.bind (run row26365Orientation.signs 16 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186))).map Grid.toRows)
private def box26365_8_gram59_run32 : Option (Grid 12) := box26365_8_gram59_run32Rows.map Grid.ofRows
private theorem box26365_8_gram59_run32_eq : (box26365_8_gram59_run0.bind (run row26365Orientation.signs 16 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186)) = box26365_8_gram59_run32 := by decide +kernel

private theorem box26365_8_gram59_run : box26365_8_gram58_left.bind (run row26365Orientation.signs 48 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a186a16565a1a951a251a821a297a186a951a821a297a16565a1a951a186a821a297a16565a1a9512194529332909140907274927092) = box26365_8_gram59_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a186a16565a1a951a251a821a297a186a951a821a297a16565a1a951a186a821a297a16565a1a9512194529332909140907274927092 box26365_8_gram59_run0_eq (box26365_8_gram59_run32_eq)

private def box26365_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram59_run32 0 0 2 4 (-117490626544691) false).map Grid.toRows)
private def box26365_8_gram59_left : Option (Grid 12) := box26365_8_gram59_leftRows.map Grid.ofRows
private theorem box26365_8_gram59_left_eq : splitChild? row26365Orientation.signs box26365_8_gram59_run32 0 0 2 4 (-117490626544691) false = box26365_8_gram59_left := by decide +kernel

private def box26365_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram59_run32 0 0 2 4 (-117490626544691) true).map Grid.toRows)
private def box26365_8_gram59_right : Option (Grid 12) := box26365_8_gram59_rightRows.map Grid.ofRows
private theorem box26365_8_gram59_right_eq : splitChild? row26365Orientation.signs box26365_8_gram59_run32 0 0 2 4 (-117490626544691) true = box26365_8_gram59_right := by decide +kernel

private def box26365_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram59_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a25191406140a186a1956194219452936092a96296429042a251a82132402140))).map Grid.toRows)
private def box26365_8_gram60_run0 : Option (Grid 12) := box26365_8_gram60_run0Rows.map Grid.ofRows
private theorem box26365_8_gram60_run0_eq : (box26365_8_gram59_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a25191406140a186a1956194219452936092a96296429042a251a82132402140)) = box26365_8_gram60_run0 := by decide +kernel

private theorem box26365_8_gram60_run : box26365_8_gram59_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a25191406140a186a1956194219452936092a96296429042a251a82132402140) = box26365_8_gram60_run0 :=
  box26365_8_gram60_run0_eq

def box26365_8_gram60 : Tree 12 := .close 20 0xa195a962a261a951a25191406140a186a1956194219452936092a96296429042a251a82132402140
private theorem box26365_8_gram60_checked : box26365_8_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box26365_8_gram60_run (by decide +kernel)

private def box26365_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram59_right.bind (run row26365Orientation.signs 2 0x72407420))).map Grid.toRows)
private def box26365_8_gram61_run0 : Option (Grid 12) := box26365_8_gram61_run0Rows.map Grid.ofRows
private theorem box26365_8_gram61_run0_eq : (box26365_8_gram59_right.bind (run row26365Orientation.signs 2 0x72407420)) = box26365_8_gram61_run0 := by decide +kernel

private theorem box26365_8_gram61_run : box26365_8_gram59_right.bind (run row26365Orientation.signs 2 0x72407420) = box26365_8_gram61_run0 :=
  box26365_8_gram61_run0_eq

def box26365_8_gram61 : Tree 12 := .close 2 0x72407420
private theorem box26365_8_gram61_checked : box26365_8_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram61_run (by decide +kernel)

def box26365_8_gram59 : Tree 12 := .split 48 0xa297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a186a16565a1a951a251a821a297a186a951a821a297a16565a1a951a186a821a297a16565a1a9512194529332909140907274927092 2 4 (-117490626544691) box26365_8_gram60 box26365_8_gram61
private theorem box26365_8_gram59_checked : box26365_8_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_8_gram59_run box26365_8_gram59_left_eq box26365_8_gram59_right_eq box26365_8_gram60_checked box26365_8_gram61_checked

private def box26365_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram58_right.bind (run row26365Orientation.signs 32 0x91a5a194a953a962a251a321532196409340324091402140a386a186a376a165219473646593529390726042a821329093406340914061407420a165639421947092609290729642904265a1))).map Grid.toRows)
private def box26365_8_gram62_run0 : Option (Grid 12) := box26365_8_gram62_run0Rows.map Grid.ofRows
private theorem box26365_8_gram62_run0_eq : (box26365_8_gram58_right.bind (run row26365Orientation.signs 32 0x91a5a194a953a962a251a321532196409340324091402140a386a186a376a165219473646593529390726042a821329093406340914061407420a165639421947092609290729642904265a1)) = box26365_8_gram62_run0 := by decide +kernel

private def box26365_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram62_run0.bind (run row26365Orientation.signs 6 0x91a5a194a953a962a251a321))).map Grid.toRows)
private def box26365_8_gram62_run32 : Option (Grid 12) := box26365_8_gram62_run32Rows.map Grid.ofRows
private theorem box26365_8_gram62_run32_eq : (box26365_8_gram62_run0.bind (run row26365Orientation.signs 6 0x91a5a194a953a962a251a321)) = box26365_8_gram62_run32 := by decide +kernel

private theorem box26365_8_gram62_run : box26365_8_gram58_right.bind (run row26365Orientation.signs 38 0x91a5a194a953a962a251a321532196409340324091402140a386a186a376a165219473646593529390726042a821329093406340914061407420a165639421947092609290729642904265a1) = box26365_8_gram62_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0x91a5a194a953a962a251a321532196409340324091402140a386a186a376a165219473646593529390726042a821329093406340914061407420a165639421947092609290729642904265a1 box26365_8_gram62_run0_eq (box26365_8_gram62_run32_eq)

def box26365_8_gram62 : Tree 12 := .close 38 0x91a5a194a953a962a251a321532196409340324091402140a386a186a376a165219473646593529390726042a821329093406340914061407420a165639421947092609290729642904265a1
private theorem box26365_8_gram62_checked : box26365_8_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box26365_8_gram62_run (by decide +kernel)

def box26365_8_gram58 : Tree 12 := .split 10 0xa1869041a821913090727096a264769260929642 2 9 (-126227031093426) box26365_8_gram59 box26365_8_gram62
private theorem box26365_8_gram58_checked : box26365_8_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram58_run box26365_8_gram58_left_eq box26365_8_gram58_right_eq box26365_8_gram59_checked box26365_8_gram62_checked

def box26365_8_gram56 : Tree 12 := .split 1 0x9042 2 4 (-126075666209001) box26365_8_gram57 box26365_8_gram58
private theorem box26365_8_gram56_checked : box26365_8_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram56_run box26365_8_gram56_left_eq box26365_8_gram56_right_eq box26365_8_gram57_checked box26365_8_gram58_checked

def box26365_8_gram40 : Tree 12 := .split 7 0xa261a16565a1a186a821a165a261 2 9 (-137782141837352) box26365_8_gram41 box26365_8_gram56
private theorem box26365_8_gram40_checked : box26365_8_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram40_run box26365_8_gram40_left_eq box26365_8_gram40_right_eq box26365_8_gram41_checked box26365_8_gram56_checked

def box26365_8_gram38 : Tree 12 := .split 0 0x0 2 4 (-143245745537621) box26365_8_gram39 box26365_8_gram40
theorem box26365_8_gram38_checked : box26365_8_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_8_gram38_run box26365_8_gram38_left_eq box26365_8_gram38_right_eq box26365_8_gram39_checked box26365_8_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
