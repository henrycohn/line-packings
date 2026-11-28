module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram569_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram570_run0 : Option (Grid 11) := box17503_7_gram570_run0Rows.map Grid.ofRows
private theorem box17503_7_gram570_run0_eq : (box17503_7_gram569_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram570_run0 := by decide +kernel

private theorem box17503_7_gram570_run : box17503_7_gram569_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram570_run0 :=
  box17503_7_gram570_run0_eq

private def box17503_7_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram570_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram570_left : Option (Grid 11) := box17503_7_gram570_leftRows.map Grid.ofRows
private theorem box17503_7_gram570_left_eq : splitChild? row17503Orientation.signs box17503_7_gram570_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram570_left := by decide +kernel

private def box17503_7_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram570_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram570_right : Option (Grid 11) := box17503_7_gram570_rightRows.map Grid.ofRows
private theorem box17503_7_gram570_right_eq : splitChild? row17503Orientation.signs box17503_7_gram570_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram570_right := by decide +kernel

private def box17503_7_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram570_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_7_gram571_run0 : Option (Grid 11) := box17503_7_gram571_run0Rows.map Grid.ofRows
private theorem box17503_7_gram571_run0_eq : (box17503_7_gram570_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_7_gram571_run0 := by decide +kernel

private theorem box17503_7_gram571_run : box17503_7_gram570_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_7_gram571_run0 :=
  box17503_7_gram571_run0_eq

private def box17503_7_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram571_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram571_left : Option (Grid 11) := box17503_7_gram571_leftRows.map Grid.ofRows
private theorem box17503_7_gram571_left_eq : splitChild? row17503Orientation.signs box17503_7_gram571_run0 0 0 1 8 (123978338667382) false = box17503_7_gram571_left := by decide +kernel

private def box17503_7_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram571_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram571_right : Option (Grid 11) := box17503_7_gram571_rightRows.map Grid.ofRows
private theorem box17503_7_gram571_right_eq : splitChild? row17503Orientation.signs box17503_7_gram571_run0 0 0 1 8 (123978338667382) true = box17503_7_gram571_right := by decide +kernel

private def box17503_7_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram571_left.bind (run row17503Orientation.signs 4 0xa041408187318031))).map Grid.toRows)
private def box17503_7_gram572_run0 : Option (Grid 11) := box17503_7_gram572_run0Rows.map Grid.ofRows
private theorem box17503_7_gram572_run0_eq : (box17503_7_gram571_left.bind (run row17503Orientation.signs 4 0xa041408187318031)) = box17503_7_gram572_run0 := by decide +kernel

private theorem box17503_7_gram572_run : box17503_7_gram571_left.bind (run row17503Orientation.signs 4 0xa041408187318031) = box17503_7_gram572_run0 :=
  box17503_7_gram572_run0_eq

private def box17503_7_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram572_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram572_left : Option (Grid 11) := box17503_7_gram572_leftRows.map Grid.ofRows
private theorem box17503_7_gram572_left_eq : splitChild? row17503Orientation.signs box17503_7_gram572_run0 0 0 1 10 (108957103927980) false = box17503_7_gram572_left := by decide +kernel

private def box17503_7_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram572_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram572_right : Option (Grid 11) := box17503_7_gram572_rightRows.map Grid.ofRows
private theorem box17503_7_gram572_right_eq : splitChild? row17503Orientation.signs box17503_7_gram572_run0 0 0 1 10 (108957103927980) true = box17503_7_gram572_right := by decide +kernel

private def box17503_7_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram572_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081))).map Grid.toRows)
private def box17503_7_gram573_run0 : Option (Grid 11) := box17503_7_gram573_run0Rows.map Grid.ofRows
private theorem box17503_7_gram573_run0_eq : (box17503_7_gram572_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081)) = box17503_7_gram573_run0 := by decide +kernel

private theorem box17503_7_gram573_run : box17503_7_gram572_left.bind (run row17503Orientation.signs 4 0x9041408184a1a081) = box17503_7_gram573_run0 :=
  box17503_7_gram573_run0_eq

private def box17503_7_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram573_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram573_left : Option (Grid 11) := box17503_7_gram573_leftRows.map Grid.ofRows
private theorem box17503_7_gram573_left_eq : splitChild? row17503Orientation.signs box17503_7_gram573_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram573_left := by decide +kernel

private def box17503_7_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram573_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram573_right : Option (Grid 11) := box17503_7_gram573_rightRows.map Grid.ofRows
private theorem box17503_7_gram573_right_eq : splitChild? row17503Orientation.signs box17503_7_gram573_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram573_right := by decide +kernel

private def box17503_7_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram573_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802180215051a850a882a5918487a1a08184a0))).map Grid.toRows)
private def box17503_7_gram574_run0 : Option (Grid 11) := box17503_7_gram574_run0Rows.map Grid.ofRows
private theorem box17503_7_gram574_run0_eq : (box17503_7_gram573_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802180215051a850a882a5918487a1a08184a0)) = box17503_7_gram574_run0 := by decide +kernel

private def box17503_7_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram574_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802180))).map Grid.toRows)
private def box17503_7_gram574_run8 : Option (Grid 11) := box17503_7_gram574_run8Rows.map Grid.ofRows
private theorem box17503_7_gram574_run8_eq : (box17503_7_gram574_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802180)) = box17503_7_gram574_run8 := by decide +kernel

private def box17503_7_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram574_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram574_run16 : Option (Grid 11) := box17503_7_gram574_run16Rows.map Grid.ofRows
private theorem box17503_7_gram574_run16_eq : (box17503_7_gram574_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram574_run16 := by decide +kernel

private theorem box17503_7_gram574_run : box17503_7_gram573_left.bind (run row17503Orientation.signs 17 0x21a77296a28592a182a19781a251a9802180215051a850a882a5918487a1a08184a0) = box17503_7_gram574_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182a19781a251a9802180215051a850a882a5918487a1a08184a0 box17503_7_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182a19781a251a9802180 box17503_7_gram574_run8_eq (box17503_7_gram574_run16_eq))

def box17503_7_gram574 : Tree 11 := .close 17 0x21a77296a28592a182a19781a251a9802180215051a850a882a5918487a1a08184a0
private theorem box17503_7_gram574_checked : box17503_7_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram573_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram574_run (by decide +kernel)

private def box17503_7_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram573_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a08184a0))).map Grid.toRows)
private def box17503_7_gram575_run0 : Option (Grid 11) := box17503_7_gram575_run0Rows.map Grid.ofRows
private theorem box17503_7_gram575_run0_eq : (box17503_7_gram573_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a08184a0)) = box17503_7_gram575_run0 := by decide +kernel

private def box17503_7_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram575_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a0))).map Grid.toRows)
private def box17503_7_gram575_run8 : Option (Grid 11) := box17503_7_gram575_run8Rows.map Grid.ofRows
private theorem box17503_7_gram575_run8_eq : (box17503_7_gram575_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a0)) = box17503_7_gram575_run8 := by decide +kernel

private def box17503_7_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram575_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_7_gram575_run16 : Option (Grid 11) := box17503_7_gram575_run16Rows.map Grid.ofRows
private theorem box17503_7_gram575_run16_eq : (box17503_7_gram575_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_7_gram575_run16 := by decide +kernel

private theorem box17503_7_gram575_run : box17503_7_gram573_right.bind (run row17503Orientation.signs 22 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a08184a0) = box17503_7_gram575_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a08184a0 box17503_7_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a99276a285918482a1a9819781a251725184a0 box17503_7_gram575_run8_eq (box17503_7_gram575_run16_eq))

def box17503_7_gram575 : Tree 11 := .close 22 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a08184a0
private theorem box17503_7_gram575_checked : box17503_7_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram573_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram575_run (by decide +kernel)

def box17503_7_gram573 : Tree 11 := .split 4 0x9041408184a1a081 8 10 (-134299832650934) box17503_7_gram574 box17503_7_gram575
private theorem box17503_7_gram573_checked : box17503_7_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram572_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram573_run box17503_7_gram573_left_eq box17503_7_gram573_right_eq box17503_7_gram574_checked box17503_7_gram575_checked

private def box17503_7_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram572_right.bind (run row17503Orientation.signs 5 0x9041408151a484a1a081))).map Grid.toRows)
private def box17503_7_gram576_run0 : Option (Grid 11) := box17503_7_gram576_run0Rows.map Grid.ofRows
private theorem box17503_7_gram576_run0_eq : (box17503_7_gram572_right.bind (run row17503Orientation.signs 5 0x9041408151a484a1a081)) = box17503_7_gram576_run0 := by decide +kernel

private theorem box17503_7_gram576_run : box17503_7_gram572_right.bind (run row17503Orientation.signs 5 0x9041408151a484a1a081) = box17503_7_gram576_run0 :=
  box17503_7_gram576_run0_eq

private def box17503_7_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram576_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram576_left : Option (Grid 11) := box17503_7_gram576_leftRows.map Grid.ofRows
private theorem box17503_7_gram576_left_eq : splitChild? row17503Orientation.signs box17503_7_gram576_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram576_left := by decide +kernel

private def box17503_7_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram576_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram576_right : Option (Grid 11) := box17503_7_gram576_rightRows.map Grid.ofRows
private theorem box17503_7_gram576_right_eq : splitChild? row17503Orientation.signs box17503_7_gram576_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram576_right := by decide +kernel

private def box17503_7_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram576_left.bind (run row17503Orientation.signs 8 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180215051a850a882a5a2859184a08184a0))).map Grid.toRows)
private def box17503_7_gram577_run0 : Option (Grid 11) := box17503_7_gram577_run0Rows.map Grid.ofRows
private theorem box17503_7_gram577_run0_eq : (box17503_7_gram576_left.bind (run row17503Orientation.signs 8 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180215051a850a882a5a2859184a08184a0)) = box17503_7_gram577_run0 := by decide +kernel

private def box17503_7_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram577_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180))).map Grid.toRows)
private def box17503_7_gram577_run8 : Option (Grid 11) := box17503_7_gram577_run8Rows.map Grid.ofRows
private theorem box17503_7_gram577_run8_eq : (box17503_7_gram577_run0.bind (run row17503Orientation.signs 8 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180)) = box17503_7_gram577_run8 := by decide +kernel

private def box17503_7_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram577_run8.bind (run row17503Orientation.signs 7 0xa421218082404296a285928182a0))).map Grid.toRows)
private def box17503_7_gram577_run16 : Option (Grid 11) := box17503_7_gram577_run16Rows.map Grid.ofRows
private theorem box17503_7_gram577_run16_eq : (box17503_7_gram577_run8.bind (run row17503Orientation.signs 7 0xa421218082404296a285928182a0)) = box17503_7_gram577_run16 := by decide +kernel

private theorem box17503_7_gram577_run : box17503_7_gram576_left.bind (run row17503Orientation.signs 23 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180215051a850a882a5a2859184a08184a0) = box17503_7_gram577_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180215051a850a882a5a2859184a08184a0 box17503_7_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180 box17503_7_gram577_run8_eq (box17503_7_gram577_run16_eq))

def box17503_7_gram577 : Tree 11 := .close 23 0xa421218082404296a285928182a06480605292a142a1a25142a0a9802180215051a850a882a5a2859184a08184a0
private theorem box17503_7_gram577_checked : box17503_7_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram576_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram577_run (by decide +kernel)

private def box17503_7_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram576_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a075a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram578_run0 : Option (Grid 11) := box17503_7_gram578_run0Rows.map Grid.ofRows
private theorem box17503_7_gram578_run0_eq : (box17503_7_gram576_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a075a851a850a8918487a384a1a381a081)) = box17503_7_gram578_run0 := by decide +kernel

private def box17503_7_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram578_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a0))).map Grid.toRows)
private def box17503_7_gram578_run8 : Option (Grid 11) := box17503_7_gram578_run8Rows.map Grid.ofRows
private theorem box17503_7_gram578_run8_eq : (box17503_7_gram578_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a0)) = box17503_7_gram578_run8 := by decide +kernel

private def box17503_7_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram578_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a9809184))).map Grid.toRows)
private def box17503_7_gram578_run16 : Option (Grid 11) := box17503_7_gram578_run16Rows.map Grid.ofRows
private theorem box17503_7_gram578_run16_eq : (box17503_7_gram578_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285918475a1978184a082a0a9809184)) = box17503_7_gram578_run16 := by decide +kernel

private def box17503_7_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram578_run16.bind (run row17503Orientation.signs 5 0x312021a932a8927672a5))).map Grid.toRows)
private def box17503_7_gram578_run24 : Option (Grid 11) := box17503_7_gram578_run24Rows.map Grid.ofRows
private theorem box17503_7_gram578_run24_eq : (box17503_7_gram578_run16.bind (run row17503Orientation.signs 5 0x312021a932a8927672a5)) = box17503_7_gram578_run24 := by decide +kernel

private theorem box17503_7_gram578_run : box17503_7_gram576_right.bind (run row17503Orientation.signs 29 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a075a851a850a8918487a384a1a381a081) = box17503_7_gram578_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a075a851a850a8918487a384a1a381a081 box17503_7_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a0 box17503_7_gram578_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a8927672a5a285918475a1978184a082a0a9809184 box17503_7_gram578_run16_eq (box17503_7_gram578_run24_eq)))

def box17503_7_gram578 : Tree 11 := .close 29 0x312021a932a8927672a5a285918475a1978184a082a0a980918471839062605287a14081a251904184a075a851a850a8918487a384a1a381a081
private theorem box17503_7_gram578_checked : box17503_7_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram576_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram578_run (by decide +kernel)

def box17503_7_gram576 : Tree 11 := .split 5 0x9041408151a484a1a081 8 10 (-134299832650934) box17503_7_gram577 box17503_7_gram578
private theorem box17503_7_gram576_checked : box17503_7_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram572_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram576_run box17503_7_gram576_left_eq box17503_7_gram576_right_eq box17503_7_gram577_checked box17503_7_gram578_checked

def box17503_7_gram572 : Tree 11 := .split 4 0xa041408187318031 1 10 (108957103927980) box17503_7_gram573 box17503_7_gram576
private theorem box17503_7_gram572_checked : box17503_7_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram572_run box17503_7_gram572_left_eq box17503_7_gram572_right_eq box17503_7_gram573_checked box17503_7_gram576_checked

private def box17503_7_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram571_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram579_run0 : Option (Grid 11) := box17503_7_gram579_run0Rows.map Grid.ofRows
private theorem box17503_7_gram579_run0_eq : (box17503_7_gram571_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram579_run0 := by decide +kernel

private theorem box17503_7_gram579_run : box17503_7_gram571_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram579_run0 :=
  box17503_7_gram579_run0_eq

private def box17503_7_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram579_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram579_left : Option (Grid 11) := box17503_7_gram579_leftRows.map Grid.ofRows
private theorem box17503_7_gram579_left_eq : splitChild? row17503Orientation.signs box17503_7_gram579_run0 0 0 1 10 (108957103927980) false = box17503_7_gram579_left := by decide +kernel

private def box17503_7_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram579_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram579_right : Option (Grid 11) := box17503_7_gram579_rightRows.map Grid.ofRows
private theorem box17503_7_gram579_right_eq : splitChild? row17503Orientation.signs box17503_7_gram579_run0 0 0 1 10 (108957103927980) true = box17503_7_gram579_right := by decide +kernel

private def box17503_7_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram579_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram580_run0 : Option (Grid 11) := box17503_7_gram580_run0Rows.map Grid.ofRows
private theorem box17503_7_gram580_run0_eq : (box17503_7_gram579_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram580_run0 := by decide +kernel

private theorem box17503_7_gram580_run : box17503_7_gram579_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram580_run0 :=
  box17503_7_gram580_run0_eq

private def box17503_7_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram580_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram580_left : Option (Grid 11) := box17503_7_gram580_leftRows.map Grid.ofRows
private theorem box17503_7_gram580_left_eq : splitChild? row17503Orientation.signs box17503_7_gram580_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram580_left := by decide +kernel

private def box17503_7_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram580_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram580_right : Option (Grid 11) := box17503_7_gram580_rightRows.map Grid.ofRows
private theorem box17503_7_gram580_right_eq : splitChild? row17503Orientation.signs box17503_7_gram580_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram580_right := by decide +kernel

private def box17503_7_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram580_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285))).map Grid.toRows)
private def box17503_7_gram581_run0 : Option (Grid 11) := box17503_7_gram581_run0Rows.map Grid.ofRows
private theorem box17503_7_gram581_run0_eq : (box17503_7_gram580_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285)) = box17503_7_gram581_run0 := by decide +kernel

private theorem box17503_7_gram581_run : box17503_7_gram580_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285) = box17503_7_gram581_run0 :=
  box17503_7_gram581_run0_eq

private def box17503_7_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram581_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram581_left : Option (Grid 11) := box17503_7_gram581_leftRows.map Grid.ofRows
private theorem box17503_7_gram581_left_eq : splitChild? row17503Orientation.signs box17503_7_gram581_run0 0 0 1 8 (136258057965871) false = box17503_7_gram581_left := by decide +kernel

private def box17503_7_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram581_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram581_right : Option (Grid 11) := box17503_7_gram581_rightRows.map Grid.ofRows
private theorem box17503_7_gram581_right_eq : splitChild? row17503Orientation.signs box17503_7_gram581_run0 0 0 1 8 (136258057965871) true = box17503_7_gram581_right := by decide +kernel

private def box17503_7_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram581_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a8918484a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram582_run0 : Option (Grid 11) := box17503_7_gram582_run0Rows.map Grid.ofRows
private theorem box17503_7_gram582_run0_eq : (box17503_7_gram581_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a8918484a1a981a0818031)) = box17503_7_gram582_run0 := by decide +kernel

private def box17503_7_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram582_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180))).map Grid.toRows)
private def box17503_7_gram582_run8 : Option (Grid 11) := box17503_7_gram582_run8Rows.map Grid.ofRows
private theorem box17503_7_gram582_run8_eq : (box17503_7_gram582_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180)) = box17503_7_gram582_run8 := by decide +kernel

private theorem box17503_7_gram582_run : box17503_7_gram581_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a02180215051a850a8918484a1a981a0818031) = box17503_7_gram582_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a02180215051a850a8918484a1a981a0818031 box17503_7_gram582_run0_eq (box17503_7_gram582_run8_eq)

def box17503_7_gram582 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a02180215051a850a8918484a1a981a0818031
private theorem box17503_7_gram582_checked : box17503_7_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram581_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram582_run (by decide +kernel)

private def box17503_7_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram581_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a8a28582a021a091a890a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram583_run0 : Option (Grid 11) := box17503_7_gram583_run0Rows.map Grid.ofRows
private theorem box17503_7_gram583_run0_eq : (box17503_7_gram581_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a8a28582a021a091a890a1a981a381a0818031)) = box17503_7_gram583_run0 := by decide +kernel

private def box17503_7_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram583_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a8a285))).map Grid.toRows)
private def box17503_7_gram583_run8 : Option (Grid 11) := box17503_7_gram583_run8Rows.map Grid.ofRows
private theorem box17503_7_gram583_run8_eq : (box17503_7_gram583_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a9802130321032a8a285)) = box17503_7_gram583_run8 := by decide +kernel

private def box17503_7_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram583_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_7_gram583_run16 : Option (Grid 11) := box17503_7_gram583_run16Rows.map Grid.ofRows
private theorem box17503_7_gram583_run16_eq : (box17503_7_gram583_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_7_gram583_run16 := by decide +kernel

private theorem box17503_7_gram583_run : box17503_7_gram581_right.bind (run row17503Orientation.signs 17 0x927697a192a172a1a9802130321032a8a28582a021a091a890a1a981a381a0818031) = box17503_7_gram583_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a9802130321032a8a28582a021a091a890a1a981a381a0818031 box17503_7_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a9802130321032a8a285 box17503_7_gram583_run8_eq (box17503_7_gram583_run16_eq))

def box17503_7_gram583 : Tree 11 := .close 17 0x927697a192a172a1a9802130321032a8a28582a021a091a890a1a981a381a0818031
private theorem box17503_7_gram583_checked : box17503_7_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram581_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram583_run (by decide +kernel)

def box17503_7_gram581 : Tree 11 := .split 5 0x9083938191a882a5a285 1 8 (136258057965871) box17503_7_gram582 box17503_7_gram583
private theorem box17503_7_gram581_checked : box17503_7_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram581_run box17503_7_gram581_left_eq box17503_7_gram581_right_eq box17503_7_gram582_checked box17503_7_gram583_checked

private def box17503_7_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram580_right.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251904151a8512050a8918484a140a1a081))).map Grid.toRows)
private def box17503_7_gram584_run0 : Option (Grid 11) := box17503_7_gram584_run0Rows.map Grid.ofRows
private theorem box17503_7_gram584_run0_eq : (box17503_7_gram580_right.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251904151a8512050a8918484a140a1a081)) = box17503_7_gram584_run0 := by decide +kernel

private def box17503_7_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram584_run0.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251))).map Grid.toRows)
private def box17503_7_gram584_run8 : Option (Grid 11) := box17503_7_gram584_run8Rows.map Grid.ofRows
private theorem box17503_7_gram584_run8_eq : (box17503_7_gram584_run0.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251)) = box17503_7_gram584_run8 := by decide +kernel

private def box17503_7_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram584_run8.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0))).map Grid.toRows)
private def box17503_7_gram584_run16 : Option (Grid 11) := box17503_7_gram584_run16Rows.map Grid.ofRows
private theorem box17503_7_gram584_run16_eq : (box17503_7_gram584_run8.bind (run row17503Orientation.signs 8 0xa1422180824042989276976292a172a142a140a121a0)) = box17503_7_gram584_run16 := by decide +kernel

private def box17503_7_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram584_run16.bind (run row17503Orientation.signs 3 0xa14221808240))).map Grid.toRows)
private def box17503_7_gram584_run24 : Option (Grid 11) := box17503_7_gram584_run24Rows.map Grid.ofRows
private theorem box17503_7_gram584_run24_eq : (box17503_7_gram584_run16.bind (run row17503Orientation.signs 3 0xa14221808240)) = box17503_7_gram584_run24 := by decide +kernel

private theorem box17503_7_gram584_run : box17503_7_gram580_right.bind (run row17503Orientation.signs 27 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251904151a8512050a8918484a140a1a081) = box17503_7_gram584_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251904151a8512050a8918484a140a1a081 box17503_7_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251 box17503_7_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa1422180824042989276976292a172a142a140a121a0 box17503_7_gram584_run16_eq (box17503_7_gram584_run24_eq)))

def box17503_7_gram584 : Tree 11 := .close 27 0xa1422180824042989276976292a172a142a140a121a0a285a08282a0a28582a042a0a980a251904151a8512050a8918484a140a1a081
private theorem box17503_7_gram584_checked : box17503_7_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram584_run (by decide +kernel)

def box17503_7_gram580 : Tree 11 := .split 3 0xa041408184a1 8 10 (-134299832650934) box17503_7_gram581 box17503_7_gram584
private theorem box17503_7_gram580_checked : box17503_7_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram579_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram580_run box17503_7_gram580_left_eq box17503_7_gram580_right_eq box17503_7_gram581_checked box17503_7_gram584_checked

private def box17503_7_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram579_right.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_7_gram585_run0 : Option (Grid 11) := box17503_7_gram585_run0Rows.map Grid.ofRows
private theorem box17503_7_gram585_run0_eq : (box17503_7_gram579_right.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_7_gram585_run0 := by decide +kernel

private theorem box17503_7_gram585_run : box17503_7_gram579_right.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_7_gram585_run0 :=
  box17503_7_gram585_run0_eq

private def box17503_7_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram585_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram585_left : Option (Grid 11) := box17503_7_gram585_leftRows.map Grid.ofRows
private theorem box17503_7_gram585_left_eq : splitChild? row17503Orientation.signs box17503_7_gram585_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram585_left := by decide +kernel

private def box17503_7_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram585_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram585_right : Option (Grid 11) := box17503_7_gram585_rightRows.map Grid.ofRows
private theorem box17503_7_gram585_right_eq : splitChild? row17503Orientation.signs box17503_7_gram585_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram585_right := by decide +kernel

private def box17503_7_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram585_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_7_gram586_run0 : Option (Grid 11) := box17503_7_gram586_run0Rows.map Grid.ofRows
private theorem box17503_7_gram586_run0_eq : (box17503_7_gram585_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_7_gram586_run0 := by decide +kernel

private theorem box17503_7_gram586_run : box17503_7_gram585_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_7_gram586_run0 :=
  box17503_7_gram586_run0_eq

private def box17503_7_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram586_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram586_left : Option (Grid 11) := box17503_7_gram586_leftRows.map Grid.ofRows
private theorem box17503_7_gram586_left_eq : splitChild? row17503Orientation.signs box17503_7_gram586_run0 0 0 1 8 (136258057965871) false = box17503_7_gram586_left := by decide +kernel

private def box17503_7_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram586_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram586_right : Option (Grid 11) := box17503_7_gram586_rightRows.map Grid.ofRows
private theorem box17503_7_gram586_right_eq : splitChild? row17503Orientation.signs box17503_7_gram586_run0 0 0 1 8 (136258057965871) true = box17503_7_gram586_right := by decide +kernel

private def box17503_7_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram586_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183a0814081a03153a884a1a981a3818031))).map Grid.toRows)
private def box17503_7_gram587_run0 : Option (Grid 11) := box17503_7_gram587_run0Rows.map Grid.ofRows
private theorem box17503_7_gram587_run0_eq : (box17503_7_gram586_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183a0814081a03153a884a1a981a3818031)) = box17503_7_gram587_run0 := by decide +kernel

private def box17503_7_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram587_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183))).map Grid.toRows)
private def box17503_7_gram587_run8 : Option (Grid 11) := box17503_7_gram587_run8Rows.map Grid.ofRows
private theorem box17503_7_gram587_run8_eq : (box17503_7_gram587_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183)) = box17503_7_gram587_run8 := by decide +kernel

private def box17503_7_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram587_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a16480213061203210))).map Grid.toRows)
private def box17503_7_gram587_run16 : Option (Grid 11) := box17503_7_gram587_run16Rows.map Grid.ofRows
private theorem box17503_7_gram587_run16_eq : (box17503_7_gram587_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a16480213061203210)) = box17503_7_gram587_run16 := by decide +kernel

private theorem box17503_7_gram587_run : box17503_7_gram586_left.bind (run row17503Orientation.signs 24 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183a0814081a03153a884a1a981a3818031) = box17503_7_gram587_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183a0814081a03153a884a1a981a3818031 box17503_7_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183 box17503_7_gram587_run8_eq (box17503_7_gram587_run16_eq))

def box17503_7_gram587 : Tree 11 := .close 24 0x2176619491a272a1648021306120321032a8a285605282a0215051a850a85183a0814081a03153a884a1a981a3818031
private theorem box17503_7_gram587_checked : box17503_7_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram586_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram587_run (by decide +kernel)

private def box17503_7_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram586_right.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a891a851a87483718387a184a1a3814381))).map Grid.toRows)
private def box17503_7_gram588_run0 : Option (Grid 11) := box17503_7_gram588_run0Rows.map Grid.ofRows
private theorem box17503_7_gram588_run0_eq : (box17503_7_gram586_right.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a891a851a87483718387a184a1a3814381)) = box17503_7_gram588_run0 := by decide +kernel

private def box17503_7_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a8))).map Grid.toRows)
private def box17503_7_gram588_run8 : Option (Grid 11) := box17503_7_gram588_run8Rows.map Grid.ofRows
private theorem box17503_7_gram588_run8_eq : (box17503_7_gram588_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a8)) = box17503_7_gram588_run8 := by decide +kernel

private def box17503_7_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a79543))).map Grid.toRows)
private def box17503_7_gram588_run16 : Option (Grid 11) := box17503_7_gram588_run16Rows.map Grid.ofRows
private theorem box17503_7_gram588_run16_eq : (box17503_7_gram588_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a79543)) = box17503_7_gram588_run16 := by decide +kernel

private def box17503_7_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a251725151986194))).map Grid.toRows)
private def box17503_7_gram588_run24 : Option (Grid 11) := box17503_7_gram588_run24Rows.map Grid.ofRows
private theorem box17503_7_gram588_run24_eq : (box17503_7_gram588_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a251725151986194)) = box17503_7_gram588_run24 := by decide +kernel

private def box17503_7_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run24.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a94296))).map Grid.toRows)
private def box17503_7_gram588_run32 : Option (Grid 11) := box17503_7_gram588_run32Rows.map Grid.ofRows
private theorem box17503_7_gram588_run32_eq : (box17503_7_gram588_run24.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1a2517251425164802130321021a94296)) = box17503_7_gram588_run32 := by decide +kernel

private def box17503_7_gram588_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run32.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1))).map Grid.toRows)
private def box17503_7_gram588_run40 : Option (Grid 11) := box17503_7_gram588_run40Rows.map Grid.ofRows
private theorem box17503_7_gram588_run40_eq : (box17503_7_gram588_run32.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243615242a1)) = box17503_7_gram588_run40 := by decide +kernel

private def box17503_7_gram588_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram588_run40.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram588_run48 : Option (Grid 11) := box17503_7_gram588_run48Rows.map Grid.ofRows
private theorem box17503_7_gram588_run48_eq : (box17503_7_gram588_run40.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram588_run48 := by decide +kernel

private theorem box17503_7_gram588_run : box17503_7_gram586_right.bind (run row17503Orientation.signs 49 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a891a851a87483718387a184a1a3814381) = box17503_7_gram588_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a891a851a87483718387a184a1a3814381 box17503_7_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a8 box17503_7_gram588_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a79543 box17503_7_gram588_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a251725151986194 box17503_7_gram588_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772962176a285619492438243615242a1a2517251425164802130321021a94296 box17503_7_gram588_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772962176a285619492438243615242a1 box17503_7_gram588_run40_eq (box17503_7_gram588_run48_eq))))))

def box17503_7_gram588 : Tree 11 := .close 49 0x21a772962176a285619492438243615242a1a2517251425164802130321021a942969276605292a16571a2517251519861949543504375a154a151a8519864a7954397a174a154a1938143814081a94153a891a851a87483718387a184a1a3814381
private theorem box17503_7_gram588_checked : box17503_7_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram586_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram588_run (by decide +kernel)

def box17503_7_gram586 : Tree 11 := .split 2 0x82a5a285 1 8 (136258057965871) box17503_7_gram587 box17503_7_gram588
private theorem box17503_7_gram586_checked : box17503_7_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram585_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram586_run box17503_7_gram586_left_eq box17503_7_gram586_right_eq box17503_7_gram587_checked box17503_7_gram588_checked

private def box17503_7_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram585_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381))).map Grid.toRows)
private def box17503_7_gram589_run0 : Option (Grid 11) := box17503_7_gram589_run0Rows.map Grid.ofRows
private theorem box17503_7_gram589_run0_eq : (box17503_7_gram585_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381)) = box17503_7_gram589_run0 := by decide +kernel

private theorem box17503_7_gram589_run : box17503_7_gram585_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381) = box17503_7_gram589_run0 :=
  box17503_7_gram589_run0_eq

private def box17503_7_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram589_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram589_left : Option (Grid 11) := box17503_7_gram589_leftRows.map Grid.ofRows
private theorem box17503_7_gram589_left_eq : splitChild? row17503Orientation.signs box17503_7_gram589_run0 0 0 1 8 (136258057965871) false = box17503_7_gram589_left := by decide +kernel

private def box17503_7_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram589_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram589_right : Option (Grid 11) := box17503_7_gram589_rightRows.map Grid.ofRows
private theorem box17503_7_gram589_right_eq : splitChild? row17503Orientation.signs box17503_7_gram589_run0 0 0 1 8 (136258057965871) true = box17503_7_gram589_right := by decide +kernel

private def box17503_7_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram589_left.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a89184908487a384a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram590_run0 : Option (Grid 11) := box17503_7_gram590_run0Rows.map Grid.ofRows
private theorem box17503_7_gram590_run0_eq : (box17503_7_gram589_left.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a89184908487a384a190a140a1a981a381a0818031)) = box17503_7_gram590_run0 := by decide +kernel

private def box17503_7_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram590_run0.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a891849084))).map Grid.toRows)
private def box17503_7_gram590_run8 : Option (Grid 11) := box17503_7_gram590_run8Rows.map Grid.ofRows
private theorem box17503_7_gram590_run8_eq : (box17503_7_gram590_run0.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a891849084)) = box17503_7_gram590_run8 := by decide +kernel

private def box17503_7_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram590_run8.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0))).map Grid.toRows)
private def box17503_7_gram590_run16 : Option (Grid 11) := box17503_7_gram590_run16Rows.map Grid.ofRows
private theorem box17503_7_gram590_run16_eq : (box17503_7_gram590_run8.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0)) = box17503_7_gram590_run16 := by decide +kernel

private def box17503_7_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram590_run16.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5))).map Grid.toRows)
private def box17503_7_gram590_run24 : Option (Grid 11) := box17503_7_gram590_run24Rows.map Grid.ofRows
private theorem box17503_7_gram590_run24_eq : (box17503_7_gram590_run16.bind (run row17503Orientation.signs 8 0xa4212180812082104298219882a721a77296927672a5)) = box17503_7_gram590_run24 := by decide +kernel

private def box17503_7_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram590_run24.bind (run row17503Orientation.signs 3 0xa42121808120))).map Grid.toRows)
private def box17503_7_gram590_run32 : Option (Grid 11) := box17503_7_gram590_run32Rows.map Grid.ofRows
private theorem box17503_7_gram590_run32_eq : (box17503_7_gram590_run24.bind (run row17503Orientation.signs 3 0xa42121808120)) = box17503_7_gram590_run32 := by decide +kernel

private theorem box17503_7_gram590_run : box17503_7_gram589_left.bind (run row17503Orientation.signs 35 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a89184908487a384a190a140a1a981a381a0818031) = box17503_7_gram590_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a89184908487a384a190a140a1a981a381a0818031 box17503_7_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a891849084 box17503_7_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0 box17503_7_gram590_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa4212180812082104298219882a721a77296927672a5 box17503_7_gram590_run24_eq (box17503_7_gram590_run32_eq))))

def box17503_7_gram590 : Tree 11 := .close 35 0xa4212180812082104298219882a721a77296927672a5a28597a187a175a192a1a25182a042a0a9802180215075a851a850a89184908487a384a190a140a1a981a381a0818031
private theorem box17503_7_gram590_checked : box17503_7_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram589_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram590_run (by decide +kernel)

private def box17503_7_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram589_right.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a891a851a887a390a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram591_run0 : Option (Grid 11) := box17503_7_gram591_run0Rows.map Grid.ofRows
private theorem box17503_7_gram591_run0_eq : (box17503_7_gram589_right.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a891a851a887a390a1a981a381a0818031)) = box17503_7_gram591_run0 := by decide +kernel

private def box17503_7_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram591_run0.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a8))).map Grid.toRows)
private def box17503_7_gram591_run8 : Option (Grid 11) := box17503_7_gram591_run8Rows.map Grid.ofRows
private theorem box17503_7_gram591_run8_eq : (box17503_7_gram591_run0.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a8)) = box17503_7_gram591_run8 := by decide +kernel

private def box17503_7_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram591_run8.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a9802130))).map Grid.toRows)
private def box17503_7_gram591_run16 : Option (Grid 11) := box17503_7_gram591_run16Rows.map Grid.ofRows
private theorem box17503_7_gram591_run16_eq : (box17503_7_gram591_run8.bind (run row17503Orientation.signs 8 0x81208210219882a721a772969276a28597a192a1725182a0a9802130)) = box17503_7_gram591_run16 := by decide +kernel

private def box17503_7_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram591_run16.bind (run row17503Orientation.signs 6 0x81208210219882a721a77296))).map Grid.toRows)
private def box17503_7_gram591_run24 : Option (Grid 11) := box17503_7_gram591_run24Rows.map Grid.ofRows
private theorem box17503_7_gram591_run24_eq : (box17503_7_gram591_run16.bind (run row17503Orientation.signs 6 0x81208210219882a721a77296)) = box17503_7_gram591_run24 := by decide +kernel

private theorem box17503_7_gram591_run : box17503_7_gram589_right.bind (run row17503Orientation.signs 30 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a891a851a887a390a1a981a381a0818031) = box17503_7_gram591_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a891a851a887a390a1a981a381a0818031 box17503_7_gram591_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a8 box17503_7_gram591_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x81208210219882a721a772969276a28597a192a1725182a0a9802130 box17503_7_gram591_run16_eq (box17503_7_gram591_run24_eq)))

def box17503_7_gram591 : Tree 11 := .close 30 0x81208210219882a721a772969276a28597a192a1725182a0a980213032a8a285718387a175a1908182a075a891a851a887a390a1a981a381a0818031
private theorem box17503_7_gram591_checked : box17503_7_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram589_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram591_run (by decide +kernel)

def box17503_7_gram589 : Tree 11 := .split 4 0xa031903191a8a381 1 8 (136258057965871) box17503_7_gram590 box17503_7_gram591
private theorem box17503_7_gram589_checked : box17503_7_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram585_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram589_run box17503_7_gram589_left_eq box17503_7_gram589_right_eq box17503_7_gram590_checked box17503_7_gram591_checked

def box17503_7_gram585 : Tree 11 := .split 3 0x938191a451a4 8 10 (-134299832650934) box17503_7_gram586 box17503_7_gram589
private theorem box17503_7_gram585_checked : box17503_7_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram585_run box17503_7_gram585_left_eq box17503_7_gram585_right_eq box17503_7_gram586_checked box17503_7_gram589_checked

def box17503_7_gram579 : Tree 11 := .split 1 0x8031 1 10 (108957103927980) box17503_7_gram580 box17503_7_gram585
private theorem box17503_7_gram579_checked : box17503_7_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram579_run box17503_7_gram579_left_eq box17503_7_gram579_right_eq box17503_7_gram580_checked box17503_7_gram585_checked

def box17503_7_gram571 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (123978338667382) box17503_7_gram572 box17503_7_gram579
private theorem box17503_7_gram571_checked : box17503_7_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram571_run box17503_7_gram571_left_eq box17503_7_gram571_right_eq box17503_7_gram572_checked box17503_7_gram579_checked

private theorem box17503_7_gram592_run : box17503_7_gram570_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram570_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram570_right

private def box17503_7_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram570_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram592_left : Option (Grid 11) := box17503_7_gram592_leftRows.map Grid.ofRows
private theorem box17503_7_gram592_left_eq : splitChild? row17503Orientation.signs box17503_7_gram570_right 0 0 1 8 (123978338667382) false = box17503_7_gram592_left := by decide +kernel

private def box17503_7_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram570_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram592_right : Option (Grid 11) := box17503_7_gram592_rightRows.map Grid.ofRows
private theorem box17503_7_gram592_right_eq : splitChild? row17503Orientation.signs box17503_7_gram570_right 0 0 1 8 (123978338667382) true = box17503_7_gram592_right := by decide +kernel

private def box17503_7_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram592_left.bind (run row17503Orientation.signs 8 0x90419184408184a051a050a8a081a08384a1a381408187318031))).map Grid.toRows)
private def box17503_7_gram593_run0 : Option (Grid 11) := box17503_7_gram593_run0Rows.map Grid.ofRows
private theorem box17503_7_gram593_run0_eq : (box17503_7_gram592_left.bind (run row17503Orientation.signs 8 0x90419184408184a051a050a8a081a08384a1a381408187318031)) = box17503_7_gram593_run0 := by decide +kernel

private def box17503_7_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram593_run0.bind (run row17503Orientation.signs 5 0x90419184408184a051a0))).map Grid.toRows)
private def box17503_7_gram593_run8 : Option (Grid 11) := box17503_7_gram593_run8Rows.map Grid.ofRows
private theorem box17503_7_gram593_run8_eq : (box17503_7_gram593_run0.bind (run row17503Orientation.signs 5 0x90419184408184a051a0)) = box17503_7_gram593_run8 := by decide +kernel

private theorem box17503_7_gram593_run : box17503_7_gram592_left.bind (run row17503Orientation.signs 13 0x90419184408184a051a050a8a081a08384a1a381408187318031) = box17503_7_gram593_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90419184408184a051a050a8a081a08384a1a381408187318031 box17503_7_gram593_run0_eq (box17503_7_gram593_run8_eq)

private def box17503_7_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram593_run8 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram593_left : Option (Grid 11) := box17503_7_gram593_leftRows.map Grid.ofRows
private theorem box17503_7_gram593_left_eq : splitChild? row17503Orientation.signs box17503_7_gram593_run8 0 0 8 10 (-108957103927982) false = box17503_7_gram593_left := by decide +kernel

private def box17503_7_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram593_run8 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram593_right : Option (Grid 11) := box17503_7_gram593_rightRows.map Grid.ofRows
private theorem box17503_7_gram593_right_eq : splitChild? row17503Orientation.signs box17503_7_gram593_run8 0 0 8 10 (-108957103927982) true = box17503_7_gram593_right := by decide +kernel

private def box17503_7_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram593_left.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1408184a075a851a882a587a3a381a081))).map Grid.toRows)
private def box17503_7_gram594_run0 : Option (Grid 11) := box17503_7_gram594_run0Rows.map Grid.ofRows
private theorem box17503_7_gram594_run0_eq : (box17503_7_gram593_left.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1408184a075a851a882a587a3a381a081)) = box17503_7_gram594_run0 := by decide +kernel

private def box17503_7_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram594_run0.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1))).map Grid.toRows)
private def box17503_7_gram594_run8 : Option (Grid 11) := box17503_7_gram594_run8Rows.map Grid.ofRows
private theorem box17503_7_gram594_run8_eq : (box17503_7_gram594_run0.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1)) = box17503_7_gram594_run8 := by decide +kernel

private def box17503_7_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram594_run8.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8))).map Grid.toRows)
private def box17503_7_gram594_run16 : Option (Grid 11) := box17503_7_gram594_run16Rows.map Grid.ofRows
private theorem box17503_7_gram594_run16_eq : (box17503_7_gram594_run8.bind (run row17503Orientation.signs 8 0x9276918490849781725184a075a850a8a08791844081873184a070a8)) = box17503_7_gram594_run16 := by decide +kernel

private def box17503_7_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram594_run16.bind (run row17503Orientation.signs 6 0x9276918490849781725184a0))).map Grid.toRows)
private def box17503_7_gram594_run24 : Option (Grid 11) := box17503_7_gram594_run24Rows.map Grid.ofRows
private theorem box17503_7_gram594_run24_eq : (box17503_7_gram594_run16.bind (run row17503Orientation.signs 6 0x9276918490849781725184a0)) = box17503_7_gram594_run24 := by decide +kernel

private theorem box17503_7_gram594_run : box17503_7_gram593_left.bind (run row17503Orientation.signs 30 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1408184a075a851a882a587a3a381a081) = box17503_7_gram594_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1408184a075a851a882a587a3a381a081 box17503_7_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1 box17503_7_gram594_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276918490849781725184a075a850a8a08791844081873184a070a8 box17503_7_gram594_run16_eq (box17503_7_gram594_run24_eq)))

private def box17503_7_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram594_run24 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram594_left : Option (Grid 11) := box17503_7_gram594_leftRows.map Grid.ofRows
private theorem box17503_7_gram594_left_eq : splitChild? row17503Orientation.signs box17503_7_gram594_run24 0 0 1 10 (108957103927980) false = box17503_7_gram594_left := by decide +kernel

private def box17503_7_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram594_run24 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram594_right : Option (Grid 11) := box17503_7_gram594_rightRows.map Grid.ofRows
private theorem box17503_7_gram594_right_eq : splitChild? row17503Orientation.signs box17503_7_gram594_run24 0 0 1 10 (108957103927980) true = box17503_7_gram594_right := by decide +kernel

private def box17503_7_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram594_left.bind (run row17503Orientation.signs 8 0x905292a0a940a28550a2905292a182a1a981a081a2519580))).map Grid.toRows)
private def box17503_7_gram595_run0 : Option (Grid 11) := box17503_7_gram595_run0Rows.map Grid.ofRows
private theorem box17503_7_gram595_run0_eq : (box17503_7_gram594_left.bind (run row17503Orientation.signs 8 0x905292a0a940a28550a2905292a182a1a981a081a2519580)) = box17503_7_gram595_run0 := by decide +kernel

private def box17503_7_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram595_run0.bind (run row17503Orientation.signs 4 0x905292a0a940a285))).map Grid.toRows)
private def box17503_7_gram595_run8 : Option (Grid 11) := box17503_7_gram595_run8Rows.map Grid.ofRows
private theorem box17503_7_gram595_run8_eq : (box17503_7_gram595_run0.bind (run row17503Orientation.signs 4 0x905292a0a940a285)) = box17503_7_gram595_run8 := by decide +kernel

private theorem box17503_7_gram595_run : box17503_7_gram594_left.bind (run row17503Orientation.signs 12 0x905292a0a940a28550a2905292a182a1a981a081a2519580) = box17503_7_gram595_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a0a940a28550a2905292a182a1a981a081a2519580 box17503_7_gram595_run0_eq (box17503_7_gram595_run8_eq)

def box17503_7_gram595 : Tree 11 := .close 12 0x905292a0a940a28550a2905292a182a1a981a081a2519580
private theorem box17503_7_gram595_checked : box17503_7_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram594_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram595_run (by decide +kernel)

private def box17503_7_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram594_right.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276918482a197819381a251725184a0918051a8905292a1a981a081a2519580))).map Grid.toRows)
private def box17503_7_gram596_run0 : Option (Grid 11) := box17503_7_gram596_run0Rows.map Grid.ofRows
private theorem box17503_7_gram596_run0_eq : (box17503_7_gram594_right.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276918482a197819381a251725184a0918051a8905292a1a981a081a2519580)) = box17503_7_gram596_run0 := by decide +kernel

private def box17503_7_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram596_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276918482a197819381a251725184a0))).map Grid.toRows)
private def box17503_7_gram596_run8 : Option (Grid 11) := box17503_7_gram596_run8Rows.map Grid.ofRows
private theorem box17503_7_gram596_run8_eq : (box17503_7_gram596_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276918482a197819381a251725184a0)) = box17503_7_gram596_run8 := by decide +kernel

private def box17503_7_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram596_run8.bind (run row17503Orientation.signs 6 0x9321218021308210321021a9))).map Grid.toRows)
private def box17503_7_gram596_run16 : Option (Grid 11) := box17503_7_gram596_run16Rows.map Grid.ofRows
private theorem box17503_7_gram596_run16_eq : (box17503_7_gram596_run8.bind (run row17503Orientation.signs 6 0x9321218021308210321021a9)) = box17503_7_gram596_run16 := by decide +kernel

private theorem box17503_7_gram596_run : box17503_7_gram594_right.bind (run row17503Orientation.signs 22 0x9321218021308210321021a99276918482a197819381a251725184a0918051a8905292a1a981a081a2519580) = box17503_7_gram596_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9321218021308210321021a99276918482a197819381a251725184a0918051a8905292a1a981a081a2519580 box17503_7_gram596_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9321218021308210321021a99276918482a197819381a251725184a0 box17503_7_gram596_run8_eq (box17503_7_gram596_run16_eq))

def box17503_7_gram596 : Tree 11 := .close 22 0x9321218021308210321021a99276918482a197819381a251725184a0918051a8905292a1a981a081a2519580
private theorem box17503_7_gram596_checked : box17503_7_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram594_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram596_run (by decide +kernel)

def box17503_7_gram594 : Tree 11 := .split 30 0x9276918490849781725184a075a850a8a08791844081873184a070a8a087718387a1408184a070a887a575a1408184a075a851a882a587a3a381a081 1 10 (108957103927980) box17503_7_gram595 box17503_7_gram596
private theorem box17503_7_gram594_checked : box17503_7_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram593_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram594_run box17503_7_gram594_left_eq box17503_7_gram594_right_eq box17503_7_gram595_checked box17503_7_gram596_checked

private def box17503_7_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram593_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081a25184a051a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_7_gram597_run0 : Option (Grid 11) := box17503_7_gram597_run0Rows.map Grid.ofRows
private theorem box17503_7_gram597_run0_eq : (box17503_7_gram593_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081a25184a051a887a3a381a081408184a0)) = box17503_7_gram597_run0 := by decide +kernel

private def box17503_7_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram597_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081))).map Grid.toRows)
private def box17503_7_gram597_run8 : Option (Grid 11) := box17503_7_gram597_run8Rows.map Grid.ofRows
private theorem box17503_7_gram597_run8_eq : (box17503_7_gram597_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081)) = box17503_7_gram597_run8 := by decide +kernel

private def box17503_7_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram597_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8))).map Grid.toRows)
private def box17503_7_gram597_run16 : Option (Grid 11) := box17503_7_gram597_run16Rows.map Grid.ofRows
private theorem box17503_7_gram597_run16_eq : (box17503_7_gram597_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8)) = box17503_7_gram597_run16 := by decide +kernel

private def box17503_7_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram597_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184))).map Grid.toRows)
private def box17503_7_gram597_run24 : Option (Grid 11) := box17503_7_gram597_run24Rows.map Grid.ofRows
private theorem box17503_7_gram597_run24_eq : (box17503_7_gram597_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184)) = box17503_7_gram597_run24 := by decide +kernel

private theorem box17503_7_gram597_run : box17503_7_gram593_right.bind (run row17503Orientation.signs 32 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081a25184a051a887a3a381a081408184a0) = box17503_7_gram597_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081a25184a051a887a3a381a081408184a0 box17503_7_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081 box17503_7_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8 box17503_7_gram597_run16_eq (box17503_7_gram597_run24_eq)))

def box17503_7_gram597 : Tree 11 := .close 32 0x21a7219772969276a2859285728591849781873184a082a09580215075a850a8a087918490847183708350a287a14081a25184a051a887a3a381a081408184a0
private theorem box17503_7_gram597_checked : box17503_7_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram597_run (by decide +kernel)

def box17503_7_gram593 : Tree 11 := .split 13 0x90419184408184a051a050a8a081a08384a1a381408187318031 8 10 (-108957103927982) box17503_7_gram594 box17503_7_gram597
private theorem box17503_7_gram593_checked : box17503_7_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram592_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram593_run box17503_7_gram593_left_eq box17503_7_gram593_right_eq box17503_7_gram594_checked box17503_7_gram597_checked

private def box17503_7_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram592_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_7_gram598_run0 : Option (Grid 11) := box17503_7_gram598_run0Rows.map Grid.ofRows
private theorem box17503_7_gram598_run0_eq : (box17503_7_gram592_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_7_gram598_run0 := by decide +kernel

private theorem box17503_7_gram598_run : box17503_7_gram592_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_7_gram598_run0 :=
  box17503_7_gram598_run0_eq

private def box17503_7_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram598_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram598_left : Option (Grid 11) := box17503_7_gram598_leftRows.map Grid.ofRows
private theorem box17503_7_gram598_left_eq : splitChild? row17503Orientation.signs box17503_7_gram598_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram598_left := by decide +kernel

private def box17503_7_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram598_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram598_right : Option (Grid 11) := box17503_7_gram598_rightRows.map Grid.ofRows
private theorem box17503_7_gram598_right_eq : splitChild? row17503Orientation.signs box17503_7_gram598_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram598_right := by decide +kernel

private theorem box17503_7_gram599_run : box17503_7_gram598_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram598_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram598_left

private def box17503_7_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram598_left 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram599_left : Option (Grid 11) := box17503_7_gram599_leftRows.map Grid.ofRows
private theorem box17503_7_gram599_left_eq : splitChild? row17503Orientation.signs box17503_7_gram598_left 0 0 1 10 (108957103927980) false = box17503_7_gram599_left := by decide +kernel

private def box17503_7_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram598_left 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram599_right : Option (Grid 11) := box17503_7_gram599_rightRows.map Grid.ofRows
private theorem box17503_7_gram599_right_eq : splitChild? row17503Orientation.signs box17503_7_gram598_left 0 0 1 10 (108957103927980) true = box17503_7_gram599_right := by decide +kernel

private def box17503_7_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram599_left.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a174814081a25151a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_7_gram600_run0 : Option (Grid 11) := box17503_7_gram600_run0Rows.map Grid.ofRows
private theorem box17503_7_gram600_run0_eq : (box17503_7_gram599_left.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a174814081a25151a887a384a1a381a081a371)) = box17503_7_gram600_run0 := by decide +kernel

private def box17503_7_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram600_run0.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a17481))).map Grid.toRows)
private def box17503_7_gram600_run8 : Option (Grid 11) := box17503_7_gram600_run8Rows.map Grid.ofRows
private theorem box17503_7_gram600_run8_eq : (box17503_7_gram600_run0.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a17481)) = box17503_7_gram600_run8 := by decide +kernel

private def box17503_7_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram600_run8.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184))).map Grid.toRows)
private def box17503_7_gram600_run16 : Option (Grid 11) := box17503_7_gram600_run16Rows.map Grid.ofRows
private theorem box17503_7_gram600_run16_eq : (box17503_7_gram600_run8.bind (run row17503Orientation.signs 8 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184)) = box17503_7_gram600_run16 := by decide +kernel

private def box17503_7_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram600_run16.bind (run row17503Orientation.signs 7 0x4280824084204298927692a172a1))).map Grid.toRows)
private def box17503_7_gram600_run24 : Option (Grid 11) := box17503_7_gram600_run24Rows.map Grid.ofRows
private theorem box17503_7_gram600_run24_eq : (box17503_7_gram600_run16.bind (run row17503Orientation.signs 7 0x4280824084204298927692a172a1)) = box17503_7_gram600_run24 := by decide +kernel

private theorem box17503_7_gram600_run : box17503_7_gram599_left.bind (run row17503Orientation.signs 31 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a174814081a25151a887a384a1a381a081a371) = box17503_7_gram600_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a174814081a25151a887a384a1a381a081a371 box17503_7_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a17481 box17503_7_gram600_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184 box17503_7_gram600_run16_eq (box17503_7_gram600_run24_eq)))

def box17503_7_gram600 : Tree 11 := .close 31 0x4280824084204298927692a172a142a1978182a042a021a0a980a2859184904184a082a082a571a487a174a174814081a25151a887a384a1a381a081a371
private theorem box17503_7_gram600_checked : box17503_7_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram599_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram600_run (by decide +kernel)

private def box17503_7_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram599_right.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a9814081a25151a850a891a451a484a1a081))).map Grid.toRows)
private def box17503_7_gram601_run0 : Option (Grid 11) := box17503_7_gram601_run0Rows.map Grid.ofRows
private theorem box17503_7_gram601_run0_eq : (box17503_7_gram599_right.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a9814081a25151a850a891a451a484a1a081)) = box17503_7_gram601_run0 := by decide +kernel

private def box17503_7_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram601_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a981))).map Grid.toRows)
private def box17503_7_gram601_run8 : Option (Grid 11) := box17503_7_gram601_run8Rows.map Grid.ofRows
private theorem box17503_7_gram601_run8_eq : (box17503_7_gram601_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a981)) = box17503_7_gram601_run8 := by decide +kernel

private def box17503_7_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram601_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a29276))).map Grid.toRows)
private def box17503_7_gram601_run16 : Option (Grid 11) := box17503_7_gram601_run16Rows.map Grid.ofRows
private theorem box17503_7_gram601_run16_eq : (box17503_7_gram601_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a29276)) = box17503_7_gram601_run16 := by decide +kernel

private theorem box17503_7_gram601_run : box17503_7_gram599_right.bind (run row17503Orientation.signs 24 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a9814081a25151a850a891a451a484a1a081) = box17503_7_gram601_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a9814081a25151a850a891a451a484a1a081 box17503_7_gram601_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a981 box17503_7_gram601_run8_eq (box17503_7_gram601_run16_eq))

def box17503_7_gram601 : Tree 11 := .close 24 0x809490a2905292a190a1a94191a2927672a121a0a28582a0a285904182a0a9814081a25151a850a891a451a484a1a081
private theorem box17503_7_gram601_checked : box17503_7_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram599_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram601_run (by decide +kernel)

def box17503_7_gram599 : Tree 11 := .split 0 0x0 1 10 (108957103927980) box17503_7_gram600 box17503_7_gram601
private theorem box17503_7_gram599_checked : box17503_7_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram598_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram599_run box17503_7_gram599_left_eq box17503_7_gram599_right_eq box17503_7_gram600_checked box17503_7_gram601_checked

private def box17503_7_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram598_right.bind (run row17503Orientation.signs 7 0x87a575a151a8518375a853a8a381))).map Grid.toRows)
private def box17503_7_gram602_run0 : Option (Grid 11) := box17503_7_gram602_run0Rows.map Grid.ofRows
private theorem box17503_7_gram602_run0_eq : (box17503_7_gram598_right.bind (run row17503Orientation.signs 7 0x87a575a151a8518375a853a8a381)) = box17503_7_gram602_run0 := by decide +kernel

private theorem box17503_7_gram602_run : box17503_7_gram598_right.bind (run row17503Orientation.signs 7 0x87a575a151a8518375a853a8a381) = box17503_7_gram602_run0 :=
  box17503_7_gram602_run0_eq

private def box17503_7_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram602_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram602_left : Option (Grid 11) := box17503_7_gram602_leftRows.map Grid.ofRows
private theorem box17503_7_gram602_left_eq : splitChild? row17503Orientation.signs box17503_7_gram602_run0 0 0 1 10 (108957103927980) false = box17503_7_gram602_left := by decide +kernel

private def box17503_7_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram602_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram602_right : Option (Grid 11) := box17503_7_gram602_rightRows.map Grid.ofRows
private theorem box17503_7_gram602_right_eq : splitChild? row17503Orientation.signs box17503_7_gram602_run0 0 0 1 10 (108957103927980) true = box17503_7_gram602_right := by decide +kernel

private def box17503_7_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram602_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a051a850a8918487a184a140a1a081a251))).map Grid.toRows)
private def box17503_7_gram603_run0 : Option (Grid 11) := box17503_7_gram603_run0Rows.map Grid.ofRows
private theorem box17503_7_gram603_run0_eq : (box17503_7_gram602_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a051a850a8918487a184a140a1a081a251)) = box17503_7_gram603_run0 := by decide +kernel

private def box17503_7_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram603_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a0))).map Grid.toRows)
private def box17503_7_gram603_run8 : Option (Grid 11) := box17503_7_gram603_run8Rows.map Grid.ofRows
private theorem box17503_7_gram603_run8_eq : (box17503_7_gram603_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a0)) = box17503_7_gram603_run8 := by decide +kernel

private def box17503_7_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram603_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276))).map Grid.toRows)
private def box17503_7_gram603_run16 : Option (Grid 11) := box17503_7_gram603_run16Rows.map Grid.ofRows
private theorem box17503_7_gram603_run16_eq : (box17503_7_gram603_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a99276)) = box17503_7_gram603_run16 := by decide +kernel

private theorem box17503_7_gram603_run : box17503_7_gram602_left.bind (run row17503Orientation.signs 24 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a051a850a8918487a184a140a1a081a251) = box17503_7_gram603_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a051a850a8918487a184a140a1a081a251 box17503_7_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a0 box17503_7_gram603_run8_eq (box17503_7_gram603_run16_eq))

def box17503_7_gram603 : Tree 11 := .close 24 0x92a1a251a92121305120321021a99276a2857285918475a1a981978184a082a051a850a8918487a184a140a1a081a251
private theorem box17503_7_gram603_checked : box17503_7_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram602_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram603_run (by decide +kernel)

private def box17503_7_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram602_right.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a98193814381408182a050a8918484a1a081a251))).map Grid.toRows)
private def box17503_7_gram604_run0 : Option (Grid 11) := box17503_7_gram604_run0Rows.map Grid.ofRows
private theorem box17503_7_gram604_run0_eq : (box17503_7_gram602_right.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a98193814381408182a050a8918484a1a081a251)) = box17503_7_gram604_run0 := by decide +kernel

private def box17503_7_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram604_run0.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a9819381))).map Grid.toRows)
private def box17503_7_gram604_run8 : Option (Grid 11) := box17503_7_gram604_run8Rows.map Grid.ofRows
private theorem box17503_7_gram604_run8_eq : (box17503_7_gram604_run0.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a9819381)) = box17503_7_gram604_run8 := by decide +kernel

private def box17503_7_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram604_run8.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a1))).map Grid.toRows)
private def box17503_7_gram604_run16 : Option (Grid 11) := box17503_7_gram604_run16Rows.map Grid.ofRows
private theorem box17503_7_gram604_run16_eq : (box17503_7_gram604_run8.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a1)) = box17503_7_gram604_run16 := by decide +kernel

private def box17503_7_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram604_run16.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941))).map Grid.toRows)
private def box17503_7_gram604_run24 : Option (Grid 11) := box17503_7_gram604_run24Rows.map Grid.ofRows
private theorem box17503_7_gram604_run24_eq : (box17503_7_gram604_run16.bind (run row17503Orientation.signs 8 0x9084904393a290a29052a942a0429381a941)) = box17503_7_gram604_run24 := by decide +kernel

private def box17503_7_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram604_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_7_gram604_run32 : Option (Grid 11) := box17503_7_gram604_run32Rows.map Grid.ofRows
private theorem box17503_7_gram604_run32_eq : (box17503_7_gram604_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_7_gram604_run32 := by decide +kernel

private theorem box17503_7_gram604_run : box17503_7_gram602_right.bind (run row17503Orientation.signs 33 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a98193814381408182a050a8918484a1a081a251) = box17503_7_gram604_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a98193814381408182a050a8918484a1a081a251 box17503_7_gram604_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a9819381 box17503_7_gram604_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a1 box17503_7_gram604_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9084904393a290a29052a942a0429381a941 box17503_7_gram604_run24_eq (box17503_7_gram604_run32_eq))))

def box17503_7_gram604 : Tree 11 := .close 33 0x9084904393a290a29052a942a0429381a941903132104298927691a292a172a142a182a042a021a0a28582a0a285a98193814381408182a050a8918484a1a081a251
private theorem box17503_7_gram604_checked : box17503_7_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram602_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram604_run (by decide +kernel)

def box17503_7_gram602 : Tree 11 := .split 7 0x87a575a151a8518375a853a8a381 1 10 (108957103927980) box17503_7_gram603 box17503_7_gram604
private theorem box17503_7_gram602_checked : box17503_7_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram598_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram602_run box17503_7_gram602_left_eq box17503_7_gram602_right_eq box17503_7_gram603_checked box17503_7_gram604_checked

def box17503_7_gram598 : Tree 11 := .split 4 0xa041408184a18031 8 10 (-108957103927982) box17503_7_gram599 box17503_7_gram602
private theorem box17503_7_gram598_checked : box17503_7_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram592_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram598_run box17503_7_gram598_left_eq box17503_7_gram598_right_eq box17503_7_gram599_checked box17503_7_gram602_checked

def box17503_7_gram592 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram593 box17503_7_gram598
private theorem box17503_7_gram592_checked : box17503_7_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram592_run box17503_7_gram592_left_eq box17503_7_gram592_right_eq box17503_7_gram593_checked box17503_7_gram598_checked

def box17503_7_gram570 : Tree 11 := .split 1 0xa371 8 10 (-121628468289458) box17503_7_gram571 box17503_7_gram592
theorem box17503_7_gram570_checked : box17503_7_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram570_run box17503_7_gram570_left_eq box17503_7_gram570_right_eq box17503_7_gram571_checked box17503_7_gram592_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
