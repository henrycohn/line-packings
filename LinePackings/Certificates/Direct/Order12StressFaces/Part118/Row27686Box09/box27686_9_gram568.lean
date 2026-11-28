module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram567_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_9_gram568_run0 : Option (Grid 12) := box27686_9_gram568_run0Rows.map Grid.ofRows
private theorem box27686_9_gram568_run0_eq : (box27686_9_gram567_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_9_gram568_run0 := by decide +kernel

private theorem box27686_9_gram568_run : box27686_9_gram567_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_9_gram568_run0 :=
  box27686_9_gram568_run0_eq

private def box27686_9_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram568_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram568_left : Option (Grid 12) := box27686_9_gram568_leftRows.map Grid.ofRows
private theorem box27686_9_gram568_left_eq : splitChild? row27686Orientation.signs box27686_9_gram568_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram568_left := by decide +kernel

private def box27686_9_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram568_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram568_right : Option (Grid 12) := box27686_9_gram568_rightRows.map Grid.ofRows
private theorem box27686_9_gram568_right_eq : splitChild? row27686Orientation.signs box27686_9_gram568_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram568_right := by decide +kernel

private def box27686_9_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram568_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817484a1a4814081849084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_9_gram569_run0 : Option (Grid 12) := box27686_9_gram569_run0Rows.map Grid.ofRows
private theorem box27686_9_gram569_run0_eq : (box27686_9_gram568_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817484a1a4814081849084a78493807387a1a47143717031)) = box27686_9_gram569_run0 := by decide +kernel

private theorem box27686_9_gram569_run : box27686_9_gram568_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817484a1a4814081849084a78493807387a1a47143717031) = box27686_9_gram569_run0 :=
  box27686_9_gram569_run0_eq

def box27686_9_gram569 : Tree 12 := .close 16 0x8174817387a18490817484a1a4814081849084a78493807387a1a47143717031
private theorem box27686_9_gram569_checked : box27686_9_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram569_run (by decide +kernel)

private def box27686_9_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram568_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_9_gram570_run0 : Option (Grid 12) := box27686_9_gram570_run0Rows.map Grid.ofRows
private theorem box27686_9_gram570_run0_eq : (box27686_9_gram568_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_9_gram570_run0 := by decide +kernel

private theorem box27686_9_gram570_run : box27686_9_gram568_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_9_gram570_run0 :=
  box27686_9_gram570_run0_eq

private def box27686_9_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram570_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram570_left : Option (Grid 12) := box27686_9_gram570_leftRows.map Grid.ofRows
private theorem box27686_9_gram570_left_eq : splitChild? row27686Orientation.signs box27686_9_gram570_run0 0 0 1 10 (41842886894570) false = box27686_9_gram570_left := by decide +kernel

private def box27686_9_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram570_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram570_right : Option (Grid 12) := box27686_9_gram570_rightRows.map Grid.ofRows
private theorem box27686_9_gram570_right_eq : splitChild? row27686Orientation.signs box27686_9_gram570_run0 0 0 1 10 (41842886894570) true = box27686_9_gram570_right := by decide +kernel

private def box27686_9_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram570_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_9_gram571_run0 : Option (Grid 12) := box27686_9_gram571_run0Rows.map Grid.ofRows
private theorem box27686_9_gram571_run0_eq : (box27686_9_gram570_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_9_gram571_run0 := by decide +kernel

private theorem box27686_9_gram571_run : box27686_9_gram570_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_9_gram571_run0 :=
  box27686_9_gram571_run0_eq

private def box27686_9_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram571_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram571_left : Option (Grid 12) := box27686_9_gram571_leftRows.map Grid.ofRows
private theorem box27686_9_gram571_left_eq : splitChild? row27686Orientation.signs box27686_9_gram571_run0 0 0 3 7 (73244783899034) false = box27686_9_gram571_left := by decide +kernel

private def box27686_9_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram571_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram571_right : Option (Grid 12) := box27686_9_gram571_rightRows.map Grid.ofRows
private theorem box27686_9_gram571_right_eq : splitChild? row27686Orientation.signs box27686_9_gram571_run0 0 0 3 7 (73244783899034) true = box27686_9_gram571_right := by decide +kernel

private def box27686_9_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram571_left.bind (run row27686Orientation.signs 21 0x849076536372408184902130321084a7b783817380737653637287a19830213032108173217380737031))).map Grid.toRows)
private def box27686_9_gram572_run0 : Option (Grid 12) := box27686_9_gram572_run0Rows.map Grid.ofRows
private theorem box27686_9_gram572_run0_eq : (box27686_9_gram571_left.bind (run row27686Orientation.signs 21 0x849076536372408184902130321084a7b783817380737653637287a19830213032108173217380737031)) = box27686_9_gram572_run0 := by decide +kernel

private theorem box27686_9_gram572_run : box27686_9_gram571_left.bind (run row27686Orientation.signs 21 0x849076536372408184902130321084a7b783817380737653637287a19830213032108173217380737031) = box27686_9_gram572_run0 :=
  box27686_9_gram572_run0_eq

private def box27686_9_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram572_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram572_left : Option (Grid 12) := box27686_9_gram572_leftRows.map Grid.ofRows
private theorem box27686_9_gram572_left_eq : splitChild? row27686Orientation.signs box27686_9_gram572_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram572_left := by decide +kernel

private def box27686_9_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram572_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram572_right : Option (Grid 12) := box27686_9_gram572_rightRows.map Grid.ofRows
private theorem box27686_9_gram572_right_eq : splitChild? row27686Orientation.signs box27686_9_gram572_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram572_right := by decide +kernel

private def box27686_9_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram572_left.bind (run row27686Orientation.signs 11 0xa87187418490718481748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_9_gram573_run0 : Option (Grid 12) := box27686_9_gram573_run0Rows.map Grid.ofRows
private theorem box27686_9_gram573_run0_eq : (box27686_9_gram572_left.bind (run row27686Orientation.signs 11 0xa87187418490718481748173807387a184a1a4717031)) = box27686_9_gram573_run0 := by decide +kernel

private theorem box27686_9_gram573_run : box27686_9_gram572_left.bind (run row27686Orientation.signs 11 0xa87187418490718481748173807387a184a1a4717031) = box27686_9_gram573_run0 :=
  box27686_9_gram573_run0_eq

def box27686_9_gram573 : Tree 12 := .close 11 0xa87187418490718481748173807387a184a1a4717031
private theorem box27686_9_gram573_checked : box27686_9_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram573_run (by decide +kernel)

private def box27686_9_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram572_right.bind (run row27686Orientation.signs 32 0x82b6b276867382737632b78163876372763287a16371864063203210618764a5b184b183817321738073a6537653607287a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_9_gram574_run0 : Option (Grid 12) := box27686_9_gram574_run0Rows.map Grid.ofRows
private theorem box27686_9_gram574_run0_eq : (box27686_9_gram572_right.bind (run row27686Orientation.signs 32 0x82b6b276867382737632b78163876372763287a16371864063203210618764a5b184b183817321738073a6537653607287a175a184a1a4715471a3715371407175417031)) = box27686_9_gram574_run0 := by decide +kernel

private def box27686_9_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram574_run0.bind (run row27686Orientation.signs 2 0x82b6b276))).map Grid.toRows)
private def box27686_9_gram574_run32 : Option (Grid 12) := box27686_9_gram574_run32Rows.map Grid.ofRows
private theorem box27686_9_gram574_run32_eq : (box27686_9_gram574_run0.bind (run row27686Orientation.signs 2 0x82b6b276)) = box27686_9_gram574_run32 := by decide +kernel

private theorem box27686_9_gram574_run : box27686_9_gram572_right.bind (run row27686Orientation.signs 34 0x82b6b276867382737632b78163876372763287a16371864063203210618764a5b184b183817321738073a6537653607287a175a184a1a4715471a3715371407175417031) = box27686_9_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x82b6b276867382737632b78163876372763287a16371864063203210618764a5b184b183817321738073a6537653607287a175a184a1a4715471a3715371407175417031 box27686_9_gram574_run0_eq (box27686_9_gram574_run32_eq)

def box27686_9_gram574 : Tree 12 := .close 34 0x82b6b276867382737632b78163876372763287a16371864063203210618764a5b184b183817321738073a6537653607287a175a184a1a4715471a3715371407175417031
private theorem box27686_9_gram574_checked : box27686_9_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram572_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram574_run (by decide +kernel)

def box27686_9_gram572 : Tree 12 := .split 21 0x849076536372408184902130321084a7b783817380737653637287a19830213032108173217380737031 1 7 (-30143445767528) box27686_9_gram573 box27686_9_gram574
private theorem box27686_9_gram572_checked : box27686_9_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram572_run box27686_9_gram572_left_eq box27686_9_gram572_right_eq box27686_9_gram573_checked box27686_9_gram574_checked

private def box27686_9_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram571_right.bind (run row27686Orientation.signs 17 0x6372849098302130321084a7817380737653637287a1213032102173765363727031))).map Grid.toRows)
private def box27686_9_gram575_run0 : Option (Grid 12) := box27686_9_gram575_run0Rows.map Grid.ofRows
private theorem box27686_9_gram575_run0_eq : (box27686_9_gram571_right.bind (run row27686Orientation.signs 17 0x6372849098302130321084a7817380737653637287a1213032102173765363727031)) = box27686_9_gram575_run0 := by decide +kernel

private theorem box27686_9_gram575_run : box27686_9_gram571_right.bind (run row27686Orientation.signs 17 0x6372849098302130321084a7817380737653637287a1213032102173765363727031) = box27686_9_gram575_run0 :=
  box27686_9_gram575_run0_eq

private def box27686_9_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram575_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram575_left : Option (Grid 12) := box27686_9_gram575_leftRows.map Grid.ofRows
private theorem box27686_9_gram575_left_eq : splitChild? row27686Orientation.signs box27686_9_gram575_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram575_left := by decide +kernel

private def box27686_9_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram575_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram575_right : Option (Grid 12) := box27686_9_gram575_rightRows.map Grid.ofRows
private theorem box27686_9_gram575_right_eq : splitChild? row27686Orientation.signs box27686_9_gram575_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram575_right := by decide +kernel

private def box27686_9_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram575_left.bind (run row27686Orientation.signs 11 0x87a187418490984081748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_9_gram576_run0 : Option (Grid 12) := box27686_9_gram576_run0Rows.map Grid.ofRows
private theorem box27686_9_gram576_run0_eq : (box27686_9_gram575_left.bind (run row27686Orientation.signs 11 0x87a187418490984081748173807387a184a1a4717031)) = box27686_9_gram576_run0 := by decide +kernel

private theorem box27686_9_gram576_run : box27686_9_gram575_left.bind (run row27686Orientation.signs 11 0x87a187418490984081748173807387a184a1a4717031) = box27686_9_gram576_run0 :=
  box27686_9_gram576_run0_eq

def box27686_9_gram576 : Tree 12 := .close 11 0x87a187418490984081748173807387a184a1a4717031
private theorem box27686_9_gram576_checked : box27686_9_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram575_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram576_run (by decide +kernel)

private def box27686_9_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram575_right.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b18385738273527381738073a6536372607287a184a14081547184909840864021303210b3a864a5b783817321738073a6537653607287a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_9_gram577_run0 : Option (Grid 12) := box27686_9_gram577_run0Rows.map Grid.ofRows
private theorem box27686_9_gram577_run0_eq : (box27686_9_gram575_right.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b18385738273527381738073a6536372607287a184a14081547184909840864021303210b3a864a5b783817321738073a6537653607287a175a184a1a4715471a3715371407175417031)) = box27686_9_gram577_run0 := by decide +kernel

private def box27686_9_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram577_run0.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b1838573827352738173))).map Grid.toRows)
private def box27686_9_gram577_run32 : Option (Grid 12) := box27686_9_gram577_run32Rows.map Grid.ofRows
private theorem box27686_9_gram577_run32_eq : (box27686_9_gram577_run0.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b1838573827352738173)) = box27686_9_gram577_run32 := by decide +kernel

private theorem box27686_9_gram577_run : box27686_9_gram575_right.bind (run row27686Orientation.signs 64 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b18385738273527381738073a6536372607287a184a14081547184909840864021303210b3a864a5b783817321738073a6537653607287a175a184a1a4715471a3715371407175417031) = box27686_9_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b18385738273527381738073a6536372607287a184a14081547184909840864021303210b3a864a5b783817321738073a6537653607287a175a184a1a4715471a3715371407175417031 box27686_9_gram577_run0_eq (box27686_9_gram577_run32_eq)

def box27686_9_gram577 : Tree 12 := .close 64 0x82b686738273b2536372763263703210b3a8ba8763876087b5865286763287a1b78153718541754186402130321063b996b864a5b184b18385738273527381738073a6536372607287a184a14081547184909840864021303210b3a864a5b783817321738073a6537653607287a175a184a1a4715471a3715371407175417031
private theorem box27686_9_gram577_checked : box27686_9_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram577_run (by decide +kernel)

def box27686_9_gram575 : Tree 12 := .split 17 0x6372849098302130321084a7817380737653637287a1213032102173765363727031 1 7 (-30143445767528) box27686_9_gram576 box27686_9_gram577
private theorem box27686_9_gram575_checked : box27686_9_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram575_run box27686_9_gram575_left_eq box27686_9_gram575_right_eq box27686_9_gram576_checked box27686_9_gram577_checked

def box27686_9_gram571 : Tree 12 := .split 2 0x75a1a471 3 7 (73244783899034) box27686_9_gram572 box27686_9_gram575
private theorem box27686_9_gram571_checked : box27686_9_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram570_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram571_run box27686_9_gram571_left_eq box27686_9_gram571_right_eq box27686_9_gram572_checked box27686_9_gram575_checked

private def box27686_9_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram570_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram578_run0 : Option (Grid 12) := box27686_9_gram578_run0Rows.map Grid.ofRows
private theorem box27686_9_gram578_run0_eq : (box27686_9_gram570_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram578_run0 := by decide +kernel

private theorem box27686_9_gram578_run : box27686_9_gram570_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram578_run0 :=
  box27686_9_gram578_run0_eq

private def box27686_9_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram578_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram578_left : Option (Grid 12) := box27686_9_gram578_leftRows.map Grid.ofRows
private theorem box27686_9_gram578_left_eq : splitChild? row27686Orientation.signs box27686_9_gram578_run0 0 0 3 7 (73244783899034) false = box27686_9_gram578_left := by decide +kernel

private def box27686_9_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram578_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram578_right : Option (Grid 12) := box27686_9_gram578_rightRows.map Grid.ofRows
private theorem box27686_9_gram578_right_eq : splitChild? row27686Orientation.signs box27686_9_gram578_run0 0 0 3 7 (73244783899034) true = box27686_9_gram578_right := by decide +kernel

private def box27686_9_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram578_left.bind (run row27686Orientation.signs 11 0x9783983021303210217380737653637287a121308173))).map Grid.toRows)
private def box27686_9_gram579_run0 : Option (Grid 12) := box27686_9_gram579_run0Rows.map Grid.ofRows
private theorem box27686_9_gram579_run0_eq : (box27686_9_gram578_left.bind (run row27686Orientation.signs 11 0x9783983021303210217380737653637287a121308173)) = box27686_9_gram579_run0 := by decide +kernel

private theorem box27686_9_gram579_run : box27686_9_gram578_left.bind (run row27686Orientation.signs 11 0x9783983021303210217380737653637287a121308173) = box27686_9_gram579_run0 :=
  box27686_9_gram579_run0_eq

private def box27686_9_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram579_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram579_left : Option (Grid 12) := box27686_9_gram579_leftRows.map Grid.ofRows
private theorem box27686_9_gram579_left_eq : splitChild? row27686Orientation.signs box27686_9_gram579_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram579_left := by decide +kernel

private def box27686_9_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram579_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram579_right : Option (Grid 12) := box27686_9_gram579_rightRows.map Grid.ofRows
private theorem box27686_9_gram579_right_eq : splitChild? row27686Orientation.signs box27686_9_gram579_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram579_right := by decide +kernel

private def box27686_9_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram579_left.bind (run row27686Orientation.signs 18 0x87a1879197417194917481939783918387a1987197319180981091748173807387a17031))).map Grid.toRows)
private def box27686_9_gram580_run0 : Option (Grid 12) := box27686_9_gram580_run0Rows.map Grid.ofRows
private theorem box27686_9_gram580_run0_eq : (box27686_9_gram579_left.bind (run row27686Orientation.signs 18 0x87a1879197417194917481939783918387a1987197319180981091748173807387a17031)) = box27686_9_gram580_run0 := by decide +kernel

private theorem box27686_9_gram580_run : box27686_9_gram579_left.bind (run row27686Orientation.signs 18 0x87a1879197417194917481939783918387a1987197319180981091748173807387a17031) = box27686_9_gram580_run0 :=
  box27686_9_gram580_run0_eq

def box27686_9_gram580 : Tree 12 := .close 18 0x87a1879197417194917481939783918387a1987197319180981091748173807387a17031
private theorem box27686_9_gram580_checked : box27686_9_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram580_run (by decide +kernel)

private def box27686_9_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram579_right.bind (run row27686Orientation.signs 30 0x7362637176513210638761876175763263a886a561a5a6858573a6536352857121303210527387a1537121306320321081732173607275a1a3717031))).map Grid.toRows)
private def box27686_9_gram581_run0 : Option (Grid 12) := box27686_9_gram581_run0Rows.map Grid.ofRows
private theorem box27686_9_gram581_run0_eq : (box27686_9_gram579_right.bind (run row27686Orientation.signs 30 0x7362637176513210638761876175763263a886a561a5a6858573a6536352857121303210527387a1537121306320321081732173607275a1a3717031)) = box27686_9_gram581_run0 := by decide +kernel

private theorem box27686_9_gram581_run : box27686_9_gram579_right.bind (run row27686Orientation.signs 30 0x7362637176513210638761876175763263a886a561a5a6858573a6536352857121303210527387a1537121306320321081732173607275a1a3717031) = box27686_9_gram581_run0 :=
  box27686_9_gram581_run0_eq

def box27686_9_gram581 : Tree 12 := .close 30 0x7362637176513210638761876175763263a886a561a5a6858573a6536352857121303210527387a1537121306320321081732173607275a1a3717031
private theorem box27686_9_gram581_checked : box27686_9_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram579_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram581_run (by decide +kernel)

def box27686_9_gram579 : Tree 12 := .split 11 0x9783983021303210217380737653637287a121308173 1 7 (-30143445767528) box27686_9_gram580 box27686_9_gram581
private theorem box27686_9_gram579_checked : box27686_9_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram579_run box27686_9_gram579_left_eq box27686_9_gram579_right_eq box27686_9_gram580_checked box27686_9_gram581_checked

private def box27686_9_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram578_right.bind (run row27686Orientation.signs 6 0x321097839830217380737031))).map Grid.toRows)
private def box27686_9_gram582_run0 : Option (Grid 12) := box27686_9_gram582_run0Rows.map Grid.ofRows
private theorem box27686_9_gram582_run0_eq : (box27686_9_gram578_right.bind (run row27686Orientation.signs 6 0x321097839830217380737031)) = box27686_9_gram582_run0 := by decide +kernel

private theorem box27686_9_gram582_run : box27686_9_gram578_right.bind (run row27686Orientation.signs 6 0x321097839830217380737031) = box27686_9_gram582_run0 :=
  box27686_9_gram582_run0_eq

private def box27686_9_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram582_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram582_left : Option (Grid 12) := box27686_9_gram582_leftRows.map Grid.ofRows
private theorem box27686_9_gram582_left_eq : splitChild? row27686Orientation.signs box27686_9_gram582_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram582_left := by decide +kernel

private def box27686_9_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram582_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram582_right : Option (Grid 12) := box27686_9_gram582_rightRows.map Grid.ofRows
private theorem box27686_9_gram582_right_eq : splitChild? row27686Orientation.signs box27686_9_gram582_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram582_right := by decide +kernel

private def box27686_9_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram582_left.bind (run row27686Orientation.signs 14 0x9183817387a19174819397839183817387a198719731917491738173))).map Grid.toRows)
private def box27686_9_gram583_run0 : Option (Grid 12) := box27686_9_gram583_run0Rows.map Grid.ofRows
private theorem box27686_9_gram583_run0_eq : (box27686_9_gram582_left.bind (run row27686Orientation.signs 14 0x9183817387a19174819397839183817387a198719731917491738173)) = box27686_9_gram583_run0 := by decide +kernel

private theorem box27686_9_gram583_run : box27686_9_gram582_left.bind (run row27686Orientation.signs 14 0x9183817387a19174819397839183817387a198719731917491738173) = box27686_9_gram583_run0 :=
  box27686_9_gram583_run0_eq

def box27686_9_gram583 : Tree 12 := .close 14 0x9183817387a19174819397839183817387a198719731917491738173
private theorem box27686_9_gram583_checked : box27686_9_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram582_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram583_run (by decide +kernel)

private def box27686_9_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram582_right.bind (run row27686Orientation.signs 17 0x321081737653607287a18571213063203210213032105371213032108173217375a1))).map Grid.toRows)
private def box27686_9_gram584_run0 : Option (Grid 12) := box27686_9_gram584_run0Rows.map Grid.ofRows
private theorem box27686_9_gram584_run0_eq : (box27686_9_gram582_right.bind (run row27686Orientation.signs 17 0x321081737653607287a18571213063203210213032105371213032108173217375a1)) = box27686_9_gram584_run0 := by decide +kernel

private theorem box27686_9_gram584_run : box27686_9_gram582_right.bind (run row27686Orientation.signs 17 0x321081737653607287a18571213063203210213032105371213032108173217375a1) = box27686_9_gram584_run0 :=
  box27686_9_gram584_run0_eq

private def box27686_9_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram584_run0 0 0 1 10 (53542328021613) false).map Grid.toRows)
private def box27686_9_gram584_left : Option (Grid 12) := box27686_9_gram584_leftRows.map Grid.ofRows
private theorem box27686_9_gram584_left_eq : splitChild? row27686Orientation.signs box27686_9_gram584_run0 0 0 1 10 (53542328021613) false = box27686_9_gram584_left := by decide +kernel

private def box27686_9_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram584_run0 0 0 1 10 (53542328021613) true).map Grid.toRows)
private def box27686_9_gram584_right : Option (Grid 12) := box27686_9_gram584_rightRows.map Grid.ofRows
private theorem box27686_9_gram584_right_eq : splitChild? row27686Orientation.signs box27686_9_gram584_run0 0 0 1 10 (53542328021613) true = box27686_9_gram584_right := by decide +kernel

private def box27686_9_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram584_left.bind (run row27686Orientation.signs 27 0x817661757653763287a163a886738173a6536352763287a163715371632061a5a6858573527381737653607287a185a175a1a3716320))).map Grid.toRows)
private def box27686_9_gram585_run0 : Option (Grid 12) := box27686_9_gram585_run0Rows.map Grid.ofRows
private theorem box27686_9_gram585_run0_eq : (box27686_9_gram584_left.bind (run row27686Orientation.signs 27 0x817661757653763287a163a886738173a6536352763287a163715371632061a5a6858573527381737653607287a185a175a1a3716320)) = box27686_9_gram585_run0 := by decide +kernel

private theorem box27686_9_gram585_run : box27686_9_gram584_left.bind (run row27686Orientation.signs 27 0x817661757653763287a163a886738173a6536352763287a163715371632061a5a6858573527381737653607287a185a175a1a3716320) = box27686_9_gram585_run0 :=
  box27686_9_gram585_run0_eq

def box27686_9_gram585 : Tree 12 := .close 27 0x817661757653763287a163a886738173a6536352763287a163715371632061a5a6858573527381737653607287a185a175a1a3716320
private theorem box27686_9_gram585_checked : box27686_9_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram585_run (by decide +kernel)

private def box27686_9_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram584_right.bind (run row27686Orientation.signs 24 0x82658562865286717621528686a561a58265857382735273a6537653635287a1537163205273817387a185a175a1a371))).map Grid.toRows)
private def box27686_9_gram586_run0 : Option (Grid 12) := box27686_9_gram586_run0Rows.map Grid.ofRows
private theorem box27686_9_gram586_run0_eq : (box27686_9_gram584_right.bind (run row27686Orientation.signs 24 0x82658562865286717621528686a561a58265857382735273a6537653635287a1537163205273817387a185a175a1a371)) = box27686_9_gram586_run0 := by decide +kernel

private theorem box27686_9_gram586_run : box27686_9_gram584_right.bind (run row27686Orientation.signs 24 0x82658562865286717621528686a561a58265857382735273a6537653635287a1537163205273817387a185a175a1a371) = box27686_9_gram586_run0 :=
  box27686_9_gram586_run0_eq

def box27686_9_gram586 : Tree 12 := .close 24 0x82658562865286717621528686a561a58265857382735273a6537653635287a1537163205273817387a185a175a1a371
private theorem box27686_9_gram586_checked : box27686_9_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram584_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram586_run (by decide +kernel)

def box27686_9_gram584 : Tree 12 := .split 17 0x321081737653607287a18571213063203210213032105371213032108173217375a1 1 10 (53542328021613) box27686_9_gram585 box27686_9_gram586
private theorem box27686_9_gram584_checked : box27686_9_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram582_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram584_run box27686_9_gram584_left_eq box27686_9_gram584_right_eq box27686_9_gram585_checked box27686_9_gram586_checked

def box27686_9_gram582 : Tree 12 := .split 6 0x321097839830217380737031 1 7 (-30143445767528) box27686_9_gram583 box27686_9_gram584
private theorem box27686_9_gram582_checked : box27686_9_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram582_run box27686_9_gram582_left_eq box27686_9_gram582_right_eq box27686_9_gram583_checked box27686_9_gram584_checked

def box27686_9_gram578 : Tree 12 := .split 1 0x75a1 3 7 (73244783899034) box27686_9_gram579 box27686_9_gram582
private theorem box27686_9_gram578_checked : box27686_9_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram570_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram578_run box27686_9_gram578_left_eq box27686_9_gram578_right_eq box27686_9_gram579_checked box27686_9_gram582_checked

def box27686_9_gram570 : Tree 12 := .split 2 0x32707031 1 10 (41842886894570) box27686_9_gram571 box27686_9_gram578
private theorem box27686_9_gram570_checked : box27686_9_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram570_run box27686_9_gram570_left_eq box27686_9_gram570_right_eq box27686_9_gram571_checked box27686_9_gram578_checked

def box27686_9_gram568 : Tree 12 := .split 2 0x98308073 1 7 (-41842886894571) box27686_9_gram569 box27686_9_gram570
theorem box27686_9_gram568_checked : box27686_9_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram568_run box27686_9_gram568_left_eq box27686_9_gram568_right_eq box27686_9_gram569_checked box27686_9_gram570_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
