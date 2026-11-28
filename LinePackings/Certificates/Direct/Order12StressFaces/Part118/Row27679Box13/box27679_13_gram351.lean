module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram329_right.bind (run row27679Orientation.signs 6 0x914054939753914390434031))).map Grid.toRows)
private def box27679_13_gram351_run0 : Option (Grid 12) := box27679_13_gram351_run0Rows.map Grid.ofRows
private theorem box27679_13_gram351_run0_eq : (box27679_13_gram329_right.bind (run row27679Orientation.signs 6 0x914054939753914390434031)) = box27679_13_gram351_run0 := by decide +kernel

private theorem box27679_13_gram351_run : box27679_13_gram329_right.bind (run row27679Orientation.signs 6 0x914054939753914390434031) = box27679_13_gram351_run0 :=
  box27679_13_gram351_run0_eq

private def box27679_13_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram351_run0 0 0 1 7 (-45020725261170) false).map Grid.toRows)
private def box27679_13_gram351_left : Option (Grid 12) := box27679_13_gram351_leftRows.map Grid.ofRows
private theorem box27679_13_gram351_left_eq : splitChild? row27679Orientation.signs box27679_13_gram351_run0 0 0 1 7 (-45020725261170) false = box27679_13_gram351_left := by decide +kernel

private def box27679_13_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram351_run0 0 0 1 7 (-45020725261170) true).map Grid.toRows)
private def box27679_13_gram351_right : Option (Grid 12) := box27679_13_gram351_rightRows.map Grid.ofRows
private theorem box27679_13_gram351_right_eq : splitChild? row27679Orientation.signs box27679_13_gram351_run0 0 0 1 7 (-45020725261170) true = box27679_13_gram351_right := by decide +kernel

private def box27679_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram351_left.bind (run row27679Orientation.signs 2 0x54717341))).map Grid.toRows)
private def box27679_13_gram352_run0 : Option (Grid 12) := box27679_13_gram352_run0Rows.map Grid.ofRows
private theorem box27679_13_gram352_run0_eq : (box27679_13_gram351_left.bind (run row27679Orientation.signs 2 0x54717341)) = box27679_13_gram352_run0 := by decide +kernel

private theorem box27679_13_gram352_run : box27679_13_gram351_left.bind (run row27679Orientation.signs 2 0x54717341) = box27679_13_gram352_run0 :=
  box27679_13_gram352_run0_eq

private def box27679_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram352_run0 0 0 3 4 (155199850510245) false).map Grid.toRows)
private def box27679_13_gram352_left : Option (Grid 12) := box27679_13_gram352_leftRows.map Grid.ofRows
private theorem box27679_13_gram352_left_eq : splitChild? row27679Orientation.signs box27679_13_gram352_run0 0 0 3 4 (155199850510245) false = box27679_13_gram352_left := by decide +kernel

private def box27679_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram352_run0 0 0 3 4 (155199850510245) true).map Grid.toRows)
private def box27679_13_gram352_right : Option (Grid 12) := box27679_13_gram352_rightRows.map Grid.ofRows
private theorem box27679_13_gram352_right_eq : splitChild? row27679Orientation.signs box27679_13_gram352_run0 0 0 3 4 (155199850510245) true = box27679_13_gram352_right := by decide +kernel

private def box27679_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram352_left.bind (run row27679Orientation.signs 19 0xa174a490a8b7a091b781a187b184a051504150315493b1938193765398439143904353414031))).map Grid.toRows)
private def box27679_13_gram353_run0 : Option (Grid 12) := box27679_13_gram353_run0Rows.map Grid.ofRows
private theorem box27679_13_gram353_run0_eq : (box27679_13_gram352_left.bind (run row27679Orientation.signs 19 0xa174a490a8b7a091b781a187b184a051504150315493b1938193765398439143904353414031)) = box27679_13_gram353_run0 := by decide +kernel

private theorem box27679_13_gram353_run : box27679_13_gram352_left.bind (run row27679Orientation.signs 19 0xa174a490a8b7a091b781a187b184a051504150315493b1938193765398439143904353414031) = box27679_13_gram353_run0 :=
  box27679_13_gram353_run0_eq

private def box27679_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram353_run0 0 0 1 7 (-53689941840591) false).map Grid.toRows)
private def box27679_13_gram353_left : Option (Grid 12) := box27679_13_gram353_leftRows.map Grid.ofRows
private theorem box27679_13_gram353_left_eq : splitChild? row27679Orientation.signs box27679_13_gram353_run0 0 0 1 7 (-53689941840591) false = box27679_13_gram353_left := by decide +kernel

private def box27679_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram353_run0 0 0 1 7 (-53689941840591) true).map Grid.toRows)
private def box27679_13_gram353_right : Option (Grid 12) := box27679_13_gram353_rightRows.map Grid.ofRows
private theorem box27679_13_gram353_right_eq : splitChild? row27679Orientation.signs box27679_13_gram353_run0 0 0 1 7 (-53689941840591) true = box27679_13_gram353_right := by decide +kernel

private def box27679_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram353_left.bind (run row27679Orientation.signs 6 0x5341a187a871547197417031))).map Grid.toRows)
private def box27679_13_gram354_run0 : Option (Grid 12) := box27679_13_gram354_run0Rows.map Grid.ofRows
private theorem box27679_13_gram354_run0_eq : (box27679_13_gram353_left.bind (run row27679Orientation.signs 6 0x5341a187a871547197417031)) = box27679_13_gram354_run0 := by decide +kernel

private theorem box27679_13_gram354_run : box27679_13_gram353_left.bind (run row27679Orientation.signs 6 0x5341a187a871547197417031) = box27679_13_gram354_run0 :=
  box27679_13_gram354_run0_eq

private def box27679_13_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram354_run0 0 0 3 4 (150446028040032) false).map Grid.toRows)
private def box27679_13_gram354_left : Option (Grid 12) := box27679_13_gram354_leftRows.map Grid.ofRows
private theorem box27679_13_gram354_left_eq : splitChild? row27679Orientation.signs box27679_13_gram354_run0 0 0 3 4 (150446028040032) false = box27679_13_gram354_left := by decide +kernel

private def box27679_13_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram354_run0 0 0 3 4 (150446028040032) true).map Grid.toRows)
private def box27679_13_gram354_right : Option (Grid 12) := box27679_13_gram354_rightRows.map Grid.ofRows
private theorem box27679_13_gram354_right_eq : splitChild? row27679Orientation.signs box27679_13_gram354_run0 0 0 3 4 (150446028040032) true = box27679_13_gram354_right := by decide +kernel

private def box27679_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram354_left.bind (run row27679Orientation.signs 10 0x75a3a395a9719571a397a3879143904373414031))).map Grid.toRows)
private def box27679_13_gram355_run0 : Option (Grid 12) := box27679_13_gram355_run0Rows.map Grid.ofRows
private theorem box27679_13_gram355_run0_eq : (box27679_13_gram354_left.bind (run row27679Orientation.signs 10 0x75a3a395a9719571a397a3879143904373414031)) = box27679_13_gram355_run0 := by decide +kernel

private theorem box27679_13_gram355_run : box27679_13_gram354_left.bind (run row27679Orientation.signs 10 0x75a3a395a9719571a397a3879143904373414031) = box27679_13_gram355_run0 :=
  box27679_13_gram355_run0_eq

private def box27679_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram355_run0 0 0 1 7 (-58024550130301) false).map Grid.toRows)
private def box27679_13_gram355_left : Option (Grid 12) := box27679_13_gram355_leftRows.map Grid.ofRows
private theorem box27679_13_gram355_left_eq : splitChild? row27679Orientation.signs box27679_13_gram355_run0 0 0 1 7 (-58024550130301) false = box27679_13_gram355_left := by decide +kernel

private def box27679_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram355_run0 0 0 1 7 (-58024550130301) true).map Grid.toRows)
private def box27679_13_gram355_right : Option (Grid 12) := box27679_13_gram355_rightRows.map Grid.ofRows
private theorem box27679_13_gram355_right_eq : splitChild? row27679Orientation.signs box27679_13_gram355_run0 0 0 1 7 (-58024550130301) true = box27679_13_gram355_right := by decide +kernel

private def box27679_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram355_left.bind (run row27679Orientation.signs 32 0x9761762121909260216097206197219792a661a560946493a673a273a6537653607263715341643161a5a36575a3a67376537632547163715371327061a5a36575a3a673756376325341703192a03270a397a097a387a187a0875471974173417041))).map Grid.toRows)
private def box27679_13_gram356_run0 : Option (Grid 12) := box27679_13_gram356_run0Rows.map Grid.ofRows
private theorem box27679_13_gram356_run0_eq : (box27679_13_gram355_left.bind (run row27679Orientation.signs 32 0x9761762121909260216097206197219792a661a560946493a673a273a6537653607263715341643161a5a36575a3a67376537632547163715371327061a5a36575a3a673756376325341703192a03270a397a097a387a187a0875471974173417041)) = box27679_13_gram356_run0 := by decide +kernel

private def box27679_13_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram356_run0.bind (run row27679Orientation.signs 17 0x9761762121909260216097206197219792a661a560946493a673a273a65376536072))).map Grid.toRows)
private def box27679_13_gram356_run32 : Option (Grid 12) := box27679_13_gram356_run32Rows.map Grid.ofRows
private theorem box27679_13_gram356_run32_eq : (box27679_13_gram356_run0.bind (run row27679Orientation.signs 17 0x9761762121909260216097206197219792a661a560946493a673a273a65376536072)) = box27679_13_gram356_run32 := by decide +kernel

private theorem box27679_13_gram356_run : box27679_13_gram355_left.bind (run row27679Orientation.signs 49 0x9761762121909260216097206197219792a661a560946493a673a273a6537653607263715341643161a5a36575a3a67376537632547163715371327061a5a36575a3a673756376325341703192a03270a397a097a387a187a0875471974173417041) = box27679_13_gram356_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x9761762121909260216097206197219792a661a560946493a673a273a6537653607263715341643161a5a36575a3a67376537632547163715371327061a5a36575a3a673756376325341703192a03270a397a097a387a187a0875471974173417041 box27679_13_gram356_run0_eq (box27679_13_gram356_run32_eq)

def box27679_13_gram356 : Tree 12 := .close 49 0x9761762121909260216097206197219792a661a560946493a673a273a6537653607263715341643161a5a36575a3a67376537632547163715371327061a5a36575a3a673756376325341703192a03270a397a097a387a187a0875471974173417041
private theorem box27679_13_gram356_checked : box27679_13_gram356.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram355_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram356_run (by decide +kernel)

private def box27679_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram355_right.bind (run row27679Orientation.signs 14 0x106360726371763161a5a67376323270a397a387a187974173417041))).map Grid.toRows)
private def box27679_13_gram357_run0 : Option (Grid 12) := box27679_13_gram357_run0Rows.map Grid.ofRows
private theorem box27679_13_gram357_run0_eq : (box27679_13_gram355_right.bind (run row27679Orientation.signs 14 0x106360726371763161a5a67376323270a397a387a187974173417041)) = box27679_13_gram357_run0 := by decide +kernel

private theorem box27679_13_gram357_run : box27679_13_gram355_right.bind (run row27679Orientation.signs 14 0x106360726371763161a5a67376323270a397a387a187974173417041) = box27679_13_gram357_run0 :=
  box27679_13_gram357_run0_eq

def box27679_13_gram357 : Tree 12 := .close 14 0x106360726371763161a5a67376323270a397a387a187974173417041
private theorem box27679_13_gram357_checked : box27679_13_gram357.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram355_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram357_run (by decide +kernel)

def box27679_13_gram355 : Tree 12 := .split 10 0x75a3a395a9719571a397a3879143904373414031 1 7 (-58024550130301) box27679_13_gram356 box27679_13_gram357
private theorem box27679_13_gram355_checked : box27679_13_gram355.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram354_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram355_run box27679_13_gram355_left_eq box27679_13_gram355_right_eq box27679_13_gram356_checked box27679_13_gram357_checked

private def box27679_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram354_right.bind (run row27679Orientation.signs 19 0xa341a395a174a471a341a490a097a174a97195719741a4903270914390437341534170414031))).map Grid.toRows)
private def box27679_13_gram358_run0 : Option (Grid 12) := box27679_13_gram358_run0Rows.map Grid.ofRows
private theorem box27679_13_gram358_run0_eq : (box27679_13_gram354_right.bind (run row27679Orientation.signs 19 0xa341a395a174a471a341a490a097a174a97195719741a4903270914390437341534170414031)) = box27679_13_gram358_run0 := by decide +kernel

private theorem box27679_13_gram358_run : box27679_13_gram354_right.bind (run row27679Orientation.signs 19 0xa341a395a174a471a341a490a097a174a97195719741a4903270914390437341534170414031) = box27679_13_gram358_run0 :=
  box27679_13_gram358_run0_eq

private def box27679_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram358_run0 0 0 1 7 (-58024550130301) false).map Grid.toRows)
private def box27679_13_gram358_left : Option (Grid 12) := box27679_13_gram358_leftRows.map Grid.ofRows
private theorem box27679_13_gram358_left_eq : splitChild? row27679Orientation.signs box27679_13_gram358_run0 0 0 1 7 (-58024550130301) false = box27679_13_gram358_left := by decide +kernel

private def box27679_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram358_run0 0 0 1 7 (-58024550130301) true).map Grid.toRows)
private def box27679_13_gram358_right : Option (Grid 12) := box27679_13_gram358_rightRows.map Grid.ofRows
private theorem box27679_13_gram358_right_eq : splitChild? row27679Orientation.signs box27679_13_gram358_run0 0 0 1 7 (-58024550130301) true = box27679_13_gram358_right := by decide +kernel

private def box27679_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram358_left.bind (run row27679Orientation.signs 16 0x719661a5765375a1a67161a5a165a673617376323270a397a187974173417041))).map Grid.toRows)
private def box27679_13_gram359_run0 : Option (Grid 12) := box27679_13_gram359_run0Rows.map Grid.ofRows
private theorem box27679_13_gram359_run0_eq : (box27679_13_gram358_left.bind (run row27679Orientation.signs 16 0x719661a5765375a1a67161a5a165a673617376323270a397a187974173417041)) = box27679_13_gram359_run0 := by decide +kernel

private theorem box27679_13_gram359_run : box27679_13_gram358_left.bind (run row27679Orientation.signs 16 0x719661a5765375a1a67161a5a165a673617376323270a397a187974173417041) = box27679_13_gram359_run0 :=
  box27679_13_gram359_run0_eq

def box27679_13_gram359 : Tree 12 := .close 16 0x719661a5765375a1a67161a5a165a673617376323270a397a187974173417041
private theorem box27679_13_gram359_checked : box27679_13_gram359.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram358_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram359_run (by decide +kernel)

private def box27679_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram358_right.bind (run row27679Orientation.signs 32 0x76a1a6917691a971a6719761a651763161a5a17575a3a6736173756376326371a3415341a4903270a397a097a187a08761a5a6737632a4715471974173417041))).map Grid.toRows)
private def box27679_13_gram360_run0 : Option (Grid 12) := box27679_13_gram360_run0Rows.map Grid.ofRows
private theorem box27679_13_gram360_run0_eq : (box27679_13_gram358_right.bind (run row27679Orientation.signs 32 0x76a1a6917691a971a6719761a651763161a5a17575a3a6736173756376326371a3415341a4903270a397a097a187a08761a5a6737632a4715471974173417041)) = box27679_13_gram360_run0 := by decide +kernel

private theorem box27679_13_gram360_run : box27679_13_gram358_right.bind (run row27679Orientation.signs 32 0x76a1a6917691a971a6719761a651763161a5a17575a3a6736173756376326371a3415341a4903270a397a097a187a08761a5a6737632a4715471974173417041) = box27679_13_gram360_run0 :=
  box27679_13_gram360_run0_eq

def box27679_13_gram360 : Tree 12 := .close 32 0x76a1a6917691a971a6719761a651763161a5a17575a3a6736173756376326371a3415341a4903270a397a097a187a08761a5a6737632a4715471974173417041
private theorem box27679_13_gram360_checked : box27679_13_gram360.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram358_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram360_run (by decide +kernel)

def box27679_13_gram358 : Tree 12 := .split 19 0xa341a395a174a471a341a490a097a174a97195719741a4903270914390437341534170414031 1 7 (-58024550130301) box27679_13_gram359 box27679_13_gram360
private theorem box27679_13_gram358_checked : box27679_13_gram358.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram354_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram358_run box27679_13_gram358_left_eq box27679_13_gram358_right_eq box27679_13_gram359_checked box27679_13_gram360_checked

def box27679_13_gram354 : Tree 12 := .split 6 0x5341a187a871547197417031 3 4 (150446028040032) box27679_13_gram355 box27679_13_gram358
private theorem box27679_13_gram354_checked : box27679_13_gram354.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram353_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram354_run box27679_13_gram354_left_eq box27679_13_gram354_right_eq box27679_13_gram355_checked box27679_13_gram358_checked

private def box27679_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram353_right.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7a08761a5a17475a3a6737632a971a471a34153417031b490a4903270a397a097a187a087b084b174a174b0838073a8719571a4715471b7419741734170417031))).map Grid.toRows)
private def box27679_13_gram361_run0 : Option (Grid 12) := box27679_13_gram361_run0Rows.map Grid.ofRows
private theorem box27679_13_gram361_run0_eq : (box27679_13_gram353_right.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7a08761a5a17475a3a6737632a971a471a34153417031b490a4903270a397a097a187a087b084b174a174b0838073a8719571a4715471b7419741734170417031)) = box27679_13_gram361_run0 := by decide +kernel

private def box27679_13_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram361_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7))).map Grid.toRows)
private def box27679_13_gram361_run32 : Option (Grid 12) := box27679_13_gram361_run32Rows.map Grid.ofRows
private theorem box27679_13_gram361_run32_eq : (box27679_13_gram361_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7)) = box27679_13_gram361_run32 := by decide +kernel

private def box27679_13_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram361_run32.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a7))).map Grid.toRows)
private def box27679_13_gram361_run64 : Option (Grid 12) := box27679_13_gram361_run64Rows.map Grid.ofRows
private theorem box27679_13_gram361_run64_eq : (box27679_13_gram361_run32.bind (run row27679Orientation.signs 32 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a7)) = box27679_13_gram361_run64 := by decide +kernel

private def box27679_13_gram361_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram361_run64.bind (run row27679Orientation.signs 22 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490))).map Grid.toRows)
private def box27679_13_gram361_run96 : Option (Grid 12) := box27679_13_gram361_run96Rows.map Grid.ofRows
private theorem box27679_13_gram361_run96_eq : (box27679_13_gram361_run64.bind (run row27679Orientation.signs 22 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490)) = box27679_13_gram361_run96 := by decide +kernel

private theorem box27679_13_gram361_run : box27679_13_gram353_right.bind (run row27679Orientation.signs 118 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7a08761a5a17475a3a6737632a971a471a34153417031b490a4903270a397a097a187a087b084b174a174b0838073a8719571a4715471b7419741734170417031) = box27679_13_gram361_run96 :=
  run_from_eq row27679Orientation.signs 32 86 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7a08761a5a17475a3a6737632a971a471a34153417031b490a4903270a397a097a187a087b084b174a174b0838073a8719571a4715471b7419741734170417031 box27679_13_gram361_run0_eq (run_from_eq row27679Orientation.signs 32 54 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7 box27679_13_gram361_run32_eq (run_from_eq row27679Orientation.signs 32 22 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a7 box27679_13_gram361_run64_eq (box27679_13_gram361_run96_eq)))

def box27679_13_gram361 : Tree 12 := .close 118 0x10636072768161a586b48174b690a690b4906490a94060b984a7a087a09680b4b084b06460727062a471b490a490649060b984a7a087a09680b4b084a174765360727062b490a49060b984a7b096a096b084b06475a3a65376536072b6718671a341b490a490649060b984a761a5b084a17475a3a673765360727632b781a051a3415041b490a4903210b084a17475a3617321737653b671a47164715471a051a3415031a490213050a984a7a08761a5a17475a3a6737632a971a471a34153417031b490a4903270a397a097a187a087b084b174a174b0838073a8719571a4715471b7419741734170417031
private theorem box27679_13_gram361_checked : box27679_13_gram361.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram353_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram361_run (by decide +kernel)

def box27679_13_gram353 : Tree 12 := .split 19 0xa174a490a8b7a091b781a187b184a051504150315493b1938193765398439143904353414031 1 7 (-53689941840591) box27679_13_gram354 box27679_13_gram361
private theorem box27679_13_gram353_checked : box27679_13_gram353.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram352_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram353_run box27679_13_gram353_left_eq box27679_13_gram353_right_eq box27679_13_gram354_checked box27679_13_gram361_checked

private def box27679_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram352_right.bind (run row27679Orientation.signs 21 0x75a3a3415341a4712130a1873270a8b7a3977094b781974197317031b184819398439143904373414031))).map Grid.toRows)
private def box27679_13_gram362_run0 : Option (Grid 12) := box27679_13_gram362_run0Rows.map Grid.ofRows
private theorem box27679_13_gram362_run0_eq : (box27679_13_gram352_right.bind (run row27679Orientation.signs 21 0x75a3a3415341a4712130a1873270a8b7a3977094b781974197317031b184819398439143904373414031)) = box27679_13_gram362_run0 := by decide +kernel

private theorem box27679_13_gram362_run : box27679_13_gram352_right.bind (run row27679Orientation.signs 21 0x75a3a3415341a4712130a1873270a8b7a3977094b781974197317031b184819398439143904373414031) = box27679_13_gram362_run0 :=
  box27679_13_gram362_run0_eq

private def box27679_13_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram362_run0 0 0 1 7 (-53689941840591) false).map Grid.toRows)
private def box27679_13_gram362_left : Option (Grid 12) := box27679_13_gram362_leftRows.map Grid.ofRows
private theorem box27679_13_gram362_left_eq : splitChild? row27679Orientation.signs box27679_13_gram362_run0 0 0 1 7 (-53689941840591) false = box27679_13_gram362_left := by decide +kernel

private def box27679_13_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram362_run0 0 0 1 7 (-53689941840591) true).map Grid.toRows)
private def box27679_13_gram362_right : Option (Grid 12) := box27679_13_gram362_rightRows.map Grid.ofRows
private theorem box27679_13_gram362_right_eq : splitChild? row27679Orientation.signs box27679_13_gram362_run0 0 0 1 7 (-53689941840591) true = box27679_13_gram362_right := by decide +kernel

private def box27679_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram362_left.bind (run row27679Orientation.signs 32 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263a3415341a365a16575a3a673a4715471a341a17475a3617375637632a971a3415341a4903270a097a087a47154717031a397a18775a380739741734170419731))).map Grid.toRows)
private def box27679_13_gram363_run0 : Option (Grid 12) := box27679_13_gram363_run0Rows.map Grid.ofRows
private theorem box27679_13_gram363_run0_eq : (box27679_13_gram362_left.bind (run row27679Orientation.signs 32 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263a3415341a365a16575a3a673a4715471a341a17475a3617375637632a971a3415341a4903270a097a087a47154717031a397a18775a380739741734170419731)) = box27679_13_gram363_run0 := by decide +kernel

private def box27679_13_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram363_run0.bind (run row27679Orientation.signs 32 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263))).map Grid.toRows)
private def box27679_13_gram363_run32 : Option (Grid 12) := box27679_13_gram363_run32Rows.map Grid.ofRows
private theorem box27679_13_gram363_run32_eq : (box27679_13_gram363_run0.bind (run row27679Orientation.signs 32 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263)) = box27679_13_gram363_run32 := by decide +kernel

private def box27679_13_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram363_run32.bind (run row27679Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27679_13_gram363_run64 : Option (Grid 12) := box27679_13_gram363_run64Rows.map Grid.ofRows
private theorem box27679_13_gram363_run64_eq : (box27679_13_gram363_run32.bind (run row27679Orientation.signs 1 0x1063)) = box27679_13_gram363_run64 := by decide +kernel

private theorem box27679_13_gram363_run : box27679_13_gram362_left.bind (run row27679Orientation.signs 65 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263a3415341a365a16575a3a673a4715471a341a17475a3617375637632a971a3415341a4903270a097a087a47154717031a397a18775a380739741734170419731) = box27679_13_gram363_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263a3415341a365a16575a3a673a4715471a341a17475a3617375637632a971a3415341a4903270a097a087a47154717031a397a18775a380739741734170419731 box27679_13_gram363_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263 box27679_13_gram363_run32_eq (box27679_13_gram363_run64_eq))

def box27679_13_gram363 : Tree 12 := .close 65 0x1063607260b961a576535341a690a960a09675a3b083a65360725471a3415341a365a165a67376537532b671a4715471637161a5a365a16575a3a673527375635263a3415341a365a16575a3a673a4715471a341a17475a3617375637632a971a3415341a4903270a097a087a47154717031a397a18775a380739741734170419731
private theorem box27679_13_gram363_checked : box27679_13_gram363.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram362_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram363_run (by decide +kernel)

private def box27679_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram362_right.bind (run row27679Orientation.signs 27 0x763276a1a671a6513210a18771a561a5a17575a3a6736173217375637632a341534121303210a397a187a1742173a471547197417341))).map Grid.toRows)
private def box27679_13_gram364_run0 : Option (Grid 12) := box27679_13_gram364_run0Rows.map Grid.ofRows
private theorem box27679_13_gram364_run0_eq : (box27679_13_gram362_right.bind (run row27679Orientation.signs 27 0x763276a1a671a6513210a18771a561a5a17575a3a6736173217375637632a341534121303210a397a187a1742173a471547197417341)) = box27679_13_gram364_run0 := by decide +kernel

private theorem box27679_13_gram364_run : box27679_13_gram362_right.bind (run row27679Orientation.signs 27 0x763276a1a671a6513210a18771a561a5a17575a3a6736173217375637632a341534121303210a397a187a1742173a471547197417341) = box27679_13_gram364_run0 :=
  box27679_13_gram364_run0_eq

def box27679_13_gram364 : Tree 12 := .close 27 0x763276a1a671a6513210a18771a561a5a17575a3a6736173217375637632a341534121303210a397a187a1742173a471547197417341
private theorem box27679_13_gram364_checked : box27679_13_gram364.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram362_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram364_run (by decide +kernel)

def box27679_13_gram362 : Tree 12 := .split 21 0x75a3a3415341a4712130a1873270a8b7a3977094b781974197317031b184819398439143904373414031 1 7 (-53689941840591) box27679_13_gram363 box27679_13_gram364
private theorem box27679_13_gram362_checked : box27679_13_gram362.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram352_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram362_run box27679_13_gram362_left_eq box27679_13_gram362_right_eq box27679_13_gram363_checked box27679_13_gram364_checked

def box27679_13_gram352 : Tree 12 := .split 2 0x54717341 3 4 (155199850510245) box27679_13_gram353 box27679_13_gram362
private theorem box27679_13_gram352_checked : box27679_13_gram352.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram351_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram352_run box27679_13_gram352_left_eq box27679_13_gram352_right_eq box27679_13_gram353_checked box27679_13_gram362_checked

private def box27679_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram351_right.bind (run row27679Orientation.signs 32 0x1063607270627031603161a5a673617376537632a34173413210a397a187719497a375a32173a471a341a49021303210a397a097a087a174217380739753a47153417031a4903270a097a187a087a8b47094a174a471547197417341))).map Grid.toRows)
private def box27679_13_gram365_run0 : Option (Grid 12) := box27679_13_gram365_run0Rows.map Grid.ofRows
private theorem box27679_13_gram365_run0_eq : (box27679_13_gram351_right.bind (run row27679Orientation.signs 32 0x1063607270627031603161a5a673617376537632a34173413210a397a187719497a375a32173a471a341a49021303210a397a097a087a174217380739753a47153417031a4903270a097a187a087a8b47094a174a471547197417341)) = box27679_13_gram365_run0 := by decide +kernel

private def box27679_13_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram365_run0.bind (run row27679Orientation.signs 14 0x1063607270627031603161a5a673617376537632a34173413210a397))).map Grid.toRows)
private def box27679_13_gram365_run32 : Option (Grid 12) := box27679_13_gram365_run32Rows.map Grid.ofRows
private theorem box27679_13_gram365_run32_eq : (box27679_13_gram365_run0.bind (run row27679Orientation.signs 14 0x1063607270627031603161a5a673617376537632a34173413210a397)) = box27679_13_gram365_run32 := by decide +kernel

private theorem box27679_13_gram365_run : box27679_13_gram351_right.bind (run row27679Orientation.signs 46 0x1063607270627031603161a5a673617376537632a34173413210a397a187719497a375a32173a471a341a49021303210a397a097a087a174217380739753a47153417031a4903270a097a187a087a8b47094a174a471547197417341) = box27679_13_gram365_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x1063607270627031603161a5a673617376537632a34173413210a397a187719497a375a32173a471a341a49021303210a397a097a087a174217380739753a47153417031a4903270a097a187a087a8b47094a174a471547197417341 box27679_13_gram365_run0_eq (box27679_13_gram365_run32_eq)

def box27679_13_gram365 : Tree 12 := .close 46 0x1063607270627031603161a5a673617376537632a34173413210a397a187719497a375a32173a471a341a49021303210a397a097a087a174217380739753a47153417031a4903270a097a187a087a8b47094a174a471547197417341
private theorem box27679_13_gram365_checked : box27679_13_gram365.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram351_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram365_run (by decide +kernel)

def box27679_13_gram351 : Tree 12 := .split 6 0x914054939753914390434031 1 7 (-45020725261170) box27679_13_gram352 box27679_13_gram365
theorem box27679_13_gram351_checked : box27679_13_gram351.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram329_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram351_run box27679_13_gram351_left_eq box27679_13_gram351_right_eq box27679_13_gram352_checked box27679_13_gram365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
