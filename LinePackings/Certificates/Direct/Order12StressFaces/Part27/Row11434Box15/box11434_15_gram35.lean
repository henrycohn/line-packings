module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram1_right.bind (run row11434Orientation.signs 2 0x87328295))).map Grid.toRows)
private def box11434_15_gram35_run0 : Option (Grid 12) := box11434_15_gram35_run0Rows.map Grid.ofRows
private theorem box11434_15_gram35_run0_eq : (box11434_15_gram1_right.bind (run row11434Orientation.signs 2 0x87328295)) = box11434_15_gram35_run0 := by decide +kernel

private theorem box11434_15_gram35_run : box11434_15_gram1_right.bind (run row11434Orientation.signs 2 0x87328295) = box11434_15_gram35_run0 :=
  box11434_15_gram35_run0_eq

private def box11434_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram35_run0 0 0 5 6 (70677948787448) false).map Grid.toRows)
private def box11434_15_gram35_left : Option (Grid 12) := box11434_15_gram35_leftRows.map Grid.ofRows
private theorem box11434_15_gram35_left_eq : splitChild? row11434Orientation.signs box11434_15_gram35_run0 0 0 5 6 (70677948787448) false = box11434_15_gram35_left := by decide +kernel

private def box11434_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram35_run0 0 0 5 6 (70677948787448) true).map Grid.toRows)
private def box11434_15_gram35_right : Option (Grid 12) := box11434_15_gram35_rightRows.map Grid.ofRows
private theorem box11434_15_gram35_right_eq : splitChild? row11434Orientation.signs box11434_15_gram35_run0 0 0 5 6 (70677948787448) true = box11434_15_gram35_right := by decide +kernel

private def box11434_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram35_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_15_gram36_run0 : Option (Grid 12) := box11434_15_gram36_run0Rows.map Grid.ofRows
private theorem box11434_15_gram36_run0_eq : (box11434_15_gram35_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_15_gram36_run0 := by decide +kernel

private theorem box11434_15_gram36_run : box11434_15_gram35_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_15_gram36_run0 :=
  box11434_15_gram36_run0_eq

def box11434_15_gram36 : Tree 12 := .close 2 0xa652a265
private theorem box11434_15_gram36_checked : box11434_15_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram36_run (by decide +kernel)

private def box11434_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram35_right.bind (run row11434Orientation.signs 15 0x97b676b997b676b997b676b997b676b997b676b9978282a6869597655062))).map Grid.toRows)
private def box11434_15_gram37_run0 : Option (Grid 12) := box11434_15_gram37_run0Rows.map Grid.ofRows
private theorem box11434_15_gram37_run0_eq : (box11434_15_gram35_right.bind (run row11434Orientation.signs 15 0x97b676b997b676b997b676b997b676b997b676b9978282a6869597655062)) = box11434_15_gram37_run0 := by decide +kernel

private theorem box11434_15_gram37_run : box11434_15_gram35_right.bind (run row11434Orientation.signs 15 0x97b676b997b676b997b676b997b676b997b676b9978282a6869597655062) = box11434_15_gram37_run0 :=
  box11434_15_gram37_run0_eq

private def box11434_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram37_run0 0 0 5 9 (122477393740160) false).map Grid.toRows)
private def box11434_15_gram37_left : Option (Grid 12) := box11434_15_gram37_leftRows.map Grid.ofRows
private theorem box11434_15_gram37_left_eq : splitChild? row11434Orientation.signs box11434_15_gram37_run0 0 0 5 9 (122477393740160) false = box11434_15_gram37_left := by decide +kernel

private def box11434_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram37_run0 0 0 5 9 (122477393740160) true).map Grid.toRows)
private def box11434_15_gram37_right : Option (Grid 12) := box11434_15_gram37_rightRows.map Grid.ofRows
private theorem box11434_15_gram37_right_eq : splitChild? row11434Orientation.signs box11434_15_gram37_run0 0 0 5 9 (122477393740160) true = box11434_15_gram37_right := by decide +kernel

private def box11434_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram37_left.bind (run row11434Orientation.signs 14 0x427576b997b676b997b676b997b676b997b674954031213076b93295))).map Grid.toRows)
private def box11434_15_gram38_run0 : Option (Grid 12) := box11434_15_gram38_run0Rows.map Grid.ofRows
private theorem box11434_15_gram38_run0_eq : (box11434_15_gram37_left.bind (run row11434Orientation.signs 14 0x427576b997b676b997b676b997b676b997b674954031213076b93295)) = box11434_15_gram38_run0 := by decide +kernel

private theorem box11434_15_gram38_run : box11434_15_gram37_left.bind (run row11434Orientation.signs 14 0x427576b997b676b997b676b997b676b997b674954031213076b93295) = box11434_15_gram38_run0 :=
  box11434_15_gram38_run0_eq

private def box11434_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram38_run0 0 0 5 6 (89429831517581) false).map Grid.toRows)
private def box11434_15_gram38_left : Option (Grid 12) := box11434_15_gram38_leftRows.map Grid.ofRows
private theorem box11434_15_gram38_left_eq : splitChild? row11434Orientation.signs box11434_15_gram38_run0 0 0 5 6 (89429831517581) false = box11434_15_gram38_left := by decide +kernel

private def box11434_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram38_run0 0 0 5 6 (89429831517581) true).map Grid.toRows)
private def box11434_15_gram38_right : Option (Grid 12) := box11434_15_gram38_rightRows.map Grid.ofRows
private theorem box11434_15_gram38_right_eq : splitChild? row11434Orientation.signs box11434_15_gram38_run0 0 0 5 6 (89429831517581) true = box11434_15_gram38_right := by decide +kernel

private def box11434_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram38_left.bind (run row11434Orientation.signs 32 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082817291323241213082ba76b9b2a997b692b6ba968796b27674957265a9b2859293723241432082ba76b9b2a997b6ba96b276a9657465a2657265426540314320))).map Grid.toRows)
private def box11434_15_gram39_run0 : Option (Grid 12) := box11434_15_gram39_run0Rows.map Grid.ofRows
private theorem box11434_15_gram39_run0_eq : (box11434_15_gram38_left.bind (run row11434Orientation.signs 32 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082817291323241213082ba76b9b2a997b692b6ba968796b27674957265a9b2859293723241432082ba76b9b2a997b6ba96b276a9657465a2657265426540314320)) = box11434_15_gram39_run0 := by decide +kernel

private def box11434_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram39_run0.bind (run row11434Orientation.signs 32 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082))).map Grid.toRows)
private def box11434_15_gram39_run32 : Option (Grid 12) := box11434_15_gram39_run32Rows.map Grid.ofRows
private theorem box11434_15_gram39_run32_eq : (box11434_15_gram39_run0.bind (run row11434Orientation.signs 32 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082)) = box11434_15_gram39_run32 := by decide +kernel

private def box11434_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram39_run32.bind (run row11434Orientation.signs 9 0x953253913291327195319231932153212130))).map Grid.toRows)
private def box11434_15_gram39_run64 : Option (Grid 12) := box11434_15_gram39_run64Rows.map Grid.ofRows
private theorem box11434_15_gram39_run64_eq : (box11434_15_gram39_run32.bind (run row11434Orientation.signs 9 0x953253913291327195319231932153212130)) = box11434_15_gram39_run64 := by decide +kernel

private theorem box11434_15_gram39_run : box11434_15_gram38_left.bind (run row11434Orientation.signs 73 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082817291323241213082ba76b9b2a997b692b6ba968796b27674957265a9b2859293723241432082ba76b9b2a997b6ba96b276a9657465a2657265426540314320) = box11434_15_gram39_run64 :=
  run_from_eq row11434Orientation.signs 32 41 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082817291323241213082ba76b9b2a997b692b6ba968796b27674957265a9b2859293723241432082ba76b9b2a997b6ba96b276a9657465a2657265426540314320 box11434_15_gram39_run0_eq (run_from_eq row11434Orientation.signs 32 9 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082 box11434_15_gram39_run32_eq (box11434_15_gram39_run64_eq))

def box11434_15_gram39 : Tree 12 := .close 73 0x9532539132913271953192319321532121303210219892b672a5917571945194915451838592539281529132932121305310321082bab2a9219897b692b6ba96a975a765519491545183a792859253925082817291323241213082ba76b9b2a997b692b6ba968796b27674957265a9b2859293723241432082ba76b9b2a997b6ba96b276a9657465a2657265426540314320
private theorem box11434_15_gram39_checked : box11434_15_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram39_run (by decide +kernel)

private def box11434_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram38_right.bind (run row11434Orientation.signs 3 0x97b676959765))).map Grid.toRows)
private def box11434_15_gram40_run0 : Option (Grid 12) := box11434_15_gram40_run0Rows.map Grid.ofRows
private theorem box11434_15_gram40_run0_eq : (box11434_15_gram38_right.bind (run row11434Orientation.signs 3 0x97b676959765)) = box11434_15_gram40_run0 := by decide +kernel

private theorem box11434_15_gram40_run : box11434_15_gram38_right.bind (run row11434Orientation.signs 3 0x97b676959765) = box11434_15_gram40_run0 :=
  box11434_15_gram40_run0_eq

def box11434_15_gram40 : Tree 12 := .close 3 0x97b676959765
private theorem box11434_15_gram40_checked : box11434_15_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram40_run (by decide +kernel)

def box11434_15_gram38 : Tree 12 := .split 14 0x427576b997b676b997b676b997b676b997b674954031213076b93295 5 6 (89429831517581) box11434_15_gram39 box11434_15_gram40
private theorem box11434_15_gram38_checked : box11434_15_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram38_run box11434_15_gram38_left_eq box11434_15_gram38_right_eq box11434_15_gram39_checked box11434_15_gram40_checked

private def box11434_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram37_right.bind (run row11434Orientation.signs 1 0x9765))).map Grid.toRows)
private def box11434_15_gram41_run0 : Option (Grid 12) := box11434_15_gram41_run0Rows.map Grid.ofRows
private theorem box11434_15_gram41_run0_eq : (box11434_15_gram37_right.bind (run row11434Orientation.signs 1 0x9765)) = box11434_15_gram41_run0 := by decide +kernel

private theorem box11434_15_gram41_run : box11434_15_gram37_right.bind (run row11434Orientation.signs 1 0x9765) = box11434_15_gram41_run0 :=
  box11434_15_gram41_run0_eq

def box11434_15_gram41 : Tree 12 := .close 1 0x9765
private theorem box11434_15_gram41_checked : box11434_15_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram41_run (by decide +kernel)

def box11434_15_gram37 : Tree 12 := .split 15 0x97b676b997b676b997b676b997b676b997b676b9978282a6869597655062 5 9 (122477393740160) box11434_15_gram38 box11434_15_gram41
private theorem box11434_15_gram37_checked : box11434_15_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram37_run box11434_15_gram37_left_eq box11434_15_gram37_right_eq box11434_15_gram38_checked box11434_15_gram41_checked

def box11434_15_gram35 : Tree 12 := .split 2 0x87328295 5 6 (70677948787448) box11434_15_gram36 box11434_15_gram37
theorem box11434_15_gram35_checked : box11434_15_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram35_run box11434_15_gram35_left_eq box11434_15_gram35_right_eq box11434_15_gram36_checked box11434_15_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
