module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

/-! # Gram checks for row 11434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram1_right.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_12_gram33_run0 : Option (Grid 12) := box11434_12_gram33_run0Rows.map Grid.ofRows
private theorem box11434_12_gram33_run0_eq : (box11434_12_gram1_right.bind (run row11434Orientation.signs 1 0x8295)) = box11434_12_gram33_run0 := by decide +kernel

private theorem box11434_12_gram33_run : box11434_12_gram1_right.bind (run row11434Orientation.signs 1 0x8295) = box11434_12_gram33_run0 :=
  box11434_12_gram33_run0_eq

private def box11434_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram33_run0 0 0 5 6 (69671765061149) false).map Grid.toRows)
private def box11434_12_gram33_left : Option (Grid 12) := box11434_12_gram33_leftRows.map Grid.ofRows
private theorem box11434_12_gram33_left_eq : splitChild? row11434Orientation.signs box11434_12_gram33_run0 0 0 5 6 (69671765061149) false = box11434_12_gram33_left := by decide +kernel

private def box11434_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram33_run0 0 0 5 6 (69671765061149) true).map Grid.toRows)
private def box11434_12_gram33_right : Option (Grid 12) := box11434_12_gram33_rightRows.map Grid.ofRows
private theorem box11434_12_gram33_right_eq : splitChild? row11434Orientation.signs box11434_12_gram33_run0 0 0 5 6 (69671765061149) true = box11434_12_gram33_right := by decide +kernel

private def box11434_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_12_gram34_run0 : Option (Grid 12) := box11434_12_gram34_run0Rows.map Grid.ofRows
private theorem box11434_12_gram34_run0_eq : (box11434_12_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_12_gram34_run0 := by decide +kernel

private theorem box11434_12_gram34_run : box11434_12_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_12_gram34_run0 :=
  box11434_12_gram34_run0_eq

def box11434_12_gram34 : Tree 12 := .close 2 0xa652a265
private theorem box11434_12_gram34_checked : box11434_12_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram34_run (by decide +kernel)

private def box11434_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram33_right.bind (run row11434Orientation.signs 32 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b997b6b276708387927032327082ba76b9a2b897b6b2767032327076b997b670838792703282ba76b997b6b27676b997b676b997b676b997b6937276b99765))).map Grid.toRows)
private def box11434_12_gram35_run0 : Option (Grid 12) := box11434_12_gram35_run0Rows.map Grid.ofRows
private theorem box11434_12_gram35_run0_eq : (box11434_12_gram33_right.bind (run row11434Orientation.signs 32 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b997b6b276708387927032327082ba76b9a2b897b6b2767032327076b997b670838792703282ba76b997b6b27676b997b676b997b676b997b6937276b99765)) = box11434_12_gram35_run0 := by decide +kernel

private def box11434_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram35_run0.bind (run row11434Orientation.signs 32 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba))).map Grid.toRows)
private def box11434_12_gram35_run32 : Option (Grid 12) := box11434_12_gram35_run32Rows.map Grid.ofRows
private theorem box11434_12_gram35_run32_eq : (box11434_12_gram35_run0.bind (run row11434Orientation.signs 32 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba)) = box11434_12_gram35_run32 := by decide +kernel

private def box11434_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram35_run32.bind (run row11434Orientation.signs 2 0x82baa2b8))).map Grid.toRows)
private def box11434_12_gram35_run64 : Option (Grid 12) := box11434_12_gram35_run64Rows.map Grid.ofRows
private theorem box11434_12_gram35_run64_eq : (box11434_12_gram35_run32.bind (run row11434Orientation.signs 2 0x82baa2b8)) = box11434_12_gram35_run64 := by decide +kernel

private theorem box11434_12_gram35_run : box11434_12_gram33_right.bind (run row11434Orientation.signs 66 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b997b6b276708387927032327082ba76b9a2b897b6b2767032327076b997b670838792703282ba76b997b6b27676b997b676b997b676b997b6937276b99765) = box11434_12_gram35_run64 :=
  run_from_eq row11434Orientation.signs 32 34 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b997b6b276708387927032327082ba76b9a2b897b6b2767032327076b997b670838792703282ba76b997b6b27676b997b676b997b676b997b6937276b99765 box11434_12_gram35_run0_eq (run_from_eq row11434Orientation.signs 32 2 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba box11434_12_gram35_run32_eq (box11434_12_gram35_run64_eq))

private def box11434_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram35_run64 0 0 5 9 (126472617053599) false).map Grid.toRows)
private def box11434_12_gram35_left : Option (Grid 12) := box11434_12_gram35_leftRows.map Grid.ofRows
private theorem box11434_12_gram35_left_eq : splitChild? row11434Orientation.signs box11434_12_gram35_run64 0 0 5 9 (126472617053599) false = box11434_12_gram35_left := by decide +kernel

private def box11434_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram35_run64 0 0 5 9 (126472617053599) true).map Grid.toRows)
private def box11434_12_gram35_right : Option (Grid 12) := box11434_12_gram35_rightRows.map Grid.ofRows
private theorem box11434_12_gram35_right_eq : splitChild? row11434Orientation.signs box11434_12_gram35_run64 0 0 5 9 (126472617053599) true = box11434_12_gram35_right := by decide +kernel

private theorem box11434_12_gram36_run : box11434_12_gram35_left.bind (run row11434Orientation.signs 0 0x0) = box11434_12_gram35_left :=
  run_from_zero row11434Orientation.signs 0 box11434_12_gram35_left

private def box11434_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram35_left 0 0 5 6 (91213566849494) false).map Grid.toRows)
private def box11434_12_gram36_left : Option (Grid 12) := box11434_12_gram36_leftRows.map Grid.ofRows
private theorem box11434_12_gram36_left_eq : splitChild? row11434Orientation.signs box11434_12_gram35_left 0 0 5 6 (91213566849494) false = box11434_12_gram36_left := by decide +kernel

private def box11434_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram35_left 0 0 5 6 (91213566849494) true).map Grid.toRows)
private def box11434_12_gram36_right : Option (Grid 12) := box11434_12_gram36_rightRows.map Grid.ofRows
private theorem box11434_12_gram36_right_eq : splitChild? row11434Orientation.signs box11434_12_gram35_left 0 0 5 6 (91213566849494) true = box11434_12_gram36_right := by decide +kernel

private def box11434_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram36_left.bind (run row11434Orientation.signs 30 0x4031432040314320403143204031432040314320403143204031432097b64031432076b997b6b2764031432076b997b642758172403176b97495a265))).map Grid.toRows)
private def box11434_12_gram37_run0 : Option (Grid 12) := box11434_12_gram37_run0Rows.map Grid.ofRows
private theorem box11434_12_gram37_run0_eq : (box11434_12_gram36_left.bind (run row11434Orientation.signs 30 0x4031432040314320403143204031432040314320403143204031432097b64031432076b997b6b2764031432076b997b642758172403176b97495a265)) = box11434_12_gram37_run0 := by decide +kernel

private theorem box11434_12_gram37_run : box11434_12_gram36_left.bind (run row11434Orientation.signs 30 0x4031432040314320403143204031432040314320403143204031432097b64031432076b997b6b2764031432076b997b642758172403176b97495a265) = box11434_12_gram37_run0 :=
  box11434_12_gram37_run0_eq

private def box11434_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram37_run0 0 0 5 9 (113149997552487) false).map Grid.toRows)
private def box11434_12_gram37_left : Option (Grid 12) := box11434_12_gram37_leftRows.map Grid.ofRows
private theorem box11434_12_gram37_left_eq : splitChild? row11434Orientation.signs box11434_12_gram37_run0 0 0 5 9 (113149997552487) false = box11434_12_gram37_left := by decide +kernel

private def box11434_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram37_run0 0 0 5 9 (113149997552487) true).map Grid.toRows)
private def box11434_12_gram37_right : Option (Grid 12) := box11434_12_gram37_rightRows.map Grid.ofRows
private theorem box11434_12_gram37_right_eq : splitChild? row11434Orientation.signs box11434_12_gram37_run0 0 0 5 9 (113149997552487) true = box11434_12_gram37_right := by decide +kernel

private def box11434_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram37_left.bind (run row11434Orientation.signs 32 0x9531932121303210219891755394519491545183815381529132823193212130321021985394519491545183937281529751213043203210219891755394519491545183815240312130432091755394519451832183815232414031213043209175539451945183815291323241403121304320539451943241403121304320859253929132324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320))).map Grid.toRows)
private def box11434_12_gram38_run0 : Option (Grid 12) := box11434_12_gram38_run0Rows.map Grid.ofRows
private theorem box11434_12_gram38_run0_eq : (box11434_12_gram37_left.bind (run row11434Orientation.signs 32 0x9531932121303210219891755394519491545183815381529132823193212130321021985394519491545183937281529751213043203210219891755394519491545183815240312130432091755394519451832183815232414031213043209175539451945183815291323241403121304320539451943241403121304320859253929132324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320)) = box11434_12_gram38_run0 := by decide +kernel

private def box11434_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram38_run0.bind (run row11434Orientation.signs 32 0x95319321213032102198917553945194915451838153815291328231932121303210219853945194915451839372815297512130432032102198917553945194915451838152403121304320917553945194518321838152324140312130432091755394519451838152))).map Grid.toRows)
private def box11434_12_gram38_run32 : Option (Grid 12) := box11434_12_gram38_run32Rows.map Grid.ofRows
private theorem box11434_12_gram38_run32_eq : (box11434_12_gram38_run0.bind (run row11434Orientation.signs 32 0x95319321213032102198917553945194915451838153815291328231932121303210219853945194915451839372815297512130432032102198917553945194915451838152403121304320917553945194518321838152324140312130432091755394519451838152)) = box11434_12_gram38_run32 := by decide +kernel

private def box11434_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram38_run32.bind (run row11434Orientation.signs 21 0x953193212130321021989175539451949154518381538152913282319321213032102198539451949154))).map Grid.toRows)
private def box11434_12_gram38_run64 : Option (Grid 12) := box11434_12_gram38_run64Rows.map Grid.ofRows
private theorem box11434_12_gram38_run64_eq : (box11434_12_gram38_run32.bind (run row11434Orientation.signs 21 0x953193212130321021989175539451949154518381538152913282319321213032102198539451949154)) = box11434_12_gram38_run64 := by decide +kernel

private theorem box11434_12_gram38_run : box11434_12_gram37_left.bind (run row11434Orientation.signs 85 0x9531932121303210219891755394519491545183815381529132823193212130321021985394519491545183937281529751213043203210219891755394519491545183815240312130432091755394519451832183815232414031213043209175539451945183815291323241403121304320539451943241403121304320859253929132324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320) = box11434_12_gram38_run64 :=
  run_from_eq row11434Orientation.signs 32 53 0x9531932121303210219891755394519491545183815381529132823193212130321021985394519491545183937281529751213043203210219891755394519491545183815240312130432091755394519451832183815232414031213043209175539451945183815291323241403121304320539451943241403121304320859253929132324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320 box11434_12_gram38_run0_eq (run_from_eq row11434Orientation.signs 32 21 0x95319321213032102198917553945194915451838153815291328231932121303210219853945194915451839372815297512130432032102198917553945194915451838152403121304320917553945194518321838152324140312130432091755394519451838152 box11434_12_gram38_run32_eq (box11434_12_gram38_run64_eq))

def box11434_12_gram38 : Tree 12 := .close 85 0x9531932121303210219891755394519491545183815381529132823193212130321021985394519491545183937281529751213043203210219891755394519491545183815240312130432091755394519451832183815232414031213043209175539451945183815291323241403121304320539451943241403121304320859253929132324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320
private theorem box11434_12_gram38_checked : box11434_12_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram38_run (by decide +kernel)

private def box11434_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769597659154518385925392))).map Grid.toRows)
private def box11434_12_gram39_run0 : Option (Grid 12) := box11434_12_gram39_run0Rows.map Grid.ofRows
private theorem box11434_12_gram39_run0_eq : (box11434_12_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769597659154518385925392)) = box11434_12_gram39_run0 := by decide +kernel

private theorem box11434_12_gram39_run : box11434_12_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769597659154518385925392) = box11434_12_gram39_run0 :=
  box11434_12_gram39_run0_eq

def box11434_12_gram39 : Tree 12 := .close 11 0x932121303210219797b6769597659154518385925392
private theorem box11434_12_gram39_checked : box11434_12_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram39_run (by decide +kernel)

def box11434_12_gram37 : Tree 12 := .split 30 0x4031432040314320403143204031432040314320403143204031432097b64031432076b997b6b2764031432076b997b642758172403176b97495a265 5 9 (113149997552487) box11434_12_gram38 box11434_12_gram39
private theorem box11434_12_gram37_checked : box11434_12_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram37_run box11434_12_gram37_left_eq box11434_12_gram37_right_eq box11434_12_gram38_checked box11434_12_gram39_checked

private def box11434_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765))).map Grid.toRows)
private def box11434_12_gram40_run0 : Option (Grid 12) := box11434_12_gram40_run0Rows.map Grid.ofRows
private theorem box11434_12_gram40_run0_eq : (box11434_12_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765)) = box11434_12_gram40_run0 := by decide +kernel

private theorem box11434_12_gram40_run : box11434_12_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765) = box11434_12_gram40_run0 :=
  box11434_12_gram40_run0_eq

def box11434_12_gram40 : Tree 12 := .close 3 0x97b676959765
private theorem box11434_12_gram40_checked : box11434_12_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram40_run (by decide +kernel)

def box11434_12_gram36 : Tree 12 := .split 0 0x0 5 6 (91213566849494) box11434_12_gram37 box11434_12_gram40
private theorem box11434_12_gram36_checked : box11434_12_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram36_run box11434_12_gram36_left_eq box11434_12_gram36_right_eq box11434_12_gram37_checked box11434_12_gram40_checked

private def box11434_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130))).map Grid.toRows)
private def box11434_12_gram41_run0 : Option (Grid 12) := box11434_12_gram41_run0Rows.map Grid.ofRows
private theorem box11434_12_gram41_run0_eq : (box11434_12_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130)) = box11434_12_gram41_run0 := by decide +kernel

private theorem box11434_12_gram41_run : box11434_12_gram35_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130) = box11434_12_gram41_run0 :=
  box11434_12_gram41_run0_eq

def box11434_12_gram41 : Tree 12 := .close 11 0x91759765519491545183859253929582917281722130
private theorem box11434_12_gram41_checked : box11434_12_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram41_run (by decide +kernel)

def box11434_12_gram35 : Tree 12 := .split 66 0x82baa2b897b6b2768792327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b9a2b897b6b276708387927032327082ba76b997b6b276708387927032327082ba76b9a2b897b6b2767032327076b997b670838792703282ba76b997b6b27676b997b676b997b676b997b6937276b99765 5 9 (126472617053599) box11434_12_gram36 box11434_12_gram41
private theorem box11434_12_gram35_checked : box11434_12_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram35_run box11434_12_gram35_left_eq box11434_12_gram35_right_eq box11434_12_gram36_checked box11434_12_gram41_checked

def box11434_12_gram33 : Tree 12 := .split 1 0x8295 5 6 (69671765061149) box11434_12_gram34 box11434_12_gram35
theorem box11434_12_gram33_checked : box11434_12_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram33_run box11434_12_gram33_left_eq box11434_12_gram33_right_eq box11434_12_gram34_checked box11434_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
