module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1066_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_15_gram1067_run0 : Option (Grid 11) := box17503_15_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1067_run0_eq : (box17503_15_gram1066_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_15_gram1067_run0 := by decide +kernel

private theorem box17503_15_gram1067_run : box17503_15_gram1066_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_15_gram1067_run0 :=
  box17503_15_gram1067_run0_eq

private def box17503_15_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1067_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1067_left : Option (Grid 11) := box17503_15_gram1067_leftRows.map Grid.ofRows
private theorem box17503_15_gram1067_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1067_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1067_left := by decide +kernel

private def box17503_15_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1067_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1067_right : Option (Grid 11) := box17503_15_gram1067_rightRows.map Grid.ofRows
private theorem box17503_15_gram1067_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1067_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1067_right := by decide +kernel

private def box17503_15_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1067_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_15_gram1068_run0 : Option (Grid 11) := box17503_15_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1068_run0_eq : (box17503_15_gram1067_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_15_gram1068_run0 := by decide +kernel

private theorem box17503_15_gram1068_run : box17503_15_gram1067_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_15_gram1068_run0 :=
  box17503_15_gram1068_run0_eq

private def box17503_15_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1068_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1068_left : Option (Grid 11) := box17503_15_gram1068_leftRows.map Grid.ofRows
private theorem box17503_15_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1068_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1068_left := by decide +kernel

private def box17503_15_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1068_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1068_right : Option (Grid 11) := box17503_15_gram1068_rightRows.map Grid.ofRows
private theorem box17503_15_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1068_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1068_right := by decide +kernel

private def box17503_15_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1068_left.bind (run row17503Orientation.signs 2 0x9041a041))).map Grid.toRows)
private def box17503_15_gram1069_run0 : Option (Grid 11) := box17503_15_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1069_run0_eq : (box17503_15_gram1068_left.bind (run row17503Orientation.signs 2 0x9041a041)) = box17503_15_gram1069_run0 := by decide +kernel

private theorem box17503_15_gram1069_run : box17503_15_gram1068_left.bind (run row17503Orientation.signs 2 0x9041a041) = box17503_15_gram1069_run0 :=
  box17503_15_gram1069_run0_eq

private def box17503_15_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1069_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1069_left : Option (Grid 11) := box17503_15_gram1069_leftRows.map Grid.ofRows
private theorem box17503_15_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1069_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1069_left := by decide +kernel

private def box17503_15_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1069_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1069_right : Option (Grid 11) := box17503_15_gram1069_rightRows.map Grid.ofRows
private theorem box17503_15_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1069_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1069_right := by decide +kernel

private def box17503_15_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1069_left.bind (run row17503Orientation.signs 5 0xa98091a882a5a285a081))).map Grid.toRows)
private def box17503_15_gram1070_run0 : Option (Grid 11) := box17503_15_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1070_run0_eq : (box17503_15_gram1069_left.bind (run row17503Orientation.signs 5 0xa98091a882a5a285a081)) = box17503_15_gram1070_run0 := by decide +kernel

private theorem box17503_15_gram1070_run : box17503_15_gram1069_left.bind (run row17503Orientation.signs 5 0xa98091a882a5a285a081) = box17503_15_gram1070_run0 :=
  box17503_15_gram1070_run0_eq

private def box17503_15_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1070_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1070_left : Option (Grid 11) := box17503_15_gram1070_leftRows.map Grid.ofRows
private theorem box17503_15_gram1070_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1070_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1070_left := by decide +kernel

private def box17503_15_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1070_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1070_right : Option (Grid 11) := box17503_15_gram1070_rightRows.map Grid.ofRows
private theorem box17503_15_gram1070_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1070_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1070_right := by decide +kernel

private def box17503_15_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1070_left.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a25184a02180215051a850a890a1a0818031))).map Grid.toRows)
private def box17503_15_gram1071_run0 : Option (Grid 11) := box17503_15_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1071_run0_eq : (box17503_15_gram1070_left.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a25184a02180215051a850a890a1a0818031)) = box17503_15_gram1071_run0 := by decide +kernel

private def box17503_15_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1071_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a251))).map Grid.toRows)
private def box17503_15_gram1071_run8 : Option (Grid 11) := box17503_15_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1071_run8_eq : (box17503_15_gram1071_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a251)) = box17503_15_gram1071_run8 := by decide +kernel

private def box17503_15_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1071_run8.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a0))).map Grid.toRows)
private def box17503_15_gram1071_run16 : Option (Grid 11) := box17503_15_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1071_run16_eq : (box17503_15_gram1071_run8.bind (run row17503Orientation.signs 8 0x809490a2a08292819081408184a082a0)) = box17503_15_gram1071_run16 := by decide +kernel

private theorem box17503_15_gram1071_run : box17503_15_gram1070_left.bind (run row17503Orientation.signs 24 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a25184a02180215051a850a890a1a0818031) = box17503_15_gram1071_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a25184a02180215051a850a890a1a0818031 box17503_15_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a251 box17503_15_gram1071_run8_eq (box17503_15_gram1071_run16_eq))

def box17503_15_gram1071 : Tree 11 := .close 24 0x809490a2a08292819081408184a082a021a0a980a285a08292a182a14081a25184a02180215051a850a890a1a0818031
private theorem box17503_15_gram1071_checked : box17503_15_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1070_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1071_run (by decide +kernel)

private def box17503_15_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1070_right.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0215091a851a850a884a190a1a0818031))).map Grid.toRows)
private def box17503_15_gram1072_run0 : Option (Grid 11) := box17503_15_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1072_run0_eq : (box17503_15_gram1070_right.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0215091a851a850a884a190a1a0818031)) = box17503_15_gram1072_run0 := by decide +kernel

private def box17503_15_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1072_run0.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0))).map Grid.toRows)
private def box17503_15_gram1072_run8 : Option (Grid 11) := box17503_15_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1072_run8_eq : (box17503_15_gram1072_run0.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0)) = box17503_15_gram1072_run8 := by decide +kernel

private def box17503_15_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1072_run8.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a1))).map Grid.toRows)
private def box17503_15_gram1072_run16 : Option (Grid 11) := box17503_15_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1072_run16_eq : (box17503_15_gram1072_run8.bind (run row17503Orientation.signs 8 0x2176619472a1648021807296a28591a2869292a1)) = box17503_15_gram1072_run16 := by decide +kernel

private def box17503_15_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1072_run16.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram1072_run24 : Option (Grid 11) := box17503_15_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1072_run24_eq : (box17503_15_gram1072_run16.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram1072_run24 := by decide +kernel

private theorem box17503_15_gram1072_run : box17503_15_gram1070_right.bind (run row17503Orientation.signs 26 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0215091a851a850a884a190a1a0818031) = box17503_15_gram1072_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0215091a851a850a884a190a1a0818031 box17503_15_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0 box17503_15_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619472a1648021807296a28591a2869292a1 box17503_15_gram1072_run16_eq (box17503_15_gram1072_run24_eq)))

def box17503_15_gram1072 : Tree 11 := .close 26 0x2176619472a1648021807296a28591a2869292a182a0a98021806120a2856052408182a0215091a851a850a884a190a1a0818031
private theorem box17503_15_gram1072_checked : box17503_15_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1070_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1072_run (by decide +kernel)

def box17503_15_gram1070 : Tree 11 := .split 5 0xa98091a882a5a285a081 1 8 (117554285930045) box17503_15_gram1071 box17503_15_gram1072
private theorem box17503_15_gram1070_checked : box17503_15_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1069_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1070_run box17503_15_gram1070_left_eq box17503_15_gram1070_right_eq box17503_15_gram1071_checked box17503_15_gram1072_checked

private def box17503_15_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1069_right.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a08282a0a28582a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_15_gram1073_run0 : Option (Grid 11) := box17503_15_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1073_run0_eq : (box17503_15_gram1069_right.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a08282a0a28582a04081a25151a884a1a081)) = box17503_15_gram1073_run0 := by decide +kernel

private def box17503_15_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1073_run0.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a082))).map Grid.toRows)
private def box17503_15_gram1073_run8 : Option (Grid 11) := box17503_15_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1073_run8_eq : (box17503_15_gram1073_run0.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a082)) = box17503_15_gram1073_run8 := by decide +kernel

private def box17503_15_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1073_run8.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276))).map Grid.toRows)
private def box17503_15_gram1073_run16 : Option (Grid 11) := box17503_15_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1073_run16_eq : (box17503_15_gram1073_run8.bind (run row17503Orientation.signs 8 0x84104098809490a292a190a1a9419276)) = box17503_15_gram1073_run16 := by decide +kernel

private theorem box17503_15_gram1073_run : box17503_15_gram1069_right.bind (run row17503Orientation.signs 24 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a08282a0a28582a04081a25151a884a1a081) = box17503_15_gram1073_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a08282a0a28582a04081a25151a884a1a081 box17503_15_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a082 box17503_15_gram1073_run8_eq (box17503_15_gram1073_run16_eq))

def box17503_15_gram1073 : Tree 11 := .close 24 0x84104098809490a292a190a1a9419276a28591a272a182a021a0a980a285a08282a0a28582a04081a25151a884a1a081
private theorem box17503_15_gram1073_checked : box17503_15_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1069_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1073_run (by decide +kernel)

def box17503_15_gram1069 : Tree 11 := .split 2 0x9041a041 8 10 (-139702372770378) box17503_15_gram1070 box17503_15_gram1073
private theorem box17503_15_gram1069_checked : box17503_15_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1069_run box17503_15_gram1069_left_eq box17503_15_gram1069_right_eq box17503_15_gram1070_checked box17503_15_gram1073_checked

private def box17503_15_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1068_right.bind (run row17503Orientation.signs 5 0xa041904191a891a451a4))).map Grid.toRows)
private def box17503_15_gram1074_run0 : Option (Grid 11) := box17503_15_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1074_run0_eq : (box17503_15_gram1068_right.bind (run row17503Orientation.signs 5 0xa041904191a891a451a4)) = box17503_15_gram1074_run0 := by decide +kernel

private theorem box17503_15_gram1074_run : box17503_15_gram1068_right.bind (run row17503Orientation.signs 5 0xa041904191a891a451a4) = box17503_15_gram1074_run0 :=
  box17503_15_gram1074_run0_eq

private def box17503_15_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1074_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1074_left : Option (Grid 11) := box17503_15_gram1074_leftRows.map Grid.ofRows
private theorem box17503_15_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1074_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1074_left := by decide +kernel

private def box17503_15_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1074_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1074_right : Option (Grid 11) := box17503_15_gram1074_rightRows.map Grid.ofRows
private theorem box17503_15_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1074_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1074_right := by decide +kernel

private def box17503_15_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1074_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081))).map Grid.toRows)
private def box17503_15_gram1075_run0 : Option (Grid 11) := box17503_15_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1075_run0_eq : (box17503_15_gram1074_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081)) = box17503_15_gram1075_run0 := by decide +kernel

private theorem box17503_15_gram1075_run : box17503_15_gram1074_left.bind (run row17503Orientation.signs 5 0x82a5a28590a1a981a081) = box17503_15_gram1075_run0 :=
  box17503_15_gram1075_run0_eq

private def box17503_15_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1075_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1075_left : Option (Grid 11) := box17503_15_gram1075_leftRows.map Grid.ofRows
private theorem box17503_15_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1075_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1075_left := by decide +kernel

private def box17503_15_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1075_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1075_right : Option (Grid 11) := box17503_15_gram1075_rightRows.map Grid.ofRows
private theorem box17503_15_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1075_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1075_right := by decide +kernel

private def box17503_15_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1075_left.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0a980215051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1076_run0 : Option (Grid 11) := box17503_15_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1076_run0_eq : (box17503_15_gram1075_left.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0a980215051a850a884a1a08190818031)) = box17503_15_gram1076_run0 := by decide +kernel

private def box17503_15_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1076_run0.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0))).map Grid.toRows)
private def box17503_15_gram1076_run8 : Option (Grid 11) := box17503_15_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1076_run8_eq : (box17503_15_gram1076_run0.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0)) = box17503_15_gram1076_run8 := by decide +kernel

private def box17503_15_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1076_run8.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a0))).map Grid.toRows)
private def box17503_15_gram1076_run16 : Option (Grid 11) := box17503_15_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1076_run16_eq : (box17503_15_gram1076_run8.bind (run row17503Orientation.signs 8 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a0)) = box17503_15_gram1076_run16 := by decide +kernel

private def box17503_15_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1076_run16.bind (run row17503Orientation.signs 8 0x746272a142a1726164806180218061308620))).map Grid.toRows)
private def box17503_15_gram1076_run24 : Option (Grid 11) := box17503_15_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1076_run24_eq : (box17503_15_gram1076_run16.bind (run row17503Orientation.signs 8 0x746272a142a1726164806180218061308620)) = box17503_15_gram1076_run24 := by decide +kernel

private def box17503_15_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1076_run24.bind (run row17503Orientation.signs 1 0x7462))).map Grid.toRows)
private def box17503_15_gram1076_run32 : Option (Grid 11) := box17503_15_gram1076_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1076_run32_eq : (box17503_15_gram1076_run24.bind (run row17503Orientation.signs 1 0x7462)) = box17503_15_gram1076_run32 := by decide +kernel

private theorem box17503_15_gram1076_run : box17503_15_gram1075_left.bind (run row17503Orientation.signs 33 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0a980215051a850a884a1a08190818031) = box17503_15_gram1076_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0a980215051a850a884a1a08190818031 box17503_15_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0 box17503_15_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a0 box17503_15_gram1076_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x746272a142a1726164806180218061308620 box17503_15_gram1076_run24_eq (box17503_15_gram1076_run32_eq))))

def box17503_15_gram1076 : Tree 11 := .close 33 0x746272a142a17261648061802180613086204296a2856194608491a2869292a182a064802180a285605274a17481408182a0a980215051a850a884a1a08190818031
private theorem box17503_15_gram1076_checked : box17503_15_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1075_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1076_run (by decide +kernel)

private def box17503_15_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1075_right.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a980958091a850a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1077_run0 : Option (Grid 11) := box17503_15_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1077_run0_eq : (box17503_15_gram1075_right.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a980958091a850a8718387a184a1a08190818031)) = box17503_15_gram1077_run0 := by decide +kernel

private def box17503_15_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1077_run0.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a9809580))).map Grid.toRows)
private def box17503_15_gram1077_run8 : Option (Grid 11) := box17503_15_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1077_run8_eq : (box17503_15_gram1077_run0.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a9809580)) = box17503_15_gram1077_run8 := by decide +kernel

private def box17503_15_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1077_run8.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a285))).map Grid.toRows)
private def box17503_15_gram1077_run16 : Option (Grid 11) := box17503_15_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1077_run16_eq : (box17503_15_gram1077_run8.bind (run row17503Orientation.signs 8 0x217661949180612064a790a2a6929052605292a172a12180a285)) = box17503_15_gram1077_run16 := by decide +kernel

private def box17503_15_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1077_run16.bind (run row17503Orientation.signs 5 0x217661949180612064a7))).map Grid.toRows)
private def box17503_15_gram1077_run24 : Option (Grid 11) := box17503_15_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1077_run24_eq : (box17503_15_gram1077_run16.bind (run row17503Orientation.signs 5 0x217661949180612064a7)) = box17503_15_gram1077_run24 := by decide +kernel

private theorem box17503_15_gram1077_run : box17503_15_gram1075_right.bind (run row17503Orientation.signs 29 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a980958091a850a8718387a184a1a08190818031) = box17503_15_gram1077_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a980958091a850a8718387a184a1a08190818031 box17503_15_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a9809580 box17503_15_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x217661949180612064a790a2a6929052605292a172a12180a285 box17503_15_gram1077_run16_eq (box17503_15_gram1077_run24_eq)))

def box17503_15_gram1077 : Tree 11 := .close 29 0x217661949180612064a790a2a6929052605292a172a12180a28582a0a28574a1748182a021a0a980958091a850a8718387a184a1a08190818031
private theorem box17503_15_gram1077_checked : box17503_15_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1075_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1077_run (by decide +kernel)

def box17503_15_gram1075 : Tree 11 := .split 5 0x82a5a28590a1a981a081 1 8 (117554285930045) box17503_15_gram1076 box17503_15_gram1077
private theorem box17503_15_gram1075_checked : box17503_15_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1074_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1075_run box17503_15_gram1075_left_eq box17503_15_gram1075_right_eq box17503_15_gram1076_checked box17503_15_gram1077_checked

private def box17503_15_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1074_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090414081a25195a891a851a884a1a081))).map Grid.toRows)
private def box17503_15_gram1078_run0 : Option (Grid 11) := box17503_15_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1078_run0_eq : (box17503_15_gram1074_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090414081a25195a891a851a884a1a081)) = box17503_15_gram1078_run0 := by decide +kernel

private def box17503_15_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1078_run0.bind (run row17503Orientation.signs 4 0x90a1a98090a1a980))).map Grid.toRows)
private def box17503_15_gram1078_run8 : Option (Grid 11) := box17503_15_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1078_run8_eq : (box17503_15_gram1078_run0.bind (run row17503Orientation.signs 4 0x90a1a98090a1a980)) = box17503_15_gram1078_run8 := by decide +kernel

private theorem box17503_15_gram1078_run : box17503_15_gram1074_right.bind (run row17503Orientation.signs 12 0x90a1a98090a1a98090414081a25195a891a851a884a1a081) = box17503_15_gram1078_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a98090a1a98090414081a25195a891a851a884a1a081 box17503_15_gram1078_run0_eq (box17503_15_gram1078_run8_eq)

private def box17503_15_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1078_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1078_left : Option (Grid 11) := box17503_15_gram1078_leftRows.map Grid.ofRows
private theorem box17503_15_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1078_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1078_left := by decide +kernel

private def box17503_15_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1078_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1078_right : Option (Grid 11) := box17503_15_gram1078_rightRows.map Grid.ofRows
private theorem box17503_15_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1078_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1078_right := by decide +kernel

private def box17503_15_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1078_left.bind (run row17503Orientation.signs 8 0x809490a292a1a9802180213032a8a28591849084408184a082a0a381a08140818031))).map Grid.toRows)
private def box17503_15_gram1079_run0 : Option (Grid 11) := box17503_15_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1079_run0_eq : (box17503_15_gram1078_left.bind (run row17503Orientation.signs 8 0x809490a292a1a9802180213032a8a28591849084408184a082a0a381a08140818031)) = box17503_15_gram1079_run0 := by decide +kernel

private def box17503_15_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1079_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a9802180213032a8a2859184))).map Grid.toRows)
private def box17503_15_gram1079_run8 : Option (Grid 11) := box17503_15_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1079_run8_eq : (box17503_15_gram1079_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a9802180213032a8a2859184)) = box17503_15_gram1079_run8 := by decide +kernel

private def box17503_15_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1079_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1079_run16 : Option (Grid 11) := box17503_15_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1079_run16_eq : (box17503_15_gram1079_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1079_run16 := by decide +kernel

private theorem box17503_15_gram1079_run : box17503_15_gram1078_left.bind (run row17503Orientation.signs 17 0x809490a292a1a9802180213032a8a28591849084408184a082a0a381a08140818031) = box17503_15_gram1079_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a292a1a9802180213032a8a28591849084408184a082a0a381a08140818031 box17503_15_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a292a1a9802180213032a8a2859184 box17503_15_gram1079_run8_eq (box17503_15_gram1079_run16_eq))

def box17503_15_gram1079 : Tree 11 := .close 17 0x809490a292a1a9802180213032a8a28591849084408184a082a0a381a08140818031
private theorem box17503_15_gram1079_checked : box17503_15_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1078_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1079_run (by decide +kernel)

private def box17503_15_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1078_right.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0a980958050a8918484a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1080_run0 : Option (Grid 11) := box17503_15_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1080_run0_eq : (box17503_15_gram1078_right.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0a980958050a8918484a1a08190818031)) = box17503_15_gram1080_run0 := by decide +kernel

private def box17503_15_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1080_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1080_run8 : Option (Grid 11) := box17503_15_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1080_run8_eq : (box17503_15_gram1080_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0)) = box17503_15_gram1080_run8 := by decide +kernel

private def box17503_15_gram1080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1080_run8.bind (run row17503Orientation.signs 6 0x809490a24081a94184909180))).map Grid.toRows)
private def box17503_15_gram1080_run16 : Option (Grid 11) := box17503_15_gram1080_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1080_run16_eq : (box17503_15_gram1080_run8.bind (run row17503Orientation.signs 6 0x809490a24081a94184909180)) = box17503_15_gram1080_run16 := by decide +kernel

private theorem box17503_15_gram1080_run : box17503_15_gram1078_right.bind (run row17503Orientation.signs 22 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0a980958050a8918484a1a08190818031) = box17503_15_gram1080_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0a980958050a8918484a1a08190818031 box17503_15_gram1080_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0 box17503_15_gram1080_run8_eq (box17503_15_gram1080_run16_eq))

def box17503_15_gram1080 : Tree 11 := .close 22 0x809490a24081a94184909180a28590a2905292a182a021a0a28582a0a980958050a8918484a1a08190818031
private theorem box17503_15_gram1080_checked : box17503_15_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1078_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1080_run (by decide +kernel)

def box17503_15_gram1078 : Tree 11 := .split 12 0x90a1a98090a1a98090414081a25195a891a851a884a1a081 1 8 (117554285930045) box17503_15_gram1079 box17503_15_gram1080
private theorem box17503_15_gram1078_checked : box17503_15_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1078_run box17503_15_gram1078_left_eq box17503_15_gram1078_right_eq box17503_15_gram1079_checked box17503_15_gram1080_checked

def box17503_15_gram1074 : Tree 11 := .split 5 0xa041904191a891a451a4 8 10 (-139702372770378) box17503_15_gram1075 box17503_15_gram1078
private theorem box17503_15_gram1074_checked : box17503_15_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1068_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1074_run box17503_15_gram1074_left_eq box17503_15_gram1074_right_eq box17503_15_gram1075_checked box17503_15_gram1078_checked

def box17503_15_gram1068 : Tree 11 := .split 2 0x40818031 1 10 (115145091884018) box17503_15_gram1069 box17503_15_gram1074
private theorem box17503_15_gram1068_checked : box17503_15_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1067_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1068_run box17503_15_gram1068_left_eq box17503_15_gram1068_right_eq box17503_15_gram1069_checked box17503_15_gram1074_checked

private def box17503_15_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1067_right.bind (run row17503Orientation.signs 3 0x908393818031))).map Grid.toRows)
private def box17503_15_gram1081_run0 : Option (Grid 11) := box17503_15_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1081_run0_eq : (box17503_15_gram1067_right.bind (run row17503Orientation.signs 3 0x908393818031)) = box17503_15_gram1081_run0 := by decide +kernel

private theorem box17503_15_gram1081_run : box17503_15_gram1067_right.bind (run row17503Orientation.signs 3 0x908393818031) = box17503_15_gram1081_run0 :=
  box17503_15_gram1081_run0_eq

private def box17503_15_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1081_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1081_left : Option (Grid 11) := box17503_15_gram1081_leftRows.map Grid.ofRows
private theorem box17503_15_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1081_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1081_left := by decide +kernel

private def box17503_15_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1081_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1081_right : Option (Grid 11) := box17503_15_gram1081_rightRows.map Grid.ofRows
private theorem box17503_15_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1081_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1081_right := by decide +kernel

private theorem box17503_15_gram1082_run : box17503_15_gram1081_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1081_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1081_left

private def box17503_15_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1081_left 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1082_left : Option (Grid 11) := box17503_15_gram1082_leftRows.map Grid.ofRows
private theorem box17503_15_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1081_left 0 0 8 10 (-139702372770378) false = box17503_15_gram1082_left := by decide +kernel

private def box17503_15_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1081_left 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1082_right : Option (Grid 11) := box17503_15_gram1082_rightRows.map Grid.ofRows
private theorem box17503_15_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1081_left 0 0 8 10 (-139702372770378) true = box17503_15_gram1082_right := by decide +kernel

private def box17503_15_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1082_left.bind (run row17503Orientation.signs 8 0x90a1903195a891a882a5a285718387a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram1083_run0 : Option (Grid 11) := box17503_15_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1083_run0_eq : (box17503_15_gram1082_left.bind (run row17503Orientation.signs 8 0x90a1903195a891a882a5a285718387a184a1a981a081)) = box17503_15_gram1083_run0 := by decide +kernel

private def box17503_15_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1083_run0.bind (run row17503Orientation.signs 3 0x90a1903195a8))).map Grid.toRows)
private def box17503_15_gram1083_run8 : Option (Grid 11) := box17503_15_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1083_run8_eq : (box17503_15_gram1083_run0.bind (run row17503Orientation.signs 3 0x90a1903195a8)) = box17503_15_gram1083_run8 := by decide +kernel

private theorem box17503_15_gram1083_run : box17503_15_gram1082_left.bind (run row17503Orientation.signs 11 0x90a1903195a891a882a5a285718387a184a1a981a081) = box17503_15_gram1083_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a1903195a891a882a5a285718387a184a1a981a081 box17503_15_gram1083_run0_eq (box17503_15_gram1083_run8_eq)

private def box17503_15_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1083_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1083_left : Option (Grid 11) := box17503_15_gram1083_leftRows.map Grid.ofRows
private theorem box17503_15_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1083_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1083_left := by decide +kernel

private def box17503_15_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1083_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1083_right : Option (Grid 11) := box17503_15_gram1083_rightRows.map Grid.ofRows
private theorem box17503_15_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1083_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1083_right := by decide +kernel

private def box17503_15_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1083_left.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a08153a8a08374a17481a381938190818031))).map Grid.toRows)
private def box17503_15_gram1084_run0 : Option (Grid 11) := box17503_15_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run0_eq : (box17503_15_gram1083_left.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a08153a8a08374a17481a381938190818031)) = box17503_15_gram1084_run0 := by decide +kernel

private def box17503_15_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run0.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a081))).map Grid.toRows)
private def box17503_15_gram1084_run8 : Option (Grid 11) := box17503_15_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run8_eq : (box17503_15_gram1084_run0.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a081)) = box17503_15_gram1084_run8 := by decide +kernel

private def box17503_15_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run8.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285))).map Grid.toRows)
private def box17503_15_gram1084_run16 : Option (Grid 11) := box17503_15_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run16_eq : (box17503_15_gram1084_run8.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285)) = box17503_15_gram1084_run16 := by decide +kernel

private def box17503_15_gram1084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run16.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180))).map Grid.toRows)
private def box17503_15_gram1084_run24 : Option (Grid 11) := box17503_15_gram1084_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run24_eq : (box17503_15_gram1084_run16.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180)) = box17503_15_gram1084_run24 := by decide +kernel

private def box17503_15_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run24.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a94184909180))).map Grid.toRows)
private def box17503_15_gram1084_run32 : Option (Grid 11) := box17503_15_gram1084_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run32_eq : (box17503_15_gram1084_run24.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176619464a7a69292a14081a94184909180)) = box17503_15_gram1084_run32 := by decide +kernel

private def box17503_15_gram1084_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run32.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176))).map Grid.toRows)
private def box17503_15_gram1084_run40 : Option (Grid 11) := box17503_15_gram1084_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run40_eq : (box17503_15_gram1084_run32.bind (run row17503Orientation.signs 8 0xa852a2717261823121808240321042762176)) = box17503_15_gram1084_run40 := by decide +kernel

private def box17503_15_gram1084_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1084_run40.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_15_gram1084_run48 : Option (Grid 11) := box17503_15_gram1084_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1084_run48_eq : (box17503_15_gram1084_run40.bind (run row17503Orientation.signs 1 0xa852)) = box17503_15_gram1084_run48 := by decide +kernel

private theorem box17503_15_gram1084_run : box17503_15_gram1083_left.bind (run row17503Orientation.signs 49 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a08153a8a08374a17481a381938190818031) = box17503_15_gram1084_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a08153a8a08374a17481a381938190818031 box17503_15_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a081 box17503_15_gram1084_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285 box17503_15_gram1084_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180 box17503_15_gram1084_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a2717261823121808240321042762176619464a7a69292a14081a94184909180 box17503_15_gram1084_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a2717261823121808240321042762176 box17503_15_gram1084_run40_eq (box17503_15_gram1084_run48_eq))))))

def box17503_15_gram1084 : Tree 11 := .close 49 0xa852a2717261823121808240321042762176619464a7a69292a14081a941849091806120729690a29762905292a172a12180a285954354a182a042a021a051a8a285605282a0a980512050a840a14381a08153a8a08374a17481a381938190818031
private theorem box17503_15_gram1084_checked : box17503_15_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1083_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1084_run (by decide +kernel)

private def box17503_15_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1083_right.bind (run row17503Orientation.signs 8 0x9381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_15_gram1085_run0 : Option (Grid 11) := box17503_15_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1085_run0_eq : (box17503_15_gram1083_right.bind (run row17503Orientation.signs 8 0x9381438153a891a851a8718387a184a1a3818031)) = box17503_15_gram1085_run0 := by decide +kernel

private def box17503_15_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1085_run0.bind (run row17503Orientation.signs 2 0x93814381))).map Grid.toRows)
private def box17503_15_gram1085_run8 : Option (Grid 11) := box17503_15_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1085_run8_eq : (box17503_15_gram1085_run0.bind (run row17503Orientation.signs 2 0x93814381)) = box17503_15_gram1085_run8 := by decide +kernel

private theorem box17503_15_gram1085_run : box17503_15_gram1083_right.bind (run row17503Orientation.signs 10 0x9381438153a891a851a8718387a184a1a3818031) = box17503_15_gram1085_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9381438153a891a851a8718387a184a1a3818031 box17503_15_gram1085_run0_eq (box17503_15_gram1085_run8_eq)

private def box17503_15_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1085_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1085_left : Option (Grid 11) := box17503_15_gram1085_leftRows.map Grid.ofRows
private theorem box17503_15_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1085_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1085_left := by decide +kernel

private def box17503_15_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1085_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1085_right : Option (Grid 11) := box17503_15_gram1085_rightRows.map Grid.ofRows
private theorem box17503_15_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1085_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1085_right := by decide +kernel

private def box17503_15_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1085_left.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a851a85198954397a184a154a1a381a941))).map Grid.toRows)
private def box17503_15_gram1086_run0 : Option (Grid 11) := box17503_15_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1086_run0_eq : (box17503_15_gram1085_left.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a851a85198954397a184a154a1a381a941)) = box17503_15_gram1086_run0 := by decide +kernel

private def box17503_15_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1086_run0.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a8))).map Grid.toRows)
private def box17503_15_gram1086_run8 : Option (Grid 11) := box17503_15_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1086_run8_eq : (box17503_15_gram1086_run0.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a8)) = box17503_15_gram1086_run8 := by decide +kernel

private def box17503_15_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1086_run8.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a0))).map Grid.toRows)
private def box17503_15_gram1086_run16 : Option (Grid 11) := box17503_15_gram1086_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1086_run16_eq : (box17503_15_gram1086_run8.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a0)) = box17503_15_gram1086_run16 := by decide +kernel

private def box17503_15_gram1086_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1086_run16.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a25172517521))).map Grid.toRows)
private def box17503_15_gram1086_run24 : Option (Grid 11) := box17503_15_gram1086_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1086_run24_eq : (box17503_15_gram1086_run16.bind (run row17503Orientation.signs 8 0x927672a5a285827387a192a1a271a25172517521)) = box17503_15_gram1086_run24 := by decide +kernel

private def box17503_15_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1086_run24.bind (run row17503Orientation.signs 2 0x927672a5))).map Grid.toRows)
private def box17503_15_gram1086_run32 : Option (Grid 11) := box17503_15_gram1086_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1086_run32_eq : (box17503_15_gram1086_run24.bind (run row17503Orientation.signs 2 0x927672a5)) = box17503_15_gram1086_run32 := by decide +kernel

private theorem box17503_15_gram1086_run : box17503_15_gram1085_left.bind (run row17503Orientation.signs 34 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a851a85198954397a184a154a1a381a941) = box17503_15_gram1086_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a851a85198954397a184a154a1a381a941 box17503_15_gram1086_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a8 box17503_15_gram1086_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a0 box17503_15_gram1086_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927672a5a285827387a192a1a271a25172517521 box17503_15_gram1086_run24_eq (box17503_15_gram1086_run32_eq))))

def box17503_15_gram1086 : Tree 11 := .close 34 0x927672a5a285827387a192a1a271a2517251752121a03210729687a575a192a1a25121a051a85198954354a14381a081a03153a851a85198954397a184a154a1a381a941
private theorem box17503_15_gram1086_checked : box17503_15_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1085_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1086_run (by decide +kernel)

private def box17503_15_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1085_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a495a3718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1087_run0 : Option (Grid 11) := box17503_15_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1087_run0_eq : (box17503_15_gram1085_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a495a3718387a184a140a1a381a081a941)) = box17503_15_gram1087_run0 := by decide +kernel

private def box17503_15_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1087_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a4))).map Grid.toRows)
private def box17503_15_gram1087_run8 : Option (Grid 11) := box17503_15_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1087_run8_eq : (box17503_15_gram1087_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a4)) = box17503_15_gram1087_run8 := by decide +kernel

private def box17503_15_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1087_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941))).map Grid.toRows)
private def box17503_15_gram1087_run16 : Option (Grid 11) := box17503_15_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1087_run16_eq : (box17503_15_gram1087_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941)) = box17503_15_gram1087_run16 := by decide +kernel

private def box17503_15_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1087_run16.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a697))).map Grid.toRows)
private def box17503_15_gram1087_run24 : Option (Grid 11) := box17503_15_gram1087_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1087_run24_eq : (box17503_15_gram1087_run16.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a697)) = box17503_15_gram1087_run24 := by decide +kernel

private def box17503_15_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1087_run24.bind (run row17503Orientation.signs 7 0x10a7a096709690766052a6716571))).map Grid.toRows)
private def box17503_15_gram1087_run32 : Option (Grid 11) := box17503_15_gram1087_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1087_run32_eq : (box17503_15_gram1087_run24.bind (run row17503Orientation.signs 7 0x10a7a096709690766052a6716571)) = box17503_15_gram1087_run32 := by decide +kernel

private theorem box17503_15_gram1087_run : box17503_15_gram1085_right.bind (run row17503Orientation.signs 39 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a495a3718387a184a140a1a381a081a941) = box17503_15_gram1087_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a495a3718387a184a140a1a381a081a941 box17503_15_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a4 box17503_15_gram1087_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941 box17503_15_gram1087_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a697 box17503_15_gram1087_run24_eq (box17503_15_gram1087_run32_eq))))

def box17503_15_gram1087 : Tree 11 := .close 39 0x10a7a096709690766052a671657161a9504375a154a1a67140315198a6976194954397a154a1938143819081a941703164a961a953a891a851a8519891a495a3718387a184a140a1a381a081a941
private theorem box17503_15_gram1087_checked : box17503_15_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1085_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1087_run (by decide +kernel)

def box17503_15_gram1085 : Tree 11 := .split 10 0x9381438153a891a851a8718387a184a1a3818031 1 10 (109005771662428) box17503_15_gram1086 box17503_15_gram1087
private theorem box17503_15_gram1085_checked : box17503_15_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1083_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1085_run box17503_15_gram1085_left_eq box17503_15_gram1085_right_eq box17503_15_gram1086_checked box17503_15_gram1087_checked

def box17503_15_gram1083 : Tree 11 := .split 11 0x90a1903195a891a882a5a285718387a184a1a981a081 1 8 (141423225660397) box17503_15_gram1084 box17503_15_gram1085
private theorem box17503_15_gram1083_checked : box17503_15_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1083_run box17503_15_gram1083_left_eq box17503_15_gram1083_right_eq box17503_15_gram1084_checked box17503_15_gram1085_checked

private def box17503_15_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1082_right.bind (run row17503Orientation.signs 3 0xa03191a8a381))).map Grid.toRows)
private def box17503_15_gram1088_run0 : Option (Grid 11) := box17503_15_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1088_run0_eq : (box17503_15_gram1082_right.bind (run row17503Orientation.signs 3 0xa03191a8a381)) = box17503_15_gram1088_run0 := by decide +kernel

private theorem box17503_15_gram1088_run : box17503_15_gram1082_right.bind (run row17503Orientation.signs 3 0xa03191a8a381) = box17503_15_gram1088_run0 :=
  box17503_15_gram1088_run0_eq

private def box17503_15_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1088_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1088_left : Option (Grid 11) := box17503_15_gram1088_leftRows.map Grid.ofRows
private theorem box17503_15_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1088_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1088_left := by decide +kernel

private def box17503_15_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1088_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1088_right : Option (Grid 11) := box17503_15_gram1088_rightRows.map Grid.ofRows
private theorem box17503_15_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1088_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1088_right := by decide +kernel

private def box17503_15_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1088_left.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a980958050a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1089_run0 : Option (Grid 11) := box17503_15_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1089_run0_eq : (box17503_15_gram1088_left.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a980958050a8908484a190a140a1a981a0818031)) = box17503_15_gram1089_run0 := by decide +kernel

private def box17503_15_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1089_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a9809580))).map Grid.toRows)
private def box17503_15_gram1089_run8 : Option (Grid 11) := box17503_15_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1089_run8_eq : (box17503_15_gram1089_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a9809580)) = box17503_15_gram1089_run8 := by decide +kernel

private def box17503_15_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1089_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a1))).map Grid.toRows)
private def box17503_15_gram1089_run16 : Option (Grid 11) := box17503_15_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1089_run16_eq : (box17503_15_gram1089_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a941a041a98091804098927690a2905292a1)) = box17503_15_gram1089_run16 := by decide +kernel

private def box17503_15_gram1089_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1089_run16.bind (run row17503Orientation.signs 4 0x809490a240a1a941))).map Grid.toRows)
private def box17503_15_gram1089_run24 : Option (Grid 11) := box17503_15_gram1089_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1089_run24_eq : (box17503_15_gram1089_run16.bind (run row17503Orientation.signs 4 0x809490a240a1a941)) = box17503_15_gram1089_run24 := by decide +kernel

private theorem box17503_15_gram1089_run : box17503_15_gram1088_left.bind (run row17503Orientation.signs 28 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a980958050a8908484a190a140a1a981a0818031) = box17503_15_gram1089_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a980958050a8908484a190a140a1a981a0818031 box17503_15_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a9809580 box17503_15_gram1089_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a240a1a941a041a98091804098927690a2905292a1 box17503_15_gram1089_run16_eq (box17503_15_gram1089_run24_eq)))

def box17503_15_gram1089 : Tree 11 := .close 28 0x809490a240a1a941a041a98091804098927690a2905292a172a1a28582a021a0a28582a0a980958050a8908484a190a140a1a981a0818031
private theorem box17503_15_gram1089_checked : box17503_15_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1088_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1089_run (by decide +kernel)

private def box17503_15_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1088_right.bind (run row17503Orientation.signs 8 0xa28582a021a0a285718382a087a575a1a25151a8a941512091a850a8718387a190a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1090_run0 : Option (Grid 11) := box17503_15_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1090_run0_eq : (box17503_15_gram1088_right.bind (run row17503Orientation.signs 8 0xa28582a021a0a285718382a087a575a1a25151a8a941512091a850a8718387a190a1a981a0818031)) = box17503_15_gram1090_run0 := by decide +kernel

private def box17503_15_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1090_run0.bind (run row17503Orientation.signs 8 0xa28582a021a0a285718382a087a575a1a25151a8a9415120))).map Grid.toRows)
private def box17503_15_gram1090_run8 : Option (Grid 11) := box17503_15_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1090_run8_eq : (box17503_15_gram1090_run0.bind (run row17503Orientation.signs 8 0xa28582a021a0a285718382a087a575a1a25151a8a9415120)) = box17503_15_gram1090_run8 := by decide +kernel

private def box17503_15_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1090_run8.bind (run row17503Orientation.signs 4 0xa28582a021a0a285))).map Grid.toRows)
private def box17503_15_gram1090_run16 : Option (Grid 11) := box17503_15_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1090_run16_eq : (box17503_15_gram1090_run8.bind (run row17503Orientation.signs 4 0xa28582a021a0a285)) = box17503_15_gram1090_run16 := by decide +kernel

private theorem box17503_15_gram1090_run : box17503_15_gram1088_right.bind (run row17503Orientation.signs 20 0xa28582a021a0a285718382a087a575a1a25151a8a941512091a850a8718387a190a1a981a0818031) = box17503_15_gram1090_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a021a0a285718382a087a575a1a25151a8a941512091a850a8718387a190a1a981a0818031 box17503_15_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a021a0a285718382a087a575a1a25151a8a9415120 box17503_15_gram1090_run8_eq (box17503_15_gram1090_run16_eq))

private def box17503_15_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1090_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1090_left : Option (Grid 11) := box17503_15_gram1090_leftRows.map Grid.ofRows
private theorem box17503_15_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1090_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1090_left := by decide +kernel

private def box17503_15_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1090_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1090_right : Option (Grid 11) := box17503_15_gram1090_rightRows.map Grid.ofRows
private theorem box17503_15_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1090_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1090_right := by decide +kernel

private def box17503_15_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1090_left.bind (run row17503Orientation.signs 8 0x809490a2a0529052a271a25121a0a98051a850a8729692769084718397a187a184a192a140a1a081725121a0))).map Grid.toRows)
private def box17503_15_gram1091_run0 : Option (Grid 11) := box17503_15_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1091_run0_eq : (box17503_15_gram1090_left.bind (run row17503Orientation.signs 8 0x809490a2a0529052a271a25121a0a98051a850a8729692769084718397a187a184a192a140a1a081725121a0)) = box17503_15_gram1091_run0 := by decide +kernel

private def box17503_15_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1091_run0.bind (run row17503Orientation.signs 8 0x809490a2a0529052a271a25121a0a98051a850a87296927690847183))).map Grid.toRows)
private def box17503_15_gram1091_run8 : Option (Grid 11) := box17503_15_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1091_run8_eq : (box17503_15_gram1091_run0.bind (run row17503Orientation.signs 8 0x809490a2a0529052a271a25121a0a98051a850a87296927690847183)) = box17503_15_gram1091_run8 := by decide +kernel

private def box17503_15_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1091_run8.bind (run row17503Orientation.signs 6 0x809490a2a0529052a271a251))).map Grid.toRows)
private def box17503_15_gram1091_run16 : Option (Grid 11) := box17503_15_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1091_run16_eq : (box17503_15_gram1091_run8.bind (run row17503Orientation.signs 6 0x809490a2a0529052a271a251)) = box17503_15_gram1091_run16 := by decide +kernel

private theorem box17503_15_gram1091_run : box17503_15_gram1090_left.bind (run row17503Orientation.signs 22 0x809490a2a0529052a271a25121a0a98051a850a8729692769084718397a187a184a192a140a1a081725121a0) = box17503_15_gram1091_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2a0529052a271a25121a0a98051a850a8729692769084718397a187a184a192a140a1a081725121a0 box17503_15_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2a0529052a271a25121a0a98051a850a87296927690847183 box17503_15_gram1091_run8_eq (box17503_15_gram1091_run16_eq))

def box17503_15_gram1091 : Tree 11 := .close 22 0x809490a2a0529052a271a25121a0a98051a850a8729692769084718397a187a184a192a140a1a081725121a0
private theorem box17503_15_gram1091_checked : box17503_15_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1091_run (by decide +kernel)

private def box17503_15_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1090_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a851a8729691a4718397a187a192a1a081))).map Grid.toRows)
private def box17503_15_gram1092_run0 : Option (Grid 11) := box17503_15_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1092_run0_eq : (box17503_15_gram1090_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a851a8729691a4718397a187a192a1a081)) = box17503_15_gram1092_run0 := by decide +kernel

private def box17503_15_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1092_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a8))).map Grid.toRows)
private def box17503_15_gram1092_run8 : Option (Grid 11) := box17503_15_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1092_run8_eq : (box17503_15_gram1092_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a94121a091a8)) = box17503_15_gram1092_run8 := by decide +kernel

private def box17503_15_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1092_run8.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_15_gram1092_run16 : Option (Grid 11) := box17503_15_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1092_run16_eq : (box17503_15_gram1092_run8.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_15_gram1092_run16 := by decide +kernel

private theorem box17503_15_gram1092_run : box17503_15_gram1090_right.bind (run row17503Orientation.signs 19 0x21a7219772969276976297a192a17251a94121a091a851a8729691a4718397a187a192a1a081) = box17503_15_gram1092_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276976297a192a17251a94121a091a851a8729691a4718397a187a192a1a081 box17503_15_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276976297a192a17251a94121a091a8 box17503_15_gram1092_run8_eq (box17503_15_gram1092_run16_eq))

def box17503_15_gram1092 : Tree 11 := .close 19 0x21a7219772969276976297a192a17251a94121a091a851a8729691a4718397a187a192a1a081
private theorem box17503_15_gram1092_checked : box17503_15_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1090_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1092_run (by decide +kernel)

def box17503_15_gram1090 : Tree 11 := .split 20 0xa28582a021a0a285718382a087a575a1a25151a8a941512091a850a8718387a190a1a981a0818031 1 10 (109005771662428) box17503_15_gram1091 box17503_15_gram1092
private theorem box17503_15_gram1090_checked : box17503_15_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1088_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1090_run box17503_15_gram1090_left_eq box17503_15_gram1090_right_eq box17503_15_gram1091_checked box17503_15_gram1092_checked

def box17503_15_gram1088 : Tree 11 := .split 3 0xa03191a8a381 1 8 (141423225660397) box17503_15_gram1089 box17503_15_gram1090
private theorem box17503_15_gram1088_checked : box17503_15_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1082_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1088_run box17503_15_gram1088_left_eq box17503_15_gram1088_right_eq box17503_15_gram1089_checked box17503_15_gram1090_checked

def box17503_15_gram1082 : Tree 11 := .split 0 0x0 8 10 (-139702372770378) box17503_15_gram1083 box17503_15_gram1088
private theorem box17503_15_gram1082_checked : box17503_15_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1081_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1082_run box17503_15_gram1082_left_eq box17503_15_gram1082_right_eq box17503_15_gram1083_checked box17503_15_gram1088_checked

private def box17503_15_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1081_right.bind (run row17503Orientation.signs 8 0x90a1a941903191a891a4718387a1a081))).map Grid.toRows)
private def box17503_15_gram1093_run0 : Option (Grid 11) := box17503_15_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1093_run0_eq : (box17503_15_gram1081_right.bind (run row17503Orientation.signs 8 0x90a1a941903191a891a4718387a1a081)) = box17503_15_gram1093_run0 := by decide +kernel

private theorem box17503_15_gram1093_run : box17503_15_gram1081_right.bind (run row17503Orientation.signs 8 0x90a1a941903191a891a4718387a1a081) = box17503_15_gram1093_run0 :=
  box17503_15_gram1093_run0_eq

private def box17503_15_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1093_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1093_left : Option (Grid 11) := box17503_15_gram1093_leftRows.map Grid.ofRows
private theorem box17503_15_gram1093_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1093_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1093_left := by decide +kernel

private def box17503_15_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1093_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1093_right : Option (Grid 11) := box17503_15_gram1093_rightRows.map Grid.ofRows
private theorem box17503_15_gram1093_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1093_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1093_right := by decide +kernel

private def box17503_15_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1093_left.bind (run row17503Orientation.signs 8 0x53a8a371a94195a891a882a5a285718387a1))).map Grid.toRows)
private def box17503_15_gram1094_run0 : Option (Grid 11) := box17503_15_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1094_run0_eq : (box17503_15_gram1093_left.bind (run row17503Orientation.signs 8 0x53a8a371a94195a891a882a5a285718387a1)) = box17503_15_gram1094_run0 := by decide +kernel

private def box17503_15_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1094_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_15_gram1094_run8 : Option (Grid 11) := box17503_15_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1094_run8_eq : (box17503_15_gram1094_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_15_gram1094_run8 := by decide +kernel

private theorem box17503_15_gram1094_run : box17503_15_gram1093_left.bind (run row17503Orientation.signs 9 0x53a8a371a94195a891a882a5a285718387a1) = box17503_15_gram1094_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a8a371a94195a891a882a5a285718387a1 box17503_15_gram1094_run0_eq (box17503_15_gram1094_run8_eq)

private def box17503_15_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1094_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1094_left : Option (Grid 11) := box17503_15_gram1094_leftRows.map Grid.ofRows
private theorem box17503_15_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1094_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1094_left := by decide +kernel

private def box17503_15_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1094_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1094_right : Option (Grid 11) := box17503_15_gram1094_rightRows.map Grid.ofRows
private theorem box17503_15_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1094_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1094_right := by decide +kernel

private def box17503_15_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1094_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1438184905198408151a895a384a1938190818031))).map Grid.toRows)
private def box17503_15_gram1095_run0 : Option (Grid 11) := box17503_15_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1095_run0_eq : (box17503_15_gram1094_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a1438184905198408151a895a384a1938190818031)) = box17503_15_gram1095_run0 := by decide +kernel

private def box17503_15_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1095_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a143818490))).map Grid.toRows)
private def box17503_15_gram1095_run8 : Option (Grid 11) := box17503_15_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1095_run8_eq : (box17503_15_gram1095_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a143818490)) = box17503_15_gram1095_run8 := by decide +kernel

private theorem box17503_15_gram1095_run : box17503_15_gram1094_left.bind (run row17503Orientation.signs 16 0x5198954354a15198954354a1438184905198408151a895a384a1938190818031) = box17503_15_gram1095_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5198954354a15198954354a1438184905198408151a895a384a1938190818031 box17503_15_gram1095_run0_eq (box17503_15_gram1095_run8_eq)

private def box17503_15_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1095_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1095_left : Option (Grid 11) := box17503_15_gram1095_leftRows.map Grid.ofRows
private theorem box17503_15_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1095_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1095_left := by decide +kernel

private def box17503_15_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1095_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1095_right : Option (Grid 11) := box17503_15_gram1095_rightRows.map Grid.ofRows
private theorem box17503_15_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1095_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1095_right := by decide +kernel

private def box17503_15_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1095_left.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a951a897a175a184a140a1a081a941a041))).map Grid.toRows)
private def box17503_15_gram1096_run0 : Option (Grid 11) := box17503_15_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1096_run0_eq : (box17503_15_gram1095_left.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a951a897a175a184a140a1a081a941a041)) = box17503_15_gram1096_run0 := by decide +kernel

private def box17503_15_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1096_run0.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a9))).map Grid.toRows)
private def box17503_15_gram1096_run8 : Option (Grid 11) := box17503_15_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1096_run8_eq : (box17503_15_gram1096_run0.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a9)) = box17503_15_gram1096_run8 := by decide +kernel

private def box17503_15_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1096_run8.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296))).map Grid.toRows)
private def box17503_15_gram1096_run16 : Option (Grid 11) := box17503_15_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1096_run16_eq : (box17503_15_gram1096_run8.bind (run row17503Orientation.signs 8 0xa852a291a271a2512180824072964296)) = box17503_15_gram1096_run16 := by decide +kernel

private theorem box17503_15_gram1096_run : box17503_15_gram1095_left.bind (run row17503Orientation.signs 24 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a951a897a175a184a140a1a081a941a041) = box17503_15_gram1096_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a951a897a175a184a140a1a081a941a041 box17503_15_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a9 box17503_15_gram1096_run8_eq (box17503_15_gram1096_run16_eq))

def box17503_15_gram1096 : Tree 11 := .close 24 0xa852a291a271a2512180824072964296927692a142a1a2517251425121a064a951a897a175a184a140a1a081a941a041
private theorem box17503_15_gram1096_checked : box17503_15_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1095_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1096_run (by decide +kernel)

private def box17503_15_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1095_right.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8519891a495a3718387a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1097_run0 : Option (Grid 11) := box17503_15_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1097_run0_eq : (box17503_15_gram1095_right.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8519891a495a3718387a1a381a081a941)) = box17503_15_gram1097_run0 := by decide +kernel

private def box17503_15_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1097_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8))).map Grid.toRows)
private def box17503_15_gram1097_run8 : Option (Grid 11) := box17503_15_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1097_run8_eq : (box17503_15_gram1097_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8)) = box17503_15_gram1097_run8 := by decide +kernel

private def box17503_15_gram1097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1097_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a1))).map Grid.toRows)
private def box17503_15_gram1097_run16 : Option (Grid 11) := box17503_15_gram1097_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1097_run16_eq : (box17503_15_gram1097_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a1)) = box17503_15_gram1097_run16 := by decide +kernel

private def box17503_15_gram1097_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1097_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671))).map Grid.toRows)
private def box17503_15_gram1097_run24 : Option (Grid 11) := box17503_15_gram1097_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1097_run24_eq : (box17503_15_gram1097_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612061a960a95098907660846052a6718671)) = box17503_15_gram1097_run24 := by decide +kernel

private def box17503_15_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1097_run24.bind (run row17503Orientation.signs 6 0x605260816571869065206120))).map Grid.toRows)
private def box17503_15_gram1097_run32 : Option (Grid 11) := box17503_15_gram1097_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1097_run32_eq : (box17503_15_gram1097_run24.bind (run row17503Orientation.signs 6 0x605260816571869065206120)) = box17503_15_gram1097_run32 := by decide +kernel

private theorem box17503_15_gram1097_run : box17503_15_gram1095_right.bind (run row17503Orientation.signs 38 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8519891a495a3718387a1a381a081a941) = box17503_15_gram1097_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8519891a495a3718387a1a381a081a941 box17503_15_gram1097_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8 box17503_15_gram1097_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a1 box17503_15_gram1097_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x60526081657186906520612061a960a95098907660846052a6718671 box17503_15_gram1097_run24_eq (box17503_15_gram1097_run32_eq))))

def box17503_15_gram1097 : Tree 11 := .close 38 0x60526081657186906520612061a960a95098907660846052a6718671657195a850a8a098a697619497a175a170a197819081a94164a961a991a851a8519891a495a3718387a1a381a081a941
private theorem box17503_15_gram1097_checked : box17503_15_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1095_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1097_run (by decide +kernel)

def box17503_15_gram1095 : Tree 11 := .split 16 0x5198954354a15198954354a1438184905198408151a895a384a1938190818031 1 10 (121284412105608) box17503_15_gram1096 box17503_15_gram1097
private theorem box17503_15_gram1095_checked : box17503_15_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1094_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1095_run box17503_15_gram1095_left_eq box17503_15_gram1095_right_eq box17503_15_gram1096_checked box17503_15_gram1097_checked

private def box17503_15_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1094_right.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a091a851a850a8a0987183a08190818031))).map Grid.toRows)
private def box17503_15_gram1098_run0 : Option (Grid 11) := box17503_15_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1098_run0_eq : (box17503_15_gram1094_right.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a091a851a850a8a0987183a08190818031)) = box17503_15_gram1098_run0 := by decide +kernel

private def box17503_15_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1098_run0.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a0))).map Grid.toRows)
private def box17503_15_gram1098_run8 : Option (Grid 11) := box17503_15_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1098_run8_eq : (box17503_15_gram1098_run0.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a0)) = box17503_15_gram1098_run8 := by decide +kernel

private def box17503_15_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1098_run8.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a8))).map Grid.toRows)
private def box17503_15_gram1098_run16 : Option (Grid 11) := box17503_15_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1098_run16_eq : (box17503_15_gram1098_run8.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a8)) = box17503_15_gram1098_run16 := by decide +kernel

private def box17503_15_gram1098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1098_run16.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a2517251))).map Grid.toRows)
private def box17503_15_gram1098_run24 : Option (Grid 11) := box17503_15_gram1098_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1098_run24_eq : (box17503_15_gram1098_run16.bind (run row17503Orientation.signs 8 0xa210a096217690766052a6716571a2517251)) = box17503_15_gram1098_run24 := by decide +kernel

private def box17503_15_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1098_run24.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_15_gram1098_run32 : Option (Grid 11) := box17503_15_gram1098_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1098_run32_eq : (box17503_15_gram1098_run24.bind (run row17503Orientation.signs 1 0xa210)) = box17503_15_gram1098_run32 := by decide +kernel

private theorem box17503_15_gram1098_run : box17503_15_gram1094_right.bind (run row17503Orientation.signs 33 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a091a851a850a8a0987183a08190818031) = box17503_15_gram1098_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a091a851a850a8a0987183a08190818031 box17503_15_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a0 box17503_15_gram1098_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a8 box17503_15_gram1098_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa210a096217690766052a6716571a2517251 box17503_15_gram1098_run24_eq (box17503_15_gram1098_run32_eq))))

def box17503_15_gram1098 : Tree 11 := .close 33 0xa210a096217690766052a6716571a251725121a05198619475a1a25164a961a995a85198a69795a397a193817081a94121a091a851a850a8a0987183a08190818031
private theorem box17503_15_gram1098_checked : box17503_15_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1098_run (by decide +kernel)

def box17503_15_gram1094 : Tree 11 := .split 9 0x53a8a371a94195a891a882a5a285718387a1 1 8 (141423225660397) box17503_15_gram1095 box17503_15_gram1098
private theorem box17503_15_gram1094_checked : box17503_15_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1093_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1094_run box17503_15_gram1094_left_eq box17503_15_gram1094_right_eq box17503_15_gram1095_checked box17503_15_gram1098_checked

private def box17503_15_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1093_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_15_gram1099_run0 : Option (Grid 11) := box17503_15_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1099_run0_eq : (box17503_15_gram1093_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_15_gram1099_run0 := by decide +kernel

private theorem box17503_15_gram1099_run : box17503_15_gram1093_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_15_gram1099_run0 :=
  box17503_15_gram1099_run0_eq

private def box17503_15_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1099_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1099_left : Option (Grid 11) := box17503_15_gram1099_leftRows.map Grid.ofRows
private theorem box17503_15_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1099_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1099_left := by decide +kernel

private def box17503_15_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1099_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1099_right : Option (Grid 11) := box17503_15_gram1099_rightRows.map Grid.ofRows
private theorem box17503_15_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1099_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1099_right := by decide +kernel

private def box17503_15_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1099_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a05198a28582a0958050a8a081a031a980a38190818031))).map Grid.toRows)
private def box17503_15_gram1100_run0 : Option (Grid 11) := box17503_15_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1100_run0_eq : (box17503_15_gram1099_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a05198a28582a0958050a8a081a031a980a38190818031)) = box17503_15_gram1100_run0 := by decide +kernel

private def box17503_15_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1100_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a05198a28582a0))).map Grid.toRows)
private def box17503_15_gram1100_run8 : Option (Grid 11) := box17503_15_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1100_run8_eq : (box17503_15_gram1100_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a05198a28582a0)) = box17503_15_gram1100_run8 := by decide +kernel

private theorem box17503_15_gram1100_run : box17503_15_gram1099_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a05198a28582a0958050a8a081a031a980a38190818031) = box17503_15_gram1100_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a05198a28582a0958050a8a081a031a980a38190818031 box17503_15_gram1100_run0_eq (box17503_15_gram1100_run8_eq)

private def box17503_15_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1100_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1100_left : Option (Grid 11) := box17503_15_gram1100_leftRows.map Grid.ofRows
private theorem box17503_15_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1100_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1100_left := by decide +kernel

private def box17503_15_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1100_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1100_right : Option (Grid 11) := box17503_15_gram1100_rightRows.map Grid.ofRows
private theorem box17503_15_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1100_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1100_right := by decide +kernel

private def box17503_15_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1100_left.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a29762905297a184a192a172a140a1a381a08121a0))).map Grid.toRows)
private def box17503_15_gram1101_run0 : Option (Grid 11) := box17503_15_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1101_run0_eq : (box17503_15_gram1100_left.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a29762905297a184a192a172a140a1a381a08121a0)) = box17503_15_gram1101_run0 := by decide +kernel

private def box17503_15_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1101_run0.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a297629052))).map Grid.toRows)
private def box17503_15_gram1101_run8 : Option (Grid 11) := box17503_15_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1101_run8_eq : (box17503_15_gram1101_run0.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a297629052)) = box17503_15_gram1101_run8 := by decide +kernel

private def box17503_15_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1101_run8.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120))).map Grid.toRows)
private def box17503_15_gram1101_run16 : Option (Grid 11) := box17503_15_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1101_run16_eq : (box17503_15_gram1101_run8.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120)) = box17503_15_gram1101_run16 := by decide +kernel

private def box17503_15_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1101_run16.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a1))).map Grid.toRows)
private def box17503_15_gram1101_run24 : Option (Grid 11) := box17503_15_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1101_run24_eq : (box17503_15_gram1101_run16.bind (run row17503Orientation.signs 8 0x321032a921a7729692762176a285619464536592637254a192a172a1)) = box17503_15_gram1101_run24 := by decide +kernel

private def box17503_15_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1101_run24.bind (run row17503Orientation.signs 6 0x321032a921a7729692762176))).map Grid.toRows)
private def box17503_15_gram1101_run32 : Option (Grid 11) := box17503_15_gram1101_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1101_run32_eq : (box17503_15_gram1101_run24.bind (run row17503Orientation.signs 6 0x321032a921a7729692762176)) = box17503_15_gram1101_run32 := by decide +kernel

private theorem box17503_15_gram1101_run : box17503_15_gram1100_left.bind (run row17503Orientation.signs 38 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a29762905297a184a192a172a140a1a381a08121a0) = box17503_15_gram1101_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a29762905297a184a192a172a140a1a381a08121a0 box17503_15_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a297629052 box17503_15_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120 box17503_15_gram1101_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a7729692762176a285619464536592637254a192a172a1 box17503_15_gram1101_run24_eq (box17503_15_gram1101_run32_eq))))

def box17503_15_gram1101 : Tree 11 := .close 38 0x321032a921a7729692762176a285619464536592637254a192a172a193814381a94182a021a0849091806120321053a851a87296927690a29762905297a184a192a172a140a1a381a08121a0
private theorem box17503_15_gram1101_checked : box17503_15_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1100_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1101_run (by decide +kernel)

private def box17503_15_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1100_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a182a021a091a4718387a1a081))).map Grid.toRows)
private def box17503_15_gram1102_run0 : Option (Grid 11) := box17503_15_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1102_run0_eq : (box17503_15_gram1100_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a182a021a091a4718387a1a081)) = box17503_15_gram1102_run0 := by decide +kernel

private def box17503_15_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1102_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a1))).map Grid.toRows)
private def box17503_15_gram1102_run8 : Option (Grid 11) := box17503_15_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1102_run8_eq : (box17503_15_gram1102_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a1)) = box17503_15_gram1102_run8 := by decide +kernel

private theorem box17503_15_gram1102_run : box17503_15_gram1100_right.bind (run row17503Orientation.signs 16 0x219882a721a772969276a28597a187a192a172a182a021a091a4718387a1a081) = box17503_15_gram1102_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x219882a721a772969276a28597a187a192a172a182a021a091a4718387a1a081 box17503_15_gram1102_run0_eq (box17503_15_gram1102_run8_eq)

def box17503_15_gram1102 : Tree 11 := .close 16 0x219882a721a772969276a28597a187a192a172a182a021a091a4718387a1a081
private theorem box17503_15_gram1102_checked : box17503_15_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1100_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1102_run (by decide +kernel)

def box17503_15_gram1100 : Tree 11 := .split 15 0xa28582a0a28582a05198a28582a0958050a8a081a031a980a38190818031 1 10 (121284412105608) box17503_15_gram1101 box17503_15_gram1102
private theorem box17503_15_gram1100_checked : box17503_15_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1099_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1100_run box17503_15_gram1100_left_eq box17503_15_gram1100_right_eq box17503_15_gram1101_checked box17503_15_gram1102_checked

private def box17503_15_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1099_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a891a851a8718387a184a1a38190818031))).map Grid.toRows)
private def box17503_15_gram1103_run0 : Option (Grid 11) := box17503_15_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1103_run0_eq : (box17503_15_gram1099_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a891a851a8718387a184a1a38190818031)) = box17503_15_gram1103_run0 := by decide +kernel

private def box17503_15_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a8))).map Grid.toRows)
private def box17503_15_gram1103_run8 : Option (Grid 11) := box17503_15_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1103_run8_eq : (box17503_15_gram1103_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a8)) = box17503_15_gram1103_run8 := by decide +kernel

private def box17503_15_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a143818490))).map Grid.toRows)
private def box17503_15_gram1103_run16 : Option (Grid 11) := box17503_15_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1103_run16_eq : (box17503_15_gram1103_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a143818490)) = box17503_15_gram1103_run16 := by decide +kernel

private def box17503_15_gram1103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_15_gram1103_run24 : Option (Grid 11) := box17503_15_gram1103_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1103_run24_eq : (box17503_15_gram1103_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1)) = box17503_15_gram1103_run24 := by decide +kernel

private def box17503_15_gram1103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_run24.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198))).map Grid.toRows)
private def box17503_15_gram1103_run32 : Option (Grid 11) := box17503_15_gram1103_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1103_run32_eq : (box17503_15_gram1103_run24.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198)) = box17503_15_gram1103_run32 := by decide +kernel

private theorem box17503_15_gram1103_run : box17503_15_gram1099_right.bind (run row17503Orientation.signs 39 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a891a851a8718387a184a1a38190818031) = box17503_15_gram1103_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a891a851a8718387a184a1a38190818031 box17503_15_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a8 box17503_15_gram1103_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a143818490 box17503_15_gram1103_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5198954354a15198954354a15198954354a15198954354a15198954354a1 box17503_15_gram1103_run24_eq (box17503_15_gram1103_run32_eq))))

private def box17503_15_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1103_run32 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1103_left : Option (Grid 11) := box17503_15_gram1103_leftRows.map Grid.ofRows
private theorem box17503_15_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1103_run32 0 0 1 10 (121284412105608) false = box17503_15_gram1103_left := by decide +kernel

private def box17503_15_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1103_run32 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1103_right : Option (Grid 11) := box17503_15_gram1103_rightRows.map Grid.ofRows
private theorem box17503_15_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1103_run32 0 0 1 10 (121284412105608) true = box17503_15_gram1103_right := by decide +kernel

private def box17503_15_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a99276a251725121a075a1a081a251a03151a897a1a381a941))).map Grid.toRows)
private def box17503_15_gram1104_run0 : Option (Grid 11) := box17503_15_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1104_run0_eq : (box17503_15_gram1103_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a99276a251725121a075a1a081a251a03151a897a1a381a941)) = box17503_15_gram1104_run0 := by decide +kernel

private def box17503_15_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1104_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a99276a251725121a0))).map Grid.toRows)
private def box17503_15_gram1104_run8 : Option (Grid 11) := box17503_15_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1104_run8_eq : (box17503_15_gram1104_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a99276a251725121a0)) = box17503_15_gram1104_run8 := by decide +kernel

private def box17503_15_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1104_run8.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_15_gram1104_run16 : Option (Grid 11) := box17503_15_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1104_run16_eq : (box17503_15_gram1104_run8.bind (run row17503Orientation.signs 1 0xa921)) = box17503_15_gram1104_run16 := by decide +kernel

private theorem box17503_15_gram1104_run : box17503_15_gram1103_left.bind (run row17503Orientation.signs 17 0xa9212130321032a921a99276a251725121a075a1a081a251a03151a897a1a381a941) = box17503_15_gram1104_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa9212130321032a921a99276a251725121a075a1a081a251a03151a897a1a381a941 box17503_15_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa9212130321032a921a99276a251725121a0 box17503_15_gram1104_run8_eq (box17503_15_gram1104_run16_eq))

def box17503_15_gram1104 : Tree 11 := .close 17 0xa9212130321032a921a99276a251725121a075a1a081a251a03151a897a1a381a941
private theorem box17503_15_gram1104_checked : box17503_15_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1103_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1104_run (by decide +kernel)

private def box17503_15_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1103_right.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a8519891a47183954387a184a154a1a081a941))).map Grid.toRows)
private def box17503_15_gram1105_run0 : Option (Grid 11) := box17503_15_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run0_eq : (box17503_15_gram1103_right.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a8519891a47183954387a184a154a1a081a941)) = box17503_15_gram1105_run0 := by decide +kernel

private def box17503_15_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1105_run0.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a85198))).map Grid.toRows)
private def box17503_15_gram1105_run8 : Option (Grid 11) := box17503_15_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run8_eq : (box17503_15_gram1105_run0.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a85198)) = box17503_15_gram1105_run8 := by decide +kernel

private def box17503_15_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1105_run8.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a09861945043))).map Grid.toRows)
private def box17503_15_gram1105_run16 : Option (Grid 11) := box17503_15_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run16_eq : (box17503_15_gram1105_run8.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a09861945043)) = box17503_15_gram1105_run16 := by decide +kernel

private def box17503_15_gram1105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1105_run16.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571))).map Grid.toRows)
private def box17503_15_gram1105_run24 : Option (Grid 11) := box17503_15_gram1105_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run24_eq : (box17503_15_gram1105_run16.bind (run row17503Orientation.signs 8 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571)) = box17503_15_gram1105_run24 := by decide +kernel

private def box17503_15_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1105_run24.bind (run row17503Orientation.signs 8 0x6180863061306320861063103210217661946152605265717251))).map Grid.toRows)
private def box17503_15_gram1105_run32 : Option (Grid 11) := box17503_15_gram1105_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run32_eq : (box17503_15_gram1105_run24.bind (run row17503Orientation.signs 8 0x6180863061306320861063103210217661946152605265717251)) = box17503_15_gram1105_run32 := by decide +kernel

private def box17503_15_gram1105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1105_run32.bind (run row17503Orientation.signs 5 0x61808630613063208610))).map Grid.toRows)
private def box17503_15_gram1105_run40 : Option (Grid 11) := box17503_15_gram1105_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1105_run40_eq : (box17503_15_gram1105_run32.bind (run row17503Orientation.signs 5 0x61808630613063208610)) = box17503_15_gram1105_run40 := by decide +kernel

private theorem box17503_15_gram1105_run : box17503_15_gram1103_right.bind (run row17503Orientation.signs 45 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a8519891a47183954387a184a154a1a081a941) = box17503_15_gram1105_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a8519891a47183954387a184a154a1a081a941 box17503_15_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a85198 box17503_15_gram1105_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a09861945043 box17503_15_gram1105_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571 box17503_15_gram1105_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x6180863061306320861063103210217661946152605265717251 box17503_15_gram1105_run32_eq (box17503_15_gram1105_run40_eq)))))

def box17503_15_gram1105 : Tree 11 := .close 45 0x618086306130632086106310321021766194615260526571725121a0648061206194605275a186716571a25164a961a950a85198a0986194504375a19081a94164a995a891a851a8519891a47183954387a184a154a1a081a941
private theorem box17503_15_gram1105_checked : box17503_15_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1103_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1105_run (by decide +kernel)

def box17503_15_gram1103 : Tree 11 := .split 39 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381849053a8519895a393814081a371a94153a891a851a8718387a184a1a38190818031 1 10 (121284412105608) box17503_15_gram1104 box17503_15_gram1105
private theorem box17503_15_gram1103_checked : box17503_15_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1099_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1103_run box17503_15_gram1103_left_eq box17503_15_gram1103_right_eq box17503_15_gram1104_checked box17503_15_gram1105_checked

def box17503_15_gram1099 : Tree 11 := .split 1 0x95a8 1 8 (141423225660397) box17503_15_gram1100 box17503_15_gram1103
private theorem box17503_15_gram1099_checked : box17503_15_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1093_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1099_run box17503_15_gram1099_left_eq box17503_15_gram1099_right_eq box17503_15_gram1100_checked box17503_15_gram1103_checked

def box17503_15_gram1093 : Tree 11 := .split 8 0x90a1a941903191a891a4718387a1a081 8 10 (-139702372770378) box17503_15_gram1094 box17503_15_gram1099
private theorem box17503_15_gram1093_checked : box17503_15_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1081_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1093_run box17503_15_gram1093_left_eq box17503_15_gram1093_right_eq box17503_15_gram1094_checked box17503_15_gram1099_checked

def box17503_15_gram1081 : Tree 11 := .split 3 0x908393818031 1 10 (115145091884018) box17503_15_gram1082 box17503_15_gram1093
private theorem box17503_15_gram1081_checked : box17503_15_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1067_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1081_run box17503_15_gram1081_left_eq box17503_15_gram1081_right_eq box17503_15_gram1082_checked box17503_15_gram1093_checked

def box17503_15_gram1067 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (129488755795221) box17503_15_gram1068 box17503_15_gram1081
theorem box17503_15_gram1067_checked : box17503_15_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1066_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1067_run box17503_15_gram1067_left_eq box17503_15_gram1067_right_eq box17503_15_gram1068_checked box17503_15_gram1081_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
