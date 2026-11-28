module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram571_run : box36647_15_gram570_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram570_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram570_left

private def box36647_15_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_left 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram571_left : Option (Grid 11) := box36647_15_gram571_leftRows.map Grid.ofRows
private theorem box36647_15_gram571_left_eq : splitChild? row36647Orientation.signs box36647_15_gram570_left 0 0 4 6 (-188816934543098) false = box36647_15_gram571_left := by decide +kernel

private def box36647_15_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_left 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram571_right : Option (Grid 11) := box36647_15_gram571_rightRows.map Grid.ofRows
private theorem box36647_15_gram571_right_eq : splitChild? row36647Orientation.signs box36647_15_gram570_left 0 0 4 6 (-188816934543098) true = box36647_15_gram571_right := by decide +kernel

private def box36647_15_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram571_left.bind (run row36647Orientation.signs 6 0x6194915482a642a686949564))).map Grid.toRows)
private def box36647_15_gram572_run0 : Option (Grid 11) := box36647_15_gram572_run0Rows.map Grid.ofRows
private theorem box36647_15_gram572_run0_eq : (box36647_15_gram571_left.bind (run row36647Orientation.signs 6 0x6194915482a642a686949564)) = box36647_15_gram572_run0 := by decide +kernel

private theorem box36647_15_gram572_run : box36647_15_gram571_left.bind (run row36647Orientation.signs 6 0x6194915482a642a686949564) = box36647_15_gram572_run0 :=
  box36647_15_gram572_run0_eq

private def box36647_15_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram572_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram572_left : Option (Grid 11) := box36647_15_gram572_leftRows.map Grid.ofRows
private theorem box36647_15_gram572_left_eq : splitChild? row36647Orientation.signs box36647_15_gram572_run0 0 0 5 6 (139702372770378) false = box36647_15_gram572_left := by decide +kernel

private def box36647_15_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram572_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram572_right : Option (Grid 11) := box36647_15_gram572_rightRows.map Grid.ofRows
private theorem box36647_15_gram572_right_eq : splitChild? row36647Orientation.signs box36647_15_gram572_run0 0 0 5 6 (139702372770378) true = box36647_15_gram572_right := by decide +kernel

private def box36647_15_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram572_left.bind (run row36647Orientation.signs 7 0x86a4615221a6a465a265a0626052))).map Grid.toRows)
private def box36647_15_gram573_run0 : Option (Grid 11) := box36647_15_gram573_run0Rows.map Grid.ofRows
private theorem box36647_15_gram573_run0_eq : (box36647_15_gram572_left.bind (run row36647Orientation.signs 7 0x86a4615221a6a465a265a0626052)) = box36647_15_gram573_run0 := by decide +kernel

private theorem box36647_15_gram573_run : box36647_15_gram572_left.bind (run row36647Orientation.signs 7 0x86a4615221a6a465a265a0626052) = box36647_15_gram573_run0 :=
  box36647_15_gram573_run0_eq

private def box36647_15_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram573_run0 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram573_left : Option (Grid 11) := box36647_15_gram573_leftRows.map Grid.ofRows
private theorem box36647_15_gram573_left_eq : splitChild? row36647Orientation.signs box36647_15_gram573_run0 0 0 4 5 (35333929003348) false = box36647_15_gram573_left := by decide +kernel

private def box36647_15_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram573_run0 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram573_right : Option (Grid 11) := box36647_15_gram573_rightRows.map Grid.ofRows
private theorem box36647_15_gram573_right_eq : splitChild? row36647Orientation.signs box36647_15_gram573_run0 0 0 4 5 (35333929003348) true = box36647_15_gram573_right := by decide +kernel

private def box36647_15_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram573_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a62165))).map Grid.toRows)
private def box36647_15_gram574_run0 : Option (Grid 11) := box36647_15_gram574_run0Rows.map Grid.ofRows
private theorem box36647_15_gram574_run0_eq : (box36647_15_gram573_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a62165)) = box36647_15_gram574_run0 := by decide +kernel

private def box36647_15_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram574_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram574_run8 : Option (Grid 11) := box36647_15_gram574_run8Rows.map Grid.ofRows
private theorem box36647_15_gram574_run8_eq : (box36647_15_gram574_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram574_run8 := by decide +kernel

private theorem box36647_15_gram574_run : box36647_15_gram573_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a686546052506185a62165) = box36647_15_gram574_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a686546052506185a62165 box36647_15_gram574_run0_eq (box36647_15_gram574_run8_eq)

private def box36647_15_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram574_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram574_left : Option (Grid 11) := box36647_15_gram574_leftRows.map Grid.ofRows
private theorem box36647_15_gram574_left_eq : splitChild? row36647Orientation.signs box36647_15_gram574_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram574_left := by decide +kernel

private def box36647_15_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram574_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram574_right : Option (Grid 11) := box36647_15_gram574_rightRows.map Grid.ofRows
private theorem box36647_15_gram574_right_eq : splitChild? row36647Orientation.signs box36647_15_gram574_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram574_right := by decide +kernel

private def box36647_15_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram574_left.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a642a681a6a465a1658694956486546154))).map Grid.toRows)
private def box36647_15_gram575_run0 : Option (Grid 11) := box36647_15_gram575_run0Rows.map Grid.ofRows
private theorem box36647_15_gram575_run0_eq : (box36647_15_gram574_left.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a642a681a6a465a1658694956486546154)) = box36647_15_gram575_run0 := by decide +kernel

private def box36647_15_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram575_run0.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a6))).map Grid.toRows)
private def box36647_15_gram575_run8 : Option (Grid 11) := box36647_15_gram575_run8Rows.map Grid.ofRows
private theorem box36647_15_gram575_run8_eq : (box36647_15_gram575_run0.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a6)) = box36647_15_gram575_run8 := by decide +kernel

private def box36647_15_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram575_run8.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065))).map Grid.toRows)
private def box36647_15_gram575_run16 : Option (Grid 11) := box36647_15_gram575_run16Rows.map Grid.ofRows
private theorem box36647_15_gram575_run16_eq : (box36647_15_gram575_run8.bind (run row36647Orientation.signs 8 0xa120a098a0849854905490a14081a961a06140519041502185a68065)) = box36647_15_gram575_run16 := by decide +kernel

private def box36647_15_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram575_run16.bind (run row36647Orientation.signs 6 0xa120a098a0849854905490a1))).map Grid.toRows)
private def box36647_15_gram575_run24 : Option (Grid 11) := box36647_15_gram575_run24Rows.map Grid.ofRows
private theorem box36647_15_gram575_run24_eq : (box36647_15_gram575_run16.bind (run row36647Orientation.signs 6 0xa120a098a0849854905490a1)) = box36647_15_gram575_run24 := by decide +kernel

private theorem box36647_15_gram575_run : box36647_15_gram574_left.bind (run row36647Orientation.signs 30 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a642a681a6a465a1658694956486546154) = box36647_15_gram575_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a642a681a6a465a1658694956486546154 box36647_15_gram575_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a6 box36647_15_gram575_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a098a0849854905490a14081a961a06140519041502185a68065 box36647_15_gram575_run16_eq (box36647_15_gram575_run24_eq)))

def box36647_15_gram575 : Tree 11 := .close 30 0xa120a098a0849854905490a14081a961a06140519041502185a68065a96486549154815421546052506185a642a681a6a465a1658694956486546154
private theorem box36647_15_gram575_checked : box36647_15_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram574_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram575_run (by decide +kernel)

private def box36647_15_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram574_right.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a67495a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram576_run0 : Option (Grid 11) := box36647_15_gram576_run0Rows.map Grid.ofRows
private theorem box36647_15_gram576_run0_eq : (box36647_15_gram574_right.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a67495a4654265a1652165956486546154)) = box36647_15_gram576_run0 := by decide +kernel

private def box36647_15_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram576_run0.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a6))).map Grid.toRows)
private def box36647_15_gram576_run8 : Option (Grid 11) := box36647_15_gram576_run8Rows.map Grid.ofRows
private theorem box36647_15_gram576_run8_eq : (box36647_15_gram576_run0.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a6)) = box36647_15_gram576_run8 := by decide +kernel

private def box36647_15_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram576_run8.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a680658654765472548154))).map Grid.toRows)
private def box36647_15_gram576_run16 : Option (Grid 11) := box36647_15_gram576_run16Rows.map Grid.ofRows
private theorem box36647_15_gram576_run16_eq : (box36647_15_gram576_run8.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a0617061405180415021821085a680658654765472548154)) = box36647_15_gram576_run16 := by decide +kernel

private def box36647_15_gram576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram576_run16.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a061706140518041))).map Grid.toRows)
private def box36647_15_gram576_run24 : Option (Grid 11) := box36647_15_gram576_run24Rows.map Grid.ofRows
private theorem box36647_15_gram576_run24_eq : (box36647_15_gram576_run16.bind (run row36647Orientation.signs 8 0x40a84085a0845084807387424081a061706140518041)) = box36647_15_gram576_run24 := by decide +kernel

private def box36647_15_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram576_run24.bind (run row36647Orientation.signs 3 0x40a84085a084))).map Grid.toRows)
private def box36647_15_gram576_run32 : Option (Grid 11) := box36647_15_gram576_run32Rows.map Grid.ofRows
private theorem box36647_15_gram576_run32_eq : (box36647_15_gram576_run24.bind (run row36647Orientation.signs 3 0x40a84085a084)) = box36647_15_gram576_run32 := by decide +kernel

private theorem box36647_15_gram576_run : box36647_15_gram574_right.bind (run row36647Orientation.signs 35 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a67495a4654265a1652165956486546154) = box36647_15_gram576_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a67495a4654265a1652165956486546154 box36647_15_gram576_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a6 box36647_15_gram576_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a84085a0845084807387424081a0617061405180415021821085a680658654765472548154 box36647_15_gram576_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a84085a0845084807387424081a061706140518041 box36647_15_gram576_run24_eq (box36647_15_gram576_run32_eq))))

def box36647_15_gram576 : Tree 11 := .close 35 0x40a84085a0845084807387424081a0617061405180415021821085a68065865476547254815471542154605250614051502185a681a67495a4654265a1652165956486546154
private theorem box36647_15_gram576_checked : box36647_15_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram574_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram576_run (by decide +kernel)

def box36647_15_gram574 : Tree 11 := .split 10 0x85a6865485a6865485a686546052506185a62165 4 6 (-194956254764688) box36647_15_gram575 box36647_15_gram576
private theorem box36647_15_gram574_checked : box36647_15_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram573_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram574_run box36647_15_gram574_left_eq box36647_15_gram574_right_eq box36647_15_gram575_checked box36647_15_gram576_checked

private def box36647_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram573_right.bind (run row36647Orientation.signs 8 0x86546052506185a68654312085a6865485a6865485a6865485a681a67465a165216563546154))).map Grid.toRows)
private def box36647_15_gram577_run0 : Option (Grid 11) := box36647_15_gram577_run0Rows.map Grid.ofRows
private theorem box36647_15_gram577_run0_eq : (box36647_15_gram573_right.bind (run row36647Orientation.signs 8 0x86546052506185a68654312085a6865485a6865485a6865485a681a67465a165216563546154)) = box36647_15_gram577_run0 := by decide +kernel

private def box36647_15_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram577_run0.bind (run row36647Orientation.signs 8 0x86546052506185a68654312085a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram577_run8 : Option (Grid 11) := box36647_15_gram577_run8Rows.map Grid.ofRows
private theorem box36647_15_gram577_run8_eq : (box36647_15_gram577_run0.bind (run row36647Orientation.signs 8 0x86546052506185a68654312085a6865485a6865485a6)) = box36647_15_gram577_run8 := by decide +kernel

private def box36647_15_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram577_run8.bind (run row36647Orientation.signs 3 0x865460525061))).map Grid.toRows)
private def box36647_15_gram577_run16 : Option (Grid 11) := box36647_15_gram577_run16Rows.map Grid.ofRows
private theorem box36647_15_gram577_run16_eq : (box36647_15_gram577_run8.bind (run row36647Orientation.signs 3 0x865460525061)) = box36647_15_gram577_run16 := by decide +kernel

private theorem box36647_15_gram577_run : box36647_15_gram573_right.bind (run row36647Orientation.signs 19 0x86546052506185a68654312085a6865485a6865485a6865485a681a67465a165216563546154) = box36647_15_gram577_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x86546052506185a68654312085a6865485a6865485a6865485a681a67465a165216563546154 box36647_15_gram577_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x86546052506185a68654312085a6865485a6865485a6 box36647_15_gram577_run8_eq (box36647_15_gram577_run16_eq))

private def box36647_15_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram577_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram577_left : Option (Grid 11) := box36647_15_gram577_leftRows.map Grid.ofRows
private theorem box36647_15_gram577_left_eq : splitChild? row36647Orientation.signs box36647_15_gram577_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram577_left := by decide +kernel

private def box36647_15_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram577_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram577_right : Option (Grid 11) := box36647_15_gram577_rightRows.map Grid.ofRows
private theorem box36647_15_gram577_right_eq : splitChild? row36647Orientation.signs box36647_15_gram577_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram577_right := by decide +kernel

private def box36647_15_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram577_left.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6a465a165869495646354615460525061))).map Grid.toRows)
private def box36647_15_gram578_run0 : Option (Grid 11) := box36647_15_gram578_run0Rows.map Grid.ofRows
private theorem box36647_15_gram578_run0_eq : (box36647_15_gram577_left.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6a465a165869495646354615460525061)) = box36647_15_gram578_run0 := by decide +kernel

private def box36647_15_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run0.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6))).map Grid.toRows)
private def box36647_15_gram578_run8 : Option (Grid 11) := box36647_15_gram578_run8Rows.map Grid.ofRows
private theorem box36647_15_gram578_run8_eq : (box36647_15_gram578_run0.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6)) = box36647_15_gram578_run8 := by decide +kernel

private def box36647_15_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run8.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154))).map Grid.toRows)
private def box36647_15_gram578_run16 : Option (Grid 11) := box36647_15_gram578_run16Rows.map Grid.ofRows
private theorem box36647_15_gram578_run16_eq : (box36647_15_gram578_run8.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154)) = box36647_15_gram578_run16 := by decide +kernel

private def box36647_15_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run16.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a0619061))).map Grid.toRows)
private def box36647_15_gram578_run24 : Option (Grid 11) := box36647_15_gram578_run24Rows.map Grid.ofRows
private theorem box36647_15_gram578_run24_eq : (box36647_15_gram578_run16.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a0619061)) = box36647_15_gram578_run24 := by decide +kernel

private def box36647_15_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run24.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8))).map Grid.toRows)
private def box36647_15_gram578_run32 : Option (Grid 11) := box36647_15_gram578_run32Rows.map Grid.ofRows
private theorem box36647_15_gram578_run32_eq : (box36647_15_gram578_run24.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8)) = box36647_15_gram578_run32 := by decide +kernel

private def box36647_15_gram578_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run32.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854))).map Grid.toRows)
private def box36647_15_gram578_run40 : Option (Grid 11) := box36647_15_gram578_run40Rows.map Grid.ofRows
private theorem box36647_15_gram578_run40_eq : (box36647_15_gram578_run32.bind (run row36647Orientation.signs 8 0xa0525042a2515041a120a210a09840859854)) = box36647_15_gram578_run40 := by decide +kernel

private def box36647_15_gram578_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram578_run40.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_15_gram578_run48 : Option (Grid 11) := box36647_15_gram578_run48Rows.map Grid.ofRows
private theorem box36647_15_gram578_run48_eq : (box36647_15_gram578_run40.bind (run row36647Orientation.signs 1 0xa052)) = box36647_15_gram578_run48 := by decide +kernel

private theorem box36647_15_gram578_run : box36647_15_gram577_left.bind (run row36647Orientation.signs 49 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6a465a165869495646354615460525061) = box36647_15_gram578_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6a465a165869495646354615460525061 box36647_15_gram578_run0_eq (run_from_eq row36647Orientation.signs 8 33 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6 box36647_15_gram578_run8_eq (run_from_eq row36647Orientation.signs 8 25 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154 box36647_15_gram578_run16_eq (run_from_eq row36647Orientation.signs 8 17 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a0619061 box36647_15_gram578_run24_eq (run_from_eq row36647Orientation.signs 8 9 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8 box36647_15_gram578_run32_eq (run_from_eq row36647Orientation.signs 8 1 0xa0525042a2515041a120a210a09840859854 box36647_15_gram578_run40_eq (box36647_15_gram578_run48_eq))))))

def box36647_15_gram578 : Tree 11 := .close 49 0xa0525042a2515041a120a210a09840859854506260a14081812085a982a980a990a8a0989854a083a34290a1a961a06190619041804143a885a69276865476549154815421546052a3615061405185a642a6a465a165869495646354615460525061
private theorem box36647_15_gram578_checked : box36647_15_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram577_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram578_run (by decide +kernel)

private def box36647_15_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram577_right.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a4654265a165956486546154605250614051))).map Grid.toRows)
private def box36647_15_gram579_run0 : Option (Grid 11) := box36647_15_gram579_run0Rows.map Grid.ofRows
private theorem box36647_15_gram579_run0_eq : (box36647_15_gram577_right.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a4654265a165956486546154605250614051)) = box36647_15_gram579_run0 := by decide +kernel

private def box36647_15_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram579_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a465))).map Grid.toRows)
private def box36647_15_gram579_run8 : Option (Grid 11) := box36647_15_gram579_run8Rows.map Grid.ofRows
private theorem box36647_15_gram579_run8_eq : (box36647_15_gram579_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a465)) = box36647_15_gram579_run8 := by decide +kernel

private def box36647_15_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram579_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a8875476549154815471542154))).map Grid.toRows)
private def box36647_15_gram579_run16 : Option (Grid 11) := box36647_15_gram579_run16Rows.map Grid.ofRows
private theorem box36647_15_gram579_run16_eq : (box36647_15_gram579_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a8875476549154815471542154)) = box36647_15_gram579_run16 := by decide +kernel

private def box36647_15_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram579_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061))).map Grid.toRows)
private def box36647_15_gram579_run24 : Option (Grid 11) := box36647_15_gram579_run24Rows.map Grid.ofRows
private theorem box36647_15_gram579_run24_eq : (box36647_15_gram579_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a0989854a0838073a34290a1a961a0617061)) = box36647_15_gram579_run24 := by decide +kernel

private def box36647_15_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram579_run24.bind (run row36647Orientation.signs 4 0x21a0a120a210a098))).map Grid.toRows)
private def box36647_15_gram579_run32 : Option (Grid 11) := box36647_15_gram579_run32Rows.map Grid.ofRows
private theorem box36647_15_gram579_run32_eq : (box36647_15_gram579_run24.bind (run row36647Orientation.signs 4 0x21a0a120a210a098)) = box36647_15_gram579_run32 := by decide +kernel

private theorem box36647_15_gram579_run : box36647_15_gram577_right.bind (run row36647Orientation.signs 36 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a4654265a165956486546154605250614051) = box36647_15_gram579_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a4654265a165956486546154605250614051 box36647_15_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a465 box36647_15_gram579_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a8875476549154815471542154 box36647_15_gram579_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x21a0a120a210a0989854a0838073a34290a1a961a0617061 box36647_15_gram579_run24_eq (box36647_15_gram579_run32_eq))))

def box36647_15_gram579 : Tree 11 := .close 36 0x21a0a120a210a0989854a0838073a34290a1a961a0617061804143a88754765491548154715421546052a36150614051904185a67495a4654265a165956486546154605250614051
private theorem box36647_15_gram579_checked : box36647_15_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram577_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram579_run (by decide +kernel)

def box36647_15_gram577 : Tree 11 := .split 19 0x86546052506185a68654312085a6865485a6865485a6865485a681a67465a165216563546154 4 6 (-194956254764688) box36647_15_gram578 box36647_15_gram579
private theorem box36647_15_gram577_checked : box36647_15_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram573_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram577_run box36647_15_gram577_left_eq box36647_15_gram577_right_eq box36647_15_gram578_checked box36647_15_gram579_checked

def box36647_15_gram573 : Tree 11 := .split 7 0x86a4615221a6a465a265a0626052 4 5 (35333929003348) box36647_15_gram574 box36647_15_gram577
private theorem box36647_15_gram573_checked : box36647_15_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram572_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram573_run box36647_15_gram573_left_eq box36647_15_gram573_right_eq box36647_15_gram574_checked box36647_15_gram577_checked

private def box36647_15_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram572_right.bind (run row36647Orientation.signs 8 0x2165a062605221a66194a9649154a2659564))).map Grid.toRows)
private def box36647_15_gram580_run0 : Option (Grid 11) := box36647_15_gram580_run0Rows.map Grid.ofRows
private theorem box36647_15_gram580_run0_eq : (box36647_15_gram572_right.bind (run row36647Orientation.signs 8 0x2165a062605221a66194a9649154a2659564)) = box36647_15_gram580_run0 := by decide +kernel

private def box36647_15_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram580_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_15_gram580_run8 : Option (Grid 11) := box36647_15_gram580_run8Rows.map Grid.ofRows
private theorem box36647_15_gram580_run8_eq : (box36647_15_gram580_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_15_gram580_run8 := by decide +kernel

private theorem box36647_15_gram580_run : box36647_15_gram572_right.bind (run row36647Orientation.signs 9 0x2165a062605221a66194a9649154a2659564) = box36647_15_gram580_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2165a062605221a66194a9649154a2659564 box36647_15_gram580_run0_eq (box36647_15_gram580_run8_eq)

private def box36647_15_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram580_run8 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram580_left : Option (Grid 11) := box36647_15_gram580_leftRows.map Grid.ofRows
private theorem box36647_15_gram580_left_eq : splitChild? row36647Orientation.signs box36647_15_gram580_run8 0 0 4 5 (35333929003348) false = box36647_15_gram580_left := by decide +kernel

private def box36647_15_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram580_run8 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram580_right : Option (Grid 11) := box36647_15_gram580_rightRows.map Grid.ofRows
private theorem box36647_15_gram580_right_eq : splitChild? row36647Orientation.signs box36647_15_gram580_run8 0 0 4 5 (35333929003348) true = box36647_15_gram580_right := by decide +kernel

private def box36647_15_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram580_left.bind (run row36647Orientation.signs 8 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6a1659154615460525061619495649154))).map Grid.toRows)
private def box36647_15_gram581_run0 : Option (Grid 11) := box36647_15_gram581_run0Rows.map Grid.ofRows
private theorem box36647_15_gram581_run0_eq : (box36647_15_gram580_left.bind (run row36647Orientation.signs 8 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6a1659154615460525061619495649154)) = box36647_15_gram581_run0 := by decide +kernel

private def box36647_15_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram581_run0.bind (run row36647Orientation.signs 8 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6))).map Grid.toRows)
private def box36647_15_gram581_run8 : Option (Grid 11) := box36647_15_gram581_run8Rows.map Grid.ofRows
private theorem box36647_15_gram581_run8_eq : (box36647_15_gram581_run0.bind (run row36647Orientation.signs 8 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6)) = box36647_15_gram581_run8 := by decide +kernel

private def box36647_15_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram581_run8.bind (run row36647Orientation.signs 8 0x4051904182a998548154506140513270))).map Grid.toRows)
private def box36647_15_gram581_run16 : Option (Grid 11) := box36647_15_gram581_run16Rows.map Grid.ofRows
private theorem box36647_15_gram581_run16_eq : (box36647_15_gram581_run8.bind (run row36647Orientation.signs 8 0x4051904182a998548154506140513270)) = box36647_15_gram581_run16 := by decide +kernel

private theorem box36647_15_gram581_run : box36647_15_gram580_left.bind (run row36647Orientation.signs 24 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6a1659154615460525061619495649154) = box36647_15_gram581_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6a1659154615460525061619495649154 box36647_15_gram581_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6 box36647_15_gram581_run8_eq (box36647_15_gram581_run16_eq))

private def box36647_15_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram581_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram581_left : Option (Grid 11) := box36647_15_gram581_leftRows.map Grid.ofRows
private theorem box36647_15_gram581_left_eq : splitChild? row36647Orientation.signs box36647_15_gram581_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram581_left := by decide +kernel

private def box36647_15_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram581_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram581_right : Option (Grid 11) := box36647_15_gram581_rightRows.map Grid.ofRows
private theorem box36647_15_gram581_right_eq : splitChild? row36647Orientation.signs box36647_15_gram581_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram581_right := by decide +kernel

private def box36647_15_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram581_left.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061804185a97495a4654265a16595646154))).map Grid.toRows)
private def box36647_15_gram582_run0 : Option (Grid 11) := box36647_15_gram582_run0Rows.map Grid.ofRows
private theorem box36647_15_gram582_run0_eq : (box36647_15_gram581_left.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061804185a97495a4654265a16595646154)) = box36647_15_gram582_run0 := by decide +kernel

private def box36647_15_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram582_run0.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061))).map Grid.toRows)
private def box36647_15_gram582_run8 : Option (Grid 11) := box36647_15_gram582_run8Rows.map Grid.ofRows
private theorem box36647_15_gram582_run8_eq : (box36647_15_gram582_run0.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061)) = box36647_15_gram582_run8 := by decide +kernel

private def box36647_15_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram582_run8.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9))).map Grid.toRows)
private def box36647_15_gram582_run16 : Option (Grid 11) := box36647_15_gram582_run16Rows.map Grid.ofRows
private theorem box36647_15_gram582_run16_eq : (box36647_15_gram582_run8.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9)) = box36647_15_gram582_run16 := by decide +kernel

private def box36647_15_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram582_run16.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961))).map Grid.toRows)
private def box36647_15_gram582_run24 : Option (Grid 11) := box36647_15_gram582_run24Rows.map Grid.ofRows
private theorem box36647_15_gram582_run24_eq : (box36647_15_gram582_run16.bind (run row36647Orientation.signs 8 0xa460a42040a8a098429640855084985490a14081a961)) = box36647_15_gram582_run24 := by decide +kernel

private def box36647_15_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram582_run24.bind (run row36647Orientation.signs 3 0xa460a42040a8))).map Grid.toRows)
private def box36647_15_gram582_run32 : Option (Grid 11) := box36647_15_gram582_run32Rows.map Grid.ofRows
private theorem box36647_15_gram582_run32_eq : (box36647_15_gram582_run24.bind (run row36647Orientation.signs 3 0xa460a42040a8)) = box36647_15_gram582_run32 := by decide +kernel

private theorem box36647_15_gram582_run : box36647_15_gram581_left.bind (run row36647Orientation.signs 35 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061804185a97495a4654265a16595646154) = box36647_15_gram582_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061804185a97495a4654265a16595646154 box36647_15_gram582_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061 box36647_15_gram582_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9 box36647_15_gram582_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa460a42040a8a098429640855084985490a14081a961 box36647_15_gram582_run24_eq (box36647_15_gram582_run32_eq))))

def box36647_15_gram582 : Tree 11 := .close 35 0xa460a42040a8a098429640855084985490a14081a961a0619061506140518041812085a982a9927698547654925491546052a9615061804185a97495a4654265a16595646154
private theorem box36647_15_gram582_checked : box36647_15_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram581_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram582_run (by decide +kernel)

private def box36647_15_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram581_right.bind (run row36647Orientation.signs 8 0xa120a210a0989854a083a34290a1a061906191542154438260525061821085a943a8a4654265a165956461548041))).map Grid.toRows)
private def box36647_15_gram583_run0 : Option (Grid 11) := box36647_15_gram583_run0Rows.map Grid.ofRows
private theorem box36647_15_gram583_run0_eq : (box36647_15_gram581_right.bind (run row36647Orientation.signs 8 0xa120a210a0989854a083a34290a1a061906191542154438260525061821085a943a8a4654265a165956461548041)) = box36647_15_gram583_run0 := by decide +kernel

private def box36647_15_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram583_run0.bind (run row36647Orientation.signs 8 0xa120a210a0989854a083a34290a1a0619061915421544382605250618210))).map Grid.toRows)
private def box36647_15_gram583_run8 : Option (Grid 11) := box36647_15_gram583_run8Rows.map Grid.ofRows
private theorem box36647_15_gram583_run8_eq : (box36647_15_gram583_run0.bind (run row36647Orientation.signs 8 0xa120a210a0989854a083a34290a1a0619061915421544382605250618210)) = box36647_15_gram583_run8 := by decide +kernel

private def box36647_15_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram583_run8.bind (run row36647Orientation.signs 7 0xa120a210a0989854a083a34290a1))).map Grid.toRows)
private def box36647_15_gram583_run16 : Option (Grid 11) := box36647_15_gram583_run16Rows.map Grid.ofRows
private theorem box36647_15_gram583_run16_eq : (box36647_15_gram583_run8.bind (run row36647Orientation.signs 7 0xa120a210a0989854a083a34290a1)) = box36647_15_gram583_run16 := by decide +kernel

private theorem box36647_15_gram583_run : box36647_15_gram581_right.bind (run row36647Orientation.signs 23 0xa120a210a0989854a083a34290a1a061906191542154438260525061821085a943a8a4654265a165956461548041) = box36647_15_gram583_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa120a210a0989854a083a34290a1a061906191542154438260525061821085a943a8a4654265a165956461548041 box36647_15_gram583_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a210a0989854a083a34290a1a0619061915421544382605250618210 box36647_15_gram583_run8_eq (box36647_15_gram583_run16_eq))

def box36647_15_gram583 : Tree 11 := .close 23 0xa120a210a0989854a083a34290a1a061906191542154438260525061821085a943a8a4654265a165956461548041
private theorem box36647_15_gram583_checked : box36647_15_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram581_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram583_run (by decide +kernel)

def box36647_15_gram581 : Tree 11 := .split 24 0x4051904182a99854815450614051327085a981a9985470626052a961506185a6a1659154615460525061619495649154 4 6 (-194956254764688) box36647_15_gram582 box36647_15_gram583
private theorem box36647_15_gram581_checked : box36647_15_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram580_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram581_run box36647_15_gram581_left_eq box36647_15_gram581_right_eq box36647_15_gram582_checked box36647_15_gram583_checked

private def box36647_15_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram580_right.bind (run row36647Orientation.signs 8 0x8041405150616052504140818041815485a9985485a9a961904181a9a16598546154a961405185a6619491549564))).map Grid.toRows)
private def box36647_15_gram584_run0 : Option (Grid 11) := box36647_15_gram584_run0Rows.map Grid.ofRows
private theorem box36647_15_gram584_run0_eq : (box36647_15_gram580_right.bind (run row36647Orientation.signs 8 0x8041405150616052504140818041815485a9985485a9a961904181a9a16598546154a961405185a6619491549564)) = box36647_15_gram584_run0 := by decide +kernel

private def box36647_15_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram584_run0.bind (run row36647Orientation.signs 8 0x8041405150616052504140818041815485a9985485a9a961904181a9a165))).map Grid.toRows)
private def box36647_15_gram584_run8 : Option (Grid 11) := box36647_15_gram584_run8Rows.map Grid.ofRows
private theorem box36647_15_gram584_run8_eq : (box36647_15_gram584_run0.bind (run row36647Orientation.signs 8 0x8041405150616052504140818041815485a9985485a9a961904181a9a165)) = box36647_15_gram584_run8 := by decide +kernel

private def box36647_15_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram584_run8.bind (run row36647Orientation.signs 7 0x8041405150616052504140818041))).map Grid.toRows)
private def box36647_15_gram584_run16 : Option (Grid 11) := box36647_15_gram584_run16Rows.map Grid.ofRows
private theorem box36647_15_gram584_run16_eq : (box36647_15_gram584_run8.bind (run row36647Orientation.signs 7 0x8041405150616052504140818041)) = box36647_15_gram584_run16 := by decide +kernel

private theorem box36647_15_gram584_run : box36647_15_gram580_right.bind (run row36647Orientation.signs 23 0x8041405150616052504140818041815485a9985485a9a961904181a9a16598546154a961405185a6619491549564) = box36647_15_gram584_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x8041405150616052504140818041815485a9985485a9a961904181a9a16598546154a961405185a6619491549564 box36647_15_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x8041405150616052504140818041815485a9985485a9a961904181a9a165 box36647_15_gram584_run8_eq (box36647_15_gram584_run16_eq))

private def box36647_15_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram584_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram584_left : Option (Grid 11) := box36647_15_gram584_leftRows.map Grid.ofRows
private theorem box36647_15_gram584_left_eq : splitChild? row36647Orientation.signs box36647_15_gram584_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram584_left := by decide +kernel

private def box36647_15_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram584_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram584_right : Option (Grid 11) := box36647_15_gram584_rightRows.map Grid.ofRows
private theorem box36647_15_gram584_right_eq : splitChild? row36647Orientation.signs box36647_15_gram584_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram584_right := by decide +kernel

private def box36647_15_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram584_left.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a942a67496a4654265a165956476546154))).map Grid.toRows)
private def box36647_15_gram585_run0 : Option (Grid 11) := box36647_15_gram585_run0Rows.map Grid.ofRows
private theorem box36647_15_gram585_run0_eq : (box36647_15_gram584_left.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a942a67496a4654265a165956476546154)) = box36647_15_gram585_run0 := by decide +kernel

private def box36647_15_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram585_run0.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a9))).map Grid.toRows)
private def box36647_15_gram585_run8 : Option (Grid 11) := box36647_15_gram585_run8Rows.map Grid.ofRows
private theorem box36647_15_gram585_run8_eq : (box36647_15_gram585_run0.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a9)) = box36647_15_gram585_run8 := by decide +kernel

private def box36647_15_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram585_run8.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296))).map Grid.toRows)
private def box36647_15_gram585_run16 : Option (Grid 11) := box36647_15_gram585_run16Rows.map Grid.ofRows
private theorem box36647_15_gram585_run16_eq : (box36647_15_gram585_run8.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296)) = box36647_15_gram585_run16 := by decide +kernel

private def box36647_15_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram585_run16.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a09840859854215480549562906260525042))).map Grid.toRows)
private def box36647_15_gram585_run24 : Option (Grid 11) := box36647_15_gram585_run24Rows.map Grid.ofRows
private theorem box36647_15_gram585_run24_eq : (box36647_15_gram585_run16.bind (run row36647Orientation.signs 8 0x402142a021a0a460a12040a8a09840859854215480549562906260525042)) = box36647_15_gram585_run24 := by decide +kernel

private def box36647_15_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram585_run24.bind (run row36647Orientation.signs 7 0x402142a021a0a460a12040a8a098))).map Grid.toRows)
private def box36647_15_gram585_run32 : Option (Grid 11) := box36647_15_gram585_run32Rows.map Grid.ofRows
private theorem box36647_15_gram585_run32_eq : (box36647_15_gram585_run24.bind (run row36647Orientation.signs 7 0x402142a021a0a460a12040a8a098)) = box36647_15_gram585_run32 := by decide +kernel

private theorem box36647_15_gram585_run : box36647_15_gram584_left.bind (run row36647Orientation.signs 39 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a942a67496a4654265a165956476546154) = box36647_15_gram585_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a942a67496a4654265a165956476546154 box36647_15_gram585_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a9 box36647_15_gram585_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296 box36647_15_gram585_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x402142a021a0a460a12040a8a09840859854215480549562906260525042 box36647_15_gram585_run24_eq (box36647_15_gram585_run32_eq))))

def box36647_15_gram585 : Tree 11 := .close 39 0x402142a021a0a460a12040a8a0984085985421548054956290626052504290a14081a961a061812085a982a94296927650849854765492549154a96185a942a67496a4654265a165956476546154
private theorem box36647_15_gram585_checked : box36647_15_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram584_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram585_run (by decide +kernel)

private def box36647_15_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram584_right.bind (run row36647Orientation.signs 8 0x542040a840855084405185a9a961a0615061a4654265a16595646154))).map Grid.toRows)
private def box36647_15_gram586_run0 : Option (Grid 11) := box36647_15_gram586_run0Rows.map Grid.ofRows
private theorem box36647_15_gram586_run0_eq : (box36647_15_gram584_right.bind (run row36647Orientation.signs 8 0x542040a840855084405185a9a961a0615061a4654265a16595646154)) = box36647_15_gram586_run0 := by decide +kernel

private def box36647_15_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram586_run0.bind (run row36647Orientation.signs 6 0x542040a840855084405185a9))).map Grid.toRows)
private def box36647_15_gram586_run8 : Option (Grid 11) := box36647_15_gram586_run8Rows.map Grid.ofRows
private theorem box36647_15_gram586_run8_eq : (box36647_15_gram586_run0.bind (run row36647Orientation.signs 6 0x542040a840855084405185a9)) = box36647_15_gram586_run8 := by decide +kernel

private theorem box36647_15_gram586_run : box36647_15_gram584_right.bind (run row36647Orientation.signs 14 0x542040a840855084405185a9a961a0615061a4654265a16595646154) = box36647_15_gram586_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x542040a840855084405185a9a961a0615061a4654265a16595646154 box36647_15_gram586_run0_eq (box36647_15_gram586_run8_eq)

def box36647_15_gram586 : Tree 11 := .close 14 0x542040a840855084405185a9a961a0615061a4654265a16595646154
private theorem box36647_15_gram586_checked : box36647_15_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram584_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram586_run (by decide +kernel)

def box36647_15_gram584 : Tree 11 := .split 23 0x8041405150616052504140818041815485a9985485a9a961904181a9a16598546154a961405185a6619491549564 4 6 (-194956254764688) box36647_15_gram585 box36647_15_gram586
private theorem box36647_15_gram584_checked : box36647_15_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram580_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram584_run box36647_15_gram584_left_eq box36647_15_gram584_right_eq box36647_15_gram585_checked box36647_15_gram586_checked

def box36647_15_gram580 : Tree 11 := .split 9 0x2165a062605221a66194a9649154a2659564 4 5 (35333929003348) box36647_15_gram581 box36647_15_gram584
private theorem box36647_15_gram580_checked : box36647_15_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram572_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram580_run box36647_15_gram580_left_eq box36647_15_gram580_right_eq box36647_15_gram581_checked box36647_15_gram584_checked

def box36647_15_gram572 : Tree 11 := .split 6 0x6194915482a642a686949564 5 6 (139702372770378) box36647_15_gram573 box36647_15_gram580
private theorem box36647_15_gram572_checked : box36647_15_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram571_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram572_run box36647_15_gram572_left_eq box36647_15_gram572_right_eq box36647_15_gram573_checked box36647_15_gram580_checked

private def box36647_15_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram571_right.bind (run row36647Orientation.signs 8 0xa05250612165615221a66194a964915498649564))).map Grid.toRows)
private def box36647_15_gram587_run0 : Option (Grid 11) := box36647_15_gram587_run0Rows.map Grid.ofRows
private theorem box36647_15_gram587_run0_eq : (box36647_15_gram571_right.bind (run row36647Orientation.signs 8 0xa05250612165615221a66194a964915498649564)) = box36647_15_gram587_run0 := by decide +kernel

private def box36647_15_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram587_run0.bind (run row36647Orientation.signs 2 0xa0525061))).map Grid.toRows)
private def box36647_15_gram587_run8 : Option (Grid 11) := box36647_15_gram587_run8Rows.map Grid.ofRows
private theorem box36647_15_gram587_run8_eq : (box36647_15_gram587_run0.bind (run row36647Orientation.signs 2 0xa0525061)) = box36647_15_gram587_run8 := by decide +kernel

private theorem box36647_15_gram587_run : box36647_15_gram571_right.bind (run row36647Orientation.signs 10 0xa05250612165615221a66194a964915498649564) = box36647_15_gram587_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa05250612165615221a66194a964915498649564 box36647_15_gram587_run0_eq (box36647_15_gram587_run8_eq)

private def box36647_15_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram587_run8 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram587_left : Option (Grid 11) := box36647_15_gram587_leftRows.map Grid.ofRows
private theorem box36647_15_gram587_left_eq : splitChild? row36647Orientation.signs box36647_15_gram587_run8 0 0 5 6 (139702372770378) false = box36647_15_gram587_left := by decide +kernel

private def box36647_15_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram587_run8 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram587_right : Option (Grid 11) := box36647_15_gram587_rightRows.map Grid.ofRows
private theorem box36647_15_gram587_right_eq : splitChild? row36647Orientation.signs box36647_15_gram587_run8 0 0 5 6 (139702372770378) true = box36647_15_gram587_right := by decide +kernel

private def box36647_15_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram587_left.bind (run row36647Orientation.signs 7 0x60525021a465a265216561546152))).map Grid.toRows)
private def box36647_15_gram588_run0 : Option (Grid 11) := box36647_15_gram588_run0Rows.map Grid.ofRows
private theorem box36647_15_gram588_run0_eq : (box36647_15_gram587_left.bind (run row36647Orientation.signs 7 0x60525021a465a265216561546152)) = box36647_15_gram588_run0 := by decide +kernel

private theorem box36647_15_gram588_run : box36647_15_gram587_left.bind (run row36647Orientation.signs 7 0x60525021a465a265216561546152) = box36647_15_gram588_run0 :=
  box36647_15_gram588_run0_eq

private def box36647_15_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram588_run0 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram588_left : Option (Grid 11) := box36647_15_gram588_leftRows.map Grid.ofRows
private theorem box36647_15_gram588_left_eq : splitChild? row36647Orientation.signs box36647_15_gram588_run0 0 0 4 5 (35333929003348) false = box36647_15_gram588_left := by decide +kernel

private def box36647_15_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram588_run0 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram588_right : Option (Grid 11) := box36647_15_gram588_rightRows.map Grid.ofRows
private theorem box36647_15_gram588_right_eq : splitChild? row36647Orientation.signs box36647_15_gram588_run0 0 0 4 5 (35333929003348) true = box36647_15_gram588_right := by decide +kernel

private def box36647_15_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram588_left.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a4654265a165216595648154615442514051))).map Grid.toRows)
private def box36647_15_gram589_run0 : Option (Grid 11) := box36647_15_gram589_run0Rows.map Grid.ofRows
private theorem box36647_15_gram589_run0_eq : (box36647_15_gram588_left.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a4654265a165216595648154615442514051)) = box36647_15_gram589_run0 := by decide +kernel

private def box36647_15_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run0.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a465))).map Grid.toRows)
private def box36647_15_gram589_run8 : Option (Grid 11) := box36647_15_gram589_run8Rows.map Grid.ofRows
private theorem box36647_15_gram589_run8_eq : (box36647_15_gram589_run0.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a465)) = box36647_15_gram589_run8 := by decide +kernel

private def box36647_15_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run8.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a4925472549154))).map Grid.toRows)
private def box36647_15_gram589_run16 : Option (Grid 11) := box36647_15_gram589_run16Rows.map Grid.ofRows
private theorem box36647_15_gram589_run16_eq : (box36647_15_gram589_run8.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a4925472549154)) = box36647_15_gram589_run16 := by decide +kernel

private def box36647_15_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run16.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021))).map Grid.toRows)
private def box36647_15_gram589_run24 : Option (Grid 11) := box36647_15_gram589_run24Rows.map Grid.ofRows
private theorem box36647_15_gram589_run24_eq : (box36647_15_gram589_run16.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021)) = box36647_15_gram589_run24 := by decide +kernel

private def box36647_15_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run24.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041))).map Grid.toRows)
private def box36647_15_gram589_run32 : Option (Grid 11) := box36647_15_gram589_run32Rows.map Grid.ofRows
private theorem box36647_15_gram589_run32_eq : (box36647_15_gram589_run24.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041)) = box36647_15_gram589_run32 := by decide +kernel

private def box36647_15_gram589_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run32.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a342))).map Grid.toRows)
private def box36647_15_gram589_run40 : Option (Grid 11) := box36647_15_gram589_run40Rows.map Grid.ofRows
private theorem box36647_15_gram589_run40_eq : (box36647_15_gram589_run32.bind (run row36647Orientation.signs 8 0xa054a482823032103274725431545342743243a8a342)) = box36647_15_gram589_run40 := by decide +kernel

private def box36647_15_gram589_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram589_run40.bind (run row36647Orientation.signs 3 0xa054a4828230))).map Grid.toRows)
private def box36647_15_gram589_run48 : Option (Grid 11) := box36647_15_gram589_run48Rows.map Grid.ofRows
private theorem box36647_15_gram589_run48_eq : (box36647_15_gram589_run40.bind (run row36647Orientation.signs 3 0xa054a4828230)) = box36647_15_gram589_run48 := by decide +kernel

private theorem box36647_15_gram589_run : box36647_15_gram588_left.bind (run row36647Orientation.signs 51 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a4654265a165216595648154615442514051) = box36647_15_gram589_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a4654265a165216595648154615442514051 box36647_15_gram589_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a465 box36647_15_gram589_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a4925472549154 box36647_15_gram589_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021 box36647_15_gram589_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041 box36647_15_gram589_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa054a482823032103274725431545342743243a8a342 box36647_15_gram589_run40_eq (box36647_15_gram589_run48_eq))))))

def box36647_15_gram589 : Tree 11 := .close 51 0xa054a482823032103274725431545342743243a8a34243823270821082a99854708387428041821082a981a68654a961405180415021821043a885a681a686a49254725491542154a45240518041502181a67495a4654265a165216595648154615442514051
private theorem box36647_15_gram589_checked : box36647_15_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram588_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram589_run (by decide +kernel)

private def box36647_15_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram588_right.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265a16586a4956491546154605250614251))).map Grid.toRows)
private def box36647_15_gram590_run0 : Option (Grid 11) := box36647_15_gram590_run0Rows.map Grid.ofRows
private theorem box36647_15_gram590_run0_eq : (box36647_15_gram588_right.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265a16586a4956491546154605250614251)) = box36647_15_gram590_run0 := by decide +kernel

private def box36647_15_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram590_run0.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265))).map Grid.toRows)
private def box36647_15_gram590_run8 : Option (Grid 11) := box36647_15_gram590_run8Rows.map Grid.ofRows
private theorem box36647_15_gram590_run8_eq : (box36647_15_gram590_run0.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265)) = box36647_15_gram590_run8 := by decide +kernel

private def box36647_15_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram590_run8.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a998549154))).map Grid.toRows)
private def box36647_15_gram590_run16 : Option (Grid 11) := box36647_15_gram590_run16Rows.map Grid.ofRows
private theorem box36647_15_gram590_run16_eq : (box36647_15_gram590_run8.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a998549154)) = box36647_15_gram590_run16 := by decide +kernel

private def box36647_15_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram590_run16.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a998548154))).map Grid.toRows)
private def box36647_15_gram590_run24 : Option (Grid 11) := box36647_15_gram590_run24Rows.map Grid.ofRows
private theorem box36647_15_gram590_run24_eq : (box36647_15_gram590_run16.bind (run row36647Orientation.signs 8 0x1084815440818041814085a940a898548154a0614051804185a998548154)) = box36647_15_gram590_run24 := by decide +kernel

private def box36647_15_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram590_run24.bind (run row36647Orientation.signs 7 0x1084815440818041814085a940a8))).map Grid.toRows)
private def box36647_15_gram590_run32 : Option (Grid 11) := box36647_15_gram590_run32Rows.map Grid.ofRows
private theorem box36647_15_gram590_run32_eq : (box36647_15_gram590_run24.bind (run row36647Orientation.signs 7 0x1084815440818041814085a940a8)) = box36647_15_gram590_run32 := by decide +kernel

private theorem box36647_15_gram590_run : box36647_15_gram588_right.bind (run row36647Orientation.signs 39 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265a16586a4956491546154605250614251) = box36647_15_gram590_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265a16586a4956491546154605250614251 box36647_15_gram590_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265 box36647_15_gram590_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a998549154 box36647_15_gram590_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x1084815440818041814085a940a898548154a0614051804185a998548154 box36647_15_gram590_run24_eq (box36647_15_gram590_run32_eq))))

def box36647_15_gram590 : Tree 11 := .close 39 0x1084815440818041814085a940a898548154a0614051804185a9985481546052a96150614051502185a9985491542154a4526052a961506185a681a64265a16586a4956491546154605250614251
private theorem box36647_15_gram590_checked : box36647_15_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram588_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram590_run (by decide +kernel)

def box36647_15_gram588 : Tree 11 := .split 7 0x60525021a465a265216561546152 4 5 (35333929003348) box36647_15_gram589 box36647_15_gram590
private theorem box36647_15_gram588_checked : box36647_15_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram587_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram588_run box36647_15_gram588_left_eq box36647_15_gram588_right_eq box36647_15_gram589_checked box36647_15_gram590_checked

private def box36647_15_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram587_right.bind (run row36647Orientation.signs 8 0x6052a961506161526052904121656154506140516194915485a6a2659564))).map Grid.toRows)
private def box36647_15_gram591_run0 : Option (Grid 11) := box36647_15_gram591_run0Rows.map Grid.ofRows
private theorem box36647_15_gram591_run0_eq : (box36647_15_gram587_right.bind (run row36647Orientation.signs 8 0x6052a961506161526052904121656154506140516194915485a6a2659564)) = box36647_15_gram591_run0 := by decide +kernel

private def box36647_15_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram591_run0.bind (run row36647Orientation.signs 7 0x6052a96150616152605290412165))).map Grid.toRows)
private def box36647_15_gram591_run8 : Option (Grid 11) := box36647_15_gram591_run8Rows.map Grid.ofRows
private theorem box36647_15_gram591_run8_eq : (box36647_15_gram591_run0.bind (run row36647Orientation.signs 7 0x6052a96150616152605290412165)) = box36647_15_gram591_run8 := by decide +kernel

private theorem box36647_15_gram591_run : box36647_15_gram587_right.bind (run row36647Orientation.signs 15 0x6052a961506161526052904121656154506140516194915485a6a2659564) = box36647_15_gram591_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6052a961506161526052904121656154506140516194915485a6a2659564 box36647_15_gram591_run0_eq (box36647_15_gram591_run8_eq)

private def box36647_15_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram591_run8 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram591_left : Option (Grid 11) := box36647_15_gram591_leftRows.map Grid.ofRows
private theorem box36647_15_gram591_left_eq : splitChild? row36647Orientation.signs box36647_15_gram591_run8 0 0 4 5 (35333929003348) false = box36647_15_gram591_left := by decide +kernel

private def box36647_15_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram591_run8 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram591_right : Option (Grid 11) := box36647_15_gram591_rightRows.map Grid.ofRows
private theorem box36647_15_gram591_right_eq : splitChild? row36647Orientation.signs box36647_15_gram591_run8 0 0 4 5 (35333929003348) true = box36647_15_gram591_right := by decide +kernel

private def box36647_15_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram591_left.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265a1652165956491548154615442514051))).map Grid.toRows)
private def box36647_15_gram592_run0 : Option (Grid 11) := box36647_15_gram592_run0Rows.map Grid.ofRows
private theorem box36647_15_gram592_run0_eq : (box36647_15_gram591_left.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265a1652165956491548154615442514051)) = box36647_15_gram592_run0 := by decide +kernel

private def box36647_15_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265))).map Grid.toRows)
private def box36647_15_gram592_run8 : Option (Grid 11) := box36647_15_gram592_run8Rows.map Grid.ofRows
private theorem box36647_15_gram592_run8_eq : (box36647_15_gram592_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265)) = box36647_15_gram592_run8 := by decide +kernel

private def box36647_15_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run8.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a961))).map Grid.toRows)
private def box36647_15_gram592_run16 : Option (Grid 11) := box36647_15_gram592_run16Rows.map Grid.ofRows
private theorem box36647_15_gram592_run16_eq : (box36647_15_gram592_run8.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a961)) = box36647_15_gram592_run16 := by decide +kernel

private def box36647_15_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run16.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a1659854))).map Grid.toRows)
private def box36647_15_gram592_run24 : Option (Grid 11) := box36647_15_gram592_run24Rows.map Grid.ofRows
private theorem box36647_15_gram592_run24_eq : (box36647_15_gram592_run16.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a1659854)) = box36647_15_gram592_run24 := by decide +kernel

private def box36647_15_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run24.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a0619061))).map Grid.toRows)
private def box36647_15_gram592_run32 : Option (Grid 11) := box36647_15_gram592_run32Rows.map Grid.ofRows
private theorem box36647_15_gram592_run32_eq : (box36647_15_gram592_run24.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a0619061)) = box36647_15_gram592_run32 := by decide +kernel

private def box36647_15_gram592_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run32.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8))).map Grid.toRows)
private def box36647_15_gram592_run40 : Option (Grid 11) := box36647_15_gram592_run40Rows.map Grid.ofRows
private theorem box36647_15_gram592_run40_eq : (box36647_15_gram592_run32.bind (run row36647Orientation.signs 8 0x914090a840a89854a06180418120821085a982a980a990a8)) = box36647_15_gram592_run40 := by decide +kernel

private def box36647_15_gram592_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram592_run40.bind (run row36647Orientation.signs 4 0x914090a840a89854))).map Grid.toRows)
private def box36647_15_gram592_run48 : Option (Grid 11) := box36647_15_gram592_run48Rows.map Grid.ofRows
private theorem box36647_15_gram592_run48_eq : (box36647_15_gram592_run40.bind (run row36647Orientation.signs 4 0x914090a840a89854)) = box36647_15_gram592_run48 := by decide +kernel

private theorem box36647_15_gram592_run : box36647_15_gram591_left.bind (run row36647Orientation.signs 52 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265a1652165956491548154615442514051) = box36647_15_gram592_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265a1652165956491548154615442514051 box36647_15_gram592_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265 box36647_15_gram592_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a961 box36647_15_gram592_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a1659854 box36647_15_gram592_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a0619061 box36647_15_gram592_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x914090a840a89854a06180418120821085a982a980a990a8 box36647_15_gram592_run40_eq (box36647_15_gram592_run48_eq))))))

def box36647_15_gram592 : Tree 11 := .close 52 0x914090a840a89854a06180418120821085a982a980a990a8a16598546152605290a1a961a061906150614051821085a981a99276a16598547654925491542154a45261526052a96150619041804185a981a97495a4654265a1652165956491548154615442514051
private theorem box36647_15_gram592_checked : box36647_15_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram591_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram592_run (by decide +kernel)

private def box36647_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram591_right.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a16595649854635491546154905442514051))).map Grid.toRows)
private def box36647_15_gram593_run0 : Option (Grid 11) := box36647_15_gram593_run0Rows.map Grid.ofRows
private theorem box36647_15_gram593_run0_eq : (box36647_15_gram591_right.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a16595649854635491546154905442514051)) = box36647_15_gram593_run0 := by decide +kernel

private def box36647_15_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run0.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a165))).map Grid.toRows)
private def box36647_15_gram593_run8 : Option (Grid 11) := box36647_15_gram593_run8Rows.map Grid.ofRows
private theorem box36647_15_gram593_run8_eq : (box36647_15_gram593_run0.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a165)) = box36647_15_gram593_run8 := by decide +kernel

private def box36647_15_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run8.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961))).map Grid.toRows)
private def box36647_15_gram593_run16 : Option (Grid 11) := box36647_15_gram593_run16Rows.map Grid.ofRows
private theorem box36647_15_gram593_run16_eq : (box36647_15_gram593_run8.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961)) = box36647_15_gram593_run16 := by decide +kernel

private def box36647_15_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run16.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a06150617651804132708210))).map Grid.toRows)
private def box36647_15_gram593_run24 : Option (Grid 11) := box36647_15_gram593_run24Rows.map Grid.ofRows
private theorem box36647_15_gram593_run24_eq : (box36647_15_gram593_run16.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a06150617651804132708210)) = box36647_15_gram593_run24 := by decide +kernel

private def box36647_15_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run24.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a342))).map Grid.toRows)
private def box36647_15_gram593_run32 : Option (Grid 11) := box36647_15_gram593_run32Rows.map Grid.ofRows
private theorem box36647_15_gram593_run32_eq : (box36647_15_gram593_run24.bind (run row36647Orientation.signs 8 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a342)) = box36647_15_gram593_run32 := by decide +kernel

private def box36647_15_gram593_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run32.bind (run row36647Orientation.signs 8 0x542040a84085508450424081405180418120))).map Grid.toRows)
private def box36647_15_gram593_run40 : Option (Grid 11) := box36647_15_gram593_run40Rows.map Grid.ofRows
private theorem box36647_15_gram593_run40_eq : (box36647_15_gram593_run32.bind (run row36647Orientation.signs 8 0x542040a84085508450424081405180418120)) = box36647_15_gram593_run40 := by decide +kernel

private def box36647_15_gram593_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram593_run40.bind (run row36647Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36647_15_gram593_run48 : Option (Grid 11) := box36647_15_gram593_run48Rows.map Grid.ofRows
private theorem box36647_15_gram593_run48_eq : (box36647_15_gram593_run40.bind (run row36647Orientation.signs 1 0x5420)) = box36647_15_gram593_run48 := by decide +kernel

private theorem box36647_15_gram593_run : box36647_15_gram591_right.bind (run row36647Orientation.signs 49 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a16595649854635491546154905442514051) = box36647_15_gram593_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a16595649854635491546154905442514051 box36647_15_gram593_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a165 box36647_15_gram593_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961 box36647_15_gram593_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a06150617651804132708210 box36647_15_gram593_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a342 box36647_15_gram593_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x542040a84085508450424081405180418120 box36647_15_gram593_run40_eq (box36647_15_gram593_run48_eq))))))

def box36647_15_gram593 : Tree 11 := .close 49 0x542040a8408550845042408140518041812085a982a980a990a892769854a083a34290a1a961a0615061765180413270821085a943a89254915481547062a452a961a3618041312085a981a9a4654265a16595649854635491546154905442514051
private theorem box36647_15_gram593_checked : box36647_15_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram591_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram593_run (by decide +kernel)

def box36647_15_gram591 : Tree 11 := .split 15 0x6052a961506161526052904121656154506140516194915485a6a2659564 4 5 (35333929003348) box36647_15_gram592 box36647_15_gram593
private theorem box36647_15_gram591_checked : box36647_15_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram587_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram591_run box36647_15_gram591_left_eq box36647_15_gram591_right_eq box36647_15_gram592_checked box36647_15_gram593_checked

def box36647_15_gram587 : Tree 11 := .split 10 0xa05250612165615221a66194a964915498649564 5 6 (139702372770378) box36647_15_gram588 box36647_15_gram591
private theorem box36647_15_gram587_checked : box36647_15_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram571_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram587_run box36647_15_gram587_left_eq box36647_15_gram587_right_eq box36647_15_gram588_checked box36647_15_gram591_checked

def box36647_15_gram571 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram572 box36647_15_gram587
theorem box36647_15_gram571_checked : box36647_15_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram570_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram571_run box36647_15_gram571_left_eq box36647_15_gram571_right_eq box36647_15_gram572_checked box36647_15_gram587_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
