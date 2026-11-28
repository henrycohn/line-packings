module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box28422_0_start : Option (Grid 12) := box28422_0_startRows.map Grid.ofRows
private theorem box28422_0_start_eq : (some (angleStart row28422Pattern row28422Cuts (203787883138514, 204157319045446))) = box28422_0_start := by decide +kernel

private def box28422_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_start.bind (run row28422Orientation.signs 8 0x213032108541213054a3a04395319031))).map Grid.toRows)
private def box28422_0_gram0_run0 : Option (Grid 12) := box28422_0_gram0_run0Rows.map Grid.ofRows
private theorem box28422_0_gram0_run0_eq : (box28422_0_start.bind (run row28422Orientation.signs 8 0x213032108541213054a3a04395319031)) = box28422_0_gram0_run0 := by decide +kernel

private theorem box28422_0_gram0_run : box28422_0_start.bind (run row28422Orientation.signs 8 0x213032108541213054a3a04395319031) = box28422_0_gram0_run0 :=
  box28422_0_gram0_run0_eq

private def box28422_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box28422_0_gram0_left : Option (Grid 12) := box28422_0_gram0_leftRows.map Grid.ofRows
private theorem box28422_0_gram0_left_eq : splitChild? row28422Orientation.signs box28422_0_gram0_run0 0 0 0 7 (108883598559678) false = box28422_0_gram0_left := by decide +kernel

private def box28422_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box28422_0_gram0_right : Option (Grid 12) := box28422_0_gram0_rightRows.map Grid.ofRows
private theorem box28422_0_gram0_right_eq : splitChild? row28422Orientation.signs box28422_0_gram0_run0 0 0 0 7 (108883598559678) true = box28422_0_gram0_right := by decide +kernel

private def box28422_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120))).map Grid.toRows)
private def box28422_0_gram1_run0 : Option (Grid 12) := box28422_0_gram1_run0Rows.map Grid.ofRows
private theorem box28422_0_gram1_run0_eq : (box28422_0_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120)) = box28422_0_gram1_run0 := by decide +kernel

private theorem box28422_0_gram1_run : box28422_0_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120) = box28422_0_gram1_run0 :=
  box28422_0_gram1_run0_eq

private def box28422_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram1_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box28422_0_gram1_left : Option (Grid 12) := box28422_0_gram1_leftRows.map Grid.ofRows
private theorem box28422_0_gram1_left_eq : splitChild? row28422Orientation.signs box28422_0_gram1_run0 0 0 4 7 (-108883598559678) false = box28422_0_gram1_left := by decide +kernel

private def box28422_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram1_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box28422_0_gram1_right : Option (Grid 12) := box28422_0_gram1_rightRows.map Grid.ofRows
private theorem box28422_0_gram1_right_eq : splitChild? row28422Orientation.signs box28422_0_gram1_run0 0 0 4 7 (-108883598559678) true = box28422_0_gram1_right := by decide +kernel

private def box28422_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram1_left.bind (run row28422Orientation.signs 7 0x97a0a94097a4a094a974a9709740))).map Grid.toRows)
private def box28422_0_gram2_run0 : Option (Grid 12) := box28422_0_gram2_run0Rows.map Grid.ofRows
private theorem box28422_0_gram2_run0_eq : (box28422_0_gram1_left.bind (run row28422Orientation.signs 7 0x97a0a94097a4a094a974a9709740)) = box28422_0_gram2_run0 := by decide +kernel

private theorem box28422_0_gram2_run : box28422_0_gram1_left.bind (run row28422Orientation.signs 7 0x97a0a94097a4a094a974a9709740) = box28422_0_gram2_run0 :=
  box28422_0_gram2_run0_eq

def box28422_0_gram2 : Tree 12 := .close 7 0x97a0a94097a4a094a974a9709740
private theorem box28422_0_gram2_checked : box28422_0_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram2_run (by decide +kernel)

private def box28422_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram1_right.bind (run row28422Orientation.signs 10 0xa920a287a893a2918291219092707084a9749740))).map Grid.toRows)
private def box28422_0_gram3_run0 : Option (Grid 12) := box28422_0_gram3_run0Rows.map Grid.ofRows
private theorem box28422_0_gram3_run0_eq : (box28422_0_gram1_right.bind (run row28422Orientation.signs 10 0xa920a287a893a2918291219092707084a9749740)) = box28422_0_gram3_run0 := by decide +kernel

private theorem box28422_0_gram3_run : box28422_0_gram1_right.bind (run row28422Orientation.signs 10 0xa920a287a893a2918291219092707084a9749740) = box28422_0_gram3_run0 :=
  box28422_0_gram3_run0_eq

def box28422_0_gram3 : Tree 12 := .close 10 0xa920a287a893a2918291219092707084a9749740
private theorem box28422_0_gram3_checked : box28422_0_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_0_gram3_run (by decide +kernel)

def box28422_0_gram1 : Tree 12 := .split 3 0xa07297817120 4 7 (-108883598559678) box28422_0_gram2 box28422_0_gram3
private theorem box28422_0_gram1_checked : box28422_0_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_0_gram1_run box28422_0_gram1_left_eq box28422_0_gram1_right_eq box28422_0_gram2_checked box28422_0_gram3_checked

private theorem box28422_0_gram4_run : box28422_0_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_0_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_0_gram0_right

private def box28422_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram0_right 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box28422_0_gram4_left : Option (Grid 12) := box28422_0_gram4_leftRows.map Grid.ofRows
private theorem box28422_0_gram4_left_eq : splitChild? row28422Orientation.signs box28422_0_gram0_right 0 0 4 7 (-108883598559678) false = box28422_0_gram4_left := by decide +kernel

private def box28422_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram0_right 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box28422_0_gram4_right : Option (Grid 12) := box28422_0_gram4_rightRows.map Grid.ofRows
private theorem box28422_0_gram4_right_eq : splitChild? row28422Orientation.signs box28422_0_gram0_right 0 0 4 7 (-108883598559678) true = box28422_0_gram4_right := by decide +kernel

private def box28422_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_0_gram5_run0 : Option (Grid 12) := box28422_0_gram5_run0Rows.map Grid.ofRows
private theorem box28422_0_gram5_run0_eq : (box28422_0_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_0_gram5_run0 := by decide +kernel

private theorem box28422_0_gram5_run : box28422_0_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_0_gram5_run0 :=
  box28422_0_gram5_run0_eq

private def box28422_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram5_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box28422_0_gram5_left : Option (Grid 12) := box28422_0_gram5_leftRows.map Grid.ofRows
private theorem box28422_0_gram5_left_eq : splitChild? row28422Orientation.signs box28422_0_gram5_run0 0 0 0 7 (156520458802562) false = box28422_0_gram5_left := by decide +kernel

private def box28422_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram5_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box28422_0_gram5_right : Option (Grid 12) := box28422_0_gram5_rightRows.map Grid.ofRows
private theorem box28422_0_gram5_right_eq : splitChild? row28422Orientation.signs box28422_0_gram5_run0 0 0 0 7 (156520458802562) true = box28422_0_gram5_right := by decide +kernel

private def box28422_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130))).map Grid.toRows)
private def box28422_0_gram6_run0 : Option (Grid 12) := box28422_0_gram6_run0Rows.map Grid.ofRows
private theorem box28422_0_gram6_run0_eq : (box28422_0_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130)) = box28422_0_gram6_run0 := by decide +kernel

private theorem box28422_0_gram6_run : box28422_0_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130) = box28422_0_gram6_run0 :=
  box28422_0_gram6_run0_eq

private def box28422_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram6_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box28422_0_gram6_left : Option (Grid 12) := box28422_0_gram6_leftRows.map Grid.ofRows
private theorem box28422_0_gram6_left_eq : splitChild? row28422Orientation.signs box28422_0_gram6_run0 0 0 4 7 (-156520458802562) false = box28422_0_gram6_left := by decide +kernel

private def box28422_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram6_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box28422_0_gram6_right : Option (Grid 12) := box28422_0_gram6_rightRows.map Grid.ofRows
private theorem box28422_0_gram6_right_eq : splitChild? row28422Orientation.signs box28422_0_gram6_run0 0 0 4 7 (-156520458802562) true = box28422_0_gram6_right := by decide +kernel

private def box28422_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram6_left.bind (run row28422Orientation.signs 12 0x948797a0a940a097a087a87597a4a97475a3978171907340))).map Grid.toRows)
private def box28422_0_gram7_run0 : Option (Grid 12) := box28422_0_gram7_run0Rows.map Grid.ofRows
private theorem box28422_0_gram7_run0_eq : (box28422_0_gram6_left.bind (run row28422Orientation.signs 12 0x948797a0a940a097a087a87597a4a97475a3978171907340)) = box28422_0_gram7_run0 := by decide +kernel

private theorem box28422_0_gram7_run : box28422_0_gram6_left.bind (run row28422Orientation.signs 12 0x948797a0a940a097a087a87597a4a97475a3978171907340) = box28422_0_gram7_run0 :=
  box28422_0_gram7_run0_eq

def box28422_0_gram7 : Tree 12 := .close 12 0x948797a0a940a097a087a87597a4a97475a3978171907340
private theorem box28422_0_gram7_checked : box28422_0_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram7_run (by decide +kernel)

private def box28422_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram6_right.bind (run row28422Orientation.signs 5 0x71a4a194a974a9709740))).map Grid.toRows)
private def box28422_0_gram8_run0 : Option (Grid 12) := box28422_0_gram8_run0Rows.map Grid.ofRows
private theorem box28422_0_gram8_run0_eq : (box28422_0_gram6_right.bind (run row28422Orientation.signs 5 0x71a4a194a974a9709740)) = box28422_0_gram8_run0 := by decide +kernel

private theorem box28422_0_gram8_run : box28422_0_gram6_right.bind (run row28422Orientation.signs 5 0x71a4a194a974a9709740) = box28422_0_gram8_run0 :=
  box28422_0_gram8_run0_eq

def box28422_0_gram8 : Tree 12 := .close 5 0x71a4a194a974a9709740
private theorem box28422_0_gram8_checked : box28422_0_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_0_gram8_run (by decide +kernel)

def box28422_0_gram6 : Tree 12 := .split 4 0x9781719097817130 4 7 (-156520458802562) box28422_0_gram7 box28422_0_gram8
private theorem box28422_0_gram6_checked : box28422_0_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_0_gram6_run box28422_0_gram6_left_eq box28422_0_gram6_right_eq box28422_0_gram7_checked box28422_0_gram8_checked

private def box28422_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320))).map Grid.toRows)
private def box28422_0_gram9_run0 : Option (Grid 12) := box28422_0_gram9_run0Rows.map Grid.ofRows
private theorem box28422_0_gram9_run0_eq : (box28422_0_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320)) = box28422_0_gram9_run0 := by decide +kernel

private theorem box28422_0_gram9_run : box28422_0_gram5_right.bind (run row28422Orientation.signs 5 0x97817190978171307320) = box28422_0_gram9_run0 :=
  box28422_0_gram9_run0_eq

private def box28422_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram9_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box28422_0_gram9_left : Option (Grid 12) := box28422_0_gram9_leftRows.map Grid.ofRows
private theorem box28422_0_gram9_left_eq : splitChild? row28422Orientation.signs box28422_0_gram9_run0 0 0 4 7 (-156520458802562) false = box28422_0_gram9_left := by decide +kernel

private def box28422_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram9_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box28422_0_gram9_right : Option (Grid 12) := box28422_0_gram9_rightRows.map Grid.ofRows
private theorem box28422_0_gram9_right_eq : splitChild? row28422Orientation.signs box28422_0_gram9_run0 0 0 4 7 (-156520458802562) true = box28422_0_gram9_right := by decide +kernel

private def box28422_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram9_left.bind (run row28422Orientation.signs 32 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba7573947094718475a3a89384938193a27376926072a091b78197819871719092703270a9407340a297a197a09797a4a09470947184a97484939781987171909740))).map Grid.toRows)
private def box28422_0_gram10_run0 : Option (Grid 12) := box28422_0_gram10_run0Rows.map Grid.ofRows
private theorem box28422_0_gram10_run0_eq : (box28422_0_gram9_left.bind (run row28422Orientation.signs 32 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba7573947094718475a3a89384938193a27376926072a091b78197819871719092703270a9407340a297a197a09797a4a09470947184a97484939781987171909740)) = box28422_0_gram10_run0 := by decide +kernel

private def box28422_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram10_run0.bind (run row28422Orientation.signs 32 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba75))).map Grid.toRows)
private def box28422_0_gram10_run32 : Option (Grid 12) := box28422_0_gram10_run32Rows.map Grid.ofRows
private theorem box28422_0_gram10_run32_eq : (box28422_0_gram10_run0.bind (run row28422Orientation.signs 32 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba75)) = box28422_0_gram10_run32 := by decide +kernel

private theorem box28422_0_gram10_run : box28422_0_gram9_left.bind (run row28422Orientation.signs 64 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba7573947094718475a3a89384938193a27376926072a091b78197819871719092703270a9407340a297a197a09797a4a09470947184a97484939781987171909740) = box28422_0_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 32 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba7573947094718475a3a89384938193a27376926072a091b78197819871719092703270a9407340a297a197a09797a4a09470947184a97484939781987171909740 box28422_0_gram10_run0_eq (box28422_0_gram10_run32_eq)

def box28422_0_gram10 : Tree 12 := .close 64 0x21a7a2972197a18792b6b296a296a6b5a1b571b575a3a89365737692ba91b981b7819781b971ba5192a06390a9402130b7a8b19898a7a697a197a097b1a5ba7573947094718475a3a89384938193a27376926072a091b78197819871719092703270a9407340a297a197a09797a4a09470947184a97484939781987171909740
private theorem box28422_0_gram10_checked : box28422_0_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram10_run (by decide +kernel)

private def box28422_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram9_right.bind (run row28422Orientation.signs 30 0xa097b1a554915091a190a940a09795a3a940a0979781a940a09771a49781a041a190a940a09771a4a1949781a940a0977190a940a087a89397a4a974))).map Grid.toRows)
private def box28422_0_gram11_run0 : Option (Grid 12) := box28422_0_gram11_run0Rows.map Grid.ofRows
private theorem box28422_0_gram11_run0_eq : (box28422_0_gram9_right.bind (run row28422Orientation.signs 30 0xa097b1a554915091a190a940a09795a3a940a0979781a940a09771a49781a041a190a940a09771a4a1949781a940a0977190a940a087a89397a4a974)) = box28422_0_gram11_run0 := by decide +kernel

private theorem box28422_0_gram11_run : box28422_0_gram9_right.bind (run row28422Orientation.signs 30 0xa097b1a554915091a190a940a09795a3a940a0979781a940a09771a49781a041a190a940a09771a4a1949781a940a0977190a940a087a89397a4a974) = box28422_0_gram11_run0 :=
  box28422_0_gram11_run0_eq

private def box28422_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram11_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box28422_0_gram11_left : Option (Grid 12) := box28422_0_gram11_leftRows.map Grid.ofRows
private theorem box28422_0_gram11_left_eq : splitChild? row28422Orientation.signs box28422_0_gram11_run0 0 0 0 7 (180338888924004) false = box28422_0_gram11_left := by decide +kernel

private def box28422_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram11_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box28422_0_gram11_right : Option (Grid 12) := box28422_0_gram11_rightRows.map Grid.ofRows
private theorem box28422_0_gram11_right_eq : splitChild? row28422Orientation.signs box28422_0_gram11_run0 0 0 0 7 (180338888924004) true = box28422_0_gram11_right := by decide +kernel

private def box28422_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram11_left.bind (run row28422Orientation.signs 25 0x20a9a29792b6b29697b1b981b781b9717190927071a9b7a8b1a5a893ba90a190a940a340a097b084b481b451b051a9409740))).map Grid.toRows)
private def box28422_0_gram12_run0 : Option (Grid 12) := box28422_0_gram12_run0Rows.map Grid.ofRows
private theorem box28422_0_gram12_run0_eq : (box28422_0_gram11_left.bind (run row28422Orientation.signs 25 0x20a9a29792b6b29697b1b981b781b9717190927071a9b7a8b1a5a893ba90a190a940a340a097b084b481b451b051a9409740)) = box28422_0_gram12_run0 := by decide +kernel

private theorem box28422_0_gram12_run : box28422_0_gram11_left.bind (run row28422Orientation.signs 25 0x20a9a29792b6b29697b1b981b781b9717190927071a9b7a8b1a5a893ba90a190a940a340a097b084b481b451b051a9409740) = box28422_0_gram12_run0 :=
  box28422_0_gram12_run0_eq

def box28422_0_gram12 : Tree 12 := .close 25 0x20a9a29792b6b29697b1b981b781b9717190927071a9b7a8b1a5a893ba90a190a940a340a097b084b481b451b051a9409740
private theorem box28422_0_gram12_checked : box28422_0_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram12_run (by decide +kernel)

private def box28422_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram11_right.bind (run row28422Orientation.signs 15 0xb4519781b05154915091b1a575a495a37190a940a140a087a89373407320))).map Grid.toRows)
private def box28422_0_gram13_run0 : Option (Grid 12) := box28422_0_gram13_run0Rows.map Grid.ofRows
private theorem box28422_0_gram13_run0_eq : (box28422_0_gram11_right.bind (run row28422Orientation.signs 15 0xb4519781b05154915091b1a575a495a37190a940a140a087a89373407320)) = box28422_0_gram13_run0 := by decide +kernel

private theorem box28422_0_gram13_run : box28422_0_gram11_right.bind (run row28422Orientation.signs 15 0xb4519781b05154915091b1a575a495a37190a940a140a087a89373407320) = box28422_0_gram13_run0 :=
  box28422_0_gram13_run0_eq

private def box28422_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram13_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box28422_0_gram13_left : Option (Grid 12) := box28422_0_gram13_leftRows.map Grid.ofRows
private theorem box28422_0_gram13_left_eq : splitChild? row28422Orientation.signs box28422_0_gram13_run0 0 0 4 7 (-132702028681120) false = box28422_0_gram13_left := by decide +kernel

private def box28422_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram13_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box28422_0_gram13_right : Option (Grid 12) := box28422_0_gram13_rightRows.map Grid.ofRows
private theorem box28422_0_gram13_right_eq : splitChild? row28422Orientation.signs box28422_0_gram13_run0 0 0 4 7 (-132702028681120) true = box28422_0_gram13_right := by decide +kernel

private def box28422_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram13_left.bind (run row28422Orientation.signs 32 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271b451b05192a0a087b1a5a8935491a0915091978198719571ba90a1907190a9402130a0877184b084807475a3a8938493a27397819871b4717190327097407340))).map Grid.toRows)
private def box28422_0_gram14_run0 : Option (Grid 12) := box28422_0_gram14_run0Rows.map Grid.ofRows
private theorem box28422_0_gram14_run0_eq : (box28422_0_gram13_left.bind (run row28422Orientation.signs 32 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271b451b05192a0a087b1a5a8935491a0915091978198719571ba90a1907190a9402130a0877184b084807475a3a8938493a27397819871b4717190327097407340)) = box28422_0_gram14_run0 := by decide +kernel

private def box28422_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram14_run0.bind (run row28422Orientation.signs 28 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271))).map Grid.toRows)
private def box28422_0_gram14_run32 : Option (Grid 12) := box28422_0_gram14_run32Rows.map Grid.ofRows
private theorem box28422_0_gram14_run32_eq : (box28422_0_gram14_run0.bind (run row28422Orientation.signs 28 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271)) = box28422_0_gram14_run32 := by decide +kernel

private theorem box28422_0_gram14_run : box28422_0_gram13_left.bind (run row28422Orientation.signs 60 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271b451b05192a0a087b1a5a8935491a0915091978198719571ba90a1907190a9402130a0877184b084807475a3a8938493a27397819871b4717190327097407340) = box28422_0_gram14_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271b451b05192a0a087b1a5a8935491a0915091978198719571ba90a1907190a9402130a0877184b084807475a3a8938493a27397819871b4717190327097407340 box28422_0_gram14_run0_eq (box28422_0_gram14_run32_eq)

def box28422_0_gram14 : Tree 12 := .close 60 0xb962b981b281827192a07190a087b296b1a5a893b98392832173ba91a09197819871b3a5b1a57184ba90a1907190a940b0848493b4718271b451b05192a0a087b1a5a8935491a0915091978198719571ba90a1907190a9402130a0877184b084807475a3a8938493a27397819871b4717190327097407340
private theorem box28422_0_gram14_checked : box28422_0_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram14_run (by decide +kernel)

private def box28422_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram13_right.bind (run row28422Orientation.signs 22 0x978398b197b1b981b781b971b1a5ba91ba90a190a940a097b1a5a091ba90a190a940a097b084b47171909740))).map Grid.toRows)
private def box28422_0_gram15_run0 : Option (Grid 12) := box28422_0_gram15_run0Rows.map Grid.ofRows
private theorem box28422_0_gram15_run0_eq : (box28422_0_gram13_right.bind (run row28422Orientation.signs 22 0x978398b197b1b981b781b971b1a5ba91ba90a190a940a097b1a5a091ba90a190a940a097b084b47171909740)) = box28422_0_gram15_run0 := by decide +kernel

private theorem box28422_0_gram15_run : box28422_0_gram13_right.bind (run row28422Orientation.signs 22 0x978398b197b1b981b781b971b1a5ba91ba90a190a940a097b1a5a091ba90a190a940a097b084b47171909740) = box28422_0_gram15_run0 :=
  box28422_0_gram15_run0_eq

def box28422_0_gram15 : Tree 12 := .close 22 0x978398b197b1b981b781b971b1a5ba91ba90a190a940a097b1a5a091ba90a190a940a097b084b47171909740
private theorem box28422_0_gram15_checked : box28422_0_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box28422_0_gram15_run (by decide +kernel)

def box28422_0_gram13 : Tree 12 := .split 15 0xb4519781b05154915091b1a575a495a37190a940a140a087a89373407320 4 7 (-132702028681120) box28422_0_gram14 box28422_0_gram15
private theorem box28422_0_gram13_checked : box28422_0_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_0_gram13_run box28422_0_gram13_left_eq box28422_0_gram13_right_eq box28422_0_gram14_checked box28422_0_gram15_checked

def box28422_0_gram11 : Tree 12 := .split 30 0xa097b1a554915091a190a940a09795a3a940a0979781a940a09771a49781a041a190a940a09771a4a1949781a940a0977190a940a087a89397a4a974 0 7 (180338888924004) box28422_0_gram12 box28422_0_gram13
private theorem box28422_0_gram11_checked : box28422_0_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_0_gram11_run box28422_0_gram11_left_eq box28422_0_gram11_right_eq box28422_0_gram12_checked box28422_0_gram13_checked

def box28422_0_gram9 : Tree 12 := .split 5 0x97817190978171307320 4 7 (-156520458802562) box28422_0_gram10 box28422_0_gram11
private theorem box28422_0_gram9_checked : box28422_0_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_0_gram9_run box28422_0_gram9_left_eq box28422_0_gram9_right_eq box28422_0_gram10_checked box28422_0_gram11_checked

def box28422_0_gram5 : Tree 12 := .split 1 0x97a4 0 7 (156520458802562) box28422_0_gram6 box28422_0_gram9
private theorem box28422_0_gram5_checked : box28422_0_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_0_gram5_run box28422_0_gram5_left_eq box28422_0_gram5_right_eq box28422_0_gram6_checked box28422_0_gram9_checked

private def box28422_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084))).map Grid.toRows)
private def box28422_0_gram16_run0 : Option (Grid 12) := box28422_0_gram16_run0Rows.map Grid.ofRows
private theorem box28422_0_gram16_run0_eq : (box28422_0_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084)) = box28422_0_gram16_run0 := by decide +kernel

private theorem box28422_0_gram16_run : box28422_0_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084) = box28422_0_gram16_run0 :=
  box28422_0_gram16_run0_eq

private def box28422_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram16_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box28422_0_gram16_left : Option (Grid 12) := box28422_0_gram16_leftRows.map Grid.ofRows
private theorem box28422_0_gram16_left_eq : splitChild? row28422Orientation.signs box28422_0_gram16_run0 0 0 4 7 (-61246738316794) false = box28422_0_gram16_left := by decide +kernel

private def box28422_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_0_gram16_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box28422_0_gram16_right : Option (Grid 12) := box28422_0_gram16_rightRows.map Grid.ofRows
private theorem box28422_0_gram16_right_eq : splitChild? row28422Orientation.signs box28422_0_gram16_run0 0 0 4 7 (-61246738316794) true = box28422_0_gram16_right := by decide +kernel

private def box28422_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram16_left.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a097927671848493819376929781987192716390a190719021909270a9409740a0979276a094a974769260727091978198717190718497817190927671a4a194a9747692978171909740))).map Grid.toRows)
private def box28422_0_gram17_run0 : Option (Grid 12) := box28422_0_gram17_run0Rows.map Grid.ofRows
private theorem box28422_0_gram17_run0_eq : (box28422_0_gram16_left.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a097927671848493819376929781987192716390a190719021909270a9409740a0979276a094a974769260727091978198717190718497817190927671a4a194a9747692978171909740)) = box28422_0_gram17_run0 := by decide +kernel

private def box28422_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram17_run0.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a0979276718484938193))).map Grid.toRows)
private def box28422_0_gram17_run32 : Option (Grid 12) := box28422_0_gram17_run32Rows.map Grid.ofRows
private theorem box28422_0_gram17_run32_eq : (box28422_0_gram17_run0.bind (run row28422Orientation.signs 32 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a0979276718484938193)) = box28422_0_gram17_run32 := by decide +kernel

private def box28422_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram17_run32.bind (run row28422Orientation.signs 2 0x61a565a3))).map Grid.toRows)
private def box28422_0_gram17_run64 : Option (Grid 12) := box28422_0_gram17_run64Rows.map Grid.ofRows
private theorem box28422_0_gram17_run64_eq : (box28422_0_gram17_run32.bind (run row28422Orientation.signs 2 0x61a565a3)) = box28422_0_gram17_run64 := by decide +kernel

private theorem box28422_0_gram17_run : box28422_0_gram16_left.bind (run row28422Orientation.signs 66 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a097927671848493819376929781987192716390a190719021909270a9409740a0979276a094a974769260727091978198717190718497817190927671a4a194a9747692978171909740) = box28422_0_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 34 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a097927671848493819376929781987192716390a190719021909270a9409740a0979276a094a974769260727091978198717190718497817190927671a4a194a9747692978171909740 box28422_0_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 2 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a0979276718484938193 box28422_0_gram17_run32_eq (box28422_0_gram17_run64_eq))

def box28422_0_gram17 : Tree 12 := .close 66 0x61a565a3a653654354a1a69064906190a940a340a14063a960a9a6976197a097649361937692a6726072a09170919781a2907190a94063a9a697a097927671848493819376929781987192716390a190719021909270a9409740a0979276a094a974769260727091978198717190718497817190927671a4a194a9747692978171909740
private theorem box28422_0_gram17_checked : box28422_0_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box28422_0_gram17_run (by decide +kernel)

private def box28422_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_0_gram16_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_0_gram18_run0 : Option (Grid 12) := box28422_0_gram18_run0Rows.map Grid.ofRows
private theorem box28422_0_gram18_run0_eq : (box28422_0_gram16_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_0_gram18_run0 := by decide +kernel

private theorem box28422_0_gram18_run : box28422_0_gram16_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_0_gram18_run0 :=
  box28422_0_gram18_run0_eq

def box28422_0_gram18 : Tree 12 := .close 2 0x70848074
private theorem box28422_0_gram18_checked : box28422_0_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box28422_0_gram18_run (by decide +kernel)

def box28422_0_gram16 : Tree 12 := .split 7 0x9781719097819740714071207084 4 7 (-61246738316794) box28422_0_gram17 box28422_0_gram18
private theorem box28422_0_gram16_checked : box28422_0_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_0_gram16_run box28422_0_gram16_left_eq box28422_0_gram16_right_eq box28422_0_gram17_checked box28422_0_gram18_checked

def box28422_0_gram4 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box28422_0_gram5 box28422_0_gram16
private theorem box28422_0_gram4_checked : box28422_0_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_0_gram4_run box28422_0_gram4_left_eq box28422_0_gram4_right_eq box28422_0_gram5_checked box28422_0_gram16_checked

def box28422_0_gram0 : Tree 12 := .split 8 0x213032108541213054a3a04395319031 0 7 (108883598559678) box28422_0_gram1 box28422_0_gram4
private theorem box28422_0_gram0_checked : box28422_0_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_0_start = true :=
  Tree.checkToFrom_split_eq box28422_0_gram0_run box28422_0_gram0_left_eq box28422_0_gram0_right_eq box28422_0_gram1_checked box28422_0_gram4_checked

def box28422_0 : CoherenceTree 12 := .box box28422_0_gram0

theorem box28422_0_checked : box28422_0.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box28422_0_gram0)
    box28422_0_start_eq box28422_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
