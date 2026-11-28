module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23653_8_start : Option (Grid 12) := box23653_8_startRows.map Grid.ofRows
private theorem box23653_8_start_eq : (some (angleStart row23653Pattern row23653Cuts (208590549928640, 208959985835573))) = box23653_8_start := by decide +kernel

private def box23653_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_start.bind (run row23653Orientation.signs 32 0x94a797a42153437295626152614254715371503121306510321094a7738597a42153537150312130321094a77385718597a48571537121306120321094a7738597a4926421536142537150219460213032107385718521856042857153718271735121303210))).map Grid.toRows)
private def box23653_8_gram0_run0 : Option (Grid 12) := box23653_8_gram0_run0Rows.map Grid.ofRows
private theorem box23653_8_gram0_run0_eq : (box23653_8_start.bind (run row23653Orientation.signs 32 0x94a797a42153437295626152614254715371503121306510321094a7738597a42153537150312130321094a77385718597a48571537121306120321094a7738597a4926421536142537150219460213032107385718521856042857153718271735121303210)) = box23653_8_gram0_run0 := by decide +kernel

private def box23653_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram0_run0.bind (run row23653Orientation.signs 19 0x94a797a42153437295626152614254715371503121306510321094a7738597a4215353715031))).map Grid.toRows)
private def box23653_8_gram0_run32 : Option (Grid 12) := box23653_8_gram0_run32Rows.map Grid.ofRows
private theorem box23653_8_gram0_run32_eq : (box23653_8_gram0_run0.bind (run row23653Orientation.signs 19 0x94a797a42153437295626152614254715371503121306510321094a7738597a4215353715031)) = box23653_8_gram0_run32 := by decide +kernel

private theorem box23653_8_gram0_run : box23653_8_start.bind (run row23653Orientation.signs 51 0x94a797a42153437295626152614254715371503121306510321094a7738597a42153537150312130321094a77385718597a48571537121306120321094a7738597a4926421536142537150219460213032107385718521856042857153718271735121303210) = box23653_8_gram0_run32 :=
  run_from_eq row23653Orientation.signs 32 19 0x94a797a42153437295626152614254715371503121306510321094a7738597a42153537150312130321094a77385718597a48571537121306120321094a7738597a4926421536142537150219460213032107385718521856042857153718271735121303210 box23653_8_gram0_run0_eq (box23653_8_gram0_run32_eq)

private def box23653_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_8_gram0_run32 0 0 3 4 (86874387679398) false).map Grid.toRows)
private def box23653_8_gram0_left : Option (Grid 12) := box23653_8_gram0_leftRows.map Grid.ofRows
private theorem box23653_8_gram0_left_eq : splitChild? row23653Orientation.signs box23653_8_gram0_run32 0 0 3 4 (86874387679398) false = box23653_8_gram0_left := by decide +kernel

private def box23653_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_8_gram0_run32 0 0 3 4 (86874387679398) true).map Grid.toRows)
private def box23653_8_gram0_right : Option (Grid 12) := box23653_8_gram0_rightRows.map Grid.ofRows
private theorem box23653_8_gram0_right_eq : splitChild? row23653Orientation.signs box23653_8_gram0_run32 0 0 3 4 (86874387679398) true = box23653_8_gram0_right := by decide +kernel

private def box23653_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram0_left.bind (run row23653Orientation.signs 26 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a4651094a797a4614294a797a4215394604051543195303210))).map Grid.toRows)
private def box23653_8_gram1_run0 : Option (Grid 12) := box23653_8_gram1_run0Rows.map Grid.ofRows
private theorem box23653_8_gram1_run0_eq : (box23653_8_gram0_left.bind (run row23653Orientation.signs 26 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a4651094a797a4614294a797a4215394604051543195303210)) = box23653_8_gram1_run0 := by decide +kernel

private theorem box23653_8_gram1_run : box23653_8_gram0_left.bind (run row23653Orientation.signs 26 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a4651094a797a4614294a797a4215394604051543195303210) = box23653_8_gram1_run0 :=
  box23653_8_gram1_run0_eq

private def box23653_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_8_gram1_run0 0 0 3 4 (59279074910733) false).map Grid.toRows)
private def box23653_8_gram1_left : Option (Grid 12) := box23653_8_gram1_leftRows.map Grid.ofRows
private theorem box23653_8_gram1_left_eq : splitChild? row23653Orientation.signs box23653_8_gram1_run0 0 0 3 4 (59279074910733) false = box23653_8_gram1_left := by decide +kernel

private def box23653_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_8_gram1_run0 0 0 3 4 (59279074910733) true).map Grid.toRows)
private def box23653_8_gram1_right : Option (Grid 12) := box23653_8_gram1_rightRows.map Grid.ofRows
private theorem box23653_8_gram1_right_eq : splitChild? row23653Orientation.signs box23653_8_gram1_run0 0 0 3 4 (59279074910733) true = box23653_8_gram1_right := by decide +kernel

private def box23653_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram1_left.bind (run row23653Orientation.signs 32 0x53979576739597a495739753764395436490946094a7957697a4975395439043604294a7957697534253764395437532543232406520957697a494a094606340a04360424051a031a1436542753254323240a37442537643405154316340))).map Grid.toRows)
private def box23653_8_gram2_run0 : Option (Grid 12) := box23653_8_gram2_run0Rows.map Grid.ofRows
private theorem box23653_8_gram2_run0_eq : (box23653_8_gram1_left.bind (run row23653Orientation.signs 32 0x53979576739597a495739753764395436490946094a7957697a4975395439043604294a7957697534253764395437532543232406520957697a494a094606340a04360424051a031a1436542753254323240a37442537643405154316340)) = box23653_8_gram2_run0 := by decide +kernel

private def box23653_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram2_run0.bind (run row23653Orientation.signs 15 0x53979576739597a495739753764395436490946094a7957697a497539543))).map Grid.toRows)
private def box23653_8_gram2_run32 : Option (Grid 12) := box23653_8_gram2_run32Rows.map Grid.ofRows
private theorem box23653_8_gram2_run32_eq : (box23653_8_gram2_run0.bind (run row23653Orientation.signs 15 0x53979576739597a495739753764395436490946094a7957697a497539543)) = box23653_8_gram2_run32 := by decide +kernel

private theorem box23653_8_gram2_run : box23653_8_gram1_left.bind (run row23653Orientation.signs 47 0x53979576739597a495739753764395436490946094a7957697a4975395439043604294a7957697534253764395437532543232406520957697a494a094606340a04360424051a031a1436542753254323240a37442537643405154316340) = box23653_8_gram2_run32 :=
  run_from_eq row23653Orientation.signs 32 15 0x53979576739597a495739753764395436490946094a7957697a4975395439043604294a7957697534253764395437532543232406520957697a494a094606340a04360424051a031a1436542753254323240a37442537643405154316340 box23653_8_gram2_run0_eq (box23653_8_gram2_run32_eq)

def box23653_8_gram2 : Tree 12 := .close 47 0x53979576739597a495739753764395436490946094a7957697a4975395439043604294a7957697534253764395437532543232406520957697a494a094606340a04360424051a031a1436542753254323240a37442537643405154316340
private theorem box23653_8_gram2_checked : box23653_8_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_8_gram2_run (by decide +kernel)

private def box23653_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram1_right.bind (run row23653Orientation.signs 29 0x906490436490946094a797a497539543904394a7957697a497539543654394605487957697a46573764395436352634275325431403132408430))).map Grid.toRows)
private def box23653_8_gram3_run0 : Option (Grid 12) := box23653_8_gram3_run0Rows.map Grid.ofRows
private theorem box23653_8_gram3_run0_eq : (box23653_8_gram1_right.bind (run row23653Orientation.signs 29 0x906490436490946094a797a497539543904394a7957697a497539543654394605487957697a46573764395436352634275325431403132408430)) = box23653_8_gram3_run0 := by decide +kernel

private theorem box23653_8_gram3_run : box23653_8_gram1_right.bind (run row23653Orientation.signs 29 0x906490436490946094a797a497539543904394a7957697a497539543654394605487957697a46573764395436352634275325431403132408430) = box23653_8_gram3_run0 :=
  box23653_8_gram3_run0_eq

def box23653_8_gram3 : Tree 12 := .close 29 0x906490436490946094a797a497539543904394a7957697a497539543654394605487957697a46573764395436352634275325431403132408430
private theorem box23653_8_gram3_checked : box23653_8_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_8_gram3_run (by decide +kernel)

def box23653_8_gram1 : Tree 12 := .split 26 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a4651094a797a4614294a797a4215394604051543195303210 3 4 (59279074910733) box23653_8_gram2 box23653_8_gram3
private theorem box23653_8_gram1_checked : box23653_8_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_8_gram1_run box23653_8_gram1_left_eq box23653_8_gram1_right_eq box23653_8_gram2_checked box23653_8_gram3_checked

private def box23653_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_8_gram0_right.bind (run row23653Orientation.signs 25 0x74a994a797a49753945395437532324094a79576437697a4736454b365736473764343726352634275325431403165103210))).map Grid.toRows)
private def box23653_8_gram4_run0 : Option (Grid 12) := box23653_8_gram4_run0Rows.map Grid.ofRows
private theorem box23653_8_gram4_run0_eq : (box23653_8_gram0_right.bind (run row23653Orientation.signs 25 0x74a994a797a49753945395437532324094a79576437697a4736454b365736473764343726352634275325431403165103210)) = box23653_8_gram4_run0 := by decide +kernel

private theorem box23653_8_gram4_run : box23653_8_gram0_right.bind (run row23653Orientation.signs 25 0x74a994a797a49753945395437532324094a79576437697a4736454b365736473764343726352634275325431403165103210) = box23653_8_gram4_run0 :=
  box23653_8_gram4_run0_eq

def box23653_8_gram4 : Tree 12 := .close 25 0x74a994a797a49753945395437532324094a79576437697a4736454b365736473764343726352634275325431403165103210
private theorem box23653_8_gram4_checked : box23653_8_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_8_gram4_run (by decide +kernel)

def box23653_8_gram0 : Tree 12 := .split 51 0x94a797a42153437295626152614254715371503121306510321094a7738597a42153537150312130321094a77385718597a48571537121306120321094a7738597a4926421536142537150219460213032107385718521856042857153718271735121303210 3 4 (86874387679398) box23653_8_gram1 box23653_8_gram4
private theorem box23653_8_gram0_checked : box23653_8_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_8_start = true :=
  Tree.checkToFrom_split_eq box23653_8_gram0_run box23653_8_gram0_left_eq box23653_8_gram0_right_eq box23653_8_gram1_checked box23653_8_gram4_checked

def box23653_8 : CoherenceTree 12 := .box box23653_8_gram0

theorem box23653_8_checked : box23653_8.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23653_8_gram0)
    box23653_8_start_eq box23653_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
