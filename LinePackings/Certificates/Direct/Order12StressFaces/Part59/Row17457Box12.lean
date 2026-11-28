module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17457_12_start : Option (Grid 12) := box17457_12_startRows.map Grid.ofRows
private theorem box17457_12_start_eq : (some (angleStart row17457Pattern row17457Cuts (208221114021707, 208590549928640))) = box17457_12_start := by decide +kernel

private def box17457_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_start.bind (run row17457Orientation.signs 6 0x2130328097a5a875a094b382))).map Grid.toRows)
private def box17457_12_gram0_run0 : Option (Grid 12) := box17457_12_gram0_run0Rows.map Grid.ofRows
private theorem box17457_12_gram0_run0_eq : (box17457_12_start.bind (run row17457Orientation.signs 6 0x2130328097a5a875a094b382)) = box17457_12_gram0_run0 := by decide +kernel

private theorem box17457_12_gram0_run : box17457_12_start.bind (run row17457Orientation.signs 6 0x2130328097a5a875a094b382) = box17457_12_gram0_run0 :=
  box17457_12_gram0_run0_eq

private def box17457_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram0_run0 0 0 3 5 (-111778128203671) false).map Grid.toRows)
private def box17457_12_gram0_left : Option (Grid 12) := box17457_12_gram0_leftRows.map Grid.ofRows
private theorem box17457_12_gram0_left_eq : splitChild? row17457Orientation.signs box17457_12_gram0_run0 0 0 3 5 (-111778128203671) false = box17457_12_gram0_left := by decide +kernel

private def box17457_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram0_run0 0 0 3 5 (-111778128203671) true).map Grid.toRows)
private def box17457_12_gram0_right : Option (Grid 12) := box17457_12_gram0_rightRows.map Grid.ofRows
private theorem box17457_12_gram0_right_eq : splitChild? row17457Orientation.signs box17457_12_gram0_run0 0 0 3 5 (-111778128203671) true = box17457_12_gram0_right := by decide +kernel

private def box17457_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram0_left.bind (run row17457Orientation.signs 23 0xb64264b9b6a7b985b5839853b943b543b3824352ba42b642764242b1b241b3212130321053b821b4b2544253b543))).map Grid.toRows)
private def box17457_12_gram1_run0 : Option (Grid 12) := box17457_12_gram1_run0Rows.map Grid.ofRows
private theorem box17457_12_gram1_run0_eq : (box17457_12_gram0_left.bind (run row17457Orientation.signs 23 0xb64264b9b6a7b985b5839853b943b543b3824352ba42b642764242b1b241b3212130321053b821b4b2544253b543)) = box17457_12_gram1_run0 := by decide +kernel

private theorem box17457_12_gram1_run : box17457_12_gram0_left.bind (run row17457Orientation.signs 23 0xb64264b9b6a7b985b5839853b943b543b3824352ba42b642764242b1b241b3212130321053b821b4b2544253b543) = box17457_12_gram1_run0 :=
  box17457_12_gram1_run0_eq

def box17457_12_gram1 : Tree 12 := .close 23 0xb64264b9b6a7b985b5839853b943b543b3824352ba42b642764242b1b241b3212130321053b821b4b2544253b543
private theorem box17457_12_gram1_checked : box17457_12_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram1_run (by decide +kernel)

private theorem box17457_12_gram2_run : box17457_12_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_12_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_12_gram0_right

private def box17457_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram0_right 0 0 0 5 (111528107601399) false).map Grid.toRows)
private def box17457_12_gram2_left : Option (Grid 12) := box17457_12_gram2_leftRows.map Grid.ofRows
private theorem box17457_12_gram2_left_eq : splitChild? row17457Orientation.signs box17457_12_gram0_right 0 0 0 5 (111528107601399) false = box17457_12_gram2_left := by decide +kernel

private def box17457_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram0_right 0 0 0 5 (111528107601399) true).map Grid.toRows)
private def box17457_12_gram2_right : Option (Grid 12) := box17457_12_gram2_rightRows.map Grid.ofRows
private theorem box17457_12_gram2_right_eq : splitChild? row17457Orientation.signs box17457_12_gram0_right 0 0 0 5 (111528107601399) true = box17457_12_gram2_right := by decide +kernel

private def box17457_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram2_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_12_gram3_run0 : Option (Grid 12) := box17457_12_gram3_run0Rows.map Grid.ofRows
private theorem box17457_12_gram3_run0_eq : (box17457_12_gram2_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_12_gram3_run0 := by decide +kernel

private theorem box17457_12_gram3_run : box17457_12_gram2_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_12_gram3_run0 :=
  box17457_12_gram3_run0_eq

private def box17457_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram3_run0 0 0 3 5 (-69183144844065) false).map Grid.toRows)
private def box17457_12_gram3_left : Option (Grid 12) := box17457_12_gram3_leftRows.map Grid.ofRows
private theorem box17457_12_gram3_left_eq : splitChild? row17457Orientation.signs box17457_12_gram3_run0 0 0 3 5 (-69183144844065) false = box17457_12_gram3_left := by decide +kernel

private def box17457_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram3_run0 0 0 3 5 (-69183144844065) true).map Grid.toRows)
private def box17457_12_gram3_right : Option (Grid 12) := box17457_12_gram3_rightRows.map Grid.ofRows
private theorem box17457_12_gram3_right_eq : splitChild? row17457Orientation.signs box17457_12_gram3_run0 0 0 3 5 (-69183144844065) true = box17457_12_gram3_right := by decide +kernel

private def box17457_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543))).map Grid.toRows)
private def box17457_12_gram4_run0 : Option (Grid 12) := box17457_12_gram4_run0Rows.map Grid.ofRows
private theorem box17457_12_gram4_run0_eq : (box17457_12_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543)) = box17457_12_gram4_run0 := by decide +kernel

private theorem box17457_12_gram4_run : box17457_12_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543) = box17457_12_gram4_run0 :=
  box17457_12_gram4_run0_eq

private def box17457_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram4_run0 0 0 0 5 (71090362553583) false).map Grid.toRows)
private def box17457_12_gram4_left : Option (Grid 12) := box17457_12_gram4_leftRows.map Grid.ofRows
private theorem box17457_12_gram4_left_eq : splitChild? row17457Orientation.signs box17457_12_gram4_run0 0 0 0 5 (71090362553583) false = box17457_12_gram4_left := by decide +kernel

private def box17457_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram4_run0 0 0 0 5 (71090362553583) true).map Grid.toRows)
private def box17457_12_gram4_right : Option (Grid 12) := box17457_12_gram4_rightRows.map Grid.ofRows
private theorem box17457_12_gram4_right_eq : splitChild? row17457Orientation.signs box17457_12_gram4_run0 0 0 0 5 (71090362553583) true = box17457_12_gram4_right := by decide +kernel

private def box17457_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram4_left.bind (run row17457Orientation.signs 32 0x6590652090a860a8a8b7879586958095a8759875a0759765ba747453876275627062803287b1a960a950975071505130762065207320321086958295a0759265756270625062705260526590765021506520))).map Grid.toRows)
private def box17457_12_gram5_run0 : Option (Grid 12) := box17457_12_gram5_run0Rows.map Grid.ofRows
private theorem box17457_12_gram5_run0_eq : (box17457_12_gram4_left.bind (run row17457Orientation.signs 32 0x6590652090a860a8a8b7879586958095a8759875a0759765ba747453876275627062803287b1a960a950975071505130762065207320321086958295a0759265756270625062705260526590765021506520)) = box17457_12_gram5_run0 := by decide +kernel

private def box17457_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram5_run0.bind (run row17457Orientation.signs 9 0x6590652090a860a8a8b7879586958095a875))).map Grid.toRows)
private def box17457_12_gram5_run32 : Option (Grid 12) := box17457_12_gram5_run32Rows.map Grid.ofRows
private theorem box17457_12_gram5_run32_eq : (box17457_12_gram5_run0.bind (run row17457Orientation.signs 9 0x6590652090a860a8a8b7879586958095a875)) = box17457_12_gram5_run32 := by decide +kernel

private theorem box17457_12_gram5_run : box17457_12_gram4_left.bind (run row17457Orientation.signs 41 0x6590652090a860a8a8b7879586958095a8759875a0759765ba747453876275627062803287b1a960a950975071505130762065207320321086958295a0759265756270625062705260526590765021506520) = box17457_12_gram5_run32 :=
  run_from_eq row17457Orientation.signs 32 9 0x6590652090a860a8a8b7879586958095a8759875a0759765ba747453876275627062803287b1a960a950975071505130762065207320321086958295a0759265756270625062705260526590765021506520 box17457_12_gram5_run0_eq (box17457_12_gram5_run32_eq)

def box17457_12_gram5 : Tree 12 := .close 41 0x6590652090a860a8a8b7879586958095a8759875a0759765ba747453876275627062803287b1a960a950975071505130762065207320321086958295a0759265756270625062705260526590765021506520
private theorem box17457_12_gram5_checked : box17457_12_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram5_run (by decide +kernel)

private theorem box17457_12_gram6_run : box17457_12_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_12_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_12_gram4_right

private def box17457_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram4_right 0 0 3 5 (-90480636523868) false).map Grid.toRows)
private def box17457_12_gram6_left : Option (Grid 12) := box17457_12_gram6_leftRows.map Grid.ofRows
private theorem box17457_12_gram6_left_eq : splitChild? row17457Orientation.signs box17457_12_gram4_right 0 0 3 5 (-90480636523868) false = box17457_12_gram6_left := by decide +kernel

private def box17457_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram4_right 0 0 3 5 (-90480636523868) true).map Grid.toRows)
private def box17457_12_gram6_right : Option (Grid 12) := box17457_12_gram6_rightRows.map Grid.ofRows
private theorem box17457_12_gram6_right_eq : splitChild? row17457Orientation.signs box17457_12_gram4_right 0 0 3 5 (-90480636523868) true = box17457_12_gram6_right := by decide +kernel

private def box17457_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350))).map Grid.toRows)
private def box17457_12_gram7_run0 : Option (Grid 12) := box17457_12_gram7_run0Rows.map Grid.ofRows
private theorem box17457_12_gram7_run0_eq : (box17457_12_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350)) = box17457_12_gram7_run0 := by decide +kernel

private theorem box17457_12_gram7_run : box17457_12_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350) = box17457_12_gram7_run0 :=
  box17457_12_gram7_run0_eq

private def box17457_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram7_run0 0 0 0 5 (91309235077491) false).map Grid.toRows)
private def box17457_12_gram7_left : Option (Grid 12) := box17457_12_gram7_leftRows.map Grid.ofRows
private theorem box17457_12_gram7_left_eq : splitChild? row17457Orientation.signs box17457_12_gram7_run0 0 0 0 5 (91309235077491) false = box17457_12_gram7_left := by decide +kernel

private def box17457_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram7_run0 0 0 0 5 (91309235077491) true).map Grid.toRows)
private def box17457_12_gram7_right : Option (Grid 12) := box17457_12_gram7_rightRows.map Grid.ofRows
private theorem box17457_12_gram7_right_eq : splitChild? row17457Orientation.signs box17457_12_gram7_run0 0 0 0 5 (91309235077491) true = box17457_12_gram7_right := by decide +kernel

private def box17457_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram7_left.bind (run row17457Orientation.signs 10 0xb6a776506520b0918091b9816590b0549143b642))).map Grid.toRows)
private def box17457_12_gram8_run0 : Option (Grid 12) := box17457_12_gram8_run0Rows.map Grid.ofRows
private theorem box17457_12_gram8_run0_eq : (box17457_12_gram7_left.bind (run row17457Orientation.signs 10 0xb6a776506520b0918091b9816590b0549143b642)) = box17457_12_gram8_run0 := by decide +kernel

private theorem box17457_12_gram8_run : box17457_12_gram7_left.bind (run row17457Orientation.signs 10 0xb6a776506520b0918091b9816590b0549143b642) = box17457_12_gram8_run0 :=
  box17457_12_gram8_run0_eq

private def box17457_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram8_run0 0 0 3 5 (-101129382363770) false).map Grid.toRows)
private def box17457_12_gram8_left : Option (Grid 12) := box17457_12_gram8_leftRows.map Grid.ofRows
private theorem box17457_12_gram8_left_eq : splitChild? row17457Orientation.signs box17457_12_gram8_run0 0 0 3 5 (-101129382363770) false = box17457_12_gram8_left := by decide +kernel

private def box17457_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram8_run0 0 0 3 5 (-101129382363770) true).map Grid.toRows)
private def box17457_12_gram8_right : Option (Grid 12) := box17457_12_gram8_rightRows.map Grid.ofRows
private theorem box17457_12_gram8_right_eq : splitChild? row17457Orientation.signs box17457_12_gram8_run0 0 0 3 5 (-101129382363770) true = box17457_12_gram8_right := by decide +kernel

private def box17457_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram8_left.bind (run row17457Orientation.signs 11 0xb0868695b054985380534053b543b581403143505130))).map Grid.toRows)
private def box17457_12_gram9_run0 : Option (Grid 12) := box17457_12_gram9_run0Rows.map Grid.ofRows
private theorem box17457_12_gram9_run0_eq : (box17457_12_gram8_left.bind (run row17457Orientation.signs 11 0xb0868695b054985380534053b543b581403143505130)) = box17457_12_gram9_run0 := by decide +kernel

private theorem box17457_12_gram9_run : box17457_12_gram8_left.bind (run row17457Orientation.signs 11 0xb0868695b054985380534053b543b581403143505130) = box17457_12_gram9_run0 :=
  box17457_12_gram9_run0_eq

def box17457_12_gram9 : Tree 12 := .close 11 0xb0868695b054985380534053b543b581403143505130
private theorem box17457_12_gram9_checked : box17457_12_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram9_run (by decide +kernel)

private def box17457_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram8_right.bind (run row17457Orientation.signs 13 0xb08686956052b091b98186b06590b68091808695908398538053))).map Grid.toRows)
private def box17457_12_gram10_run0 : Option (Grid 12) := box17457_12_gram10_run0Rows.map Grid.ofRows
private theorem box17457_12_gram10_run0_eq : (box17457_12_gram8_right.bind (run row17457Orientation.signs 13 0xb08686956052b091b98186b06590b68091808695908398538053)) = box17457_12_gram10_run0 := by decide +kernel

private theorem box17457_12_gram10_run : box17457_12_gram8_right.bind (run row17457Orientation.signs 13 0xb08686956052b091b98186b06590b68091808695908398538053) = box17457_12_gram10_run0 :=
  box17457_12_gram10_run0_eq

def box17457_12_gram10 : Tree 12 := .close 13 0xb08686956052b091b98186b06590b68091808695908398538053
private theorem box17457_12_gram10_checked : box17457_12_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17457_12_gram10_run (by decide +kernel)

def box17457_12_gram8 : Tree 12 := .split 10 0xb6a776506520b0918091b9816590b0549143b642 3 5 (-101129382363770) box17457_12_gram9 box17457_12_gram10
private theorem box17457_12_gram8_checked : box17457_12_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box17457_12_gram8_run box17457_12_gram8_left_eq box17457_12_gram8_right_eq box17457_12_gram9_checked box17457_12_gram10_checked

private def box17457_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box17457_12_gram11_run0 : Option (Grid 12) := box17457_12_gram11_run0Rows.map Grid.ofRows
private theorem box17457_12_gram11_run0_eq : (box17457_12_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350)) = box17457_12_gram11_run0 := by decide +kernel

private theorem box17457_12_gram11_run : box17457_12_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350) = box17457_12_gram11_run0 :=
  box17457_12_gram11_run0_eq

def box17457_12_gram11 : Tree 12 := .close 5 0x40314310405340314350
private theorem box17457_12_gram11_checked : box17457_12_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_12_gram11_run (by decide +kernel)

def box17457_12_gram7 : Tree 12 := .split 11 0x40314310ba4240314310b98598534253405340314350 0 5 (91309235077491) box17457_12_gram8 box17457_12_gram11
private theorem box17457_12_gram7_checked : box17457_12_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_12_gram7_run box17457_12_gram7_left_eq box17457_12_gram7_right_eq box17457_12_gram8_checked box17457_12_gram11_checked

private def box17457_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram6_right.bind (run row17457Orientation.signs 6 0x712021303280b98598538053))).map Grid.toRows)
private def box17457_12_gram12_run0 : Option (Grid 12) := box17457_12_gram12_run0Rows.map Grid.ofRows
private theorem box17457_12_gram12_run0_eq : (box17457_12_gram6_right.bind (run row17457Orientation.signs 6 0x712021303280b98598538053)) = box17457_12_gram12_run0 := by decide +kernel

private theorem box17457_12_gram12_run : box17457_12_gram6_right.bind (run row17457Orientation.signs 6 0x712021303280b98598538053) = box17457_12_gram12_run0 :=
  box17457_12_gram12_run0_eq

private def box17457_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram12_run0 0 0 0 5 (91309235077491) false).map Grid.toRows)
private def box17457_12_gram12_left : Option (Grid 12) := box17457_12_gram12_leftRows.map Grid.ofRows
private theorem box17457_12_gram12_left_eq : splitChild? row17457Orientation.signs box17457_12_gram12_run0 0 0 0 5 (91309235077491) false = box17457_12_gram12_left := by decide +kernel

private def box17457_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram12_run0 0 0 0 5 (91309235077491) true).map Grid.toRows)
private def box17457_12_gram12_right : Option (Grid 12) := box17457_12_gram12_rightRows.map Grid.ofRows
private theorem box17457_12_gram12_right_eq : splitChild? row17457Orientation.signs box17457_12_gram12_run0 0 0 0 5 (91309235077491) true = box17457_12_gram12_right := by decide +kernel

private def box17457_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram12_left.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a9649143976275627062615240314321402176506450925042502130652032107065928360528032403143216590435042503250213065203210809590534031435021505130))).map Grid.toRows)
private def box17457_12_gram13_run0 : Option (Grid 12) := box17457_12_gram13_run0Rows.map Grid.ofRows
private theorem box17457_12_gram13_run0_eq : (box17457_12_gram12_left.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a9649143976275627062615240314321402176506450925042502130652032107065928360528032403143216590435042503250213065203210809590534031435021505130)) = box17457_12_gram13_run0 := by decide +kernel

private def box17457_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram13_run0.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a96491439762))).map Grid.toRows)
private def box17457_12_gram13_run32 : Option (Grid 12) := box17457_12_gram13_run32Rows.map Grid.ofRows
private theorem box17457_12_gram13_run32_eq : (box17457_12_gram13_run0.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a96491439762)) = box17457_12_gram13_run32 := by decide +kernel

private def box17457_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram13_run32.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120))).map Grid.toRows)
private def box17457_12_gram13_run64 : Option (Grid 12) := box17457_12_gram13_run64Rows.map Grid.ofRows
private theorem box17457_12_gram13_run64_eq : (box17457_12_gram13_run32.bind (run row17457Orientation.signs 32 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120)) = box17457_12_gram13_run64 := by decide +kernel

private def box17457_12_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram13_run64.bind (run row17457Orientation.signs 11 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9))).map Grid.toRows)
private def box17457_12_gram13_run96 : Option (Grid 12) := box17457_12_gram13_run96Rows.map Grid.ofRows
private theorem box17457_12_gram13_run96_eq : (box17457_12_gram13_run64.bind (run row17457Orientation.signs 11 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9)) = box17457_12_gram13_run96 := by decide +kernel

private theorem box17457_12_gram13_run : box17457_12_gram12_left.bind (run row17457Orientation.signs 107 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a9649143976275627062615240314321402176506450925042502130652032107065928360528032403143216590435042503250213065203210809590534031435021505130) = box17457_12_gram13_run96 :=
  run_from_eq row17457Orientation.signs 32 75 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a9649143976275627062615240314321402176506450925042502130652032107065928360528032403143216590435042503250213065203210809590534031435021505130 box17457_12_gram13_run0_eq (run_from_eq row17457Orientation.signs 32 43 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a96491439762 box17457_12_gram13_run32_eq (run_from_eq row17457Orientation.signs 32 11 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120 box17457_12_gram13_run64_eq (box17457_12_gram13_run96_eq)))

def box17457_12_gram13 : Tree 12 := .close 107 0x61b861a8a8b7b6a7ba7476a2618286b1b681a15074b9b6a786a7a29797a6a296a0968795a985a8758762b691b981b97186a09180a8b797a68795a875a9b4ba7491437432803287b1b9714321a9604250715061505120321097a68795a075a9b47394ba747562b6427432b981b9714031732143219180a9609750765042507150213073205120321086958295a075a094a9649143976275627062615240314321402176506450925042502130652032107065928360528032403143216590435042503250213065203210809590534031435021505130
private theorem box17457_12_gram13_checked : box17457_12_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram13_run (by decide +kernel)

private def box17457_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram12_right.bind (run row17457Orientation.signs 17 0x403142504310914340314310403143104031431040314310a1548053405351306520))).map Grid.toRows)
private def box17457_12_gram14_run0 : Option (Grid 12) := box17457_12_gram14_run0Rows.map Grid.ofRows
private theorem box17457_12_gram14_run0_eq : (box17457_12_gram12_right.bind (run row17457Orientation.signs 17 0x403142504310914340314310403143104031431040314310a1548053405351306520)) = box17457_12_gram14_run0 := by decide +kernel

private theorem box17457_12_gram14_run : box17457_12_gram12_right.bind (run row17457Orientation.signs 17 0x403142504310914340314310403143104031431040314310a1548053405351306520) = box17457_12_gram14_run0 :=
  box17457_12_gram14_run0_eq

private def box17457_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram14_run0 0 0 3 5 (-79831890683967) false).map Grid.toRows)
private def box17457_12_gram14_left : Option (Grid 12) := box17457_12_gram14_leftRows.map Grid.ofRows
private theorem box17457_12_gram14_left_eq : splitChild? row17457Orientation.signs box17457_12_gram14_run0 0 0 3 5 (-79831890683967) false = box17457_12_gram14_left := by decide +kernel

private def box17457_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram14_run0 0 0 3 5 (-79831890683967) true).map Grid.toRows)
private def box17457_12_gram14_right : Option (Grid 12) := box17457_12_gram14_rightRows.map Grid.ofRows
private theorem box17457_12_gram14_right_eq : splitChild? row17457Orientation.signs box17457_12_gram14_run0 0 0 3 5 (-79831890683967) true = box17457_12_gram14_right := by decide +kernel

private def box17457_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram14_left.bind (run row17457Orientation.signs 32 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310a296a9859485a8b4a094819384539253924391439043ba428091a04140319180425032404310a154849398534253805340537352809140319180435042505130))).map Grid.toRows)
private def box17457_12_gram15_run0 : Option (Grid 12) := box17457_12_gram15_run0Rows.map Grid.ofRows
private theorem box17457_12_gram15_run0_eq : (box17457_12_gram14_left.bind (run row17457Orientation.signs 32 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310a296a9859485a8b4a094819384539253924391439043ba428091a04140319180425032404310a154849398534253805340537352809140319180435042505130)) = box17457_12_gram15_run0 := by decide +kernel

private def box17457_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram15_run0.bind (run row17457Orientation.signs 22 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310))).map Grid.toRows)
private def box17457_12_gram15_run32 : Option (Grid 12) := box17457_12_gram15_run32Rows.map Grid.ofRows
private theorem box17457_12_gram15_run32_eq : (box17457_12_gram15_run0.bind (run row17457Orientation.signs 22 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310)) = box17457_12_gram15_run32 := by decide +kernel

private theorem box17457_12_gram15_run : box17457_12_gram14_left.bind (run row17457Orientation.signs 54 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310a296a9859485a8b4a094819384539253924391439043ba428091a04140319180425032404310a154849398534253805340537352809140319180435042505130) = box17457_12_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 22 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310a296a9859485a8b4a094819384539253924391439043ba428091a04140319180425032404310a154849398534253805340537352809140319180435042505130 box17457_12_gram15_run0_eq (box17457_12_gram15_run32_eq)

def box17457_12_gram15 : Tree 12 := .close 54 0xa92092a7a29797a6a296a096a9b4b9a4ba749253904376a27432b981a04140319180a960a950425032404310a296a9859485a8b4a094819384539253924391439043ba428091a04140319180425032404310a154849398534253805340537352809140319180435042505130
private theorem box17457_12_gram15_checked : box17457_12_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram15_run (by decide +kernel)

private def box17457_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram14_right.bind (run row17457Orientation.signs 9 0x829592538091869086959283985332503240))).map Grid.toRows)
private def box17457_12_gram16_run0 : Option (Grid 12) := box17457_12_gram16_run0Rows.map Grid.ofRows
private theorem box17457_12_gram16_run0_eq : (box17457_12_gram14_right.bind (run row17457Orientation.signs 9 0x829592538091869086959283985332503240)) = box17457_12_gram16_run0 := by decide +kernel

private theorem box17457_12_gram16_run : box17457_12_gram14_right.bind (run row17457Orientation.signs 9 0x829592538091869086959283985332503240) = box17457_12_gram16_run0 :=
  box17457_12_gram16_run0_eq

private def box17457_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram16_run0 0 0 0 5 (101418671339445) false).map Grid.toRows)
private def box17457_12_gram16_left : Option (Grid 12) := box17457_12_gram16_leftRows.map Grid.ofRows
private theorem box17457_12_gram16_left_eq : splitChild? row17457Orientation.signs box17457_12_gram16_run0 0 0 0 5 (101418671339445) false = box17457_12_gram16_left := by decide +kernel

private def box17457_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram16_run0 0 0 0 5 (101418671339445) true).map Grid.toRows)
private def box17457_12_gram16_right : Option (Grid 12) := box17457_12_gram16_rightRows.map Grid.ofRows
private theorem box17457_12_gram16_right_eq : splitChild? row17457Orientation.signs box17457_12_gram16_run0 0 0 0 5 (101418671339445) true = box17457_12_gram16_right := by decide +kernel

private def box17457_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram16_left.bind (run row17457Orientation.signs 32 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a9609750765071508130213097a587a58295a9859485a975a875a8b4a094845392539053805391439762876270528432a051a0414321659076503250215051306520))).map Grid.toRows)
private def box17457_12_gram17_run0 : Option (Grid 12) := box17457_12_gram17_run0Rows.map Grid.ofRows
private theorem box17457_12_gram17_run0_eq : (box17457_12_gram16_left.bind (run row17457Orientation.signs 32 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a9609750765071508130213097a587a58295a9859485a975a875a8b4a094845392539053805391439762876270528432a051a0414321659076503250215051306520)) = box17457_12_gram17_run0 := by decide +kernel

private def box17457_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram17_run0.bind (run row17457Orientation.signs 18 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a960))).map Grid.toRows)
private def box17457_12_gram17_run32 : Option (Grid 12) := box17457_12_gram17_run32Rows.map Grid.ofRows
private theorem box17457_12_gram17_run32_eq : (box17457_12_gram17_run0.bind (run row17457Orientation.signs 18 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a960)) = box17457_12_gram17_run32 := by decide +kernel

private theorem box17457_12_gram17_run : box17457_12_gram16_left.bind (run row17457Orientation.signs 50 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a9609750765071508130213097a587a58295a9859485a975a875a8b4a094845392539053805391439762876270528432a051a0414321659076503250215051306520) = box17457_12_gram17_run32 :=
  run_from_eq row17457Orientation.signs 32 18 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a9609750765071508130213097a587a58295a9859485a975a875a8b4a094845392539053805391439762876270528432a051a0414321659076503250215051306520 box17457_12_gram17_run0_eq (box17457_12_gram17_run32_eq)

def box17457_12_gram17 : Tree 12 := .close 50 0x8097908797a680967065a9b4b9a4867287626052ba4287b1b981b281869065909180a9609750765071508130213097a587a58295a9859485a975a875a8b4a094845392539053805391439762876270528432a051a0414321659076503250215051306520
private theorem box17457_12_gram17_checked : box17457_12_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram17_run (by decide +kernel)

private def box17457_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram16_right.bind (run row17457Orientation.signs 32 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b09481936052ba42b981b281b081a041659064909180a960a9509485a094a154845390538053405390434052b64284328132a04140314321765042503250715021505130))).map Grid.toRows)
private def box17457_12_gram18_run0 : Option (Grid 12) := box17457_12_gram18_run0Rows.map Grid.ofRows
private theorem box17457_12_gram18_run0_eq : (box17457_12_gram16_right.bind (run row17457Orientation.signs 32 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b09481936052ba42b981b281b081a041659064909180a960a9509485a094a154845390538053405390434052b64284328132a04140314321765042503250715021505130)) = box17457_12_gram18_run0 := by decide +kernel

private def box17457_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram18_run0.bind (run row17457Orientation.signs 16 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b0948193))).map Grid.toRows)
private def box17457_12_gram18_run32 : Option (Grid 12) := box17457_12_gram18_run32Rows.map Grid.ofRows
private theorem box17457_12_gram18_run32_eq : (box17457_12_gram18_run0.bind (run row17457Orientation.signs 16 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b0948193)) = box17457_12_gram18_run32 := by decide +kernel

private theorem box17457_12_gram18_run : box17457_12_gram16_right.bind (run row17457Orientation.signs 48 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b09481936052ba42b981b281b081a041659064909180a960a9509485a094a154845390538053405390434052b64284328132a04140314321765042503250715021505130) = box17457_12_gram18_run32 :=
  run_from_eq row17457Orientation.signs 32 16 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b09481936052ba42b981b281b081a041659064909180a960a9509485a094a154845390538053405390434052b64284328132a04140314321765042503250715021505130 box17457_12_gram18_run0_eq (box17457_12_gram18_run32_eq)

def box17457_12_gram18 : Tree 12 := .close 48 0xb086b6a4867287b1b08164a0ba90b6908690a09687a5a9b4a8b4b9a4b09481936052ba42b981b281b081a041659064909180a960a9509485a094a154845390538053405390434052b64284328132a04140314321765042503250715021505130
private theorem box17457_12_gram18_checked : box17457_12_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_12_gram18_run (by decide +kernel)

def box17457_12_gram16 : Tree 12 := .split 9 0x829592538091869086959283985332503240 0 5 (101418671339445) box17457_12_gram17 box17457_12_gram18
private theorem box17457_12_gram16_checked : box17457_12_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram16_run box17457_12_gram16_left_eq box17457_12_gram16_right_eq box17457_12_gram17_checked box17457_12_gram18_checked

def box17457_12_gram14 : Tree 12 := .split 17 0x403142504310914340314310403143104031431040314310a1548053405351306520 3 5 (-79831890683967) box17457_12_gram15 box17457_12_gram16
private theorem box17457_12_gram14_checked : box17457_12_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram14_run box17457_12_gram14_left_eq box17457_12_gram14_right_eq box17457_12_gram15_checked box17457_12_gram16_checked

def box17457_12_gram12 : Tree 12 := .split 6 0x712021303280b98598538053 0 5 (91309235077491) box17457_12_gram13 box17457_12_gram14
private theorem box17457_12_gram12_checked : box17457_12_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram12_run box17457_12_gram12_left_eq box17457_12_gram12_right_eq box17457_12_gram13_checked box17457_12_gram14_checked

def box17457_12_gram6 : Tree 12 := .split 0 0x0 3 5 (-90480636523868) box17457_12_gram7 box17457_12_gram12
private theorem box17457_12_gram6_checked : box17457_12_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram6_run box17457_12_gram6_left_eq box17457_12_gram6_right_eq box17457_12_gram7_checked box17457_12_gram12_checked

def box17457_12_gram4 : Tree 12 := .split 4 0xba4298534253b543 0 5 (71090362553583) box17457_12_gram5 box17457_12_gram6
private theorem box17457_12_gram4_checked : box17457_12_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_12_gram4_run box17457_12_gram4_left_eq box17457_12_gram4_right_eq box17457_12_gram5_checked box17457_12_gram6_checked

private def box17457_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_12_gram19_run0 : Option (Grid 12) := box17457_12_gram19_run0Rows.map Grid.ofRows
private theorem box17457_12_gram19_run0_eq : (box17457_12_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_12_gram19_run0 := by decide +kernel

private theorem box17457_12_gram19_run : box17457_12_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_12_gram19_run0 :=
  box17457_12_gram19_run0_eq

def box17457_12_gram19 : Tree 12 := .close 3 0x985353989853
private theorem box17457_12_gram19_checked : box17457_12_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_12_gram19_run (by decide +kernel)

def box17457_12_gram3 : Tree 12 := .split 1 0x7052 3 5 (-69183144844065) box17457_12_gram4 box17457_12_gram19
private theorem box17457_12_gram3_checked : box17457_12_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_12_gram3_run box17457_12_gram3_left_eq box17457_12_gram3_right_eq box17457_12_gram4_checked box17457_12_gram19_checked

private def box17457_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram2_right.bind (run row17457Orientation.signs 13 0x5082403143108091403143109143403143104031431040956590))).map Grid.toRows)
private def box17457_12_gram20_run0 : Option (Grid 12) := box17457_12_gram20_run0Rows.map Grid.ofRows
private theorem box17457_12_gram20_run0_eq : (box17457_12_gram2_right.bind (run row17457Orientation.signs 13 0x5082403143108091403143109143403143104031431040956590)) = box17457_12_gram20_run0 := by decide +kernel

private theorem box17457_12_gram20_run : box17457_12_gram2_right.bind (run row17457Orientation.signs 13 0x5082403143108091403143109143403143104031431040956590) = box17457_12_gram20_run0 :=
  box17457_12_gram20_run0_eq

private def box17457_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram20_run0 0 0 3 5 (-69183144844065) false).map Grid.toRows)
private def box17457_12_gram20_left : Option (Grid 12) := box17457_12_gram20_leftRows.map Grid.ofRows
private theorem box17457_12_gram20_left_eq : splitChild? row17457Orientation.signs box17457_12_gram20_run0 0 0 3 5 (-69183144844065) false = box17457_12_gram20_left := by decide +kernel

private def box17457_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_12_gram20_run0 0 0 3 5 (-69183144844065) true).map Grid.toRows)
private def box17457_12_gram20_right : Option (Grid 12) := box17457_12_gram20_rightRows.map Grid.ofRows
private theorem box17457_12_gram20_right_eq : splitChild? row17457Orientation.signs box17457_12_gram20_run0 0 0 3 5 (-69183144844065) true = box17457_12_gram20_right := by decide +kernel

private def box17457_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram20_left.bind (run row17457Orientation.signs 32 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a960985042502150a940534091405140214051304310a154b054914390435043ba428091a041403151304310b985a094a154425380534053b543914350434031985043505130))).map Grid.toRows)
private def box17457_12_gram21_run0 : Option (Grid 12) := box17457_12_gram21_run0Rows.map Grid.ofRows
private theorem box17457_12_gram21_run0_eq : (box17457_12_gram20_left.bind (run row17457Orientation.signs 32 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a960985042502150a940534091405140214051304310a154b054914390435043ba428091a041403151304310b985a094a154425380534053b543914350434031985043505130)) = box17457_12_gram21_run0 := by decide +kernel

private def box17457_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram21_run0.bind (run row17457Orientation.signs 32 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a96098504250))).map Grid.toRows)
private def box17457_12_gram21_run32 : Option (Grid 12) := box17457_12_gram21_run32Rows.map Grid.ofRows
private theorem box17457_12_gram21_run32_eq : (box17457_12_gram21_run0.bind (run row17457Orientation.signs 32 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a96098504250)) = box17457_12_gram21_run32 := by decide +kernel

private def box17457_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram21_run32.bind (run row17457Orientation.signs 15 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490))).map Grid.toRows)
private def box17457_12_gram21_run64 : Option (Grid 12) := box17457_12_gram21_run64Rows.map Grid.ofRows
private theorem box17457_12_gram21_run64_eq : (box17457_12_gram21_run32.bind (run row17457Orientation.signs 15 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490)) = box17457_12_gram21_run64 := by decide +kernel

private theorem box17457_12_gram21_run : box17457_12_gram20_left.bind (run row17457Orientation.signs 79 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a960985042502150a940534091405140214051304310a154b054914390435043ba428091a041403151304310b985a094a154425380534053b543914350434031985043505130) = box17457_12_gram21_run64 :=
  run_from_eq row17457Orientation.signs 32 47 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a960985042502150a940534091405140214051304310a154b054914390435043ba428091a041403151304310b985a094a154425380534053b543914350434031985043505130 box17457_12_gram21_run0_eq (run_from_eq row17457Orientation.signs 32 15 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a96098504250 box17457_12_gram21_run32_eq (box17457_12_gram21_run64_eq))

def box17457_12_gram21 : Tree 12 := .close 79 0xb08686b4b6a4b094945384538053b9434031b32164a0ba90b69086906490b980945021505340324051304310a0968695a9859485a8b4b094b0549853945384538053b94390435043b6428091b241a0414031a8908490b980a960985042502150a940534091405140214051304310a154b054914390435043ba428091a041403151304310b985a094a154425380534053b543914350434031985043505130
private theorem box17457_12_gram21_checked : box17457_12_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box17457_12_gram21_run (by decide +kernel)

private def box17457_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_12_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_12_gram22_run0 : Option (Grid 12) := box17457_12_gram22_run0Rows.map Grid.ofRows
private theorem box17457_12_gram22_run0_eq : (box17457_12_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_12_gram22_run0 := by decide +kernel

private theorem box17457_12_gram22_run : box17457_12_gram20_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_12_gram22_run0 :=
  box17457_12_gram22_run0_eq

def box17457_12_gram22 : Tree 12 := .close 3 0x985353989853
private theorem box17457_12_gram22_checked : box17457_12_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_12_gram22_run (by decide +kernel)

def box17457_12_gram20 : Tree 12 := .split 13 0x5082403143108091403143109143403143104031431040956590 3 5 (-69183144844065) box17457_12_gram21 box17457_12_gram22
private theorem box17457_12_gram20_checked : box17457_12_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram20_run box17457_12_gram20_left_eq box17457_12_gram20_right_eq box17457_12_gram21_checked box17457_12_gram22_checked

def box17457_12_gram2 : Tree 12 := .split 0 0x0 0 5 (111528107601399) box17457_12_gram3 box17457_12_gram20
private theorem box17457_12_gram2_checked : box17457_12_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_12_gram2_run box17457_12_gram2_left_eq box17457_12_gram2_right_eq box17457_12_gram3_checked box17457_12_gram20_checked

def box17457_12_gram0 : Tree 12 := .split 6 0x2130328097a5a875a094b382 3 5 (-111778128203671) box17457_12_gram1 box17457_12_gram2
private theorem box17457_12_gram0_checked : box17457_12_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_12_start = true :=
  Tree.checkToFrom_split_eq box17457_12_gram0_run box17457_12_gram0_left_eq box17457_12_gram0_right_eq box17457_12_gram1_checked box17457_12_gram2_checked

def box17457_12 : CoherenceTree 12 := .box box17457_12_gram0

theorem box17457_12_checked : box17457_12.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17457_12_gram0)
    box17457_12_start_eq box17457_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
