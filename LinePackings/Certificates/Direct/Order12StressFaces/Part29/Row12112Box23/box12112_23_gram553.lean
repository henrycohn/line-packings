module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram361_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_23_gram553_run0 : Option (Grid 12) := box12112_23_gram553_run0Rows.map Grid.ofRows
private theorem box12112_23_gram553_run0_eq : (box12112_23_gram361_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130)) = box12112_23_gram553_run0 := by decide +kernel

private theorem box12112_23_gram553_run : box12112_23_gram361_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130) = box12112_23_gram553_run0 :=
  box12112_23_gram553_run0_eq

private def box12112_23_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram553_run0 0 0 3 6 (-28451830305837) false).map Grid.toRows)
private def box12112_23_gram553_left : Option (Grid 12) := box12112_23_gram553_leftRows.map Grid.ofRows
private theorem box12112_23_gram553_left_eq : splitChild? row12112Orientation.signs box12112_23_gram553_run0 0 0 3 6 (-28451830305837) false = box12112_23_gram553_left := by decide +kernel

private def box12112_23_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram553_run0 0 0 3 6 (-28451830305837) true).map Grid.toRows)
private def box12112_23_gram553_right : Option (Grid 12) := box12112_23_gram553_rightRows.map Grid.ofRows
private theorem box12112_23_gram553_right_eq : splitChild? row12112Orientation.signs box12112_23_gram553_run0 0 0 3 6 (-28451830305837) true = box12112_23_gram553_right := by decide +kernel

private theorem box12112_23_gram554_run : box12112_23_gram553_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram553_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram553_left

private def box12112_23_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram553_left 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram554_left : Option (Grid 12) := box12112_23_gram554_leftRows.map Grid.ofRows
private theorem box12112_23_gram554_left_eq : splitChild? row12112Orientation.signs box12112_23_gram553_left 0 0 2 8 (-71586646132274) false = box12112_23_gram554_left := by decide +kernel

private def box12112_23_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram553_left 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram554_right : Option (Grid 12) := box12112_23_gram554_rightRows.map Grid.ofRows
private theorem box12112_23_gram554_right_eq : splitChild? row12112Orientation.signs box12112_23_gram553_left 0 0 2 8 (-71586646132274) true = box12112_23_gram554_right := by decide +kernel

private def box12112_23_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram554_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_23_gram555_run0 : Option (Grid 12) := box12112_23_gram555_run0Rows.map Grid.ofRows
private theorem box12112_23_gram555_run0_eq : (box12112_23_gram554_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_23_gram555_run0 := by decide +kernel

private theorem box12112_23_gram555_run : box12112_23_gram554_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_23_gram555_run0 :=
  box12112_23_gram555_run0_eq

private def box12112_23_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram555_run0 0 0 3 6 (-52098891734450) false).map Grid.toRows)
private def box12112_23_gram555_left : Option (Grid 12) := box12112_23_gram555_leftRows.map Grid.ofRows
private theorem box12112_23_gram555_left_eq : splitChild? row12112Orientation.signs box12112_23_gram555_run0 0 0 3 6 (-52098891734450) false = box12112_23_gram555_left := by decide +kernel

private def box12112_23_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram555_run0 0 0 3 6 (-52098891734450) true).map Grid.toRows)
private def box12112_23_gram555_right : Option (Grid 12) := box12112_23_gram555_rightRows.map Grid.ofRows
private theorem box12112_23_gram555_right_eq : splitChild? row12112Orientation.signs box12112_23_gram555_run0 0 0 3 6 (-52098891734450) true = box12112_23_gram555_right := by decide +kernel

private def box12112_23_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram555_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_23_gram556_run0 : Option (Grid 12) := box12112_23_gram556_run0Rows.map Grid.ofRows
private theorem box12112_23_gram556_run0_eq : (box12112_23_gram555_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_23_gram556_run0 := by decide +kernel

private theorem box12112_23_gram556_run : box12112_23_gram555_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_23_gram556_run0 :=
  box12112_23_gram556_run0_eq

def box12112_23_gram556 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_23_gram556_checked : box12112_23_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram556_run (by decide +kernel)

private def box12112_23_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram555_right.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_23_gram557_run0 : Option (Grid 12) := box12112_23_gram557_run0Rows.map Grid.ofRows
private theorem box12112_23_gram557_run0_eq : (box12112_23_gram555_right.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_23_gram557_run0 := by decide +kernel

private theorem box12112_23_gram557_run : box12112_23_gram555_right.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_23_gram557_run0 :=
  box12112_23_gram557_run0_eq

private def box12112_23_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram557_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram557_left : Option (Grid 12) := box12112_23_gram557_leftRows.map Grid.ofRows
private theorem box12112_23_gram557_left_eq : splitChild? row12112Orientation.signs box12112_23_gram557_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram557_left := by decide +kernel

private def box12112_23_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram557_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram557_right : Option (Grid 12) := box12112_23_gram557_rightRows.map Grid.ofRows
private theorem box12112_23_gram557_right_eq : splitChild? row12112Orientation.signs box12112_23_gram557_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram557_right := by decide +kernel

private def box12112_23_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram557_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_23_gram558_run0 : Option (Grid 12) := box12112_23_gram558_run0Rows.map Grid.ofRows
private theorem box12112_23_gram558_run0_eq : (box12112_23_gram557_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_23_gram558_run0 := by decide +kernel

private theorem box12112_23_gram558_run : box12112_23_gram557_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_23_gram558_run0 :=
  box12112_23_gram558_run0_eq

def box12112_23_gram558 : Tree 12 := .close 2 0x82968632
private theorem box12112_23_gram558_checked : box12112_23_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram558_run (by decide +kernel)

private def box12112_23_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram557_right.bind (run row12112Orientation.signs 32 0x927692859265768372839582658295628652927165988296928692857283718391829562863281329271829672838632927182967183918281329271918381739362713292719286728391838132))).map Grid.toRows)
private def box12112_23_gram559_run0 : Option (Grid 12) := box12112_23_gram559_run0Rows.map Grid.ofRows
private theorem box12112_23_gram559_run0_eq : (box12112_23_gram557_right.bind (run row12112Orientation.signs 32 0x927692859265768372839582658295628652927165988296928692857283718391829562863281329271829672838632927182967183918281329271918381739362713292719286728391838132)) = box12112_23_gram559_run0 := by decide +kernel

private def box12112_23_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram559_run0.bind (run row12112Orientation.signs 7 0x9276928592657683728395826582))).map Grid.toRows)
private def box12112_23_gram559_run32 : Option (Grid 12) := box12112_23_gram559_run32Rows.map Grid.ofRows
private theorem box12112_23_gram559_run32_eq : (box12112_23_gram559_run0.bind (run row12112Orientation.signs 7 0x9276928592657683728395826582)) = box12112_23_gram559_run32 := by decide +kernel

private theorem box12112_23_gram559_run : box12112_23_gram557_right.bind (run row12112Orientation.signs 39 0x927692859265768372839582658295628652927165988296928692857283718391829562863281329271829672838632927182967183918281329271918381739362713292719286728391838132) = box12112_23_gram559_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x927692859265768372839582658295628652927165988296928692857283718391829562863281329271829672838632927182967183918281329271918381739362713292719286728391838132 box12112_23_gram559_run0_eq (box12112_23_gram559_run32_eq)

def box12112_23_gram559 : Tree 12 := .close 39 0x927692859265768372839582658295628652927165988296928692857283718391829562863281329271829672838632927182967183918281329271918381739362713292719286728391838132
private theorem box12112_23_gram559_checked : box12112_23_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram559_run (by decide +kernel)

def box12112_23_gram557 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-94359057447180) box12112_23_gram558 box12112_23_gram559
private theorem box12112_23_gram557_checked : box12112_23_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram557_run box12112_23_gram557_left_eq box12112_23_gram557_right_eq box12112_23_gram558_checked box12112_23_gram559_checked

def box12112_23_gram555 : Tree 12 := .split 3 0x927172838632 3 6 (-52098891734450) box12112_23_gram556 box12112_23_gram557
private theorem box12112_23_gram555_checked : box12112_23_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram554_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram555_run box12112_23_gram555_left_eq box12112_23_gram555_right_eq box12112_23_gram556_checked box12112_23_gram557_checked

private def box12112_23_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram554_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132))).map Grid.toRows)
private def box12112_23_gram560_run0 : Option (Grid 12) := box12112_23_gram560_run0Rows.map Grid.ofRows
private theorem box12112_23_gram560_run0_eq : (box12112_23_gram554_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132)) = box12112_23_gram560_run0 := by decide +kernel

private theorem box12112_23_gram560_run : box12112_23_gram554_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132) = box12112_23_gram560_run0 :=
  box12112_23_gram560_run0_eq

def box12112_23_gram560 : Tree 12 := .close 7 0x4320438542855482842142858132
private theorem box12112_23_gram560_checked : box12112_23_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram554_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram560_run (by decide +kernel)

def box12112_23_gram554 : Tree 12 := .split 0 0x0 2 8 (-71586646132274) box12112_23_gram555 box12112_23_gram560
private theorem box12112_23_gram554_checked : box12112_23_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram553_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram554_run box12112_23_gram554_left_eq box12112_23_gram554_right_eq box12112_23_gram555_checked box12112_23_gram560_checked

private def box12112_23_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram553_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032))).map Grid.toRows)
private def box12112_23_gram561_run0 : Option (Grid 12) := box12112_23_gram561_run0Rows.map Grid.ofRows
private theorem box12112_23_gram561_run0_eq : (box12112_23_gram553_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032)) = box12112_23_gram561_run0 := by decide +kernel

private theorem box12112_23_gram561_run : box12112_23_gram553_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032) = box12112_23_gram561_run0 :=
  box12112_23_gram561_run0_eq

private def box12112_23_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram561_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram561_left : Option (Grid 12) := box12112_23_gram561_leftRows.map Grid.ofRows
private theorem box12112_23_gram561_left_eq : splitChild? row12112Orientation.signs box12112_23_gram561_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram561_left := by decide +kernel

private def box12112_23_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram561_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram561_right : Option (Grid 12) := box12112_23_gram561_rightRows.map Grid.ofRows
private theorem box12112_23_gram561_right_eq : splitChild? row12112Orientation.signs box12112_23_gram561_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram561_right := by decide +kernel

private def box12112_23_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram561_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram562_run0 : Option (Grid 12) := box12112_23_gram562_run0Rows.map Grid.ofRows
private theorem box12112_23_gram562_run0_eq : (box12112_23_gram561_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram562_run0 := by decide +kernel

private theorem box12112_23_gram562_run : box12112_23_gram561_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram562_run0 :=
  box12112_23_gram562_run0_eq

private def box12112_23_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram562_run0 0 0 3 6 (-4804768877224) false).map Grid.toRows)
private def box12112_23_gram562_left : Option (Grid 12) := box12112_23_gram562_leftRows.map Grid.ofRows
private theorem box12112_23_gram562_left_eq : splitChild? row12112Orientation.signs box12112_23_gram562_run0 0 0 3 6 (-4804768877224) false = box12112_23_gram562_left := by decide +kernel

private def box12112_23_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram562_run0 0 0 3 6 (-4804768877224) true).map Grid.toRows)
private def box12112_23_gram562_right : Option (Grid 12) := box12112_23_gram562_rightRows.map Grid.ofRows
private theorem box12112_23_gram562_right_eq : splitChild? row12112Orientation.signs box12112_23_gram562_run0 0 0 3 6 (-4804768877224) true = box12112_23_gram562_right := by decide +kernel

private def box12112_23_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram562_left.bind (run row12112Orientation.signs 4 0x9362927186737263))).map Grid.toRows)
private def box12112_23_gram563_run0 : Option (Grid 12) := box12112_23_gram563_run0Rows.map Grid.ofRows
private theorem box12112_23_gram563_run0_eq : (box12112_23_gram562_left.bind (run row12112Orientation.signs 4 0x9362927186737263)) = box12112_23_gram563_run0 := by decide +kernel

private theorem box12112_23_gram563_run : box12112_23_gram562_left.bind (run row12112Orientation.signs 4 0x9362927186737263) = box12112_23_gram563_run0 :=
  box12112_23_gram563_run0_eq

private def box12112_23_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram563_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram563_left : Option (Grid 12) := box12112_23_gram563_leftRows.map Grid.ofRows
private theorem box12112_23_gram563_left_eq : splitChild? row12112Orientation.signs box12112_23_gram563_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram563_left := by decide +kernel

private def box12112_23_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram563_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram563_right : Option (Grid 12) := box12112_23_gram563_rightRows.map Grid.ofRows
private theorem box12112_23_gram563_right_eq : splitChild? row12112Orientation.signs box12112_23_gram563_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram563_right := by decide +kernel

private def box12112_23_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram563_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_23_gram564_run0 : Option (Grid 12) := box12112_23_gram564_run0Rows.map Grid.ofRows
private theorem box12112_23_gram564_run0_eq : (box12112_23_gram563_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_23_gram564_run0 := by decide +kernel

private theorem box12112_23_gram564_run : box12112_23_gram563_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_23_gram564_run0 :=
  box12112_23_gram564_run0_eq

def box12112_23_gram564 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_23_gram564_checked : box12112_23_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram564_run (by decide +kernel)

private def box12112_23_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram563_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132))).map Grid.toRows)
private def box12112_23_gram565_run0 : Option (Grid 12) := box12112_23_gram565_run0Rows.map Grid.ofRows
private theorem box12112_23_gram565_run0_eq : (box12112_23_gram563_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132)) = box12112_23_gram565_run0 := by decide +kernel

private theorem box12112_23_gram565_run : box12112_23_gram563_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132) = box12112_23_gram565_run0 :=
  box12112_23_gram565_run0_eq

private def box12112_23_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram565_run0 0 0 3 6 (-16628299591531) false).map Grid.toRows)
private def box12112_23_gram565_left : Option (Grid 12) := box12112_23_gram565_leftRows.map Grid.ofRows
private theorem box12112_23_gram565_left_eq : splitChild? row12112Orientation.signs box12112_23_gram565_run0 0 0 3 6 (-16628299591531) false = box12112_23_gram565_left := by decide +kernel

private def box12112_23_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram565_run0 0 0 3 6 (-16628299591531) true).map Grid.toRows)
private def box12112_23_gram565_right : Option (Grid 12) := box12112_23_gram565_rightRows.map Grid.ofRows
private theorem box12112_23_gram565_right_eq : splitChild? row12112Orientation.signs box12112_23_gram565_run0 0 0 3 6 (-16628299591531) true = box12112_23_gram565_right := by decide +kernel

private def box12112_23_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram565_left.bind (run row12112Orientation.signs 10 0x9562927191829286867386327632653261326130))).map Grid.toRows)
private def box12112_23_gram566_run0 : Option (Grid 12) := box12112_23_gram566_run0Rows.map Grid.ofRows
private theorem box12112_23_gram566_run0_eq : (box12112_23_gram565_left.bind (run row12112Orientation.signs 10 0x9562927191829286867386327632653261326130)) = box12112_23_gram566_run0 := by decide +kernel

private theorem box12112_23_gram566_run : box12112_23_gram565_left.bind (run row12112Orientation.signs 10 0x9562927191829286867386327632653261326130) = box12112_23_gram566_run0 :=
  box12112_23_gram566_run0_eq

private def box12112_23_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram566_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram566_left : Option (Grid 12) := box12112_23_gram566_leftRows.map Grid.ofRows
private theorem box12112_23_gram566_left_eq : splitChild? row12112Orientation.signs box12112_23_gram566_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram566_left := by decide +kernel

private def box12112_23_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram566_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram566_right : Option (Grid 12) := box12112_23_gram566_rightRows.map Grid.ofRows
private theorem box12112_23_gram566_right_eq : splitChild? row12112Orientation.signs box12112_23_gram566_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram566_right := by decide +kernel

private def box12112_23_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram566_left.bind (run row12112Orientation.signs 4 0x8296863292717283))).map Grid.toRows)
private def box12112_23_gram567_run0 : Option (Grid 12) := box12112_23_gram567_run0Rows.map Grid.ofRows
private theorem box12112_23_gram567_run0_eq : (box12112_23_gram566_left.bind (run row12112Orientation.signs 4 0x8296863292717283)) = box12112_23_gram567_run0 := by decide +kernel

private theorem box12112_23_gram567_run : box12112_23_gram566_left.bind (run row12112Orientation.signs 4 0x8296863292717283) = box12112_23_gram567_run0 :=
  box12112_23_gram567_run0_eq

def box12112_23_gram567 : Tree 12 := .close 4 0x8296863292717283
private theorem box12112_23_gram567_checked : box12112_23_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram567_run (by decide +kernel)

private def box12112_23_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram566_right.bind (run row12112Orientation.signs 28 0x8642643284914281864184314321869043106198869291829082905292719071425190214021549692864285718365829182518286328132))).map Grid.toRows)
private def box12112_23_gram568_run0 : Option (Grid 12) := box12112_23_gram568_run0Rows.map Grid.ofRows
private theorem box12112_23_gram568_run0_eq : (box12112_23_gram566_right.bind (run row12112Orientation.signs 28 0x8642643284914281864184314321869043106198869291829082905292719071425190214021549692864285718365829182518286328132)) = box12112_23_gram568_run0 := by decide +kernel

private theorem box12112_23_gram568_run : box12112_23_gram566_right.bind (run row12112Orientation.signs 28 0x8642643284914281864184314321869043106198869291829082905292719071425190214021549692864285718365829182518286328132) = box12112_23_gram568_run0 :=
  box12112_23_gram568_run0_eq

def box12112_23_gram568 : Tree 12 := .close 28 0x8642643284914281864184314321869043106198869291829082905292719071425190214021549692864285718365829182518286328132
private theorem box12112_23_gram568_checked : box12112_23_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram568_run (by decide +kernel)

def box12112_23_gram566 : Tree 12 := .split 10 0x9562927191829286867386327632653261326130 2 8 (-82972851789727) box12112_23_gram567 box12112_23_gram568
private theorem box12112_23_gram566_checked : box12112_23_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram565_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram566_run box12112_23_gram566_left_eq box12112_23_gram566_right_eq box12112_23_gram567_checked box12112_23_gram568_checked

private def box12112_23_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram565_right.bind (run row12112Orientation.signs 5 0x61308673906276326032))).map Grid.toRows)
private def box12112_23_gram569_run0 : Option (Grid 12) := box12112_23_gram569_run0Rows.map Grid.ofRows
private theorem box12112_23_gram569_run0_eq : (box12112_23_gram565_right.bind (run row12112Orientation.signs 5 0x61308673906276326032)) = box12112_23_gram569_run0 := by decide +kernel

private theorem box12112_23_gram569_run : box12112_23_gram565_right.bind (run row12112Orientation.signs 5 0x61308673906276326032) = box12112_23_gram569_run0 :=
  box12112_23_gram569_run0_eq

private def box12112_23_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram569_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram569_left : Option (Grid 12) := box12112_23_gram569_leftRows.map Grid.ofRows
private theorem box12112_23_gram569_left_eq : splitChild? row12112Orientation.signs box12112_23_gram569_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram569_left := by decide +kernel

private def box12112_23_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram569_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram569_right : Option (Grid 12) := box12112_23_gram569_rightRows.map Grid.ofRows
private theorem box12112_23_gram569_right_eq : splitChild? row12112Orientation.signs box12112_23_gram569_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram569_right := by decide +kernel

private def box12112_23_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram569_left.bind (run row12112Orientation.signs 23 0x61946483849143918690938291829082905292868690906395829362927190718031928672837183918286328132))).map Grid.toRows)
private def box12112_23_gram570_run0 : Option (Grid 12) := box12112_23_gram570_run0Rows.map Grid.ofRows
private theorem box12112_23_gram570_run0_eq : (box12112_23_gram569_left.bind (run row12112Orientation.signs 23 0x61946483849143918690938291829082905292868690906395829362927190718031928672837183918286328132)) = box12112_23_gram570_run0 := by decide +kernel

private theorem box12112_23_gram570_run : box12112_23_gram569_left.bind (run row12112Orientation.signs 23 0x61946483849143918690938291829082905292868690906395829362927190718031928672837183918286328132) = box12112_23_gram570_run0 :=
  box12112_23_gram570_run0_eq

def box12112_23_gram570 : Tree 12 := .close 23 0x61946483849143918690938291829082905292868690906395829362927190718031928672837183918286328132
private theorem box12112_23_gram570_checked : box12112_23_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram569_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram570_run (by decide +kernel)

private def box12112_23_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram569_right.bind (run row12112Orientation.signs 9 0x619464838453432143109182402142855382))).map Grid.toRows)
private def box12112_23_gram571_run0 : Option (Grid 12) := box12112_23_gram571_run0Rows.map Grid.ofRows
private theorem box12112_23_gram571_run0_eq : (box12112_23_gram569_right.bind (run row12112Orientation.signs 9 0x619464838453432143109182402142855382)) = box12112_23_gram571_run0 := by decide +kernel

private theorem box12112_23_gram571_run : box12112_23_gram569_right.bind (run row12112Orientation.signs 9 0x619464838453432143109182402142855382) = box12112_23_gram571_run0 :=
  box12112_23_gram571_run0_eq

def box12112_23_gram571 : Tree 12 := .close 9 0x619464838453432143109182402142855382
private theorem box12112_23_gram571_checked : box12112_23_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram569_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram571_run (by decide +kernel)

def box12112_23_gram569 : Tree 12 := .split 5 0x61308673906276326032 2 8 (-82972851789727) box12112_23_gram570 box12112_23_gram571
private theorem box12112_23_gram569_checked : box12112_23_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram569_run box12112_23_gram569_left_eq box12112_23_gram569_right_eq box12112_23_gram570_checked box12112_23_gram571_checked

def box12112_23_gram565 : Tree 12 := .split 7 0x8132817371327032728391838132 3 6 (-16628299591531) box12112_23_gram566 box12112_23_gram569
private theorem box12112_23_gram565_checked : box12112_23_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram565_run box12112_23_gram565_left_eq box12112_23_gram565_right_eq box12112_23_gram566_checked box12112_23_gram569_checked

def box12112_23_gram563 : Tree 12 := .split 4 0x9362927186737263 2 8 (-94359057447180) box12112_23_gram564 box12112_23_gram565
private theorem box12112_23_gram563_checked : box12112_23_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram563_run box12112_23_gram563_left_eq box12112_23_gram563_right_eq box12112_23_gram564_checked box12112_23_gram565_checked

private theorem box12112_23_gram572_run : box12112_23_gram562_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram562_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram562_right

private def box12112_23_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram562_right 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram572_left : Option (Grid 12) := box12112_23_gram572_leftRows.map Grid.ofRows
private theorem box12112_23_gram572_left_eq : splitChild? row12112Orientation.signs box12112_23_gram562_right 0 0 2 8 (-94359057447180) false = box12112_23_gram572_left := by decide +kernel

private def box12112_23_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram562_right 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram572_right : Option (Grid 12) := box12112_23_gram572_rightRows.map Grid.ofRows
private theorem box12112_23_gram572_right_eq : splitChild? row12112Orientation.signs box12112_23_gram562_right 0 0 2 8 (-94359057447180) true = box12112_23_gram572_right := by decide +kernel

private def box12112_23_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram572_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132))).map Grid.toRows)
private def box12112_23_gram573_run0 : Option (Grid 12) := box12112_23_gram573_run0Rows.map Grid.ofRows
private theorem box12112_23_gram573_run0_eq : (box12112_23_gram572_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132)) = box12112_23_gram573_run0 := by decide +kernel

private theorem box12112_23_gram573_run : box12112_23_gram572_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132) = box12112_23_gram573_run0 :=
  box12112_23_gram573_run0_eq

private def box12112_23_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram573_run0 0 0 3 6 (7018761837082) false).map Grid.toRows)
private def box12112_23_gram573_left : Option (Grid 12) := box12112_23_gram573_leftRows.map Grid.ofRows
private theorem box12112_23_gram573_left_eq : splitChild? row12112Orientation.signs box12112_23_gram573_run0 0 0 3 6 (7018761837082) false = box12112_23_gram573_left := by decide +kernel

private def box12112_23_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram573_run0 0 0 3 6 (7018761837082) true).map Grid.toRows)
private def box12112_23_gram573_right : Option (Grid 12) := box12112_23_gram573_rightRows.map Grid.ofRows
private theorem box12112_23_gram573_right_eq : splitChild? row12112Orientation.signs box12112_23_gram573_run0 0 0 3 6 (7018761837082) true = box12112_23_gram573_right := by decide +kernel

private def box12112_23_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram573_left.bind (run row12112Orientation.signs 11 0x80328296928686329271829692869183867393628632))).map Grid.toRows)
private def box12112_23_gram574_run0 : Option (Grid 12) := box12112_23_gram574_run0Rows.map Grid.ofRows
private theorem box12112_23_gram574_run0_eq : (box12112_23_gram573_left.bind (run row12112Orientation.signs 11 0x80328296928686329271829692869183867393628632)) = box12112_23_gram574_run0 := by decide +kernel

private theorem box12112_23_gram574_run : box12112_23_gram573_left.bind (run row12112Orientation.signs 11 0x80328296928686329271829692869183867393628632) = box12112_23_gram574_run0 :=
  box12112_23_gram574_run0_eq

def box12112_23_gram574 : Tree 12 := .close 11 0x80328296928686329271829692869183867393628632
private theorem box12112_23_gram574_checked : box12112_23_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram573_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram574_run (by decide +kernel)

private def box12112_23_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram573_right.bind (run row12112Orientation.signs 32 0x964164906480613061986098809690869183816380639362905284919271907140318690928690659183718381638063958265829562936243919271907186909286918371838163806393629271907190318690918390639362928686909063936292868690907190637063936292717683918386739362613260326130))).map Grid.toRows)
private def box12112_23_gram575_run0 : Option (Grid 12) := box12112_23_gram575_run0Rows.map Grid.ofRows
private theorem box12112_23_gram575_run0_eq : (box12112_23_gram573_right.bind (run row12112Orientation.signs 32 0x964164906480613061986098809690869183816380639362905284919271907140318690928690659183718381638063958265829562936243919271907186909286918371838163806393629271907190318690918390639362928686909063936292868690907190637063936292717683918386739362613260326130)) = box12112_23_gram575_run0 := by decide +kernel

private def box12112_23_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram575_run0.bind (run row12112Orientation.signs 31 0x9641649064806130619860988096908691838163806393629052849192719071403186909286906591837183816380639582658295629362439192719071))).map Grid.toRows)
private def box12112_23_gram575_run32 : Option (Grid 12) := box12112_23_gram575_run32Rows.map Grid.ofRows
private theorem box12112_23_gram575_run32_eq : (box12112_23_gram575_run0.bind (run row12112Orientation.signs 31 0x9641649064806130619860988096908691838163806393629052849192719071403186909286906591837183816380639582658295629362439192719071)) = box12112_23_gram575_run32 := by decide +kernel

private theorem box12112_23_gram575_run : box12112_23_gram573_right.bind (run row12112Orientation.signs 63 0x964164906480613061986098809690869183816380639362905284919271907140318690928690659183718381638063958265829562936243919271907186909286918371838163806393629271907190318690918390639362928686909063936292868690907190637063936292717683918386739362613260326130) = box12112_23_gram575_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x964164906480613061986098809690869183816380639362905284919271907140318690928690659183718381638063958265829562936243919271907186909286918371838163806393629271907190318690918390639362928686909063936292868690907190637063936292717683918386739362613260326130 box12112_23_gram575_run0_eq (box12112_23_gram575_run32_eq)

def box12112_23_gram575 : Tree 12 := .close 63 0x964164906480613061986098809690869183816380639362905284919271907140318690928690659183718381638063958265829562936243919271907186909286918371838163806393629271907190318690918390639362928686909063936292868690907190637063936292717683918386739362613260326130
private theorem box12112_23_gram575_checked : box12112_23_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram573_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram575_run (by decide +kernel)

def box12112_23_gram573 : Tree 12 := .split 10 0x9271903172859183936292717521728386328132 3 6 (7018761837082) box12112_23_gram574 box12112_23_gram575
private theorem box12112_23_gram573_checked : box12112_23_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram572_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram573_run box12112_23_gram573_left_eq box12112_23_gram573_right_eq box12112_23_gram574_checked box12112_23_gram575_checked

private def box12112_23_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram572_right.bind (run row12112Orientation.signs 2 0x92714285))).map Grid.toRows)
private def box12112_23_gram576_run0 : Option (Grid 12) := box12112_23_gram576_run0Rows.map Grid.ofRows
private theorem box12112_23_gram576_run0_eq : (box12112_23_gram572_right.bind (run row12112Orientation.signs 2 0x92714285)) = box12112_23_gram576_run0 := by decide +kernel

private theorem box12112_23_gram576_run : box12112_23_gram572_right.bind (run row12112Orientation.signs 2 0x92714285) = box12112_23_gram576_run0 :=
  box12112_23_gram576_run0_eq

private def box12112_23_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram576_run0 0 0 3 6 (7018761837082) false).map Grid.toRows)
private def box12112_23_gram576_left : Option (Grid 12) := box12112_23_gram576_leftRows.map Grid.ofRows
private theorem box12112_23_gram576_left_eq : splitChild? row12112Orientation.signs box12112_23_gram576_run0 0 0 3 6 (7018761837082) false = box12112_23_gram576_left := by decide +kernel

private def box12112_23_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram576_run0 0 0 3 6 (7018761837082) true).map Grid.toRows)
private def box12112_23_gram576_right : Option (Grid 12) := box12112_23_gram576_rightRows.map Grid.ofRows
private theorem box12112_23_gram576_right_eq : splitChild? row12112Orientation.signs box12112_23_gram576_run0 0 0 3 6 (7018761837082) true = box12112_23_gram576_right := by decide +kernel

private def box12112_23_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram576_left.bind (run row12112Orientation.signs 4 0x9021867372636130))).map Grid.toRows)
private def box12112_23_gram577_run0 : Option (Grid 12) := box12112_23_gram577_run0Rows.map Grid.ofRows
private theorem box12112_23_gram577_run0_eq : (box12112_23_gram576_left.bind (run row12112Orientation.signs 4 0x9021867372636130)) = box12112_23_gram577_run0 := by decide +kernel

private theorem box12112_23_gram577_run : box12112_23_gram576_left.bind (run row12112Orientation.signs 4 0x9021867372636130) = box12112_23_gram577_run0 :=
  box12112_23_gram577_run0_eq

private def box12112_23_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram577_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram577_left : Option (Grid 12) := box12112_23_gram577_leftRows.map Grid.ofRows
private theorem box12112_23_gram577_left_eq : splitChild? row12112Orientation.signs box12112_23_gram577_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram577_left := by decide +kernel

private def box12112_23_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram577_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram577_right : Option (Grid 12) := box12112_23_gram577_rightRows.map Grid.ofRows
private theorem box12112_23_gram577_right_eq : splitChild? row12112Orientation.signs box12112_23_gram577_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram577_right := by decide +kernel

private def box12112_23_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram577_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132))).map Grid.toRows)
private def box12112_23_gram578_run0 : Option (Grid 12) := box12112_23_gram578_run0Rows.map Grid.ofRows
private theorem box12112_23_gram578_run0_eq : (box12112_23_gram577_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132)) = box12112_23_gram578_run0 := by decide +kernel

private theorem box12112_23_gram578_run : box12112_23_gram577_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132) = box12112_23_gram578_run0 :=
  box12112_23_gram578_run0_eq

private def box12112_23_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram578_run0 0 0 2 3 (96510860179086) false).map Grid.toRows)
private def box12112_23_gram578_left : Option (Grid 12) := box12112_23_gram578_leftRows.map Grid.ofRows
private theorem box12112_23_gram578_left_eq : splitChild? row12112Orientation.signs box12112_23_gram578_run0 0 0 2 3 (96510860179086) false = box12112_23_gram578_left := by decide +kernel

private def box12112_23_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram578_run0 0 0 2 3 (96510860179086) true).map Grid.toRows)
private def box12112_23_gram578_right : Option (Grid 12) := box12112_23_gram578_rightRows.map Grid.ofRows
private theorem box12112_23_gram578_right_eq : splitChild? row12112Orientation.signs box12112_23_gram578_run0 0 0 2 3 (96510860179086) true = box12112_23_gram578_right := by decide +kernel

private def box12112_23_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram578_left.bind (run row12112Orientation.signs 10 0x4362643242818431432143104210813240212130))).map Grid.toRows)
private def box12112_23_gram579_run0 : Option (Grid 12) := box12112_23_gram579_run0Rows.map Grid.ofRows
private theorem box12112_23_gram579_run0_eq : (box12112_23_gram578_left.bind (run row12112Orientation.signs 10 0x4362643242818431432143104210813240212130)) = box12112_23_gram579_run0 := by decide +kernel

private theorem box12112_23_gram579_run : box12112_23_gram578_left.bind (run row12112Orientation.signs 10 0x4362643242818431432143104210813240212130) = box12112_23_gram579_run0 :=
  box12112_23_gram579_run0_eq

def box12112_23_gram579 : Tree 12 := .close 10 0x4362643242818431432143104210813240212130
private theorem box12112_23_gram579_checked : box12112_23_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram578_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram579_run (by decide +kernel)

private def box12112_23_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram578_right.bind (run row12112Orientation.signs 18 0x619464838453538243218690532043104210321090635082936261328032603240212130))).map Grid.toRows)
private def box12112_23_gram580_run0 : Option (Grid 12) := box12112_23_gram580_run0Rows.map Grid.ofRows
private theorem box12112_23_gram580_run0_eq : (box12112_23_gram578_right.bind (run row12112Orientation.signs 18 0x619464838453538243218690532043104210321090635082936261328032603240212130)) = box12112_23_gram580_run0 := by decide +kernel

private theorem box12112_23_gram580_run : box12112_23_gram578_right.bind (run row12112Orientation.signs 18 0x619464838453538243218690532043104210321090635082936261328032603240212130) = box12112_23_gram580_run0 :=
  box12112_23_gram580_run0_eq

def box12112_23_gram580 : Tree 12 := .close 18 0x619464838453538243218690532043104210321090635082936261328032603240212130
private theorem box12112_23_gram580_checked : box12112_23_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram578_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram580_run (by decide +kernel)

def box12112_23_gram578 : Tree 12 := .split 6 0x907191837063936276838132 2 3 (96510860179086) box12112_23_gram579 box12112_23_gram580
private theorem box12112_23_gram578_checked : box12112_23_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram578_run box12112_23_gram578_left_eq box12112_23_gram578_right_eq box12112_23_gram579_checked box12112_23_gram580_checked

private def box12112_23_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram577_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665329571752140214285728371835382918251828132))).map Grid.toRows)
private def box12112_23_gram581_run0 : Option (Grid 12) := box12112_23_gram581_run0Rows.map Grid.ofRows
private theorem box12112_23_gram581_run0_eq : (box12112_23_gram577_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665329571752140214285728371835382918251828132)) = box12112_23_gram581_run0 := by decide +kernel

private theorem box12112_23_gram581_run : box12112_23_gram577_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665329571752140214285728371835382918251828132) = box12112_23_gram581_run0 :=
  box12112_23_gram581_run0_eq

def box12112_23_gram581 : Tree 12 := .close 19 0x4362643242814251843143214310549665329571752140214285728371835382918251828132
private theorem box12112_23_gram581_checked : box12112_23_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram577_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram581_run (by decide +kernel)

def box12112_23_gram577 : Tree 12 := .split 4 0x9021867372636130 2 8 (-82972851789727) box12112_23_gram578 box12112_23_gram581
private theorem box12112_23_gram577_checked : box12112_23_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram577_run box12112_23_gram577_left_eq box12112_23_gram577_right_eq box12112_23_gram578_checked box12112_23_gram581_checked

private def box12112_23_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram576_right.bind (run row12112Orientation.signs 6 0x902172638652653260326130))).map Grid.toRows)
private def box12112_23_gram582_run0 : Option (Grid 12) := box12112_23_gram582_run0Rows.map Grid.ofRows
private theorem box12112_23_gram582_run0_eq : (box12112_23_gram576_right.bind (run row12112Orientation.signs 6 0x902172638652653260326130)) = box12112_23_gram582_run0 := by decide +kernel

private theorem box12112_23_gram582_run : box12112_23_gram576_right.bind (run row12112Orientation.signs 6 0x902172638652653260326130) = box12112_23_gram582_run0 :=
  box12112_23_gram582_run0_eq

private def box12112_23_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram582_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram582_left : Option (Grid 12) := box12112_23_gram582_leftRows.map Grid.ofRows
private theorem box12112_23_gram582_left_eq : splitChild? row12112Orientation.signs box12112_23_gram582_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram582_left := by decide +kernel

private def box12112_23_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram582_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram582_right : Option (Grid 12) := box12112_23_gram582_rightRows.map Grid.ofRows
private theorem box12112_23_gram582_right_eq : splitChild? row12112Orientation.signs box12112_23_gram582_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram582_right := by decide +kernel

private def box12112_23_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram582_left.bind (run row12112Orientation.signs 11 0x86909071918390637063936292717683728386328132))).map Grid.toRows)
private def box12112_23_gram583_run0 : Option (Grid 12) := box12112_23_gram583_run0Rows.map Grid.ofRows
private theorem box12112_23_gram583_run0_eq : (box12112_23_gram582_left.bind (run row12112Orientation.signs 11 0x86909071918390637063936292717683728386328132)) = box12112_23_gram583_run0 := by decide +kernel

private theorem box12112_23_gram583_run : box12112_23_gram582_left.bind (run row12112Orientation.signs 11 0x86909071918390637063936292717683728386328132) = box12112_23_gram583_run0 :=
  box12112_23_gram583_run0_eq

private def box12112_23_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram583_run0 0 0 2 3 (96510860179086) false).map Grid.toRows)
private def box12112_23_gram583_left : Option (Grid 12) := box12112_23_gram583_leftRows.map Grid.ofRows
private theorem box12112_23_gram583_left_eq : splitChild? row12112Orientation.signs box12112_23_gram583_run0 0 0 2 3 (96510860179086) false = box12112_23_gram583_left := by decide +kernel

private def box12112_23_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram583_run0 0 0 2 3 (96510860179086) true).map Grid.toRows)
private def box12112_23_gram583_right : Option (Grid 12) := box12112_23_gram583_rightRows.map Grid.ofRows
private theorem box12112_23_gram583_right_eq : splitChild? row12112Orientation.signs box12112_23_gram583_run0 0 0 2 3 (96510860179086) true = box12112_23_gram583_right := by decide +kernel

private def box12112_23_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram583_left.bind (run row12112Orientation.signs 14 0x54324381428184618641843143214310421086328132613240212130))).map Grid.toRows)
private def box12112_23_gram584_run0 : Option (Grid 12) := box12112_23_gram584_run0Rows.map Grid.ofRows
private theorem box12112_23_gram584_run0_eq : (box12112_23_gram583_left.bind (run row12112Orientation.signs 14 0x54324381428184618641843143214310421086328132613240212130)) = box12112_23_gram584_run0 := by decide +kernel

private theorem box12112_23_gram584_run : box12112_23_gram583_left.bind (run row12112Orientation.signs 14 0x54324381428184618641843143214310421086328132613240212130) = box12112_23_gram584_run0 :=
  box12112_23_gram584_run0_eq

def box12112_23_gram584 : Tree 12 := .close 14 0x54324381428184618641843143214310421086328132613240212130
private theorem box12112_23_gram584_checked : box12112_23_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram584_run (by decide +kernel)

private def box12112_23_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram583_right.bind (run row12112Orientation.signs 13 0x6194648384538632613243218690431042103210603240212130))).map Grid.toRows)
private def box12112_23_gram585_run0 : Option (Grid 12) := box12112_23_gram585_run0Rows.map Grid.ofRows
private theorem box12112_23_gram585_run0_eq : (box12112_23_gram583_right.bind (run row12112Orientation.signs 13 0x6194648384538632613243218690431042103210603240212130)) = box12112_23_gram585_run0 := by decide +kernel

private theorem box12112_23_gram585_run : box12112_23_gram583_right.bind (run row12112Orientation.signs 13 0x6194648384538632613243218690431042103210603240212130) = box12112_23_gram585_run0 :=
  box12112_23_gram585_run0_eq

def box12112_23_gram585 : Tree 12 := .close 13 0x6194648384538632613243218690431042103210603240212130
private theorem box12112_23_gram585_checked : box12112_23_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram585_run (by decide +kernel)

def box12112_23_gram583 : Tree 12 := .split 11 0x86909071918390637063936292717683728386328132 2 3 (96510860179086) box12112_23_gram584 box12112_23_gram585
private theorem box12112_23_gram583_checked : box12112_23_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram583_run box12112_23_gram583_left_eq box12112_23_gram583_right_eq box12112_23_gram584_checked box12112_23_gram585_checked

private def box12112_23_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram582_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132))).map Grid.toRows)
private def box12112_23_gram586_run0 : Option (Grid 12) := box12112_23_gram586_run0Rows.map Grid.ofRows
private theorem box12112_23_gram586_run0_eq : (box12112_23_gram582_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132)) = box12112_23_gram586_run0 := by decide +kernel

private theorem box12112_23_gram586_run : box12112_23_gram582_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132) = box12112_23_gram586_run0 :=
  box12112_23_gram586_run0_eq

def box12112_23_gram586 : Tree 12 := .close 18 0x436264324281425184314321431054966532957175214021428572837183538251828132
private theorem box12112_23_gram586_checked : box12112_23_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram586_run (by decide +kernel)

def box12112_23_gram582 : Tree 12 := .split 6 0x902172638652653260326130 2 8 (-82972851789727) box12112_23_gram583 box12112_23_gram586
private theorem box12112_23_gram582_checked : box12112_23_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram576_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram582_run box12112_23_gram582_left_eq box12112_23_gram582_right_eq box12112_23_gram583_checked box12112_23_gram586_checked

def box12112_23_gram576 : Tree 12 := .split 2 0x92714285 3 6 (7018761837082) box12112_23_gram577 box12112_23_gram582
private theorem box12112_23_gram576_checked : box12112_23_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram572_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram576_run box12112_23_gram576_left_eq box12112_23_gram576_right_eq box12112_23_gram577_checked box12112_23_gram582_checked

def box12112_23_gram572 : Tree 12 := .split 0 0x0 2 8 (-94359057447180) box12112_23_gram573 box12112_23_gram576
private theorem box12112_23_gram572_checked : box12112_23_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram572_run box12112_23_gram572_left_eq box12112_23_gram572_right_eq box12112_23_gram573_checked box12112_23_gram576_checked

def box12112_23_gram562 : Tree 12 := .split 1 0x7283 3 6 (-4804768877224) box12112_23_gram563 box12112_23_gram572
private theorem box12112_23_gram562_checked : box12112_23_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram562_run box12112_23_gram562_left_eq box12112_23_gram562_right_eq box12112_23_gram563_checked box12112_23_gram572_checked

private def box12112_23_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram561_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132))).map Grid.toRows)
private def box12112_23_gram587_run0 : Option (Grid 12) := box12112_23_gram587_run0Rows.map Grid.ofRows
private theorem box12112_23_gram587_run0_eq : (box12112_23_gram561_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132)) = box12112_23_gram587_run0 := by decide +kernel

private theorem box12112_23_gram587_run : box12112_23_gram561_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132) = box12112_23_gram587_run0 :=
  box12112_23_gram587_run0_eq

def box12112_23_gram587 : Tree 12 := .close 7 0x4320438542855482842142858132
private theorem box12112_23_gram587_checked : box12112_23_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram587_run (by decide +kernel)

def box12112_23_gram561 : Tree 12 := .split 6 0x513250325120506365326032 2 8 (-71586646132274) box12112_23_gram562 box12112_23_gram587
private theorem box12112_23_gram561_checked : box12112_23_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram553_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram561_run box12112_23_gram561_left_eq box12112_23_gram561_right_eq box12112_23_gram562_checked box12112_23_gram587_checked

def box12112_23_gram553 : Tree 12 := .split 13 0x3210213032102130421032102130321021303210213032102130 3 6 (-28451830305837) box12112_23_gram554 box12112_23_gram561
theorem box12112_23_gram553_checked : box12112_23_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram553_run box12112_23_gram553_left_eq box12112_23_gram553_right_eq box12112_23_gram554_checked box12112_23_gram561_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
