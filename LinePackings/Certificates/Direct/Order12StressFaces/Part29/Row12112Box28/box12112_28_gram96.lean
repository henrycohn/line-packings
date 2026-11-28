module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram95_left.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_28_gram96_run0 : Option (Grid 12) := box12112_28_gram96_run0Rows.map Grid.ofRows
private theorem box12112_28_gram96_run0_eq : (box12112_28_gram95_left.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_28_gram96_run0 := by decide +kernel

private theorem box12112_28_gram96_run : box12112_28_gram95_left.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_28_gram96_run0 :=
  box12112_28_gram96_run0_eq

private def box12112_28_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram96_run0 0 0 2 8 (-139632807724321) false).map Grid.toRows)
private def box12112_28_gram96_left : Option (Grid 12) := box12112_28_gram96_leftRows.map Grid.ofRows
private theorem box12112_28_gram96_left_eq : splitChild? row12112Orientation.signs box12112_28_gram96_run0 0 0 2 8 (-139632807724321) false = box12112_28_gram96_left := by decide +kernel

private def box12112_28_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram96_run0 0 0 2 8 (-139632807724321) true).map Grid.toRows)
private def box12112_28_gram96_right : Option (Grid 12) := box12112_28_gram96_rightRows.map Grid.ofRows
private theorem box12112_28_gram96_right_eq : splitChild? row12112Orientation.signs box12112_28_gram96_run0 0 0 2 8 (-139632807724321) true = box12112_28_gram96_right := by decide +kernel

private def box12112_28_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram96_left.bind (run row12112Orientation.signs 5 0x61729286768372838632))).map Grid.toRows)
private def box12112_28_gram97_run0 : Option (Grid 12) := box12112_28_gram97_run0Rows.map Grid.ofRows
private theorem box12112_28_gram97_run0_eq : (box12112_28_gram96_left.bind (run row12112Orientation.signs 5 0x61729286768372838632)) = box12112_28_gram97_run0 := by decide +kernel

private theorem box12112_28_gram97_run : box12112_28_gram96_left.bind (run row12112Orientation.signs 5 0x61729286768372838632) = box12112_28_gram97_run0 :=
  box12112_28_gram97_run0_eq

private def box12112_28_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram97_run0 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram97_left : Option (Grid 12) := box12112_28_gram97_leftRows.map Grid.ofRows
private theorem box12112_28_gram97_left_eq : splitChild? row12112Orientation.signs box12112_28_gram97_run0 0 0 2 3 (41018641933202) false = box12112_28_gram97_left := by decide +kernel

private def box12112_28_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram97_run0 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram97_right : Option (Grid 12) := box12112_28_gram97_rightRows.map Grid.ofRows
private theorem box12112_28_gram97_right_eq : splitChild? row12112Orientation.signs box12112_28_gram97_run0 0 0 2 3 (41018641933202) true = box12112_28_gram97_right := by decide +kernel

private def box12112_28_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram97_left.bind (run row12112Orientation.signs 3 0x728391722130))).map Grid.toRows)
private def box12112_28_gram98_run0 : Option (Grid 12) := box12112_28_gram98_run0Rows.map Grid.ofRows
private theorem box12112_28_gram98_run0_eq : (box12112_28_gram97_left.bind (run row12112Orientation.signs 3 0x728391722130)) = box12112_28_gram98_run0 := by decide +kernel

private theorem box12112_28_gram98_run : box12112_28_gram97_left.bind (run row12112Orientation.signs 3 0x728391722130) = box12112_28_gram98_run0 :=
  box12112_28_gram98_run0_eq

private def box12112_28_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram98_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram98_left : Option (Grid 12) := box12112_28_gram98_leftRows.map Grid.ofRows
private theorem box12112_28_gram98_left_eq : splitChild? row12112Orientation.signs box12112_28_gram98_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram98_left := by decide +kernel

private def box12112_28_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram98_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram98_right : Option (Grid 12) := box12112_28_gram98_rightRows.map Grid.ofRows
private theorem box12112_28_gram98_right_eq : splitChild? row12112Orientation.signs box12112_28_gram98_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram98_right := by decide +kernel

private def box12112_28_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram98_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632))).map Grid.toRows)
private def box12112_28_gram99_run0 : Option (Grid 12) := box12112_28_gram99_run0Rows.map Grid.ofRows
private theorem box12112_28_gram99_run0_eq : (box12112_28_gram98_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632)) = box12112_28_gram99_run0 := by decide +kernel

private theorem box12112_28_gram99_run : box12112_28_gram98_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632) = box12112_28_gram99_run0 :=
  box12112_28_gram99_run0_eq

def box12112_28_gram99 : Tree 12 := .close 8 0x32969263936292719276768372638632
private theorem box12112_28_gram99_checked : box12112_28_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram99_run (by decide +kernel)

private def box12112_28_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram98_right.bind (run row12112Orientation.signs 7 0x9172927671329286768386736532))).map Grid.toRows)
private def box12112_28_gram100_run0 : Option (Grid 12) := box12112_28_gram100_run0Rows.map Grid.ofRows
private theorem box12112_28_gram100_run0_eq : (box12112_28_gram98_right.bind (run row12112Orientation.signs 7 0x9172927671329286768386736532)) = box12112_28_gram100_run0 := by decide +kernel

private theorem box12112_28_gram100_run : box12112_28_gram98_right.bind (run row12112Orientation.signs 7 0x9172927671329286768386736532) = box12112_28_gram100_run0 :=
  box12112_28_gram100_run0_eq

private def box12112_28_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram100_run0 0 0 2 8 (-149968445074544) false).map Grid.toRows)
private def box12112_28_gram100_left : Option (Grid 12) := box12112_28_gram100_leftRows.map Grid.ofRows
private theorem box12112_28_gram100_left_eq : splitChild? row12112Orientation.signs box12112_28_gram100_run0 0 0 2 8 (-149968445074544) false = box12112_28_gram100_left := by decide +kernel

private def box12112_28_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram100_run0 0 0 2 8 (-149968445074544) true).map Grid.toRows)
private def box12112_28_gram100_right : Option (Grid 12) := box12112_28_gram100_rightRows.map Grid.ofRows
private theorem box12112_28_gram100_right_eq : splitChild? row12112Orientation.signs box12112_28_gram100_run0 0 0 2 8 (-149968445074544) true = box12112_28_gram100_right := by decide +kernel

private def box12112_28_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram100_left.bind (run row12112Orientation.signs 23 0x97212130729821973296978392639172928593659563653292715396936595829172713292719276768372838632))).map Grid.toRows)
private def box12112_28_gram101_run0 : Option (Grid 12) := box12112_28_gram101_run0Rows.map Grid.ofRows
private theorem box12112_28_gram101_run0_eq : (box12112_28_gram100_left.bind (run row12112Orientation.signs 23 0x97212130729821973296978392639172928593659563653292715396936595829172713292719276768372838632)) = box12112_28_gram101_run0 := by decide +kernel

private theorem box12112_28_gram101_run : box12112_28_gram100_left.bind (run row12112Orientation.signs 23 0x97212130729821973296978392639172928593659563653292715396936595829172713292719276768372838632) = box12112_28_gram101_run0 :=
  box12112_28_gram101_run0_eq

def box12112_28_gram101 : Tree 12 := .close 23 0x97212130729821973296978392639172928593659563653292715396936595829172713292719276768372838632
private theorem box12112_28_gram101_checked : box12112_28_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram101_run (by decide +kernel)

private def box12112_28_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram100_right.bind (run row12112Orientation.signs 12 0x958292839271936595829172653271329271927672835382))).map Grid.toRows)
private def box12112_28_gram102_run0 : Option (Grid 12) := box12112_28_gram102_run0Rows.map Grid.ofRows
private theorem box12112_28_gram102_run0_eq : (box12112_28_gram100_right.bind (run row12112Orientation.signs 12 0x958292839271936595829172653271329271927672835382)) = box12112_28_gram102_run0 := by decide +kernel

private theorem box12112_28_gram102_run : box12112_28_gram100_right.bind (run row12112Orientation.signs 12 0x958292839271936595829172653271329271927672835382) = box12112_28_gram102_run0 :=
  box12112_28_gram102_run0_eq

private def box12112_28_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram102_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram102_left : Option (Grid 12) := box12112_28_gram102_leftRows.map Grid.ofRows
private theorem box12112_28_gram102_left_eq : splitChild? row12112Orientation.signs box12112_28_gram102_run0 0 0 2 3 (34898502095956) false = box12112_28_gram102_left := by decide +kernel

private def box12112_28_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram102_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram102_right : Option (Grid 12) := box12112_28_gram102_rightRows.map Grid.ofRows
private theorem box12112_28_gram102_right_eq : splitChild? row12112Orientation.signs box12112_28_gram102_run0 0 0 2 3 (34898502095956) true = box12112_28_gram102_right := by decide +kernel

private def box12112_28_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram102_left.bind (run row12112Orientation.signs 12 0x825353825396329692769365768392837283658253828632))).map Grid.toRows)
private def box12112_28_gram103_run0 : Option (Grid 12) := box12112_28_gram103_run0Rows.map Grid.ofRows
private theorem box12112_28_gram103_run0_eq : (box12112_28_gram102_left.bind (run row12112Orientation.signs 12 0x825353825396329692769365768392837283658253828632)) = box12112_28_gram103_run0 := by decide +kernel

private theorem box12112_28_gram103_run : box12112_28_gram102_left.bind (run row12112Orientation.signs 12 0x825353825396329692769365768392837283658253828632) = box12112_28_gram103_run0 :=
  box12112_28_gram103_run0_eq

def box12112_28_gram103 : Tree 12 := .close 12 0x825353825396329692769365768392837283658253828632
private theorem box12112_28_gram103_checked : box12112_28_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram103_run (by decide +kernel)

private def box12112_28_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram102_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130))).map Grid.toRows)
private def box12112_28_gram104_run0 : Option (Grid 12) := box12112_28_gram104_run0Rows.map Grid.ofRows
private theorem box12112_28_gram104_run0_eq : (box12112_28_gram102_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130)) = box12112_28_gram104_run0 := by decide +kernel

private theorem box12112_28_gram104_run : box12112_28_gram102_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130) = box12112_28_gram104_run0 :=
  box12112_28_gram104_run0_eq

def box12112_28_gram104 : Tree 12 := .close 7 0x9276768372839263863292712130
private theorem box12112_28_gram104_checked : box12112_28_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram102_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram104_run (by decide +kernel)

def box12112_28_gram102 : Tree 12 := .split 12 0x958292839271936595829172653271329271927672835382 2 3 (34898502095956) box12112_28_gram103 box12112_28_gram104
private theorem box12112_28_gram102_checked : box12112_28_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram102_run box12112_28_gram102_left_eq box12112_28_gram102_right_eq box12112_28_gram103_checked box12112_28_gram104_checked

def box12112_28_gram100 : Tree 12 := .split 7 0x9172927671329286768386736532 2 8 (-149968445074544) box12112_28_gram101 box12112_28_gram102
private theorem box12112_28_gram100_checked : box12112_28_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram100_run box12112_28_gram100_left_eq box12112_28_gram100_right_eq box12112_28_gram101_checked box12112_28_gram102_checked

def box12112_28_gram98 : Tree 12 := .split 3 0x728391722130 3 6 (-61377045850388) box12112_28_gram99 box12112_28_gram100
private theorem box12112_28_gram98_checked : box12112_28_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram98_run box12112_28_gram98_left_eq box12112_28_gram98_right_eq box12112_28_gram99_checked box12112_28_gram100_checked

private def box12112_28_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram97_right.bind (run row12112Orientation.signs 13 0x6321619791767683918361729362863281327132613292712130))).map Grid.toRows)
private def box12112_28_gram105_run0 : Option (Grid 12) := box12112_28_gram105_run0Rows.map Grid.ofRows
private theorem box12112_28_gram105_run0_eq : (box12112_28_gram97_right.bind (run row12112Orientation.signs 13 0x6321619791767683918361729362863281327132613292712130)) = box12112_28_gram105_run0 := by decide +kernel

private theorem box12112_28_gram105_run : box12112_28_gram97_right.bind (run row12112Orientation.signs 13 0x6321619791767683918361729362863281327132613292712130) = box12112_28_gram105_run0 :=
  box12112_28_gram105_run0_eq

def box12112_28_gram105 : Tree 12 := .close 13 0x6321619791767683918361729362863281327132613292712130
private theorem box12112_28_gram105_checked : box12112_28_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram105_run (by decide +kernel)

def box12112_28_gram97 : Tree 12 := .split 5 0x61729286768372838632 2 3 (41018641933202) box12112_28_gram98 box12112_28_gram105
private theorem box12112_28_gram97_checked : box12112_28_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram97_run box12112_28_gram97_left_eq box12112_28_gram97_right_eq box12112_28_gram98_checked box12112_28_gram105_checked

private theorem box12112_28_gram106_run : box12112_28_gram96_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram96_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram96_right

private def box12112_28_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram96_right 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram106_left : Option (Grid 12) := box12112_28_gram106_leftRows.map Grid.ofRows
private theorem box12112_28_gram106_left_eq : splitChild? row12112Orientation.signs box12112_28_gram96_right 0 0 2 3 (41018641933202) false = box12112_28_gram106_left := by decide +kernel

private def box12112_28_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram96_right 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram106_right : Option (Grid 12) := box12112_28_gram106_rightRows.map Grid.ofRows
private theorem box12112_28_gram106_right_eq : splitChild? row12112Orientation.signs box12112_28_gram96_right 0 0 2 3 (41018641933202) true = box12112_28_gram106_right := by decide +kernel

private theorem box12112_28_gram107_run : box12112_28_gram106_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram106_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram106_left

private def box12112_28_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram106_left 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram107_left : Option (Grid 12) := box12112_28_gram107_leftRows.map Grid.ofRows
private theorem box12112_28_gram107_left_eq : splitChild? row12112Orientation.signs box12112_28_gram106_left 0 0 3 6 (-61377045850388) false = box12112_28_gram107_left := by decide +kernel

private def box12112_28_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram106_left 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram107_right : Option (Grid 12) := box12112_28_gram107_rightRows.map Grid.ofRows
private theorem box12112_28_gram107_right_eq : splitChild? row12112Orientation.signs box12112_28_gram106_left 0 0 3 6 (-61377045850388) true = box12112_28_gram107_right := by decide +kernel

private def box12112_28_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram107_left.bind (run row12112Orientation.signs 5 0x93659582928686326532))).map Grid.toRows)
private def box12112_28_gram108_run0 : Option (Grid 12) := box12112_28_gram108_run0Rows.map Grid.ofRows
private theorem box12112_28_gram108_run0_eq : (box12112_28_gram107_left.bind (run row12112Orientation.signs 5 0x93659582928686326532)) = box12112_28_gram108_run0 := by decide +kernel

private theorem box12112_28_gram108_run : box12112_28_gram107_left.bind (run row12112Orientation.signs 5 0x93659582928686326532) = box12112_28_gram108_run0 :=
  box12112_28_gram108_run0_eq

private def box12112_28_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram108_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram108_left : Option (Grid 12) := box12112_28_gram108_leftRows.map Grid.ofRows
private theorem box12112_28_gram108_left_eq : splitChild? row12112Orientation.signs box12112_28_gram108_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram108_left := by decide +kernel

private def box12112_28_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram108_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram108_right : Option (Grid 12) := box12112_28_gram108_rightRows.map Grid.ofRows
private theorem box12112_28_gram108_right_eq : splitChild? row12112Orientation.signs box12112_28_gram108_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram108_right := by decide +kernel

private def box12112_28_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram108_left.bind (run row12112Orientation.signs 7 0x9276928576837283956365825382))).map Grid.toRows)
private def box12112_28_gram109_run0 : Option (Grid 12) := box12112_28_gram109_run0Rows.map Grid.ofRows
private theorem box12112_28_gram109_run0_eq : (box12112_28_gram108_left.bind (run row12112Orientation.signs 7 0x9276928576837283956365825382)) = box12112_28_gram109_run0 := by decide +kernel

private theorem box12112_28_gram109_run : box12112_28_gram108_left.bind (run row12112Orientation.signs 7 0x9276928576837283956365825382) = box12112_28_gram109_run0 :=
  box12112_28_gram109_run0_eq

def box12112_28_gram109 : Tree 12 := .close 7 0x9276928576837283956365825382
private theorem box12112_28_gram109_checked : box12112_28_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram108_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram109_run (by decide +kernel)

private def box12112_28_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram108_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_28_gram110_run0 : Option (Grid 12) := box12112_28_gram110_run0Rows.map Grid.ofRows
private theorem box12112_28_gram110_run0_eq : (box12112_28_gram108_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_28_gram110_run0 := by decide +kernel

private theorem box12112_28_gram110_run : box12112_28_gram108_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_28_gram110_run0 :=
  box12112_28_gram110_run0_eq

def box12112_28_gram110 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_28_gram110_checked : box12112_28_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram110_run (by decide +kernel)

def box12112_28_gram108 : Tree 12 := .split 5 0x93659582928686326532 2 8 (-129297170374098) box12112_28_gram109 box12112_28_gram110
private theorem box12112_28_gram108_checked : box12112_28_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram107_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram108_run box12112_28_gram108_left_eq box12112_28_gram108_right_eq box12112_28_gram109_checked box12112_28_gram110_checked

private def box12112_28_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram107_right.bind (run row12112Orientation.signs 3 0x928686326532))).map Grid.toRows)
private def box12112_28_gram111_run0 : Option (Grid 12) := box12112_28_gram111_run0Rows.map Grid.ofRows
private theorem box12112_28_gram111_run0_eq : (box12112_28_gram107_right.bind (run row12112Orientation.signs 3 0x928686326532)) = box12112_28_gram111_run0 := by decide +kernel

private theorem box12112_28_gram111_run : box12112_28_gram107_right.bind (run row12112Orientation.signs 3 0x928686326532) = box12112_28_gram111_run0 :=
  box12112_28_gram111_run0_eq

private def box12112_28_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram111_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram111_left : Option (Grid 12) := box12112_28_gram111_leftRows.map Grid.ofRows
private theorem box12112_28_gram111_left_eq : splitChild? row12112Orientation.signs box12112_28_gram111_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram111_left := by decide +kernel

private def box12112_28_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram111_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram111_right : Option (Grid 12) := box12112_28_gram111_rightRows.map Grid.ofRows
private theorem box12112_28_gram111_right_eq : splitChild? row12112Orientation.signs box12112_28_gram111_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram111_right := by decide +kernel

private def box12112_28_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram111_left.bind (run row12112Orientation.signs 15 0x928595639582936292769283653293869286936576837283958253828632))).map Grid.toRows)
private def box12112_28_gram112_run0 : Option (Grid 12) := box12112_28_gram112_run0Rows.map Grid.ofRows
private theorem box12112_28_gram112_run0_eq : (box12112_28_gram111_left.bind (run row12112Orientation.signs 15 0x928595639582936292769283653293869286936576837283958253828632)) = box12112_28_gram112_run0 := by decide +kernel

private theorem box12112_28_gram112_run : box12112_28_gram111_left.bind (run row12112Orientation.signs 15 0x928595639582936292769283653293869286936576837283958253828632) = box12112_28_gram112_run0 :=
  box12112_28_gram112_run0_eq

def box12112_28_gram112 : Tree 12 := .close 15 0x928595639582936292769283653293869286936576837283958253828632
private theorem box12112_28_gram112_checked : box12112_28_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram111_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram112_run (by decide +kernel)

private def box12112_28_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram111_right.bind (run row12112Orientation.signs 11 0x98628652829692859563938293626532928653828632))).map Grid.toRows)
private def box12112_28_gram113_run0 : Option (Grid 12) := box12112_28_gram113_run0Rows.map Grid.ofRows
private theorem box12112_28_gram113_run0_eq : (box12112_28_gram111_right.bind (run row12112Orientation.signs 11 0x98628652829692859563938293626532928653828632)) = box12112_28_gram113_run0 := by decide +kernel

private theorem box12112_28_gram113_run : box12112_28_gram111_right.bind (run row12112Orientation.signs 11 0x98628652829692859563938293626532928653828632) = box12112_28_gram113_run0 :=
  box12112_28_gram113_run0_eq

def box12112_28_gram113 : Tree 12 := .close 11 0x98628652829692859563938293626532928653828632
private theorem box12112_28_gram113_checked : box12112_28_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram111_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram113_run (by decide +kernel)

def box12112_28_gram111 : Tree 12 := .split 3 0x928686326532 2 8 (-129297170374098) box12112_28_gram112 box12112_28_gram113
private theorem box12112_28_gram111_checked : box12112_28_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram111_run box12112_28_gram111_left_eq box12112_28_gram111_right_eq box12112_28_gram112_checked box12112_28_gram113_checked

def box12112_28_gram107 : Tree 12 := .split 0 0x0 3 6 (-61377045850388) box12112_28_gram108 box12112_28_gram111
private theorem box12112_28_gram107_checked : box12112_28_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram107_run box12112_28_gram107_left_eq box12112_28_gram107_right_eq box12112_28_gram108_checked box12112_28_gram111_checked

private def box12112_28_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram106_right.bind (run row12112Orientation.signs 5 0x92719172713272832130))).map Grid.toRows)
private def box12112_28_gram114_run0 : Option (Grid 12) := box12112_28_gram114_run0Rows.map Grid.ofRows
private theorem box12112_28_gram114_run0_eq : (box12112_28_gram106_right.bind (run row12112Orientation.signs 5 0x92719172713272832130)) = box12112_28_gram114_run0 := by decide +kernel

private theorem box12112_28_gram114_run : box12112_28_gram106_right.bind (run row12112Orientation.signs 5 0x92719172713272832130) = box12112_28_gram114_run0 :=
  box12112_28_gram114_run0_eq

private def box12112_28_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram114_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram114_left : Option (Grid 12) := box12112_28_gram114_leftRows.map Grid.ofRows
private theorem box12112_28_gram114_left_eq : splitChild? row12112Orientation.signs box12112_28_gram114_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram114_left := by decide +kernel

private def box12112_28_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram114_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram114_right : Option (Grid 12) := box12112_28_gram114_rightRows.map Grid.ofRows
private theorem box12112_28_gram114_right_eq : splitChild? row12112Orientation.signs box12112_28_gram114_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram114_right := by decide +kernel

private def box12112_28_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram114_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_28_gram115_run0 : Option (Grid 12) := box12112_28_gram115_run0Rows.map Grid.ofRows
private theorem box12112_28_gram115_run0_eq : (box12112_28_gram114_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_28_gram115_run0 := by decide +kernel

private theorem box12112_28_gram115_run : box12112_28_gram114_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_28_gram115_run0 :=
  box12112_28_gram115_run0_eq

def box12112_28_gram115 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_28_gram115_checked : box12112_28_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram115_run (by decide +kernel)

private def box12112_28_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram114_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532))).map Grid.toRows)
private def box12112_28_gram116_run0 : Option (Grid 12) := box12112_28_gram116_run0Rows.map Grid.ofRows
private theorem box12112_28_gram116_run0_eq : (box12112_28_gram114_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532)) = box12112_28_gram116_run0 := by decide +kernel

private theorem box12112_28_gram116_run : box12112_28_gram114_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532) = box12112_28_gram116_run0 :=
  box12112_28_gram116_run0_eq

def box12112_28_gram116 : Tree 12 := .close 12 0x927692857683956286328296926393629286863286736532
private theorem box12112_28_gram116_checked : box12112_28_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram114_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram116_run (by decide +kernel)

def box12112_28_gram114 : Tree 12 := .split 5 0x92719172713272832130 3 6 (-61377045850388) box12112_28_gram115 box12112_28_gram116
private theorem box12112_28_gram114_checked : box12112_28_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram106_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram114_run box12112_28_gram114_left_eq box12112_28_gram114_right_eq box12112_28_gram115_checked box12112_28_gram116_checked

def box12112_28_gram106 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram107 box12112_28_gram114
private theorem box12112_28_gram106_checked : box12112_28_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram106_run box12112_28_gram106_left_eq box12112_28_gram106_right_eq box12112_28_gram107_checked box12112_28_gram114_checked

def box12112_28_gram96 : Tree 12 := .split 3 0x867372636130 2 8 (-139632807724321) box12112_28_gram97 box12112_28_gram106
theorem box12112_28_gram96_checked : box12112_28_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram96_run box12112_28_gram96_left_eq box12112_28_gram96_right_eq box12112_28_gram97_checked box12112_28_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
