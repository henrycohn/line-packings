module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram101_left.bind (run row12112Orientation.signs 3 0x612086737263))).map Grid.toRows)
private def box12112_26_gram102_run0 : Option (Grid 12) := box12112_26_gram102_run0Rows.map Grid.ofRows
private theorem box12112_26_gram102_run0_eq : (box12112_26_gram101_left.bind (run row12112Orientation.signs 3 0x612086737263)) = box12112_26_gram102_run0 := by decide +kernel

private theorem box12112_26_gram102_run : box12112_26_gram101_left.bind (run row12112Orientation.signs 3 0x612086737263) = box12112_26_gram102_run0 :=
  box12112_26_gram102_run0_eq

private def box12112_26_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram102_run0 0 0 2 8 (-139614498362666) false).map Grid.toRows)
private def box12112_26_gram102_left : Option (Grid 12) := box12112_26_gram102_leftRows.map Grid.ofRows
private theorem box12112_26_gram102_left_eq : splitChild? row12112Orientation.signs box12112_26_gram102_run0 0 0 2 8 (-139614498362666) false = box12112_26_gram102_left := by decide +kernel

private def box12112_26_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram102_run0 0 0 2 8 (-139614498362666) true).map Grid.toRows)
private def box12112_26_gram102_right : Option (Grid 12) := box12112_26_gram102_rightRows.map Grid.ofRows
private theorem box12112_26_gram102_right_eq : splitChild? row12112Orientation.signs box12112_26_gram102_run0 0 0 2 8 (-139614498362666) true = box12112_26_gram102_right := by decide +kernel

private def box12112_26_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram102_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_26_gram103_run0 : Option (Grid 12) := box12112_26_gram103_run0Rows.map Grid.ofRows
private theorem box12112_26_gram103_run0_eq : (box12112_26_gram102_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_26_gram103_run0 := by decide +kernel

private theorem box12112_26_gram103_run : box12112_26_gram102_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_26_gram103_run0 :=
  box12112_26_gram103_run0_eq

private def box12112_26_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram103_run0 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram103_left : Option (Grid 12) := box12112_26_gram103_leftRows.map Grid.ofRows
private theorem box12112_26_gram103_left_eq : splitChild? row12112Orientation.signs box12112_26_gram103_run0 0 0 2 3 (40203911896087) false = box12112_26_gram103_left := by decide +kernel

private def box12112_26_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram103_run0 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram103_right : Option (Grid 12) := box12112_26_gram103_rightRows.map Grid.ofRows
private theorem box12112_26_gram103_right_eq : splitChild? row12112Orientation.signs box12112_26_gram103_run0 0 0 2 3 (40203911896087) true = box12112_26_gram103_right := by decide +kernel

private def box12112_26_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram103_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_26_gram104_run0 : Option (Grid 12) := box12112_26_gram104_run0Rows.map Grid.ofRows
private theorem box12112_26_gram104_run0_eq : (box12112_26_gram103_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_26_gram104_run0 := by decide +kernel

private theorem box12112_26_gram104_run : box12112_26_gram103_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_26_gram104_run0 :=
  box12112_26_gram104_run0_eq

private def box12112_26_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram104_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram104_left : Option (Grid 12) := box12112_26_gram104_leftRows.map Grid.ofRows
private theorem box12112_26_gram104_left_eq : splitChild? row12112Orientation.signs box12112_26_gram104_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram104_left := by decide +kernel

private def box12112_26_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram104_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram104_right : Option (Grid 12) := box12112_26_gram104_rightRows.map Grid.ofRows
private theorem box12112_26_gram104_right_eq : splitChild? row12112Orientation.signs box12112_26_gram104_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram104_right := by decide +kernel

private def box12112_26_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram104_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632))).map Grid.toRows)
private def box12112_26_gram105_run0 : Option (Grid 12) := box12112_26_gram105_run0Rows.map Grid.ofRows
private theorem box12112_26_gram105_run0_eq : (box12112_26_gram104_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632)) = box12112_26_gram105_run0 := by decide +kernel

private theorem box12112_26_gram105_run : box12112_26_gram104_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632) = box12112_26_gram105_run0 :=
  box12112_26_gram105_run0_eq

def box12112_26_gram105 : Tree 12 := .close 8 0x32969263936292719276768372638632
private theorem box12112_26_gram105_checked : box12112_26_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram105_run (by decide +kernel)

private def box12112_26_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram104_right.bind (run row12112Orientation.signs 5 0x92868673726365326132))).map Grid.toRows)
private def box12112_26_gram106_run0 : Option (Grid 12) := box12112_26_gram106_run0Rows.map Grid.ofRows
private theorem box12112_26_gram106_run0_eq : (box12112_26_gram104_right.bind (run row12112Orientation.signs 5 0x92868673726365326132)) = box12112_26_gram106_run0 := by decide +kernel

private theorem box12112_26_gram106_run : box12112_26_gram104_right.bind (run row12112Orientation.signs 5 0x92868673726365326132) = box12112_26_gram106_run0 :=
  box12112_26_gram106_run0_eq

private def box12112_26_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram106_run0 0 0 2 8 (-150307357547890) false).map Grid.toRows)
private def box12112_26_gram106_left : Option (Grid 12) := box12112_26_gram106_leftRows.map Grid.ofRows
private theorem box12112_26_gram106_left_eq : splitChild? row12112Orientation.signs box12112_26_gram106_run0 0 0 2 8 (-150307357547890) false = box12112_26_gram106_left := by decide +kernel

private def box12112_26_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram106_run0 0 0 2 8 (-150307357547890) true).map Grid.toRows)
private def box12112_26_gram106_right : Option (Grid 12) := box12112_26_gram106_rightRows.map Grid.ofRows
private theorem box12112_26_gram106_right_eq : splitChild? row12112Orientation.signs box12112_26_gram106_run0 0 0 2 8 (-150307357547890) true = box12112_26_gram106_right := by decide +kernel

private def box12112_26_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram106_left.bind (run row12112Orientation.signs 21 0x632121306197329692659783768395638652653292715396936595829172713292719276768372838632))).map Grid.toRows)
private def box12112_26_gram107_run0 : Option (Grid 12) := box12112_26_gram107_run0Rows.map Grid.ofRows
private theorem box12112_26_gram107_run0_eq : (box12112_26_gram106_left.bind (run row12112Orientation.signs 21 0x632121306197329692659783768395638652653292715396936595829172713292719276768372838632)) = box12112_26_gram107_run0 := by decide +kernel

private theorem box12112_26_gram107_run : box12112_26_gram106_left.bind (run row12112Orientation.signs 21 0x632121306197329692659783768395638652653292715396936595829172713292719276768372838632) = box12112_26_gram107_run0 :=
  box12112_26_gram107_run0_eq

def box12112_26_gram107 : Tree 12 := .close 21 0x632121306197329692659783768395638652653292715396936595829172713292719276768372838632
private theorem box12112_26_gram107_checked : box12112_26_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram107_run (by decide +kernel)

private def box12112_26_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram106_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917271329271927676837283))).map Grid.toRows)
private def box12112_26_gram108_run0 : Option (Grid 12) := box12112_26_gram108_run0Rows.map Grid.ofRows
private theorem box12112_26_gram108_run0_eq : (box12112_26_gram106_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917271329271927676837283)) = box12112_26_gram108_run0 := by decide +kernel

private theorem box12112_26_gram108_run : box12112_26_gram106_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917271329271927676837283) = box12112_26_gram108_run0 :=
  box12112_26_gram108_run0_eq

def box12112_26_gram108 : Tree 12 := .close 15 0x329692859563539695829283927193659582917271329271927676837283
private theorem box12112_26_gram108_checked : box12112_26_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram108_run (by decide +kernel)

def box12112_26_gram106 : Tree 12 := .split 5 0x92868673726365326132 2 8 (-150307357547890) box12112_26_gram107 box12112_26_gram108
private theorem box12112_26_gram106_checked : box12112_26_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram106_run box12112_26_gram106_left_eq box12112_26_gram106_right_eq box12112_26_gram107_checked box12112_26_gram108_checked

def box12112_26_gram104 : Tree 12 := .split 2 0x72832130 3 6 (-62435248829904) box12112_26_gram105 box12112_26_gram106
private theorem box12112_26_gram104_checked : box12112_26_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram104_run box12112_26_gram104_left_eq box12112_26_gram104_right_eq box12112_26_gram105_checked box12112_26_gram106_checked

private def box12112_26_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram103_right.bind (run row12112Orientation.signs 16 0x6593956365929582956293629271927676837283726391728632653271322130))).map Grid.toRows)
private def box12112_26_gram109_run0 : Option (Grid 12) := box12112_26_gram109_run0Rows.map Grid.ofRows
private theorem box12112_26_gram109_run0_eq : (box12112_26_gram103_right.bind (run row12112Orientation.signs 16 0x6593956365929582956293629271927676837283726391728632653271322130)) = box12112_26_gram109_run0 := by decide +kernel

private theorem box12112_26_gram109_run : box12112_26_gram103_right.bind (run row12112Orientation.signs 16 0x6593956365929582956293629271927676837283726391728632653271322130) = box12112_26_gram109_run0 :=
  box12112_26_gram109_run0_eq

def box12112_26_gram109 : Tree 12 := .close 16 0x6593956365929582956293629271927676837283726391728632653271322130
private theorem box12112_26_gram109_checked : box12112_26_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram109_run (by decide +kernel)

def box12112_26_gram103 : Tree 12 := .split 3 0x928672838632 2 3 (40203911896087) box12112_26_gram104 box12112_26_gram109
private theorem box12112_26_gram103_checked : box12112_26_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram103_run box12112_26_gram103_left_eq box12112_26_gram103_right_eq box12112_26_gram104_checked box12112_26_gram109_checked

private theorem box12112_26_gram110_run : box12112_26_gram102_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram102_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram102_right

private def box12112_26_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram102_right 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram110_left : Option (Grid 12) := box12112_26_gram110_leftRows.map Grid.ofRows
private theorem box12112_26_gram110_left_eq : splitChild? row12112Orientation.signs box12112_26_gram102_right 0 0 2 3 (40203911896087) false = box12112_26_gram110_left := by decide +kernel

private def box12112_26_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram102_right 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram110_right : Option (Grid 12) := box12112_26_gram110_rightRows.map Grid.ofRows
private theorem box12112_26_gram110_right_eq : splitChild? row12112Orientation.signs box12112_26_gram102_right 0 0 2 3 (40203911896087) true = box12112_26_gram110_right := by decide +kernel

private def box12112_26_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram110_left.bind (run row12112Orientation.signs 1 0x5382))).map Grid.toRows)
private def box12112_26_gram111_run0 : Option (Grid 12) := box12112_26_gram111_run0Rows.map Grid.ofRows
private theorem box12112_26_gram111_run0_eq : (box12112_26_gram110_left.bind (run row12112Orientation.signs 1 0x5382)) = box12112_26_gram111_run0 := by decide +kernel

private theorem box12112_26_gram111_run : box12112_26_gram110_left.bind (run row12112Orientation.signs 1 0x5382) = box12112_26_gram111_run0 :=
  box12112_26_gram111_run0_eq

private def box12112_26_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram111_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram111_left : Option (Grid 12) := box12112_26_gram111_leftRows.map Grid.ofRows
private theorem box12112_26_gram111_left_eq : splitChild? row12112Orientation.signs box12112_26_gram111_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram111_left := by decide +kernel

private def box12112_26_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram111_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram111_right : Option (Grid 12) := box12112_26_gram111_rightRows.map Grid.ofRows
private theorem box12112_26_gram111_right_eq : splitChild? row12112Orientation.signs box12112_26_gram111_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram111_right := by decide +kernel

private def box12112_26_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532))).map Grid.toRows)
private def box12112_26_gram112_run0 : Option (Grid 12) := box12112_26_gram112_run0Rows.map Grid.ofRows
private theorem box12112_26_gram112_run0_eq : (box12112_26_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532)) = box12112_26_gram112_run0 := by decide +kernel

private theorem box12112_26_gram112_run : box12112_26_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532) = box12112_26_gram112_run0 :=
  box12112_26_gram112_run0_eq

private def box12112_26_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram112_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram112_left : Option (Grid 12) := box12112_26_gram112_leftRows.map Grid.ofRows
private theorem box12112_26_gram112_left_eq : splitChild? row12112Orientation.signs box12112_26_gram112_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram112_left := by decide +kernel

private def box12112_26_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram112_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram112_right : Option (Grid 12) := box12112_26_gram112_rightRows.map Grid.ofRows
private theorem box12112_26_gram112_right_eq : splitChild? row12112Orientation.signs box12112_26_gram112_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram112_right := by decide +kernel

private def box12112_26_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram112_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_26_gram113_run0 : Option (Grid 12) := box12112_26_gram113_run0Rows.map Grid.ofRows
private theorem box12112_26_gram113_run0_eq : (box12112_26_gram112_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_26_gram113_run0 := by decide +kernel

private theorem box12112_26_gram113_run : box12112_26_gram112_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_26_gram113_run0 :=
  box12112_26_gram113_run0_eq

def box12112_26_gram113 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_26_gram113_checked : box12112_26_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram113_run (by decide +kernel)

private def box12112_26_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram112_right.bind (run row12112Orientation.signs 6 0x928686959285956395825382))).map Grid.toRows)
private def box12112_26_gram114_run0 : Option (Grid 12) := box12112_26_gram114_run0Rows.map Grid.ofRows
private theorem box12112_26_gram114_run0_eq : (box12112_26_gram112_right.bind (run row12112Orientation.signs 6 0x928686959285956395825382)) = box12112_26_gram114_run0 := by decide +kernel

private theorem box12112_26_gram114_run : box12112_26_gram112_right.bind (run row12112Orientation.signs 6 0x928686959285956395825382) = box12112_26_gram114_run0 :=
  box12112_26_gram114_run0_eq

def box12112_26_gram114 : Tree 12 := .close 6 0x928686959285956395825382
private theorem box12112_26_gram114_checked : box12112_26_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram114_run (by decide +kernel)

def box12112_26_gram112 : Tree 12 := .split 5 0x93659582928686326532 2 8 (-128921639177442) box12112_26_gram113 box12112_26_gram114
private theorem box12112_26_gram112_checked : box12112_26_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram112_run box12112_26_gram112_left_eq box12112_26_gram112_right_eq box12112_26_gram113_checked box12112_26_gram114_checked

private def box12112_26_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram111_right.bind (run row12112Orientation.signs 5 0x93659586928686326532))).map Grid.toRows)
private def box12112_26_gram115_run0 : Option (Grid 12) := box12112_26_gram115_run0Rows.map Grid.ofRows
private theorem box12112_26_gram115_run0_eq : (box12112_26_gram111_right.bind (run row12112Orientation.signs 5 0x93659586928686326532)) = box12112_26_gram115_run0 := by decide +kernel

private theorem box12112_26_gram115_run : box12112_26_gram111_right.bind (run row12112Orientation.signs 5 0x93659586928686326532) = box12112_26_gram115_run0 :=
  box12112_26_gram115_run0_eq

private def box12112_26_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram115_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram115_left : Option (Grid 12) := box12112_26_gram115_leftRows.map Grid.ofRows
private theorem box12112_26_gram115_left_eq : splitChild? row12112Orientation.signs box12112_26_gram115_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram115_left := by decide +kernel

private def box12112_26_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram115_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram115_right : Option (Grid 12) := box12112_26_gram115_rightRows.map Grid.ofRows
private theorem box12112_26_gram115_right_eq : splitChild? row12112Orientation.signs box12112_26_gram115_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram115_right := by decide +kernel

private def box12112_26_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram115_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632))).map Grid.toRows)
private def box12112_26_gram116_run0 : Option (Grid 12) := box12112_26_gram116_run0Rows.map Grid.ofRows
private theorem box12112_26_gram116_run0_eq : (box12112_26_gram115_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632)) = box12112_26_gram116_run0 := by decide +kernel

private theorem box12112_26_gram116_run : box12112_26_gram115_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632) = box12112_26_gram116_run0 :=
  box12112_26_gram116_run0_eq

def box12112_26_gram116 : Tree 12 := .close 15 0x659395639582936292769283938692869365768372839582658253828632
private theorem box12112_26_gram116_checked : box12112_26_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram116_run (by decide +kernel)

private def box12112_26_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram115_right.bind (run row12112Orientation.signs 14 0x92769285768372839563865265988296928692859563658253828632))).map Grid.toRows)
private def box12112_26_gram117_run0 : Option (Grid 12) := box12112_26_gram117_run0Rows.map Grid.ofRows
private theorem box12112_26_gram117_run0_eq : (box12112_26_gram115_right.bind (run row12112Orientation.signs 14 0x92769285768372839563865265988296928692859563658253828632)) = box12112_26_gram117_run0 := by decide +kernel

private theorem box12112_26_gram117_run : box12112_26_gram115_right.bind (run row12112Orientation.signs 14 0x92769285768372839563865265988296928692859563658253828632) = box12112_26_gram117_run0 :=
  box12112_26_gram117_run0_eq

def box12112_26_gram117 : Tree 12 := .close 14 0x92769285768372839563865265988296928692859563658253828632
private theorem box12112_26_gram117_checked : box12112_26_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram117_run (by decide +kernel)

def box12112_26_gram115 : Tree 12 := .split 5 0x93659586928686326532 2 8 (-128921639177442) box12112_26_gram116 box12112_26_gram117
private theorem box12112_26_gram115_checked : box12112_26_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram115_run box12112_26_gram115_left_eq box12112_26_gram115_right_eq box12112_26_gram116_checked box12112_26_gram117_checked

def box12112_26_gram111 : Tree 12 := .split 1 0x5382 3 6 (-62435248829904) box12112_26_gram112 box12112_26_gram115
private theorem box12112_26_gram111_checked : box12112_26_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram111_run box12112_26_gram111_left_eq box12112_26_gram111_right_eq box12112_26_gram112_checked box12112_26_gram115_checked

private def box12112_26_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram110_right.bind (run row12112Orientation.signs 4 0x9271713272832130))).map Grid.toRows)
private def box12112_26_gram118_run0 : Option (Grid 12) := box12112_26_gram118_run0Rows.map Grid.ofRows
private theorem box12112_26_gram118_run0_eq : (box12112_26_gram110_right.bind (run row12112Orientation.signs 4 0x9271713272832130)) = box12112_26_gram118_run0 := by decide +kernel

private theorem box12112_26_gram118_run : box12112_26_gram110_right.bind (run row12112Orientation.signs 4 0x9271713272832130) = box12112_26_gram118_run0 :=
  box12112_26_gram118_run0_eq

private def box12112_26_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram118_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram118_left : Option (Grid 12) := box12112_26_gram118_leftRows.map Grid.ofRows
private theorem box12112_26_gram118_left_eq : splitChild? row12112Orientation.signs box12112_26_gram118_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram118_left := by decide +kernel

private def box12112_26_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram118_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram118_right : Option (Grid 12) := box12112_26_gram118_rightRows.map Grid.ofRows
private theorem box12112_26_gram118_right_eq : splitChild? row12112Orientation.signs box12112_26_gram118_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram118_right := by decide +kernel

private def box12112_26_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram118_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_26_gram119_run0 : Option (Grid 12) := box12112_26_gram119_run0Rows.map Grid.ofRows
private theorem box12112_26_gram119_run0_eq : (box12112_26_gram118_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_26_gram119_run0 := by decide +kernel

private theorem box12112_26_gram119_run : box12112_26_gram118_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_26_gram119_run0 :=
  box12112_26_gram119_run0_eq

def box12112_26_gram119 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_26_gram119_checked : box12112_26_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram119_run (by decide +kernel)

private def box12112_26_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram118_right.bind (run row12112Orientation.signs 13 0x9276928576837283956286328296926393629286863286736532))).map Grid.toRows)
private def box12112_26_gram120_run0 : Option (Grid 12) := box12112_26_gram120_run0Rows.map Grid.ofRows
private theorem box12112_26_gram120_run0_eq : (box12112_26_gram118_right.bind (run row12112Orientation.signs 13 0x9276928576837283956286328296926393629286863286736532)) = box12112_26_gram120_run0 := by decide +kernel

private theorem box12112_26_gram120_run : box12112_26_gram118_right.bind (run row12112Orientation.signs 13 0x9276928576837283956286328296926393629286863286736532) = box12112_26_gram120_run0 :=
  box12112_26_gram120_run0_eq

def box12112_26_gram120 : Tree 12 := .close 13 0x9276928576837283956286328296926393629286863286736532
private theorem box12112_26_gram120_checked : box12112_26_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram120_run (by decide +kernel)

def box12112_26_gram118 : Tree 12 := .split 4 0x9271713272832130 3 6 (-62435248829904) box12112_26_gram119 box12112_26_gram120
private theorem box12112_26_gram118_checked : box12112_26_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram118_run box12112_26_gram118_left_eq box12112_26_gram118_right_eq box12112_26_gram119_checked box12112_26_gram120_checked

def box12112_26_gram110 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram111 box12112_26_gram118
private theorem box12112_26_gram110_checked : box12112_26_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram110_run box12112_26_gram110_left_eq box12112_26_gram110_right_eq box12112_26_gram111_checked box12112_26_gram118_checked

def box12112_26_gram102 : Tree 12 := .split 3 0x612086737263 2 8 (-139614498362666) box12112_26_gram103 box12112_26_gram110
theorem box12112_26_gram102_checked : box12112_26_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram102_run box12112_26_gram102_left_eq box12112_26_gram102_right_eq box12112_26_gram103_checked box12112_26_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
