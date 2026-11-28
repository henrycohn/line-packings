module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram93_right.bind (run row12112Orientation.signs 2 0x72636130))).map Grid.toRows)
private def box12112_21_gram113_run0 : Option (Grid 12) := box12112_21_gram113_run0Rows.map Grid.ofRows
private theorem box12112_21_gram113_run0_eq : (box12112_21_gram93_right.bind (run row12112Orientation.signs 2 0x72636130)) = box12112_21_gram113_run0 := by decide +kernel

private theorem box12112_21_gram113_run : box12112_21_gram93_right.bind (run row12112Orientation.signs 2 0x72636130) = box12112_21_gram113_run0 :=
  box12112_21_gram113_run0_eq

private def box12112_21_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram113_left : Option (Grid 12) := box12112_21_gram113_leftRows.map Grid.ofRows
private theorem box12112_21_gram113_left_eq : splitChild? row12112Orientation.signs box12112_21_gram113_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram113_left := by decide +kernel

private def box12112_21_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram113_right : Option (Grid 12) := box12112_21_gram113_rightRows.map Grid.ofRows
private theorem box12112_21_gram113_right_eq : splitChild? row12112Orientation.signs box12112_21_gram113_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram113_right := by decide +kernel

private theorem box12112_21_gram114_run : box12112_21_gram113_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram113_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram113_left

private def box12112_21_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_left 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram114_left : Option (Grid 12) := box12112_21_gram114_leftRows.map Grid.ofRows
private theorem box12112_21_gram114_left_eq : splitChild? row12112Orientation.signs box12112_21_gram113_left 0 0 2 3 (38160245881322) false = box12112_21_gram114_left := by decide +kernel

private def box12112_21_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_left 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram114_right : Option (Grid 12) := box12112_21_gram114_rightRows.map Grid.ofRows
private theorem box12112_21_gram114_right_eq : splitChild? row12112Orientation.signs box12112_21_gram113_left 0 0 2 3 (38160245881322) true = box12112_21_gram114_right := by decide +kernel

private def box12112_21_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram114_left.bind (run row12112Orientation.signs 5 0x76835162863265322130))).map Grid.toRows)
private def box12112_21_gram115_run0 : Option (Grid 12) := box12112_21_gram115_run0Rows.map Grid.ofRows
private theorem box12112_21_gram115_run0_eq : (box12112_21_gram114_left.bind (run row12112Orientation.signs 5 0x76835162863265322130)) = box12112_21_gram115_run0 := by decide +kernel

private theorem box12112_21_gram115_run : box12112_21_gram114_left.bind (run row12112Orientation.signs 5 0x76835162863265322130) = box12112_21_gram115_run0 :=
  box12112_21_gram115_run0_eq

private def box12112_21_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram115_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram115_left : Option (Grid 12) := box12112_21_gram115_leftRows.map Grid.ofRows
private theorem box12112_21_gram115_left_eq : splitChild? row12112Orientation.signs box12112_21_gram115_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram115_left := by decide +kernel

private def box12112_21_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram115_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram115_right : Option (Grid 12) := box12112_21_gram115_rightRows.map Grid.ofRows
private theorem box12112_21_gram115_right_eq : splitChild? row12112Orientation.signs box12112_21_gram115_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram115_right := by decide +kernel

private def box12112_21_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram115_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_21_gram116_run0 : Option (Grid 12) := box12112_21_gram116_run0Rows.map Grid.ofRows
private theorem box12112_21_gram116_run0_eq : (box12112_21_gram115_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_21_gram116_run0 := by decide +kernel

private theorem box12112_21_gram116_run : box12112_21_gram115_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_21_gram116_run0 :=
  box12112_21_gram116_run0_eq

private def box12112_21_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram116_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram116_left : Option (Grid 12) := box12112_21_gram116_leftRows.map Grid.ofRows
private theorem box12112_21_gram116_left_eq : splitChild? row12112Orientation.signs box12112_21_gram116_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram116_left := by decide +kernel

private def box12112_21_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram116_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram116_right : Option (Grid 12) := box12112_21_gram116_rightRows.map Grid.ofRows
private theorem box12112_21_gram116_right_eq : splitChild? row12112Orientation.signs box12112_21_gram116_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram116_right := by decide +kernel

private def box12112_21_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram116_left.bind (run row12112Orientation.signs 4 0x9172928672838632))).map Grid.toRows)
private def box12112_21_gram117_run0 : Option (Grid 12) := box12112_21_gram117_run0Rows.map Grid.ofRows
private theorem box12112_21_gram117_run0_eq : (box12112_21_gram116_left.bind (run row12112Orientation.signs 4 0x9172928672838632)) = box12112_21_gram117_run0 := by decide +kernel

private theorem box12112_21_gram117_run : box12112_21_gram116_left.bind (run row12112Orientation.signs 4 0x9172928672838632) = box12112_21_gram117_run0 :=
  box12112_21_gram117_run0_eq

private def box12112_21_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram117_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram117_left : Option (Grid 12) := box12112_21_gram117_leftRows.map Grid.ofRows
private theorem box12112_21_gram117_left_eq : splitChild? row12112Orientation.signs box12112_21_gram117_run0 0 0 2 3 (31555424036841) false = box12112_21_gram117_left := by decide +kernel

private def box12112_21_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram117_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram117_right : Option (Grid 12) := box12112_21_gram117_rightRows.map Grid.ofRows
private theorem box12112_21_gram117_right_eq : splitChild? row12112Orientation.signs box12112_21_gram117_run0 0 0 2 3 (31555424036841) true = box12112_21_gram117_right := by decide +kernel

private def box12112_21_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram117_left.bind (run row12112Orientation.signs 32 0x31203296928686932163864343618490439893656194846364814081436184906480958240819271843190314361431040816197816390627132849140314398619791769783816321637132849161979176936597838163216395824391927161979276936595829172763271329271928672838632653271326132803260322130))).map Grid.toRows)
private def box12112_21_gram118_run0 : Option (Grid 12) := box12112_21_gram118_run0Rows.map Grid.ofRows
private theorem box12112_21_gram118_run0_eq : (box12112_21_gram117_left.bind (run row12112Orientation.signs 32 0x31203296928686932163864343618490439893656194846364814081436184906480958240819271843190314361431040816197816390627132849140314398619791769783816321637132849161979176936597838163216395824391927161979276936595829172763271329271928672838632653271326132803260322130)) = box12112_21_gram118_run0 := by decide +kernel

private def box12112_21_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram118_run0.bind (run row12112Orientation.signs 32 0x312032969286869321638643436184904398936561948463648140814361849064809582408192718431903143614310408161978163906271328491403143986197))).map Grid.toRows)
private def box12112_21_gram118_run32 : Option (Grid 12) := box12112_21_gram118_run32Rows.map Grid.ofRows
private theorem box12112_21_gram118_run32_eq : (box12112_21_gram118_run0.bind (run row12112Orientation.signs 32 0x312032969286869321638643436184904398936561948463648140814361849064809582408192718431903143614310408161978163906271328491403143986197)) = box12112_21_gram118_run32 := by decide +kernel

private def box12112_21_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram118_run32.bind (run row12112Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12112_21_gram118_run64 : Option (Grid 12) := box12112_21_gram118_run64Rows.map Grid.ofRows
private theorem box12112_21_gram118_run64_eq : (box12112_21_gram118_run32.bind (run row12112Orientation.signs 1 0x3120)) = box12112_21_gram118_run64 := by decide +kernel

private theorem box12112_21_gram118_run : box12112_21_gram117_left.bind (run row12112Orientation.signs 65 0x31203296928686932163864343618490439893656194846364814081436184906480958240819271843190314361431040816197816390627132849140314398619791769783816321637132849161979176936597838163216395824391927161979276936595829172763271329271928672838632653271326132803260322130) = box12112_21_gram118_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x31203296928686932163864343618490439893656194846364814081436184906480958240819271843190314361431040816197816390627132849140314398619791769783816321637132849161979176936597838163216395824391927161979276936595829172763271329271928672838632653271326132803260322130 box12112_21_gram118_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x312032969286869321638643436184904398936561948463648140814361849064809582408192718431903143614310408161978163906271328491403143986197 box12112_21_gram118_run32_eq (box12112_21_gram118_run64_eq))

def box12112_21_gram118 : Tree 12 := .close 65 0x31203296928686932163864343618490439893656194846364814081436184906480958240819271843190314361431040816197816390627132849140314398619791769783816321637132849161979176936597838163216395824391927161979276936595829172763271329271928672838632653271326132803260322130
private theorem box12112_21_gram118_checked : box12112_21_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram118_run (by decide +kernel)

private def box12112_21_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_21_gram119_run0 : Option (Grid 12) := box12112_21_gram119_run0Rows.map Grid.ofRows
private theorem box12112_21_gram119_run0_eq : (box12112_21_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_21_gram119_run0 := by decide +kernel

private theorem box12112_21_gram119_run : box12112_21_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_21_gram119_run0 :=
  box12112_21_gram119_run0_eq

def box12112_21_gram119 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_21_gram119_checked : box12112_21_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram119_run (by decide +kernel)

def box12112_21_gram117 : Tree 12 := .split 4 0x9172928672838632 2 3 (31555424036841) box12112_21_gram118 box12112_21_gram119
private theorem box12112_21_gram117_checked : box12112_21_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram117_run box12112_21_gram117_left_eq box12112_21_gram117_right_eq box12112_21_gram118_checked box12112_21_gram119_checked

private def box12112_21_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram116_right.bind (run row12112Orientation.signs 6 0x936595829271928672838632))).map Grid.toRows)
private def box12112_21_gram120_run0 : Option (Grid 12) := box12112_21_gram120_run0Rows.map Grid.ofRows
private theorem box12112_21_gram120_run0_eq : (box12112_21_gram116_right.bind (run row12112Orientation.signs 6 0x936595829271928672838632)) = box12112_21_gram120_run0 := by decide +kernel

private theorem box12112_21_gram120_run : box12112_21_gram116_right.bind (run row12112Orientation.signs 6 0x936595829271928672838632) = box12112_21_gram120_run0 :=
  box12112_21_gram120_run0_eq

private def box12112_21_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram120_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram120_left : Option (Grid 12) := box12112_21_gram120_leftRows.map Grid.ofRows
private theorem box12112_21_gram120_left_eq : splitChild? row12112Orientation.signs box12112_21_gram120_run0 0 0 2 3 (31555424036841) false = box12112_21_gram120_left := by decide +kernel

private def box12112_21_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram120_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram120_right : Option (Grid 12) := box12112_21_gram120_rightRows.map Grid.ofRows
private theorem box12112_21_gram120_right_eq : splitChild? row12112Orientation.signs box12112_21_gram120_run0 0 0 2 3 (31555424036841) true = box12112_21_gram120_right := by decide +kernel

private def box12112_21_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram120_left.bind (run row12112Orientation.signs 9 0x928595639562653292767683928372835382))).map Grid.toRows)
private def box12112_21_gram121_run0 : Option (Grid 12) := box12112_21_gram121_run0Rows.map Grid.ofRows
private theorem box12112_21_gram121_run0_eq : (box12112_21_gram120_left.bind (run row12112Orientation.signs 9 0x928595639562653292767683928372835382)) = box12112_21_gram121_run0 := by decide +kernel

private theorem box12112_21_gram121_run : box12112_21_gram120_left.bind (run row12112Orientation.signs 9 0x928595639562653292767683928372835382) = box12112_21_gram121_run0 :=
  box12112_21_gram121_run0_eq

def box12112_21_gram121 : Tree 12 := .close 9 0x928595639562653292767683928372835382
private theorem box12112_21_gram121_checked : box12112_21_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram121_run (by decide +kernel)

private def box12112_21_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_21_gram122_run0 : Option (Grid 12) := box12112_21_gram122_run0Rows.map Grid.ofRows
private theorem box12112_21_gram122_run0_eq : (box12112_21_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_21_gram122_run0 := by decide +kernel

private theorem box12112_21_gram122_run : box12112_21_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_21_gram122_run0 :=
  box12112_21_gram122_run0_eq

def box12112_21_gram122 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_21_gram122_checked : box12112_21_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram122_run (by decide +kernel)

def box12112_21_gram120 : Tree 12 := .split 6 0x936595829271928672838632 2 3 (31555424036841) box12112_21_gram121 box12112_21_gram122
private theorem box12112_21_gram120_checked : box12112_21_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram116_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram120_run box12112_21_gram120_left_eq box12112_21_gram120_right_eq box12112_21_gram121_checked box12112_21_gram122_checked

def box12112_21_gram116 : Tree 12 := .split 1 0x8673 2 8 (-150695091889020) box12112_21_gram117 box12112_21_gram120
private theorem box12112_21_gram116_checked : box12112_21_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram116_run box12112_21_gram116_left_eq box12112_21_gram116_right_eq box12112_21_gram117_checked box12112_21_gram120_checked

private def box12112_21_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132))).map Grid.toRows)
private def box12112_21_gram123_run0 : Option (Grid 12) := box12112_21_gram123_run0Rows.map Grid.ofRows
private theorem box12112_21_gram123_run0_eq : (box12112_21_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132)) = box12112_21_gram123_run0 := by decide +kernel

private theorem box12112_21_gram123_run : box12112_21_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132) = box12112_21_gram123_run0 :=
  box12112_21_gram123_run0_eq

private def box12112_21_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram123_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram123_left : Option (Grid 12) := box12112_21_gram123_leftRows.map Grid.ofRows
private theorem box12112_21_gram123_left_eq : splitChild? row12112Orientation.signs box12112_21_gram123_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram123_left := by decide +kernel

private def box12112_21_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram123_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram123_right : Option (Grid 12) := box12112_21_gram123_rightRows.map Grid.ofRows
private theorem box12112_21_gram123_right_eq : splitChild? row12112Orientation.signs box12112_21_gram123_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram123_right := by decide +kernel

private def box12112_21_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_21_gram124_run0 : Option (Grid 12) := box12112_21_gram124_run0Rows.map Grid.ofRows
private theorem box12112_21_gram124_run0_eq : (box12112_21_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_21_gram124_run0 := by decide +kernel

private theorem box12112_21_gram124_run : box12112_21_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_21_gram124_run0 :=
  box12112_21_gram124_run0_eq

private def box12112_21_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram124_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram124_left : Option (Grid 12) := box12112_21_gram124_leftRows.map Grid.ofRows
private theorem box12112_21_gram124_left_eq : splitChild? row12112Orientation.signs box12112_21_gram124_run0 0 0 2 3 (31555424036841) false = box12112_21_gram124_left := by decide +kernel

private def box12112_21_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram124_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram124_right : Option (Grid 12) := box12112_21_gram124_rightRows.map Grid.ofRows
private theorem box12112_21_gram124_right_eq : splitChild? row12112Orientation.signs box12112_21_gram124_run0 0 0 2 3 (31555424036841) true = box12112_21_gram124_right := by decide +kernel

private def box12112_21_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram124_left.bind (run row12112Orientation.signs 32 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a2859783b263b3729365b263b372b263b163b372b2639582b372b263b3729286b2768632763271327032927172835163917250628652653271326132513280322130))).map Grid.toRows)
private def box12112_21_gram125_run0 : Option (Grid 12) := box12112_21_gram125_run0Rows.map Grid.ofRows
private theorem box12112_21_gram125_run0_eq : (box12112_21_gram124_left.bind (run row12112Orientation.signs 32 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a2859783b263b3729365b263b372b263b163b372b2639582b372b263b3729286b2768632763271327032927172835163917250628652653271326132513280322130)) = box12112_21_gram125_run0 := by decide +kernel

private def box12112_21_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram125_run0.bind (run row12112Orientation.signs 24 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a285))).map Grid.toRows)
private def box12112_21_gram125_run32 : Option (Grid 12) := box12112_21_gram125_run32Rows.map Grid.ofRows
private theorem box12112_21_gram125_run32_eq : (box12112_21_gram125_run0.bind (run row12112Orientation.signs 24 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a285)) = box12112_21_gram125_run32 := by decide +kernel

private theorem box12112_21_gram125_run : box12112_21_gram124_left.bind (run row12112Orientation.signs 56 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a2859783b263b3729365b263b372b263b163b372b2639582b372b263b3729286b2768632763271327032927172835163917250628652653271326132513280322130) = box12112_21_gram125_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a2859783b263b3729365b263b372b263b163b372b2639582b372b263b3729286b2768632763271327032927172835163917250628652653271326132513280322130 box12112_21_gram125_run0_eq (box12112_21_gram125_run32_eq)

private def box12112_21_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram125_run32 0 0 3 6 (-35390053123454) false).map Grid.toRows)
private def box12112_21_gram125_left : Option (Grid 12) := box12112_21_gram125_leftRows.map Grid.ofRows
private theorem box12112_21_gram125_left_eq : splitChild? row12112Orientation.signs box12112_21_gram125_run32 0 0 3 6 (-35390053123454) false = box12112_21_gram125_left := by decide +kernel

private def box12112_21_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram125_run32 0 0 3 6 (-35390053123454) true).map Grid.toRows)
private def box12112_21_gram125_right : Option (Grid 12) := box12112_21_gram125_rightRows.map Grid.ofRows
private theorem box12112_21_gram125_right_eq : splitChild? row12112Orientation.signs box12112_21_gram125_run32 0 0 3 6 (-35390053123454) true = box12112_21_gram125_right := by decide +kernel

private def box12112_21_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram125_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a1948163b832b532a15051baa0b8a0b761979176a8b5b1a57683b863b2635163b063b37250628632b5326532b13261326032a051))).map Grid.toRows)
private def box12112_21_gram126_run0 : Option (Grid 12) := box12112_21_gram126_run0Rows.map Grid.ofRows
private theorem box12112_21_gram126_run0_eq : (box12112_21_gram125_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a1948163b832b532a15051baa0b8a0b761979176a8b5b1a57683b863b2635163b063b37250628632b5326532b13261326032a051)) = box12112_21_gram126_run0 := by decide +kernel

private theorem box12112_21_gram126_run : box12112_21_gram125_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a1948163b832b532a15051baa0b8a0b761979176a8b5b1a57683b863b2635163b063b37250628632b5326532b13261326032a051) = box12112_21_gram126_run0 :=
  box12112_21_gram126_run0_eq

def box12112_21_gram126 : Tree 12 := .close 30 0x51baa1b8a8b5b1a5a1948163b832b532a15051baa0b8a0b761979176a8b5b1a57683b863b2635163b063b37250628632b5326532b13261326032a051
private theorem box12112_21_gram126_checked : box12112_21_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram126_run (by decide +kernel)

private def box12112_21_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram125_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5a194b863b3729172a15051baa0b8a0b79286a8b5b1a5b563b26381635163b063b832863265326132b032a051))).map Grid.toRows)
private def box12112_21_gram127_run0 : Option (Grid 12) := box12112_21_gram127_run0Rows.map Grid.ofRows
private theorem box12112_21_gram127_run0_eq : (box12112_21_gram125_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5a194b863b3729172a15051baa0b8a0b79286a8b5b1a5b563b26381635163b063b832863265326132b032a051)) = box12112_21_gram127_run0 := by decide +kernel

private theorem box12112_21_gram127_run : box12112_21_gram125_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5a194b863b3729172a15051baa0b8a0b79286a8b5b1a5b563b26381635163b063b832863265326132b032a051) = box12112_21_gram127_run0 :=
  box12112_21_gram127_run0_eq

def box12112_21_gram127 : Tree 12 := .close 25 0x51baa1b8b1a5a194b863b3729172a15051baa0b8a0b79286a8b5b1a5b563b26381635163b063b832863265326132b032a051
private theorem box12112_21_gram127_checked : box12112_21_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram127_run (by decide +kernel)

def box12112_21_gram125 : Tree 12 := .split 56 0x51bab1a5b263b37251bab1a5b263b372b532b13251bab1a5b263b372b532b132b263b372a721a194b263b3729172a2859783b263b3729365b263b372b263b163b372b2639582b372b263b3729286b2768632763271327032927172835163917250628652653271326132513280322130 3 6 (-35390053123454) box12112_21_gram126 box12112_21_gram127
private theorem box12112_21_gram125_checked : box12112_21_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram125_run box12112_21_gram125_left_eq box12112_21_gram125_right_eq box12112_21_gram126_checked box12112_21_gram127_checked

private def box12112_21_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram124_right.bind (run row12112Orientation.signs 32 0x43818461436186418621619781967196978386929362763276918491439192716197819692869176728576837283918393628652815286327532653281327132613292712130))).map Grid.toRows)
private def box12112_21_gram128_run0 : Option (Grid 12) := box12112_21_gram128_run0Rows.map Grid.ofRows
private theorem box12112_21_gram128_run0_eq : (box12112_21_gram124_right.bind (run row12112Orientation.signs 32 0x43818461436186418621619781967196978386929362763276918491439192716197819692869176728576837283918393628652815286327532653281327132613292712130)) = box12112_21_gram128_run0 := by decide +kernel

private def box12112_21_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram128_run0.bind (run row12112Orientation.signs 3 0x438184614361))).map Grid.toRows)
private def box12112_21_gram128_run32 : Option (Grid 12) := box12112_21_gram128_run32Rows.map Grid.ofRows
private theorem box12112_21_gram128_run32_eq : (box12112_21_gram128_run0.bind (run row12112Orientation.signs 3 0x438184614361)) = box12112_21_gram128_run32 := by decide +kernel

private theorem box12112_21_gram128_run : box12112_21_gram124_right.bind (run row12112Orientation.signs 35 0x43818461436186418621619781967196978386929362763276918491439192716197819692869176728576837283918393628652815286327532653281327132613292712130) = box12112_21_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x43818461436186418621619781967196978386929362763276918491439192716197819692869176728576837283918393628652815286327532653281327132613292712130 box12112_21_gram128_run0_eq (box12112_21_gram128_run32_eq)

def box12112_21_gram128 : Tree 12 := .close 35 0x43818461436186418621619781967196978386929362763276918491439192716197819692869176728576837283918393628652815286327532653281327132613292712130
private theorem box12112_21_gram128_checked : box12112_21_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram128_run (by decide +kernel)

def box12112_21_gram124 : Tree 12 := .split 4 0x7285753272835082 2 3 (31555424036841) box12112_21_gram125 box12112_21_gram128
private theorem box12112_21_gram124_checked : box12112_21_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram124_run box12112_21_gram124_left_eq box12112_21_gram124_right_eq box12112_21_gram125_checked box12112_21_gram128_checked

private def box12112_21_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram123_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b163b372b263b37291729286b2767683728353828632))).map Grid.toRows)
private def box12112_21_gram129_run0 : Option (Grid 12) := box12112_21_gram129_run0Rows.map Grid.ofRows
private theorem box12112_21_gram129_run0_eq : (box12112_21_gram123_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b163b372b263b37291729286b2767683728353828632)) = box12112_21_gram129_run0 := by decide +kernel

private theorem box12112_21_gram129_run : box12112_21_gram123_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b163b372b263b37291729286b2767683728353828632) = box12112_21_gram129_run0 :=
  box12112_21_gram129_run0_eq

private def box12112_21_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram129_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram129_left : Option (Grid 12) := box12112_21_gram129_leftRows.map Grid.ofRows
private theorem box12112_21_gram129_left_eq : splitChild? row12112Orientation.signs box12112_21_gram129_run0 0 0 2 3 (31555424036841) false = box12112_21_gram129_left := by decide +kernel

private def box12112_21_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram129_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram129_right : Option (Grid 12) := box12112_21_gram129_rightRows.map Grid.ofRows
private theorem box12112_21_gram129_right_eq : splitChild? row12112Orientation.signs box12112_21_gram129_run0 0 0 2 3 (31555424036841) true = box12112_21_gram129_right := by decide +kernel

private def box12112_21_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram129_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b83275326532b13292867283b263816353828632713261322130))).map Grid.toRows)
private def box12112_21_gram130_run0 : Option (Grid 12) := box12112_21_gram130_run0Rows.map Grid.ofRows
private theorem box12112_21_gram130_run0_eq : (box12112_21_gram129_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b83275326532b13292867283b263816353828632713261322130)) = box12112_21_gram130_run0 := by decide +kernel

private theorem box12112_21_gram130_run : box12112_21_gram129_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b83275326532b13292867283b263816353828632713261322130) = box12112_21_gram130_run0 :=
  box12112_21_gram130_run0_eq

def box12112_21_gram130 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b83275326532b13292867283b263816353828632713261322130
private theorem box12112_21_gram130_checked : box12112_21_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram130_run (by decide +kernel)

private def box12112_21_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram129_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram131_run0 : Option (Grid 12) := box12112_21_gram131_run0Rows.map Grid.ofRows
private theorem box12112_21_gram131_run0_eq : (box12112_21_gram129_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_21_gram131_run0 := by decide +kernel

private theorem box12112_21_gram131_run : box12112_21_gram129_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_21_gram131_run0 :=
  box12112_21_gram131_run0_eq

def box12112_21_gram131 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_21_gram131_checked : box12112_21_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram131_run (by decide +kernel)

def box12112_21_gram129 : Tree 12 := .split 15 0xb372b263b372b263b163b372b263b37291729286b2767683728353828632 2 3 (31555424036841) box12112_21_gram130 box12112_21_gram131
private theorem box12112_21_gram129_checked : box12112_21_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram129_run box12112_21_gram129_left_eq box12112_21_gram129_right_eq box12112_21_gram130_checked box12112_21_gram131_checked

def box12112_21_gram123 : Tree 12 := .split 5 0x75635163865265326132 2 8 (-150695091889020) box12112_21_gram124 box12112_21_gram129
private theorem box12112_21_gram123_checked : box12112_21_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram123_run box12112_21_gram123_left_eq box12112_21_gram123_right_eq box12112_21_gram124_checked box12112_21_gram129_checked

def box12112_21_gram115 : Tree 12 := .split 5 0x76835162863265322130 3 6 (-41322778275606) box12112_21_gram116 box12112_21_gram123
private theorem box12112_21_gram115_checked : box12112_21_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram115_run box12112_21_gram115_left_eq box12112_21_gram115_right_eq box12112_21_gram116_checked box12112_21_gram123_checked

private def box12112_21_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram114_right.bind (run row12112Orientation.signs 13 0x7532713292717285753275217283516286326532613251322130))).map Grid.toRows)
private def box12112_21_gram132_run0 : Option (Grid 12) := box12112_21_gram132_run0Rows.map Grid.ofRows
private theorem box12112_21_gram132_run0_eq : (box12112_21_gram114_right.bind (run row12112Orientation.signs 13 0x7532713292717285753275217283516286326532613251322130)) = box12112_21_gram132_run0 := by decide +kernel

private theorem box12112_21_gram132_run : box12112_21_gram114_right.bind (run row12112Orientation.signs 13 0x7532713292717285753275217283516286326532613251322130) = box12112_21_gram132_run0 :=
  box12112_21_gram132_run0_eq

private def box12112_21_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram132_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram132_left : Option (Grid 12) := box12112_21_gram132_leftRows.map Grid.ofRows
private theorem box12112_21_gram132_left_eq : splitChild? row12112Orientation.signs box12112_21_gram132_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram132_left := by decide +kernel

private def box12112_21_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram132_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram132_right : Option (Grid 12) := box12112_21_gram132_rightRows.map Grid.ofRows
private theorem box12112_21_gram132_right_eq : splitChild? row12112Orientation.signs box12112_21_gram132_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram132_right := by decide +kernel

private def box12112_21_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram132_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_21_gram133_run0 : Option (Grid 12) := box12112_21_gram133_run0Rows.map Grid.ofRows
private theorem box12112_21_gram133_run0_eq : (box12112_21_gram132_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_21_gram133_run0 := by decide +kernel

private theorem box12112_21_gram133_run : box12112_21_gram132_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_21_gram133_run0 :=
  box12112_21_gram133_run0_eq

def box12112_21_gram133 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_21_gram133_checked : box12112_21_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram133_run (by decide +kernel)

private def box12112_21_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram132_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032))).map Grid.toRows)
private def box12112_21_gram134_run0 : Option (Grid 12) := box12112_21_gram134_run0Rows.map Grid.ofRows
private theorem box12112_21_gram134_run0_eq : (box12112_21_gram132_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032)) = box12112_21_gram134_run0 := by decide +kernel

private theorem box12112_21_gram134_run : box12112_21_gram132_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032) = box12112_21_gram134_run0 :=
  box12112_21_gram134_run0_eq

private def box12112_21_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram134_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram134_left : Option (Grid 12) := box12112_21_gram134_leftRows.map Grid.ofRows
private theorem box12112_21_gram134_left_eq : splitChild? row12112Orientation.signs box12112_21_gram134_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram134_left := by decide +kernel

private def box12112_21_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram134_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram134_right : Option (Grid 12) := box12112_21_gram134_rightRows.map Grid.ofRows
private theorem box12112_21_gram134_right_eq : splitChild? row12112Orientation.signs box12112_21_gram134_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram134_right := by decide +kernel

private def box12112_21_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram134_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_21_gram135_run0 : Option (Grid 12) := box12112_21_gram135_run0Rows.map Grid.ofRows
private theorem box12112_21_gram135_run0_eq : (box12112_21_gram134_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_21_gram135_run0 := by decide +kernel

private theorem box12112_21_gram135_run : box12112_21_gram134_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_21_gram135_run0 :=
  box12112_21_gram135_run0_eq

def box12112_21_gram135 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_21_gram135_checked : box12112_21_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram135_run (by decide +kernel)

private def box12112_21_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram134_right.bind (run row12112Orientation.signs 32 0x8641869084906480619881969086806384914081907186906198819690869076906576839183869295829562936284919271907181969286728581939183869293629062753271327032927192867285918350828132))).map Grid.toRows)
private def box12112_21_gram136_run0 : Option (Grid 12) := box12112_21_gram136_run0Rows.map Grid.ofRows
private theorem box12112_21_gram136_run0_eq : (box12112_21_gram134_right.bind (run row12112Orientation.signs 32 0x8641869084906480619881969086806384914081907186906198819690869076906576839183869295829562936284919271907181969286728581939183869293629062753271327032927192867285918350828132)) = box12112_21_gram136_run0 := by decide +kernel

private def box12112_21_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram136_run0.bind (run row12112Orientation.signs 11 0x86418690849064806198819690868063849140819071))).map Grid.toRows)
private def box12112_21_gram136_run32 : Option (Grid 12) := box12112_21_gram136_run32Rows.map Grid.ofRows
private theorem box12112_21_gram136_run32_eq : (box12112_21_gram136_run0.bind (run row12112Orientation.signs 11 0x86418690849064806198819690868063849140819071)) = box12112_21_gram136_run32 := by decide +kernel

private theorem box12112_21_gram136_run : box12112_21_gram134_right.bind (run row12112Orientation.signs 43 0x8641869084906480619881969086806384914081907186906198819690869076906576839183869295829562936284919271907181969286728581939183869293629062753271327032927192867285918350828132) = box12112_21_gram136_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8641869084906480619881969086806384914081907186906198819690869076906576839183869295829562936284919271907181969286728581939183869293629062753271327032927192867285918350828132 box12112_21_gram136_run0_eq (box12112_21_gram136_run32_eq)

def box12112_21_gram136 : Tree 12 := .close 43 0x8641869084906480619881969086806384914081907186906198819690869076906576839183869295829562936284919271907181969286728581939183869293629062753271327032927192867285918350828132
private theorem box12112_21_gram136_checked : box12112_21_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram136_run (by decide +kernel)

def box12112_21_gram134 : Tree 12 := .split 7 0x9362928686735063653261326032 2 8 (-150695091889020) box12112_21_gram135 box12112_21_gram136
private theorem box12112_21_gram134_checked : box12112_21_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram132_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram134_run box12112_21_gram134_left_eq box12112_21_gram134_right_eq box12112_21_gram135_checked box12112_21_gram136_checked

def box12112_21_gram132 : Tree 12 := .split 13 0x7532713292717285753275217283516286326532613251322130 3 6 (-41322778275606) box12112_21_gram133 box12112_21_gram134
private theorem box12112_21_gram132_checked : box12112_21_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram132_run box12112_21_gram132_left_eq box12112_21_gram132_right_eq box12112_21_gram133_checked box12112_21_gram134_checked

def box12112_21_gram114 : Tree 12 := .split 0 0x0 2 3 (38160245881322) box12112_21_gram115 box12112_21_gram132
private theorem box12112_21_gram114_checked : box12112_21_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram114_run box12112_21_gram114_left_eq box12112_21_gram114_right_eq box12112_21_gram115_checked box12112_21_gram132_checked

private theorem box12112_21_gram137_run : box12112_21_gram113_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram113_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram113_right

private def box12112_21_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_right 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram137_left : Option (Grid 12) := box12112_21_gram137_leftRows.map Grid.ofRows
private theorem box12112_21_gram137_left_eq : splitChild? row12112Orientation.signs box12112_21_gram113_right 0 0 2 3 (38160245881322) false = box12112_21_gram137_left := by decide +kernel

private def box12112_21_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram113_right 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram137_right : Option (Grid 12) := box12112_21_gram137_rightRows.map Grid.ofRows
private theorem box12112_21_gram137_right_eq : splitChild? row12112Orientation.signs box12112_21_gram113_right 0 0 2 3 (38160245881322) true = box12112_21_gram137_right := by decide +kernel

private def box12112_21_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram137_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130))).map Grid.toRows)
private def box12112_21_gram138_run0 : Option (Grid 12) := box12112_21_gram138_run0Rows.map Grid.ofRows
private theorem box12112_21_gram138_run0_eq : (box12112_21_gram137_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130)) = box12112_21_gram138_run0 := by decide +kernel

private theorem box12112_21_gram138_run : box12112_21_gram137_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130) = box12112_21_gram138_run0 :=
  box12112_21_gram138_run0_eq

private def box12112_21_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram138_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram138_left : Option (Grid 12) := box12112_21_gram138_leftRows.map Grid.ofRows
private theorem box12112_21_gram138_left_eq : splitChild? row12112Orientation.signs box12112_21_gram138_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram138_left := by decide +kernel

private def box12112_21_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram138_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram138_right : Option (Grid 12) := box12112_21_gram138_rightRows.map Grid.ofRows
private theorem box12112_21_gram138_right_eq : splitChild? row12112Orientation.signs box12112_21_gram138_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram138_right := by decide +kernel

private def box12112_21_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram138_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727683b263b372))).map Grid.toRows)
private def box12112_21_gram139_run0 : Option (Grid 12) := box12112_21_gram139_run0Rows.map Grid.ofRows
private theorem box12112_21_gram139_run0_eq : (box12112_21_gram138_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727683b263b372)) = box12112_21_gram139_run0 := by decide +kernel

private theorem box12112_21_gram139_run : box12112_21_gram138_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727683b263b372) = box12112_21_gram139_run0 :=
  box12112_21_gram139_run0_eq

private def box12112_21_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram139_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram139_left : Option (Grid 12) := box12112_21_gram139_leftRows.map Grid.ofRows
private theorem box12112_21_gram139_left_eq : splitChild? row12112Orientation.signs box12112_21_gram139_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram139_left := by decide +kernel

private def box12112_21_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram139_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram139_right : Option (Grid 12) := box12112_21_gram139_rightRows.map Grid.ofRows
private theorem box12112_21_gram139_right_eq : splitChild? row12112Orientation.signs box12112_21_gram139_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram139_right := by decide +kernel

private def box12112_21_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram139_left.bind (run row12112Orientation.signs 28 0xb194b983b963b872b372b1729172b962936271327296928576b3b8739563b263b372956293629283b263b372936265329286728353828632))).map Grid.toRows)
private def box12112_21_gram140_run0 : Option (Grid 12) := box12112_21_gram140_run0Rows.map Grid.ofRows
private theorem box12112_21_gram140_run0_eq : (box12112_21_gram139_left.bind (run row12112Orientation.signs 28 0xb194b983b963b872b372b1729172b962936271327296928576b3b8739563b263b372956293629283b263b372936265329286728353828632)) = box12112_21_gram140_run0 := by decide +kernel

private theorem box12112_21_gram140_run : box12112_21_gram139_left.bind (run row12112Orientation.signs 28 0xb194b983b963b872b372b1729172b962936271327296928576b3b8739563b263b372956293629283b263b372936265329286728353828632) = box12112_21_gram140_run0 :=
  box12112_21_gram140_run0_eq

def box12112_21_gram140 : Tree 12 := .close 28 0xb194b983b963b872b372b1729172b962936271327296928576b3b8739563b263b372956293629283b263b372936265329286728353828632
private theorem box12112_21_gram140_checked : box12112_21_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram140_run (by decide +kernel)

private def box12112_21_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram139_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5a285b873b263b372b832b5324251403154969563b263b372936265325132438192867283538286328132))).map Grid.toRows)
private def box12112_21_gram141_run0 : Option (Grid 12) := box12112_21_gram141_run0Rows.map Grid.ofRows
private theorem box12112_21_gram141_run0_eq : (box12112_21_gram139_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5a285b873b263b372b832b5324251403154969563b263b372936265325132438192867283538286328132)) = box12112_21_gram141_run0 := by decide +kernel

private def box12112_21_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram141_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_21_gram141_run32 : Option (Grid 12) := box12112_21_gram141_run32Rows.map Grid.ofRows
private theorem box12112_21_gram141_run32_eq : (box12112_21_gram141_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_21_gram141_run32 := by decide +kernel

private theorem box12112_21_gram141_run : box12112_21_gram139_right.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5a285b873b263b372b832b5324251403154969563b263b372936265325132438192867283538286328132) = box12112_21_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5a285b873b263b372b832b5324251403154969563b263b372936265325132438192867283538286328132 box12112_21_gram141_run0_eq (box12112_21_gram141_run32_eq)

def box12112_21_gram141 : Tree 12 := .close 33 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5a285b873b263b372b832b5324251403154969563b263b372936265325132438192867283538286328132
private theorem box12112_21_gram141_checked : box12112_21_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram141_run (by decide +kernel)

def box12112_21_gram139 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b3727683b263b372 2 8 (-127832457398718) box12112_21_gram140 box12112_21_gram141
private theorem box12112_21_gram139_checked : box12112_21_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram139_run box12112_21_gram139_left_eq box12112_21_gram139_right_eq box12112_21_gram140_checked box12112_21_gram141_checked

private def box12112_21_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram138_right.bind (run row12112Orientation.signs 21 0x538676b38673b2637263b3726532538676b3b263b372b263b372b263b372b263b3726532b263b3728632))).map Grid.toRows)
private def box12112_21_gram142_run0 : Option (Grid 12) := box12112_21_gram142_run0Rows.map Grid.ofRows
private theorem box12112_21_gram142_run0_eq : (box12112_21_gram138_right.bind (run row12112Orientation.signs 21 0x538676b38673b2637263b3726532538676b3b263b372b263b372b263b372b263b3726532b263b3728632)) = box12112_21_gram142_run0 := by decide +kernel

private theorem box12112_21_gram142_run : box12112_21_gram138_right.bind (run row12112Orientation.signs 21 0x538676b38673b2637263b3726532538676b3b263b372b263b372b263b372b263b3726532b263b3728632) = box12112_21_gram142_run0 :=
  box12112_21_gram142_run0_eq

private def box12112_21_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram142_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram142_left : Option (Grid 12) := box12112_21_gram142_leftRows.map Grid.ofRows
private theorem box12112_21_gram142_left_eq : splitChild? row12112Orientation.signs box12112_21_gram142_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram142_left := by decide +kernel

private def box12112_21_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram142_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram142_right : Option (Grid 12) := box12112_21_gram142_rightRows.map Grid.ofRows
private theorem box12112_21_gram142_right_eq : splitChild? row12112Orientation.signs box12112_21_gram142_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram142_right := by decide +kernel

private def box12112_21_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram142_left.bind (run row12112Orientation.signs 6 0xb263b3729286728353828632))).map Grid.toRows)
private def box12112_21_gram143_run0 : Option (Grid 12) := box12112_21_gram143_run0Rows.map Grid.ofRows
private theorem box12112_21_gram143_run0_eq : (box12112_21_gram142_left.bind (run row12112Orientation.signs 6 0xb263b3729286728353828632)) = box12112_21_gram143_run0 := by decide +kernel

private theorem box12112_21_gram143_run : box12112_21_gram142_left.bind (run row12112Orientation.signs 6 0xb263b3729286728353828632) = box12112_21_gram143_run0 :=
  box12112_21_gram143_run0_eq

private def box12112_21_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram143_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram143_left : Option (Grid 12) := box12112_21_gram143_leftRows.map Grid.ofRows
private theorem box12112_21_gram143_left_eq : splitChild? row12112Orientation.signs box12112_21_gram143_run0 0 0 2 3 (31555424036841) false = box12112_21_gram143_left := by decide +kernel

private def box12112_21_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram143_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram143_right : Option (Grid 12) := box12112_21_gram143_rightRows.map Grid.ofRows
private theorem box12112_21_gram143_right_eq : splitChild? row12112Orientation.signs box12112_21_gram143_run0 0 0 2 3 (31555424036841) true = box12112_21_gram143_right := by decide +kernel

private def box12112_21_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram143_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130))).map Grid.toRows)
private def box12112_21_gram144_run0 : Option (Grid 12) := box12112_21_gram144_run0Rows.map Grid.ofRows
private theorem box12112_21_gram144_run0_eq : (box12112_21_gram143_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130)) = box12112_21_gram144_run0 := by decide +kernel

private theorem box12112_21_gram144_run : box12112_21_gram143_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130) = box12112_21_gram144_run0 :=
  box12112_21_gram144_run0_eq

def box12112_21_gram144 : Tree 12 := .close 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130
private theorem box12112_21_gram144_checked : box12112_21_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram144_run (by decide +kernel)

private def box12112_21_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram143_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b5326532b132813251322130))).map Grid.toRows)
private def box12112_21_gram145_run0 : Option (Grid 12) := box12112_21_gram145_run0Rows.map Grid.ofRows
private theorem box12112_21_gram145_run0_eq : (box12112_21_gram143_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b5326532b132813251322130)) = box12112_21_gram145_run0 := by decide +kernel

private theorem box12112_21_gram145_run : box12112_21_gram143_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b5326532b132813251322130) = box12112_21_gram145_run0 :=
  box12112_21_gram145_run0_eq

def box12112_21_gram145 : Tree 12 := .close 11 0xb1a5a194b56353829182b5326532b132813251322130
private theorem box12112_21_gram145_checked : box12112_21_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram145_run (by decide +kernel)

def box12112_21_gram143 : Tree 12 := .split 6 0xb263b3729286728353828632 2 3 (31555424036841) box12112_21_gram144 box12112_21_gram145
private theorem box12112_21_gram143_checked : box12112_21_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram143_run box12112_21_gram143_left_eq box12112_21_gram143_right_eq box12112_21_gram144_checked box12112_21_gram145_checked

private def box12112_21_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram142_right.bind (run row12112Orientation.signs 27 0x2051503151baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b8738673b263b372b832863265328132))).map Grid.toRows)
private def box12112_21_gram146_run0 : Option (Grid 12) := box12112_21_gram146_run0Rows.map Grid.ofRows
private theorem box12112_21_gram146_run0_eq : (box12112_21_gram142_right.bind (run row12112Orientation.signs 27 0x2051503151baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b8738673b263b372b832863265328132)) = box12112_21_gram146_run0 := by decide +kernel

private theorem box12112_21_gram146_run : box12112_21_gram142_right.bind (run row12112Orientation.signs 27 0x2051503151baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b8738673b263b372b832863265328132) = box12112_21_gram146_run0 :=
  box12112_21_gram146_run0_eq

def box12112_21_gram146 : Tree 12 := .close 27 0x2051503151baa1b8a187a8b5a7b5b873b5635163b832b53275326532b1325132b38753867283b8738673b263b372b832863265328132
private theorem box12112_21_gram146_checked : box12112_21_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram146_run (by decide +kernel)

def box12112_21_gram142 : Tree 12 := .split 21 0x538676b38673b2637263b3726532538676b3b263b372b263b372b263b372b263b3726532b263b3728632 2 8 (-127832457398718) box12112_21_gram143 box12112_21_gram146
private theorem box12112_21_gram142_checked : box12112_21_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram142_run box12112_21_gram142_left_eq box12112_21_gram142_right_eq box12112_21_gram143_checked box12112_21_gram146_checked

def box12112_21_gram138 : Tree 12 := .split 13 0xb276b16576838163516386324210728351628652653261322130 3 6 (-41322778275606) box12112_21_gram139 box12112_21_gram142
private theorem box12112_21_gram138_checked : box12112_21_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram138_run box12112_21_gram138_left_eq box12112_21_gram138_right_eq box12112_21_gram139_checked box12112_21_gram142_checked

private def box12112_21_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram137_right.bind (run row12112Orientation.signs 6 0x728351628652653261322130))).map Grid.toRows)
private def box12112_21_gram147_run0 : Option (Grid 12) := box12112_21_gram147_run0Rows.map Grid.ofRows
private theorem box12112_21_gram147_run0_eq : (box12112_21_gram137_right.bind (run row12112Orientation.signs 6 0x728351628652653261322130)) = box12112_21_gram147_run0 := by decide +kernel

private theorem box12112_21_gram147_run : box12112_21_gram137_right.bind (run row12112Orientation.signs 6 0x728351628652653261322130) = box12112_21_gram147_run0 :=
  box12112_21_gram147_run0_eq

private def box12112_21_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram147_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram147_left : Option (Grid 12) := box12112_21_gram147_leftRows.map Grid.ofRows
private theorem box12112_21_gram147_left_eq : splitChild? row12112Orientation.signs box12112_21_gram147_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram147_left := by decide +kernel

private def box12112_21_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram147_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram147_right : Option (Grid 12) := box12112_21_gram147_rightRows.map Grid.ofRows
private theorem box12112_21_gram147_right_eq : splitChild? row12112Orientation.signs box12112_21_gram147_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram147_right := by decide +kernel

private def box12112_21_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram147_left.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_21_gram148_run0 : Option (Grid 12) := box12112_21_gram148_run0Rows.map Grid.ofRows
private theorem box12112_21_gram148_run0_eq : (box12112_21_gram147_left.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_21_gram148_run0 := by decide +kernel

private theorem box12112_21_gram148_run : box12112_21_gram147_left.bind (run row12112Orientation.signs 2 0x93629271) = box12112_21_gram148_run0 :=
  box12112_21_gram148_run0_eq

private def box12112_21_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram148_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram148_left : Option (Grid 12) := box12112_21_gram148_leftRows.map Grid.ofRows
private theorem box12112_21_gram148_left_eq : splitChild? row12112Orientation.signs box12112_21_gram148_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram148_left := by decide +kernel

private def box12112_21_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram148_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram148_right : Option (Grid 12) := box12112_21_gram148_rightRows.map Grid.ofRows
private theorem box12112_21_gram148_right_eq : splitChild? row12112Orientation.signs box12112_21_gram148_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram148_right := by decide +kernel

private def box12112_21_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram148_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632))).map Grid.toRows)
private def box12112_21_gram149_run0 : Option (Grid 12) := box12112_21_gram149_run0Rows.map Grid.ofRows
private theorem box12112_21_gram149_run0_eq : (box12112_21_gram148_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632)) = box12112_21_gram149_run0 := by decide +kernel

private theorem box12112_21_gram149_run : box12112_21_gram148_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632) = box12112_21_gram149_run0 :=
  box12112_21_gram149_run0_eq

def box12112_21_gram149 : Tree 12 := .close 9 0x986286328296926393629271928672838632
private theorem box12112_21_gram149_checked : box12112_21_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram149_run (by decide +kernel)

private def box12112_21_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram148_right.bind (run row12112Orientation.signs 14 0x98628652659882969285956395829362926365329286928353828632))).map Grid.toRows)
private def box12112_21_gram150_run0 : Option (Grid 12) := box12112_21_gram150_run0Rows.map Grid.ofRows
private theorem box12112_21_gram150_run0_eq : (box12112_21_gram148_right.bind (run row12112Orientation.signs 14 0x98628652659882969285956395829362926365329286928353828632)) = box12112_21_gram150_run0 := by decide +kernel

private theorem box12112_21_gram150_run : box12112_21_gram148_right.bind (run row12112Orientation.signs 14 0x98628652659882969285956395829362926365329286928353828632) = box12112_21_gram150_run0 :=
  box12112_21_gram150_run0_eq

def box12112_21_gram150 : Tree 12 := .close 14 0x98628652659882969285956395829362926365329286928353828632
private theorem box12112_21_gram150_checked : box12112_21_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram150_run (by decide +kernel)

def box12112_21_gram148 : Tree 12 := .split 2 0x93629271 2 8 (-127832457398718) box12112_21_gram149 box12112_21_gram150
private theorem box12112_21_gram148_checked : box12112_21_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram148_run box12112_21_gram148_left_eq box12112_21_gram148_right_eq box12112_21_gram149_checked box12112_21_gram150_checked

private def box12112_21_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram147_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132))).map Grid.toRows)
private def box12112_21_gram151_run0 : Option (Grid 12) := box12112_21_gram151_run0Rows.map Grid.ofRows
private theorem box12112_21_gram151_run0_eq : (box12112_21_gram147_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132)) = box12112_21_gram151_run0 := by decide +kernel

private theorem box12112_21_gram151_run : box12112_21_gram147_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132) = box12112_21_gram151_run0 :=
  box12112_21_gram151_run0_eq

private def box12112_21_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram151_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram151_left : Option (Grid 12) := box12112_21_gram151_leftRows.map Grid.ofRows
private theorem box12112_21_gram151_left_eq : splitChild? row12112Orientation.signs box12112_21_gram151_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram151_left := by decide +kernel

private def box12112_21_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram151_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram151_right : Option (Grid 12) := box12112_21_gram151_rightRows.map Grid.ofRows
private theorem box12112_21_gram151_right_eq : splitChild? row12112Orientation.signs box12112_21_gram151_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram151_right := by decide +kernel

private def box12112_21_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551bab1a5b563b263b372b532b132a25151bab1a5b563b263b372b132b263b372b263b372b263b372a194b263b3729172653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_21_gram152_run0 : Option (Grid 12) := box12112_21_gram152_run0Rows.map Grid.ofRows
private theorem box12112_21_gram152_run0_eq : (box12112_21_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551bab1a5b563b263b372b532b132a25151bab1a5b563b263b372b132b263b372b263b372b263b372a194b263b3729172653251329286b27676837283538286328132)) = box12112_21_gram152_run0 := by decide +kernel

private def box12112_21_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram152_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551ba))).map Grid.toRows)
private def box12112_21_gram152_run32 : Option (Grid 12) := box12112_21_gram152_run32Rows.map Grid.ofRows
private theorem box12112_21_gram152_run32_eq : (box12112_21_gram152_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551ba)) = box12112_21_gram152_run32 := by decide +kernel

private theorem box12112_21_gram152_run : box12112_21_gram151_left.bind (run row12112Orientation.signs 45 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551bab1a5b563b263b372b532b132a25151bab1a5b563b263b372b132b263b372b263b372b263b372a194b263b3729172653251329286b27676837283538286328132) = box12112_21_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551bab1a5b563b263b372b532b132a25151bab1a5b563b263b372b132b263b372b263b372b263b372a194b263b3729172653251329286b27676837283538286328132 box12112_21_gram152_run0_eq (box12112_21_gram152_run32_eq)

def box12112_21_gram152 : Tree 12 := .close 45 0x51baa1b8a8b5b1a5b873b563a152b532a2b1b32151bab1a551bab1a5b563b263b372b532b132a25151bab1a5b563b263b372b132b263b372b263b372b263b372a194b263b3729172653251329286b27676837283538286328132
private theorem box12112_21_gram152_checked : box12112_21_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram152_run (by decide +kernel)

private def box12112_21_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram151_right.bind (run row12112Orientation.signs 25 0x21b7b1a5b563a182b372a251a8b5b873b563b263b372a194b2639182b3726532713251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_21_gram153_run0 : Option (Grid 12) := box12112_21_gram153_run0Rows.map Grid.ofRows
private theorem box12112_21_gram153_run0_eq : (box12112_21_gram151_right.bind (run row12112Orientation.signs 25 0x21b7b1a5b563a182b372a251a8b5b873b563b263b372a194b2639182b3726532713251329286b27676837283538286328132)) = box12112_21_gram153_run0 := by decide +kernel

private theorem box12112_21_gram153_run : box12112_21_gram151_right.bind (run row12112Orientation.signs 25 0x21b7b1a5b563a182b372a251a8b5b873b563b263b372a194b2639182b3726532713251329286b27676837283538286328132) = box12112_21_gram153_run0 :=
  box12112_21_gram153_run0_eq

def box12112_21_gram153 : Tree 12 := .close 25 0x21b7b1a5b563a182b372a251a8b5b873b563b263b372a194b2639182b3726532713251329286b27676837283538286328132
private theorem box12112_21_gram153_checked : box12112_21_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram153_run (by decide +kernel)

def box12112_21_gram151 : Tree 12 := .split 5 0x8163b165865265326132 2 8 (-127832457398718) box12112_21_gram152 box12112_21_gram153
private theorem box12112_21_gram151_checked : box12112_21_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram151_run box12112_21_gram151_left_eq box12112_21_gram151_right_eq box12112_21_gram152_checked box12112_21_gram153_checked

def box12112_21_gram147 : Tree 12 := .split 6 0x728351628652653261322130 3 6 (-41322778275606) box12112_21_gram148 box12112_21_gram151
private theorem box12112_21_gram147_checked : box12112_21_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram147_run box12112_21_gram147_left_eq box12112_21_gram147_right_eq box12112_21_gram148_checked box12112_21_gram151_checked

def box12112_21_gram137 : Tree 12 := .split 0 0x0 2 3 (38160245881322) box12112_21_gram138 box12112_21_gram147
private theorem box12112_21_gram137_checked : box12112_21_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram137_run box12112_21_gram137_left_eq box12112_21_gram137_right_eq box12112_21_gram138_checked box12112_21_gram147_checked

def box12112_21_gram113 : Tree 12 := .split 2 0x72636130 2 8 (-139263774643869) box12112_21_gram114 box12112_21_gram137
theorem box12112_21_gram113_checked : box12112_21_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram93_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram113_run box12112_21_gram113_left_eq box12112_21_gram113_right_eq box12112_21_gram114_checked box12112_21_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
