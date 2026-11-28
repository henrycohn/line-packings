module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1190_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_25_gram1191_run0 : Option (Grid 12) := box27686_25_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1191_run0_eq : (box27686_25_gram1190_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_25_gram1191_run0 := by decide +kernel

private theorem box27686_25_gram1191_run : box27686_25_gram1190_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_25_gram1191_run0 :=
  box27686_25_gram1191_run0_eq

private def box27686_25_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_run0 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram1191_left : Option (Grid 12) := box27686_25_gram1191_leftRows.map Grid.ofRows
private theorem box27686_25_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_run0 0 0 1 10 (72498875745468) false = box27686_25_gram1191_left := by decide +kernel

private def box27686_25_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_run0 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram1191_right : Option (Grid 12) := box27686_25_gram1191_rightRows.map Grid.ofRows
private theorem box27686_25_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_run0 0 0 1 10 (72498875745468) true = box27686_25_gram1191_right := by decide +kernel

private theorem box27686_25_gram1192_run : box27686_25_gram1191_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1191_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1191_left

private def box27686_25_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_left 0 0 3 7 (90524212283026) false).map Grid.toRows)
private def box27686_25_gram1192_left : Option (Grid 12) := box27686_25_gram1192_leftRows.map Grid.ofRows
private theorem box27686_25_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_left 0 0 3 7 (90524212283026) false = box27686_25_gram1192_left := by decide +kernel

private def box27686_25_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_left 0 0 3 7 (90524212283026) true).map Grid.toRows)
private def box27686_25_gram1192_right : Option (Grid 12) := box27686_25_gram1192_rightRows.map Grid.ofRows
private theorem box27686_25_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_left 0 0 3 7 (90524212283026) true = box27686_25_gram1192_right := by decide +kernel

private theorem box27686_25_gram1193_run : box27686_25_gram1192_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1192_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1192_left

private def box27686_25_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1192_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1193_left : Option (Grid 12) := box27686_25_gram1193_leftRows.map Grid.ofRows
private theorem box27686_25_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1192_left 0 0 1 7 (-95180821442664) false = box27686_25_gram1193_left := by decide +kernel

private def box27686_25_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1192_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1193_right : Option (Grid 12) := box27686_25_gram1193_rightRows.map Grid.ofRows
private theorem box27686_25_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1192_left 0 0 1 7 (-95180821442664) true = box27686_25_gram1193_right := by decide +kernel

private def box27686_25_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1193_left.bind (run row27686Orientation.signs 16 0x8273a073a2719231213032102130321092308230213091734371327187317031))).map Grid.toRows)
private def box27686_25_gram1194_run0 : Option (Grid 12) := box27686_25_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1194_run0_eq : (box27686_25_gram1193_left.bind (run row27686Orientation.signs 16 0x8273a073a2719231213032102130321092308230213091734371327187317031)) = box27686_25_gram1194_run0 := by decide +kernel

private theorem box27686_25_gram1194_run : box27686_25_gram1193_left.bind (run row27686Orientation.signs 16 0x8273a073a2719231213032102130321092308230213091734371327187317031) = box27686_25_gram1194_run0 :=
  box27686_25_gram1194_run0_eq

private def box27686_25_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1194_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram1194_left : Option (Grid 12) := box27686_25_gram1194_leftRows.map Grid.ofRows
private theorem box27686_25_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1194_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1194_left := by decide +kernel

private def box27686_25_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1194_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram1194_right : Option (Grid 12) := box27686_25_gram1194_rightRows.map Grid.ofRows
private theorem box27686_25_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1194_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1194_right := by decide +kernel

private def box27686_25_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1194_left.bind (run row27686Orientation.signs 15 0x87a1874184a0849084a781a78493a08380739832873282a1a471a251a321))).map Grid.toRows)
private def box27686_25_gram1195_run0 : Option (Grid 12) := box27686_25_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1195_run0_eq : (box27686_25_gram1194_left.bind (run row27686Orientation.signs 15 0x87a1874184a0849084a781a78493a08380739832873282a1a471a251a321)) = box27686_25_gram1195_run0 := by decide +kernel

private theorem box27686_25_gram1195_run : box27686_25_gram1194_left.bind (run row27686Orientation.signs 15 0x87a1874184a0849084a781a78493a08380739832873282a1a471a251a321) = box27686_25_gram1195_run0 :=
  box27686_25_gram1195_run0_eq

def box27686_25_gram1195 : Tree 12 := .close 15 0x87a1874184a0849084a781a78493a08380739832873282a1a471a251a321
private theorem box27686_25_gram1195_checked : box27686_25_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1194_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1195_run (by decide +kernel)

private def box27686_25_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1194_right.bind (run row27686Orientation.signs 13 0x8174847287a184909830849380739832873282a142a1a471a271))).map Grid.toRows)
private def box27686_25_gram1196_run0 : Option (Grid 12) := box27686_25_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1196_run0_eq : (box27686_25_gram1194_right.bind (run row27686Orientation.signs 13 0x8174847287a184909830849380739832873282a142a1a471a271)) = box27686_25_gram1196_run0 := by decide +kernel

private theorem box27686_25_gram1196_run : box27686_25_gram1194_right.bind (run row27686Orientation.signs 13 0x8174847287a184909830849380739832873282a142a1a471a271) = box27686_25_gram1196_run0 :=
  box27686_25_gram1196_run0_eq

def box27686_25_gram1196 : Tree 12 := .close 13 0x8174847287a184909830849380739832873282a142a1a471a271
private theorem box27686_25_gram1196_checked : box27686_25_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1194_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1196_run (by decide +kernel)

def box27686_25_gram1194 : Tree 12 := .split 16 0x8273a073a2719231213032102130321092308230213091734371327187317031 1 10 (49816930048273) box27686_25_gram1195 box27686_25_gram1196
private theorem box27686_25_gram1194_checked : box27686_25_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1193_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1194_run box27686_25_gram1194_left_eq box27686_25_gram1194_right_eq box27686_25_gram1195_checked box27686_25_gram1196_checked

private def box27686_25_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1193_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_25_gram1197_run0 : Option (Grid 12) := box27686_25_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1197_run0_eq : (box27686_25_gram1193_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_25_gram1197_run0 := by decide +kernel

private theorem box27686_25_gram1197_run : box27686_25_gram1193_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_25_gram1197_run0 :=
  box27686_25_gram1197_run0_eq

private def box27686_25_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1197_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram1197_left : Option (Grid 12) := box27686_25_gram1197_leftRows.map Grid.ofRows
private theorem box27686_25_gram1197_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1197_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1197_left := by decide +kernel

private def box27686_25_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1197_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram1197_right : Option (Grid 12) := box27686_25_gram1197_rightRows.map Grid.ofRows
private theorem box27686_25_gram1197_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1197_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1197_right := by decide +kernel

private def box27686_25_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1197_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_25_gram1198_run0 : Option (Grid 12) := box27686_25_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1198_run0_eq : (box27686_25_gram1197_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_25_gram1198_run0 := by decide +kernel

private theorem box27686_25_gram1198_run : box27686_25_gram1197_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_25_gram1198_run0 :=
  box27686_25_gram1198_run0_eq

def box27686_25_gram1198 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_25_gram1198_checked : box27686_25_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1197_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1198_run (by decide +kernel)

private def box27686_25_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1197_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_25_gram1199_run0 : Option (Grid 12) := box27686_25_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1199_run0_eq : (box27686_25_gram1197_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_25_gram1199_run0 := by decide +kernel

private theorem box27686_25_gram1199_run : box27686_25_gram1197_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_25_gram1199_run0 :=
  box27686_25_gram1199_run0_eq

private def box27686_25_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1199_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1199_left : Option (Grid 12) := box27686_25_gram1199_leftRows.map Grid.ofRows
private theorem box27686_25_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1199_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1199_left := by decide +kernel

private def box27686_25_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1199_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1199_right : Option (Grid 12) := box27686_25_gram1199_rightRows.map Grid.ofRows
private theorem box27686_25_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1199_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1199_right := by decide +kernel

private def box27686_25_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1199_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173807387a187a3a083a073a3717031))).map Grid.toRows)
private def box27686_25_gram1200_run0 : Option (Grid 12) := box27686_25_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1200_run0_eq : (box27686_25_gram1199_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173807387a187a3a083a073a3717031)) = box27686_25_gram1200_run0 := by decide +kernel

private theorem box27686_25_gram1200_run : box27686_25_gram1199_left.bind (run row27686Orientation.signs 13 0x87a1874184a0849098308173807387a187a3a083a073a3717031) = box27686_25_gram1200_run0 :=
  box27686_25_gram1200_run0_eq

def box27686_25_gram1200 : Tree 12 := .close 13 0x87a1874184a0849098308173807387a187a3a083a073a3717031
private theorem box27686_25_gram1200_checked : box27686_25_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1199_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1200_run (by decide +kernel)

private theorem box27686_25_gram1201_run : box27686_25_gram1199_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1199_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1199_right

private def box27686_25_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1199_right 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1201_left : Option (Grid 12) := box27686_25_gram1201_leftRows.map Grid.ofRows
private theorem box27686_25_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1199_right 0 0 1 7 (-83839848594067) false = box27686_25_gram1201_left := by decide +kernel

private def box27686_25_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1199_right 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1201_right : Option (Grid 12) := box27686_25_gram1201_rightRows.map Grid.ofRows
private theorem box27686_25_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1199_right 0 0 1 7 (-83839848594067) true = box27686_25_gram1201_right := by decide +kernel

private def box27686_25_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1201_left.bind (run row27686Orientation.signs 4 0x71a887a3a3718731))).map Grid.toRows)
private def box27686_25_gram1202_run0 : Option (Grid 12) := box27686_25_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1202_run0_eq : (box27686_25_gram1201_left.bind (run row27686Orientation.signs 4 0x71a887a3a3718731)) = box27686_25_gram1202_run0 := by decide +kernel

private theorem box27686_25_gram1202_run : box27686_25_gram1201_left.bind (run row27686Orientation.signs 4 0x71a887a3a3718731) = box27686_25_gram1202_run0 :=
  box27686_25_gram1202_run0_eq

def box27686_25_gram1202 : Tree 12 := .close 4 0x71a887a3a3718731
private theorem box27686_25_gram1202_checked : box27686_25_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1201_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1202_run (by decide +kernel)

private def box27686_25_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1201_right.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1))).map Grid.toRows)
private def box27686_25_gram1203_run0 : Option (Grid 12) := box27686_25_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1203_run0_eq : (box27686_25_gram1201_right.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1)) = box27686_25_gram1203_run0 := by decide +kernel

private theorem box27686_25_gram1203_run : box27686_25_gram1201_right.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1) = box27686_25_gram1203_run0 :=
  box27686_25_gram1203_run0_eq

def box27686_25_gram1203 : Tree 12 := .close 7 0x87418490984084a78173807387a1
private theorem box27686_25_gram1203_checked : box27686_25_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1203_run (by decide +kernel)

def box27686_25_gram1201 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram1202 box27686_25_gram1203
private theorem box27686_25_gram1201_checked : box27686_25_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1199_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1201_run box27686_25_gram1201_left_eq box27686_25_gram1201_right_eq box27686_25_gram1202_checked box27686_25_gram1203_checked

def box27686_25_gram1199 : Tree 12 := .split 2 0xa341a471 3 7 (78717578518465) box27686_25_gram1200 box27686_25_gram1201
private theorem box27686_25_gram1199_checked : box27686_25_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1197_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1199_run box27686_25_gram1199_left_eq box27686_25_gram1199_right_eq box27686_25_gram1200_checked box27686_25_gram1201_checked

def box27686_25_gram1197 : Tree 12 := .split 3 0x847143717031 1 10 (49816930048273) box27686_25_gram1198 box27686_25_gram1199
private theorem box27686_25_gram1197_checked : box27686_25_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1193_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1197_run box27686_25_gram1197_left_eq box27686_25_gram1197_right_eq box27686_25_gram1198_checked box27686_25_gram1199_checked

def box27686_25_gram1193 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram1194 box27686_25_gram1197
private theorem box27686_25_gram1193_checked : box27686_25_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1192_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1193_run box27686_25_gram1193_left_eq box27686_25_gram1193_right_eq box27686_25_gram1194_checked box27686_25_gram1197_checked

private def box27686_25_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1192_right.bind (run row27686Orientation.signs 24 0x71a881a7718387a18731872121303210713282a1a27121303210713221303210827321303210a2512130321021733271))).map Grid.toRows)
private def box27686_25_gram1204_run0 : Option (Grid 12) := box27686_25_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1204_run0_eq : (box27686_25_gram1192_right.bind (run row27686Orientation.signs 24 0x71a881a7718387a18731872121303210713282a1a27121303210713221303210827321303210a2512130321021733271)) = box27686_25_gram1204_run0 := by decide +kernel

private theorem box27686_25_gram1204_run : box27686_25_gram1192_right.bind (run row27686Orientation.signs 24 0x71a881a7718387a18731872121303210713282a1a27121303210713221303210827321303210a2512130321021733271) = box27686_25_gram1204_run0 :=
  box27686_25_gram1204_run0_eq

def box27686_25_gram1204 : Tree 12 := .close 24 0x71a881a7718387a18731872121303210713282a1a27121303210713221303210827321303210a2512130321021733271
private theorem box27686_25_gram1204_checked : box27686_25_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1192_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1204_run (by decide +kernel)

def box27686_25_gram1192 : Tree 12 := .split 0 0x0 3 7 (90524212283026) box27686_25_gram1193 box27686_25_gram1204
private theorem box27686_25_gram1192_checked : box27686_25_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1191_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1192_run box27686_25_gram1192_left_eq box27686_25_gram1192_right_eq box27686_25_gram1193_checked box27686_25_gram1204_checked

private theorem box27686_25_gram1205_run : box27686_25_gram1191_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1191_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1191_right

private def box27686_25_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_right 0 0 3 7 (90524212283026) false).map Grid.toRows)
private def box27686_25_gram1205_left : Option (Grid 12) := box27686_25_gram1205_leftRows.map Grid.ofRows
private theorem box27686_25_gram1205_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_right 0 0 3 7 (90524212283026) false = box27686_25_gram1205_left := by decide +kernel

private def box27686_25_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1191_right 0 0 3 7 (90524212283026) true).map Grid.toRows)
private def box27686_25_gram1205_right : Option (Grid 12) := box27686_25_gram1205_rightRows.map Grid.ofRows
private theorem box27686_25_gram1205_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1191_right 0 0 3 7 (90524212283026) true = box27686_25_gram1205_right := by decide +kernel

private theorem box27686_25_gram1206_run : box27686_25_gram1205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1205_left

private def box27686_25_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1205_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram1206_left : Option (Grid 12) := box27686_25_gram1206_leftRows.map Grid.ofRows
private theorem box27686_25_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1205_left 0 0 1 10 (95180821442663) false = box27686_25_gram1206_left := by decide +kernel

private def box27686_25_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1205_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram1206_right : Option (Grid 12) := box27686_25_gram1206_rightRows.map Grid.ofRows
private theorem box27686_25_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1205_left 0 0 1 10 (95180821442663) true = box27686_25_gram1206_right := by decide +kernel

private theorem box27686_25_gram1207_run : box27686_25_gram1206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1206_left

private def box27686_25_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1206_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1207_left : Option (Grid 12) := box27686_25_gram1207_leftRows.map Grid.ofRows
private theorem box27686_25_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1206_left 0 0 1 7 (-95180821442664) false = box27686_25_gram1207_left := by decide +kernel

private def box27686_25_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1206_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1207_right : Option (Grid 12) := box27686_25_gram1207_rightRows.map Grid.ofRows
private theorem box27686_25_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1206_left 0 0 1 7 (-95180821442664) true = box27686_25_gram1207_right := by decide +kernel

private def box27686_25_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1207_left.bind (run row27686Orientation.signs 20 0xa3213210a2714031213032104351a051a94192302130a273507375a154a1a471a371437132717031))).map Grid.toRows)
private def box27686_25_gram1208_run0 : Option (Grid 12) := box27686_25_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1208_run0_eq : (box27686_25_gram1207_left.bind (run row27686Orientation.signs 20 0xa3213210a2714031213032104351a051a94192302130a273507375a154a1a471a371437132717031)) = box27686_25_gram1208_run0 := by decide +kernel

private theorem box27686_25_gram1208_run : box27686_25_gram1207_left.bind (run row27686Orientation.signs 20 0xa3213210a2714031213032104351a051a94192302130a273507375a154a1a471a371437132717031) = box27686_25_gram1208_run0 :=
  box27686_25_gram1208_run0_eq

private def box27686_25_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1208_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1208_left : Option (Grid 12) := box27686_25_gram1208_leftRows.map Grid.ofRows
private theorem box27686_25_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1208_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1208_left := by decide +kernel

private def box27686_25_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1208_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1208_right : Option (Grid 12) := box27686_25_gram1208_rightRows.map Grid.ofRows
private theorem box27686_25_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1208_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1208_right := by decide +kernel

private def box27686_25_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1208_left.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_25_gram1209_run0 : Option (Grid 12) := box27686_25_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1209_run0_eq : (box27686_25_gram1208_left.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_25_gram1209_run0 := by decide +kernel

private theorem box27686_25_gram1209_run : box27686_25_gram1208_left.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_25_gram1209_run0 :=
  box27686_25_gram1209_run0_eq

private def box27686_25_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1209_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1209_left : Option (Grid 12) := box27686_25_gram1209_leftRows.map Grid.ofRows
private theorem box27686_25_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1209_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1209_left := by decide +kernel

private def box27686_25_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1209_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1209_right : Option (Grid 12) := box27686_25_gram1209_rightRows.map Grid.ofRows
private theorem box27686_25_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1209_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1209_right := by decide +kernel

private def box27686_25_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1209_left.bind (run row27686Orientation.signs 29 0xa98282a1a2719841923184a084909870a940974082302130321084a7917487a38493a983827391732173a07380737032a471a371327187317031))).map Grid.toRows)
private def box27686_25_gram1210_run0 : Option (Grid 12) := box27686_25_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1210_run0_eq : (box27686_25_gram1209_left.bind (run row27686Orientation.signs 29 0xa98282a1a2719841923184a084909870a940974082302130321084a7917487a38493a983827391732173a07380737032a471a371327187317031)) = box27686_25_gram1210_run0 := by decide +kernel

private theorem box27686_25_gram1210_run : box27686_25_gram1209_left.bind (run row27686Orientation.signs 29 0xa98282a1a2719841923184a084909870a940974082302130321084a7917487a38493a983827391732173a07380737032a471a371327187317031) = box27686_25_gram1210_run0 :=
  box27686_25_gram1210_run0_eq

def box27686_25_gram1210 : Tree 12 := .close 29 0xa98282a1a2719841923184a084909870a940974082302130321084a7917487a38493a983827391732173a07380737032a471a371327187317031
private theorem box27686_25_gram1210_checked : box27686_25_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1209_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1210_run (by decide +kernel)

private def box27686_25_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1209_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a38493a471a371437187317031))).map Grid.toRows)
private def box27686_25_gram1211_run0 : Option (Grid 12) := box27686_25_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1211_run0_eq : (box27686_25_gram1209_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a38493a471a371437187317031)) = box27686_25_gram1211_run0 := by decide +kernel

private theorem box27686_25_gram1211_run : box27686_25_gram1209_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a38493a471a371437187317031) = box27686_25_gram1211_run0 :=
  box27686_25_gram1211_run0_eq

def box27686_25_gram1211 : Tree 12 := .close 13 0x8074849387a14031984084a787a38493a471a371437187317031
private theorem box27686_25_gram1211_checked : box27686_25_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1209_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1211_run (by decide +kernel)

def box27686_25_gram1209 : Tree 12 := .split 3 0x983080737031 1 7 (-106521794291262) box27686_25_gram1210 box27686_25_gram1211
private theorem box27686_25_gram1209_checked : box27686_25_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1209_run box27686_25_gram1209_left_eq box27686_25_gram1209_right_eq box27686_25_gram1210_checked box27686_25_gram1211_checked

private def box27686_25_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1208_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031))).map Grid.toRows)
private def box27686_25_gram1212_run0 : Option (Grid 12) := box27686_25_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1212_run0_eq : (box27686_25_gram1208_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031)) = box27686_25_gram1212_run0 := by decide +kernel

private theorem box27686_25_gram1212_run : box27686_25_gram1208_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031) = box27686_25_gram1212_run0 :=
  box27686_25_gram1212_run0_eq

def box27686_25_gram1212 : Tree 12 := .close 15 0x907497839083807387a19841843187a084a084a79173a073807387317031
private theorem box27686_25_gram1212_checked : box27686_25_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1208_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1212_run (by decide +kernel)

def box27686_25_gram1208 : Tree 12 := .split 20 0xa3213210a2714031213032104351a051a94192302130a273507375a154a1a471a371437132717031 3 7 (78717578518465) box27686_25_gram1209 box27686_25_gram1212
private theorem box27686_25_gram1208_checked : box27686_25_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1207_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1208_run box27686_25_gram1208_left_eq box27686_25_gram1208_right_eq box27686_25_gram1209_checked box27686_25_gram1212_checked

private def box27686_25_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1207_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_25_gram1213_run0 : Option (Grid 12) := box27686_25_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1213_run0_eq : (box27686_25_gram1207_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_25_gram1213_run0 := by decide +kernel

private theorem box27686_25_gram1213_run : box27686_25_gram1207_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_25_gram1213_run0 :=
  box27686_25_gram1213_run0_eq

private def box27686_25_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1213_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1213_left : Option (Grid 12) := box27686_25_gram1213_leftRows.map Grid.ofRows
private theorem box27686_25_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1213_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1213_left := by decide +kernel

private def box27686_25_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1213_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1213_right : Option (Grid 12) := box27686_25_gram1213_rightRows.map Grid.ofRows
private theorem box27686_25_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1213_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1213_right := by decide +kernel

private def box27686_25_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1213_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_25_gram1214_run0 : Option (Grid 12) := box27686_25_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1214_run0_eq : (box27686_25_gram1213_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_25_gram1214_run0 := by decide +kernel

private theorem box27686_25_gram1214_run : box27686_25_gram1213_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_25_gram1214_run0 :=
  box27686_25_gram1214_run0_eq

private def box27686_25_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1214_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1214_left : Option (Grid 12) := box27686_25_gram1214_leftRows.map Grid.ofRows
private theorem box27686_25_gram1214_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1214_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1214_left := by decide +kernel

private def box27686_25_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1214_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1214_right : Option (Grid 12) := box27686_25_gram1214_rightRows.map Grid.ofRows
private theorem box27686_25_gram1214_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1214_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1214_right := by decide +kernel

private def box27686_25_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1214_left.bind (run row27686Orientation.signs 15 0x81748493819387a19871974084a787a391739143a471a371437187317031))).map Grid.toRows)
private def box27686_25_gram1215_run0 : Option (Grid 12) := box27686_25_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1215_run0_eq : (box27686_25_gram1214_left.bind (run row27686Orientation.signs 15 0x81748493819387a19871974084a787a391739143a471a371437187317031)) = box27686_25_gram1215_run0 := by decide +kernel

private theorem box27686_25_gram1215_run : box27686_25_gram1214_left.bind (run row27686Orientation.signs 15 0x81748493819387a19871974084a787a391739143a471a371437187317031) = box27686_25_gram1215_run0 :=
  box27686_25_gram1215_run0_eq

def box27686_25_gram1215 : Tree 12 := .close 15 0x81748493819387a19871974084a787a391739143a471a371437187317031
private theorem box27686_25_gram1215_checked : box27686_25_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1214_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1215_run (by decide +kernel)

private def box27686_25_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1214_right.bind (run row27686Orientation.signs 18 0x30a77094a084849397838473807387a198714031974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1216_run0 : Option (Grid 12) := box27686_25_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1216_run0_eq : (box27686_25_gram1214_right.bind (run row27686Orientation.signs 18 0x30a77094a084849397838473807387a198714031974087a3a0739143a471a37143717031)) = box27686_25_gram1216_run0 := by decide +kernel

private theorem box27686_25_gram1216_run : box27686_25_gram1214_right.bind (run row27686Orientation.signs 18 0x30a77094a084849397838473807387a198714031974087a3a0739143a471a37143717031) = box27686_25_gram1216_run0 :=
  box27686_25_gram1216_run0_eq

def box27686_25_gram1216 : Tree 12 := .close 18 0x30a77094a084849397838473807387a198714031974087a3a0739143a471a37143717031
private theorem box27686_25_gram1216_checked : box27686_25_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1214_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1216_run (by decide +kernel)

def box27686_25_gram1214 : Tree 12 := .split 4 0x9741403191734371 1 7 (-83839848594067) box27686_25_gram1215 box27686_25_gram1216
private theorem box27686_25_gram1214_checked : box27686_25_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1213_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1214_run box27686_25_gram1214_left_eq box27686_25_gram1214_right_eq box27686_25_gram1215_checked box27686_25_gram1216_checked

private def box27686_25_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1213_right.bind (run row27686Orientation.signs 7 0xa051403198308073507343717031))).map Grid.toRows)
private def box27686_25_gram1217_run0 : Option (Grid 12) := box27686_25_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1217_run0_eq : (box27686_25_gram1213_right.bind (run row27686Orientation.signs 7 0xa051403198308073507343717031)) = box27686_25_gram1217_run0 := by decide +kernel

private theorem box27686_25_gram1217_run : box27686_25_gram1213_right.bind (run row27686Orientation.signs 7 0xa051403198308073507343717031) = box27686_25_gram1217_run0 :=
  box27686_25_gram1217_run0_eq

private def box27686_25_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1217_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1217_left : Option (Grid 12) := box27686_25_gram1217_leftRows.map Grid.ofRows
private theorem box27686_25_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1217_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1217_left := by decide +kernel

private def box27686_25_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1217_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1217_right : Option (Grid 12) := box27686_25_gram1217_rightRows.map Grid.ofRows
private theorem box27686_25_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1217_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1217_right := by decide +kernel

private def box27686_25_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1217_left.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403184a084a787a384939173a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_25_gram1218_run0 : Option (Grid 12) := box27686_25_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1218_run0_eq : (box27686_25_gram1217_left.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403184a084a787a384939173a0738073a471a371437187317031)) = box27686_25_gram1218_run0 := by decide +kernel

private theorem box27686_25_gram1218_run : box27686_25_gram1217_left.bind (run row27686Orientation.signs 19 0x907497839083807387a19841403184a084a787a384939173a0738073a471a371437187317031) = box27686_25_gram1218_run0 :=
  box27686_25_gram1218_run0_eq

def box27686_25_gram1218 : Tree 12 := .close 19 0x907497839083807387a19841403184a084a787a384939173a0738073a471a371437187317031
private theorem box27686_25_gram1218_checked : box27686_25_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1217_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1218_run (by decide +kernel)

private def box27686_25_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1217_right.bind (run row27686Orientation.signs 16 0x40a8a0848493807387a1984084a787a38493a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_25_gram1219_run0 : Option (Grid 12) := box27686_25_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1219_run0_eq : (box27686_25_gram1217_right.bind (run row27686Orientation.signs 16 0x40a8a0848493807387a1984084a787a38493a0738073a471a371437187317031)) = box27686_25_gram1219_run0 := by decide +kernel

private theorem box27686_25_gram1219_run : box27686_25_gram1217_right.bind (run row27686Orientation.signs 16 0x40a8a0848493807387a1984084a787a38493a0738073a471a371437187317031) = box27686_25_gram1219_run0 :=
  box27686_25_gram1219_run0_eq

def box27686_25_gram1219 : Tree 12 := .close 16 0x40a8a0848493807387a1984084a787a38493a0738073a471a371437187317031
private theorem box27686_25_gram1219_checked : box27686_25_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1217_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1219_run (by decide +kernel)

def box27686_25_gram1217 : Tree 12 := .split 7 0xa051403198308073507343717031 1 7 (-83839848594067) box27686_25_gram1218 box27686_25_gram1219
private theorem box27686_25_gram1217_checked : box27686_25_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1213_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1217_run box27686_25_gram1217_left_eq box27686_25_gram1217_right_eq box27686_25_gram1218_checked box27686_25_gram1219_checked

def box27686_25_gram1213 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (78717578518465) box27686_25_gram1214 box27686_25_gram1217
private theorem box27686_25_gram1213_checked : box27686_25_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1207_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1213_run box27686_25_gram1213_left_eq box27686_25_gram1213_right_eq box27686_25_gram1214_checked box27686_25_gram1217_checked

def box27686_25_gram1207 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram1208 box27686_25_gram1213
private theorem box27686_25_gram1207_checked : box27686_25_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1206_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1207_run box27686_25_gram1207_left_eq box27686_25_gram1207_right_eq box27686_25_gram1208_checked box27686_25_gram1213_checked

private theorem box27686_25_gram1220_run : box27686_25_gram1206_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1206_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1206_right

private def box27686_25_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1206_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1220_left : Option (Grid 12) := box27686_25_gram1220_leftRows.map Grid.ofRows
private theorem box27686_25_gram1220_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1206_right 0 0 1 7 (-95180821442664) false = box27686_25_gram1220_left := by decide +kernel

private def box27686_25_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1206_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1220_right : Option (Grid 12) := box27686_25_gram1220_rightRows.map Grid.ofRows
private theorem box27686_25_gram1220_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1206_right 0 0 1 7 (-95180821442664) true = box27686_25_gram1220_right := by decide +kernel

private def box27686_25_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1220_left.bind (run row27686Orientation.signs 30 0x98408493a983a32121303210a271a3414031213032104351a051a94198302130321084a7a27321738073507375a154a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_25_gram1221_run0 : Option (Grid 12) := box27686_25_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1221_run0_eq : (box27686_25_gram1220_left.bind (run row27686Orientation.signs 30 0x98408493a983a32121303210a271a3414031213032104351a051a94198302130321084a7a27321738073507375a154a1a471a3714371327187317031)) = box27686_25_gram1221_run0 := by decide +kernel

private theorem box27686_25_gram1221_run : box27686_25_gram1220_left.bind (run row27686Orientation.signs 30 0x98408493a983a32121303210a271a3414031213032104351a051a94198302130321084a7a27321738073507375a154a1a471a3714371327187317031) = box27686_25_gram1221_run0 :=
  box27686_25_gram1221_run0_eq

private def box27686_25_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1221_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1221_left : Option (Grid 12) := box27686_25_gram1221_leftRows.map Grid.ofRows
private theorem box27686_25_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1221_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1221_left := by decide +kernel

private def box27686_25_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1221_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1221_right : Option (Grid 12) := box27686_25_gram1221_rightRows.map Grid.ofRows
private theorem box27686_25_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1221_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1221_right := by decide +kernel

private def box27686_25_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1221_left.bind (run row27686Orientation.signs 24 0xa174a490a980984090a8a084807387a084a0a4908490a98098408493a983807387a084a0807387a0a940a07380737031))).map Grid.toRows)
private def box27686_25_gram1222_run0 : Option (Grid 12) := box27686_25_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1222_run0_eq : (box27686_25_gram1221_left.bind (run row27686Orientation.signs 24 0xa174a490a980984090a8a084807387a084a0a4908490a98098408493a983807387a084a0807387a0a940a07380737031)) = box27686_25_gram1222_run0 := by decide +kernel

private theorem box27686_25_gram1222_run : box27686_25_gram1221_left.bind (run row27686Orientation.signs 24 0xa174a490a980984090a8a084807387a084a0a4908490a98098408493a983807387a084a0807387a0a940a07380737031) = box27686_25_gram1222_run0 :=
  box27686_25_gram1222_run0_eq

def box27686_25_gram1222 : Tree 12 := .close 24 0xa174a490a980984090a8a084807387a084a0a4908490a98098408493a983807387a084a0807387a0a940a07380737031
private theorem box27686_25_gram1222_checked : box27686_25_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1222_run (by decide +kernel)

private def box27686_25_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1221_right.bind (run row27686Orientation.signs 26 0x90a890a4a9838073a471a32198a087a0a94098402130321084a771a5a3758493a273a07380737132703243713271873175317031))).map Grid.toRows)
private def box27686_25_gram1223_run0 : Option (Grid 12) := box27686_25_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1223_run0_eq : (box27686_25_gram1221_right.bind (run row27686Orientation.signs 26 0x90a890a4a9838073a471a32198a087a0a94098402130321084a771a5a3758493a273a07380737132703243713271873175317031)) = box27686_25_gram1223_run0 := by decide +kernel

private theorem box27686_25_gram1223_run : box27686_25_gram1221_right.bind (run row27686Orientation.signs 26 0x90a890a4a9838073a471a32198a087a0a94098402130321084a771a5a3758493a273a07380737132703243713271873175317031) = box27686_25_gram1223_run0 :=
  box27686_25_gram1223_run0_eq

def box27686_25_gram1223 : Tree 12 := .close 26 0x90a890a4a9838073a471a32198a087a0a94098402130321084a771a5a3758493a273a07380737132703243713271873175317031
private theorem box27686_25_gram1223_checked : box27686_25_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1223_run (by decide +kernel)

def box27686_25_gram1221 : Tree 12 := .split 30 0x98408493a983a32121303210a271a3414031213032104351a051a94198302130321084a7a27321738073507375a154a1a471a3714371327187317031 3 7 (78717578518465) box27686_25_gram1222 box27686_25_gram1223
private theorem box27686_25_gram1221_checked : box27686_25_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1220_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1221_run box27686_25_gram1221_left_eq box27686_25_gram1221_right_eq box27686_25_gram1222_checked box27686_25_gram1223_checked

private def box27686_25_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1220_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_25_gram1224_run0 : Option (Grid 12) := box27686_25_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1224_run0_eq : (box27686_25_gram1220_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_25_gram1224_run0 := by decide +kernel

private theorem box27686_25_gram1224_run : box27686_25_gram1220_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_25_gram1224_run0 :=
  box27686_25_gram1224_run0_eq

private def box27686_25_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1224_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1224_left : Option (Grid 12) := box27686_25_gram1224_leftRows.map Grid.ofRows
private theorem box27686_25_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1224_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1224_left := by decide +kernel

private def box27686_25_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1224_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1224_right : Option (Grid 12) := box27686_25_gram1224_rightRows.map Grid.ofRows
private theorem box27686_25_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1224_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1224_right := by decide +kernel

private def box27686_25_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1224_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_25_gram1225_run0 : Option (Grid 12) := box27686_25_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1225_run0_eq : (box27686_25_gram1224_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_25_gram1225_run0 := by decide +kernel

private theorem box27686_25_gram1225_run : box27686_25_gram1224_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_25_gram1225_run0 :=
  box27686_25_gram1225_run0_eq

private def box27686_25_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1225_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1225_left : Option (Grid 12) := box27686_25_gram1225_leftRows.map Grid.ofRows
private theorem box27686_25_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1225_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1225_left := by decide +kernel

private def box27686_25_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1225_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1225_right : Option (Grid 12) := box27686_25_gram1225_rightRows.map Grid.ofRows
private theorem box27686_25_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1225_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1225_right := by decide +kernel

private def box27686_25_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1225_left.bind (run row27686Orientation.signs 21 0x987387a19731819098109174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371))).map Grid.toRows)
private def box27686_25_gram1226_run0 : Option (Grid 12) := box27686_25_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1226_run0_eq : (box27686_25_gram1225_left.bind (run row27686Orientation.signs 21 0x987387a19731819098109174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371)) = box27686_25_gram1226_run0 := by decide +kernel

private theorem box27686_25_gram1226_run : box27686_25_gram1225_left.bind (run row27686Orientation.signs 21 0x987387a19731819098109174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371) = box27686_25_gram1226_run0 :=
  box27686_25_gram1226_run0_eq

def box27686_25_gram1226 : Tree 12 := .close 21 0x987387a19731819098109174978398a0a983807387a1a940983087a3a0738073a941a34187a3a471a371
private theorem box27686_25_gram1226_checked : box27686_25_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1225_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1226_run (by decide +kernel)

private def box27686_25_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1225_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_25_gram1227_run0 : Option (Grid 12) := box27686_25_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1227_run0_eq : (box27686_25_gram1225_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_25_gram1227_run0 := by decide +kernel

private theorem box27686_25_gram1227_run : box27686_25_gram1225_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_25_gram1227_run0 :=
  box27686_25_gram1227_run0_eq

private def box27686_25_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1227_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1227_left : Option (Grid 12) := box27686_25_gram1227_leftRows.map Grid.ofRows
private theorem box27686_25_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1227_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1227_left := by decide +kernel

private def box27686_25_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1227_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1227_right : Option (Grid 12) := box27686_25_gram1227_rightRows.map Grid.ofRows
private theorem box27686_25_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1227_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1227_right := by decide +kernel

private def box27686_25_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1227_left.bind (run row27686Orientation.signs 19 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1228_run0 : Option (Grid 12) := box27686_25_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1228_run0_eq : (box27686_25_gram1227_left.bind (run row27686Orientation.signs 19 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a37143717031)) = box27686_25_gram1228_run0 := by decide +kernel

private theorem box27686_25_gram1228_run : box27686_25_gram1227_left.bind (run row27686Orientation.signs 19 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a37143717031) = box27686_25_gram1228_run0 :=
  box27686_25_gram1228_run0_eq

def box27686_25_gram1228 : Tree 12 := .close 19 0xa1949174a983978387a1a34198a0a940984084a787a380a384939173a073a471a37143717031
private theorem box27686_25_gram1228_checked : box27686_25_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1227_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1228_run (by decide +kernel)

private def box27686_25_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1227_right.bind (run row27686Orientation.signs 32 0x7193978387a1874184a08490984080a4a0849174819397839173807387a1874198a084a0a0849174849381939783807387a1403198a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1229_run0 : Option (Grid 12) := box27686_25_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1229_run0_eq : (box27686_25_gram1227_right.bind (run row27686Orientation.signs 32 0x7193978387a1874184a08490984080a4a0849174819397839173807387a1874198a084a0a0849174849381939783807387a1403198a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_25_gram1229_run0 := by decide +kernel

private def box27686_25_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1229_run0.bind (run row27686Orientation.signs 7 0x7193978387a1874184a084909840))).map Grid.toRows)
private def box27686_25_gram1229_run32 : Option (Grid 12) := box27686_25_gram1229_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1229_run32_eq : (box27686_25_gram1229_run0.bind (run row27686Orientation.signs 7 0x7193978387a1874184a084909840)) = box27686_25_gram1229_run32 := by decide +kernel

private theorem box27686_25_gram1229_run : box27686_25_gram1227_right.bind (run row27686Orientation.signs 39 0x7193978387a1874184a08490984080a4a0849174819397839173807387a1874198a084a0a0849174849381939783807387a1403198a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_25_gram1229_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x7193978387a1874184a08490984080a4a0849174819397839173807387a1874198a084a0a0849174849381939783807387a1403198a0a940984084a787a380a38493a0739143a471a37143717031 box27686_25_gram1229_run0_eq (box27686_25_gram1229_run32_eq)

def box27686_25_gram1229 : Tree 12 := .close 39 0x7193978387a1874184a08490984080a4a0849174819397839173807387a1874198a084a0a0849174849381939783807387a1403198a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_25_gram1229_checked : box27686_25_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1227_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1229_run (by decide +kernel)

def box27686_25_gram1227 : Tree 12 := .split 2 0xa051a941 1 7 (-83839848594067) box27686_25_gram1228 box27686_25_gram1229
private theorem box27686_25_gram1227_checked : box27686_25_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1225_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1227_run box27686_25_gram1227_left_eq box27686_25_gram1227_right_eq box27686_25_gram1228_checked box27686_25_gram1229_checked

def box27686_25_gram1225 : Tree 12 := .split 3 0x403143717031 1 10 (106521794291261) box27686_25_gram1226 box27686_25_gram1227
private theorem box27686_25_gram1225_checked : box27686_25_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1224_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1225_run box27686_25_gram1225_left_eq box27686_25_gram1225_right_eq box27686_25_gram1226_checked box27686_25_gram1227_checked

private def box27686_25_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1224_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_25_gram1230_run0 : Option (Grid 12) := box27686_25_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1230_run0_eq : (box27686_25_gram1224_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_25_gram1230_run0 := by decide +kernel

private theorem box27686_25_gram1230_run : box27686_25_gram1224_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_25_gram1230_run0 :=
  box27686_25_gram1230_run0_eq

private def box27686_25_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1230_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1230_left : Option (Grid 12) := box27686_25_gram1230_leftRows.map Grid.ofRows
private theorem box27686_25_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1230_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1230_left := by decide +kernel

private def box27686_25_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1230_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1230_right : Option (Grid 12) := box27686_25_gram1230_rightRows.map Grid.ofRows
private theorem box27686_25_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1230_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1230_right := by decide +kernel

private def box27686_25_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1230_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_25_gram1231_run0 : Option (Grid 12) := box27686_25_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1231_run0_eq : (box27686_25_gram1230_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_25_gram1231_run0 := by decide +kernel

private theorem box27686_25_gram1231_run : box27686_25_gram1230_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_25_gram1231_run0 :=
  box27686_25_gram1231_run0_eq

private def box27686_25_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1231_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1231_left : Option (Grid 12) := box27686_25_gram1231_leftRows.map Grid.ofRows
private theorem box27686_25_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1231_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1231_left := by decide +kernel

private def box27686_25_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1231_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1231_right : Option (Grid 12) := box27686_25_gram1231_rightRows.map Grid.ofRows
private theorem box27686_25_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1231_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1231_right := by decide +kernel

private def box27686_25_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1231_left.bind (run row27686Orientation.signs 17 0x81748493817387a198a084a0a940984084a787a38493a0738073a371437187317031))).map Grid.toRows)
private def box27686_25_gram1232_run0 : Option (Grid 12) := box27686_25_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1232_run0_eq : (box27686_25_gram1231_left.bind (run row27686Orientation.signs 17 0x81748493817387a198a084a0a940984084a787a38493a0738073a371437187317031)) = box27686_25_gram1232_run0 := by decide +kernel

private theorem box27686_25_gram1232_run : box27686_25_gram1231_left.bind (run row27686Orientation.signs 17 0x81748493817387a198a084a0a940984084a787a38493a0738073a371437187317031) = box27686_25_gram1232_run0 :=
  box27686_25_gram1232_run0_eq

def box27686_25_gram1232 : Tree 12 := .close 17 0x81748493817387a198a084a0a940984084a787a38493a0738073a371437187317031
private theorem box27686_25_gram1232_checked : box27686_25_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1231_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1232_run (by decide +kernel)

private def box27686_25_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1231_right.bind (run row27686Orientation.signs 24 0x10a880a4a084817484938173807387a184a1403198a084a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_25_gram1233_run0 : Option (Grid 12) := box27686_25_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1233_run0_eq : (box27686_25_gram1231_right.bind (run row27686Orientation.signs 24 0x10a880a4a084817484938173807387a184a1403198a084a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_25_gram1233_run0 := by decide +kernel

private theorem box27686_25_gram1233_run : box27686_25_gram1231_right.bind (run row27686Orientation.signs 24 0x10a880a4a084817484938173807387a184a1403198a084a0a940984084a787a380a38493a073a471a371437187317031) = box27686_25_gram1233_run0 :=
  box27686_25_gram1233_run0_eq

def box27686_25_gram1233 : Tree 12 := .close 24 0x10a880a4a084817484938173807387a184a1403198a084a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_25_gram1233_checked : box27686_25_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1231_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1233_run (by decide +kernel)

def box27686_25_gram1231 : Tree 12 := .split 2 0xa051a941 1 7 (-83839848594067) box27686_25_gram1232 box27686_25_gram1233
private theorem box27686_25_gram1231_checked : box27686_25_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1230_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1231_run box27686_25_gram1231_left_eq box27686_25_gram1231_right_eq box27686_25_gram1232_checked box27686_25_gram1233_checked

private def box27686_25_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1230_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051))).map Grid.toRows)
private def box27686_25_gram1234_run0 : Option (Grid 12) := box27686_25_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1234_run0_eq : (box27686_25_gram1230_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051)) = box27686_25_gram1234_run0 := by decide +kernel

private theorem box27686_25_gram1234_run : box27686_25_gram1230_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051) = box27686_25_gram1234_run0 :=
  box27686_25_gram1234_run0_eq

private def box27686_25_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1234_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1234_left : Option (Grid 12) := box27686_25_gram1234_leftRows.map Grid.ofRows
private theorem box27686_25_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1234_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1234_left := by decide +kernel

private def box27686_25_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1234_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1234_right : Option (Grid 12) := box27686_25_gram1234_rightRows.map Grid.ofRows
private theorem box27686_25_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1234_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1234_right := by decide +kernel

private def box27686_25_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1234_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031))).map Grid.toRows)
private def box27686_25_gram1235_run0 : Option (Grid 12) := box27686_25_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1235_run0_eq : (box27686_25_gram1234_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031)) = box27686_25_gram1235_run0 := by decide +kernel

private theorem box27686_25_gram1235_run : box27686_25_gram1234_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031) = box27686_25_gram1235_run0 :=
  box27686_25_gram1235_run0_eq

def box27686_25_gram1235 : Tree 12 := .close 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031
private theorem box27686_25_gram1235_checked : box27686_25_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1234_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1235_run (by decide +kernel)

private def box27686_25_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1234_right.bind (run row27686Orientation.signs 22 0x93a8a39898a0a980a940a0848493807387a1403198a084a0a940983084a787a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1236_run0 : Option (Grid 12) := box27686_25_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1236_run0_eq : (box27686_25_gram1234_right.bind (run row27686Orientation.signs 22 0x93a8a39898a0a980a940a0848493807387a1403198a084a0a940983084a787a380a3a073a471a37143717031)) = box27686_25_gram1236_run0 := by decide +kernel

private theorem box27686_25_gram1236_run : box27686_25_gram1234_right.bind (run row27686Orientation.signs 22 0x93a8a39898a0a980a940a0848493807387a1403198a084a0a940983084a787a380a3a073a471a37143717031) = box27686_25_gram1236_run0 :=
  box27686_25_gram1236_run0_eq

def box27686_25_gram1236 : Tree 12 := .close 22 0x93a8a39898a0a980a940a0848493807387a1403198a084a0a940983084a787a380a3a073a471a37143717031
private theorem box27686_25_gram1236_checked : box27686_25_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1234_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1236_run (by decide +kernel)

def box27686_25_gram1234 : Tree 12 := .split 5 0x4031435175a154a1a051 1 7 (-83839848594067) box27686_25_gram1235 box27686_25_gram1236
private theorem box27686_25_gram1234_checked : box27686_25_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1230_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1234_run box27686_25_gram1234_left_eq box27686_25_gram1234_right_eq box27686_25_gram1235_checked box27686_25_gram1236_checked

def box27686_25_gram1230 : Tree 12 := .split 1 0x4371 1 10 (106521794291261) box27686_25_gram1231 box27686_25_gram1234
private theorem box27686_25_gram1230_checked : box27686_25_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1224_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1230_run box27686_25_gram1230_left_eq box27686_25_gram1230_right_eq box27686_25_gram1231_checked box27686_25_gram1234_checked

def box27686_25_gram1224 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (78717578518465) box27686_25_gram1225 box27686_25_gram1230
private theorem box27686_25_gram1224_checked : box27686_25_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1220_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1224_run box27686_25_gram1224_left_eq box27686_25_gram1224_right_eq box27686_25_gram1225_checked box27686_25_gram1230_checked

def box27686_25_gram1220 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram1221 box27686_25_gram1224
private theorem box27686_25_gram1220_checked : box27686_25_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1206_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1220_run box27686_25_gram1220_left_eq box27686_25_gram1220_right_eq box27686_25_gram1221_checked box27686_25_gram1224_checked

def box27686_25_gram1206 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram1207 box27686_25_gram1220
private theorem box27686_25_gram1206_checked : box27686_25_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1205_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1206_run box27686_25_gram1206_left_eq box27686_25_gram1206_right_eq box27686_25_gram1207_checked box27686_25_gram1220_checked

private def box27686_25_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1205_right.bind (run row27686Orientation.signs 12 0x703132108273502121303210213032108230213091733271))).map Grid.toRows)
private def box27686_25_gram1237_run0 : Option (Grid 12) := box27686_25_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1237_run0_eq : (box27686_25_gram1205_right.bind (run row27686Orientation.signs 12 0x703132108273502121303210213032108230213091733271)) = box27686_25_gram1237_run0 := by decide +kernel

private theorem box27686_25_gram1237_run : box27686_25_gram1205_right.bind (run row27686Orientation.signs 12 0x703132108273502121303210213032108230213091733271) = box27686_25_gram1237_run0 :=
  box27686_25_gram1237_run0_eq

private def box27686_25_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1237_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram1237_left : Option (Grid 12) := box27686_25_gram1237_leftRows.map Grid.ofRows
private theorem box27686_25_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1237_run0 0 0 1 10 (95180821442663) false = box27686_25_gram1237_left := by decide +kernel

private def box27686_25_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1237_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram1237_right : Option (Grid 12) := box27686_25_gram1237_rightRows.map Grid.ofRows
private theorem box27686_25_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1237_run0 0 0 1 10 (95180821442663) true = box27686_25_gram1237_right := by decide +kernel

private def box27686_25_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1237_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_25_gram1238_run0 : Option (Grid 12) := box27686_25_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1238_run0_eq : (box27686_25_gram1237_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_25_gram1238_run0 := by decide +kernel

private theorem box27686_25_gram1238_run : box27686_25_gram1237_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_25_gram1238_run0 :=
  box27686_25_gram1238_run0_eq

private def box27686_25_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1238_run0 0 0 1 7 (-94046213159694) false).map Grid.toRows)
private def box27686_25_gram1238_left : Option (Grid 12) := box27686_25_gram1238_leftRows.map Grid.ofRows
private theorem box27686_25_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1238_run0 0 0 1 7 (-94046213159694) false = box27686_25_gram1238_left := by decide +kernel

private def box27686_25_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1238_run0 0 0 1 7 (-94046213159694) true).map Grid.toRows)
private def box27686_25_gram1238_right : Option (Grid 12) := box27686_25_gram1238_rightRows.map Grid.ofRows
private theorem box27686_25_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1238_run0 0 0 1 7 (-94046213159694) true = box27686_25_gram1238_right := by decide +kernel

private def box27686_25_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1238_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram1239_run0 : Option (Grid 12) := box27686_25_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1239_run0_eq : (box27686_25_gram1238_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram1239_run0 := by decide +kernel

private theorem box27686_25_gram1239_run : box27686_25_gram1238_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram1239_run0 :=
  box27686_25_gram1239_run0_eq

def box27686_25_gram1239 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram1239_checked : box27686_25_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1238_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1239_run (by decide +kernel)

private def box27686_25_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1238_right.bind (run row27686Orientation.signs 26 0xa9719731a9809810a087917497837083807387a1a081984184a08490984084a7a073807387a282a1a4718471a371a27187317031))).map Grid.toRows)
private def box27686_25_gram1240_run0 : Option (Grid 12) := box27686_25_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1240_run0_eq : (box27686_25_gram1238_right.bind (run row27686Orientation.signs 26 0xa9719731a9809810a087917497837083807387a1a081984184a08490984084a7a073807387a282a1a4718471a371a27187317031)) = box27686_25_gram1240_run0 := by decide +kernel

private theorem box27686_25_gram1240_run : box27686_25_gram1238_right.bind (run row27686Orientation.signs 26 0xa9719731a9809810a087917497837083807387a1a081984184a08490984084a7a073807387a282a1a4718471a371a27187317031) = box27686_25_gram1240_run0 :=
  box27686_25_gram1240_run0_eq

def box27686_25_gram1240 : Tree 12 := .close 26 0xa9719731a9809810a087917497837083807387a1a081984184a08490984084a7a073807387a282a1a4718471a371a27187317031
private theorem box27686_25_gram1240_checked : box27686_25_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1238_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1240_run (by decide +kernel)

def box27686_25_gram1238 : Tree 12 := .split 1 0xa051 1 7 (-94046213159694) box27686_25_gram1239 box27686_25_gram1240
private theorem box27686_25_gram1238_checked : box27686_25_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1237_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1238_run box27686_25_gram1238_left_eq box27686_25_gram1238_right_eq box27686_25_gram1239_checked box27686_25_gram1240_checked

private def box27686_25_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1237_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_25_gram1241_run0 : Option (Grid 12) := box27686_25_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1241_run0_eq : (box27686_25_gram1237_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_25_gram1241_run0 := by decide +kernel

private theorem box27686_25_gram1241_run : box27686_25_gram1237_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_25_gram1241_run0 :=
  box27686_25_gram1241_run0_eq

private def box27686_25_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1241_run0 0 0 1 7 (-94046213159694) false).map Grid.toRows)
private def box27686_25_gram1241_left : Option (Grid 12) := box27686_25_gram1241_leftRows.map Grid.ofRows
private theorem box27686_25_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1241_run0 0 0 1 7 (-94046213159694) false = box27686_25_gram1241_left := by decide +kernel

private def box27686_25_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1241_run0 0 0 1 7 (-94046213159694) true).map Grid.toRows)
private def box27686_25_gram1241_right : Option (Grid 12) := box27686_25_gram1241_rightRows.map Grid.ofRows
private theorem box27686_25_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1241_run0 0 0 1 7 (-94046213159694) true = box27686_25_gram1241_right := by decide +kernel

private def box27686_25_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1241_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram1242_run0 : Option (Grid 12) := box27686_25_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1242_run0_eq : (box27686_25_gram1241_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram1242_run0 := by decide +kernel

private theorem box27686_25_gram1242_run : box27686_25_gram1241_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram1242_run0 :=
  box27686_25_gram1242_run0_eq

def box27686_25_gram1242 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram1242_checked : box27686_25_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1241_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1242_run (by decide +kernel)

private def box27686_25_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1241_right.bind (run row27686Orientation.signs 3 0x84a7a4718731))).map Grid.toRows)
private def box27686_25_gram1243_run0 : Option (Grid 12) := box27686_25_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1243_run0_eq : (box27686_25_gram1241_right.bind (run row27686Orientation.signs 3 0x84a7a4718731)) = box27686_25_gram1243_run0 := by decide +kernel

private theorem box27686_25_gram1243_run : box27686_25_gram1241_right.bind (run row27686Orientation.signs 3 0x84a7a4718731) = box27686_25_gram1243_run0 :=
  box27686_25_gram1243_run0_eq

private def box27686_25_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1243_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram1243_left : Option (Grid 12) := box27686_25_gram1243_leftRows.map Grid.ofRows
private theorem box27686_25_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1243_run0 0 0 3 7 (102330846047587) false = box27686_25_gram1243_left := by decide +kernel

private def box27686_25_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1243_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram1243_right : Option (Grid 12) := box27686_25_gram1243_rightRows.map Grid.ofRows
private theorem box27686_25_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1243_run0 0 0 3 7 (102330846047587) true = box27686_25_gram1243_right := by decide +kernel

private def box27686_25_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1243_left.bind (run row27686Orientation.signs 27 0x973171949174978387a1819391739174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_25_gram1244_run0 : Option (Grid 12) := box27686_25_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1244_run0_eq : (box27686_25_gram1243_left.bind (run row27686Orientation.signs 27 0x973171949174978387a1819391739174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_25_gram1244_run0 := by decide +kernel

private theorem box27686_25_gram1244_run : box27686_25_gram1243_left.bind (run row27686Orientation.signs 27 0x973171949174978387a1819391739174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_25_gram1244_run0 :=
  box27686_25_gram1244_run0_eq

def box27686_25_gram1244 : Tree 12 := .close 27 0x973171949174978387a1819391739174978387a187a09840807387a084a0807387a0807387a0807387a0807387a0a0738073a3717031
private theorem box27686_25_gram1244_checked : box27686_25_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1243_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1244_run (by decide +kernel)

private def box27686_25_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1243_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_25_gram1245_run0 : Option (Grid 12) := box27686_25_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1245_run0_eq : (box27686_25_gram1243_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_25_gram1245_run0 := by decide +kernel

private theorem box27686_25_gram1245_run : box27686_25_gram1243_right.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_25_gram1245_run0 :=
  box27686_25_gram1245_run0_eq

def box27686_25_gram1245 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_25_gram1245_checked : box27686_25_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1243_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1245_run (by decide +kernel)

def box27686_25_gram1243 : Tree 12 := .split 3 0x84a7a4718731 3 7 (102330846047587) box27686_25_gram1244 box27686_25_gram1245
private theorem box27686_25_gram1243_checked : box27686_25_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1243_run box27686_25_gram1243_left_eq box27686_25_gram1243_right_eq box27686_25_gram1244_checked box27686_25_gram1245_checked

def box27686_25_gram1241 : Tree 12 := .split 3 0xa051507375a1 1 7 (-94046213159694) box27686_25_gram1242 box27686_25_gram1243
private theorem box27686_25_gram1241_checked : box27686_25_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1237_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1241_run box27686_25_gram1241_left_eq box27686_25_gram1241_right_eq box27686_25_gram1242_checked box27686_25_gram1243_checked

def box27686_25_gram1237 : Tree 12 := .split 12 0x703132108273502121303210213032108230213091733271 1 10 (95180821442663) box27686_25_gram1238 box27686_25_gram1241
private theorem box27686_25_gram1237_checked : box27686_25_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1205_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1237_run box27686_25_gram1237_left_eq box27686_25_gram1237_right_eq box27686_25_gram1238_checked box27686_25_gram1241_checked

def box27686_25_gram1205 : Tree 12 := .split 0 0x0 3 7 (90524212283026) box27686_25_gram1206 box27686_25_gram1237
private theorem box27686_25_gram1205_checked : box27686_25_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1191_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1205_run box27686_25_gram1205_left_eq box27686_25_gram1205_right_eq box27686_25_gram1206_checked box27686_25_gram1237_checked

def box27686_25_gram1191 : Tree 12 := .split 2 0x32102130 1 10 (72498875745468) box27686_25_gram1192 box27686_25_gram1205
theorem box27686_25_gram1191_checked : box27686_25_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1190_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1191_run box27686_25_gram1191_left_eq box27686_25_gram1191_right_eq box27686_25_gram1192_checked box27686_25_gram1205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
