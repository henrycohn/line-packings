module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram980_run : box17503_2_gram979_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram979_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram979_left

private def box17503_2_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram979_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram980_left : Option (Grid 11) := box17503_2_gram980_leftRows.map Grid.ofRows
private theorem box17503_2_gram980_left_eq : splitChild? row17503Orientation.signs box17503_2_gram979_left 0 0 1 8 (170531361739392) false = box17503_2_gram980_left := by decide +kernel

private def box17503_2_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram979_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram980_right : Option (Grid 11) := box17503_2_gram980_rightRows.map Grid.ofRows
private theorem box17503_2_gram980_right_eq : splitChild? row17503Orientation.signs box17503_2_gram979_left 0 0 1 8 (170531361739392) true = box17503_2_gram980_right := by decide +kernel

private def box17503_2_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram980_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031))).map Grid.toRows)
private def box17503_2_gram981_run0 : Option (Grid 11) := box17503_2_gram981_run0Rows.map Grid.ofRows
private theorem box17503_2_gram981_run0_eq : (box17503_2_gram980_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031)) = box17503_2_gram981_run0 := by decide +kernel

private theorem box17503_2_gram981_run : box17503_2_gram980_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031) = box17503_2_gram981_run0 :=
  box17503_2_gram981_run0_eq

private def box17503_2_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram981_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram981_left : Option (Grid 11) := box17503_2_gram981_leftRows.map Grid.ofRows
private theorem box17503_2_gram981_left_eq : splitChild? row17503Orientation.signs box17503_2_gram981_run0 0 0 1 10 (156772880508141) false = box17503_2_gram981_left := by decide +kernel

private def box17503_2_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram981_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram981_right : Option (Grid 11) := box17503_2_gram981_rightRows.map Grid.ofRows
private theorem box17503_2_gram981_right_eq : splitChild? row17503Orientation.signs box17503_2_gram981_run0 0 0 1 10 (156772880508141) true = box17503_2_gram981_right := by decide +kernel

private def box17503_2_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram981_left.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918393814381a25151a8918484a140a1a381a081a3719031))).map Grid.toRows)
private def box17503_2_gram982_run0 : Option (Grid 11) := box17503_2_gram982_run0Rows.map Grid.ofRows
private theorem box17503_2_gram982_run0_eq : (box17503_2_gram981_left.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918393814381a25151a8918484a140a1a381a081a3719031)) = box17503_2_gram982_run0 := by decide +kernel

private def box17503_2_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram982_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918393814381a251))).map Grid.toRows)
private def box17503_2_gram982_run8 : Option (Grid 11) := box17503_2_gram982_run8Rows.map Grid.ofRows
private theorem box17503_2_gram982_run8_eq : (box17503_2_gram982_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918393814381a251)) = box17503_2_gram982_run8 := by decide +kernel

private theorem box17503_2_gram982_run : box17503_2_gram981_left.bind (run row17503Orientation.signs 16 0x918393a8a94182a0918393814381a25151a8918484a140a1a381a081a3719031) = box17503_2_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a94182a0918393814381a25151a8918484a140a1a381a081a3719031 box17503_2_gram982_run0_eq (box17503_2_gram982_run8_eq)

private def box17503_2_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram982_run8 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram982_left : Option (Grid 11) := box17503_2_gram982_leftRows.map Grid.ofRows
private theorem box17503_2_gram982_left_eq : splitChild? row17503Orientation.signs box17503_2_gram982_run8 0 0 8 10 (-27658051774160) false = box17503_2_gram982_left := by decide +kernel

private def box17503_2_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram982_run8 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram982_right : Option (Grid 11) := box17503_2_gram982_rightRows.map Grid.ofRows
private theorem box17503_2_gram982_right_eq : splitChild? row17503Orientation.signs box17503_2_gram982_run8 0 0 8 10 (-27658051774160) true = box17503_2_gram982_right := by decide +kernel

private def box17503_2_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram982_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a150a182a093a853a851a8a285a381a941))).map Grid.toRows)
private def box17503_2_gram983_run0 : Option (Grid 11) := box17503_2_gram983_run0Rows.map Grid.ofRows
private theorem box17503_2_gram983_run0_eq : (box17503_2_gram982_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a150a182a093a853a851a8a285a381a941)) = box17503_2_gram983_run0 := by decide +kernel

private def box17503_2_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram983_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a1))).map Grid.toRows)
private def box17503_2_gram983_run8 : Option (Grid 11) := box17503_2_gram983_run8Rows.map Grid.ofRows
private theorem box17503_2_gram983_run8_eq : (box17503_2_gram983_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a1)) = box17503_2_gram983_run8 := by decide +kernel

private def box17503_2_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram983_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a0))).map Grid.toRows)
private def box17503_2_gram983_run16 : Option (Grid 11) := box17503_2_gram983_run16Rows.map Grid.ofRows
private theorem box17503_2_gram983_run16_eq : (box17503_2_gram983_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a94191a4a9809052a2859285954382a0)) = box17503_2_gram983_run16 := by decide +kernel

private def box17503_2_gram983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram983_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8))).map Grid.toRows)
private def box17503_2_gram983_run24 : Option (Grid 11) := box17503_2_gram983_run24Rows.map Grid.ofRows
private theorem box17503_2_gram983_run24_eq : (box17503_2_gram983_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8)) = box17503_2_gram983_run24 := by decide +kernel

private theorem box17503_2_gram983_run : box17503_2_gram982_left.bind (run row17503Orientation.signs 28 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a150a182a093a853a851a8a285a381a941) = box17503_2_gram983_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a150a182a093a853a851a8a285a381a941 box17503_2_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a1 box17503_2_gram983_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905292a8a94191a4a9809052a2859285954382a0 box17503_2_gram983_run16_eq (box17503_2_gram983_run24_eq)))

def box17503_2_gram983 : Tree 11 := .close 28 0x84104098905292a8a94191a4a9809052a2859285954382a093a8a285a94182a050a8a285918354a150a182a093a853a851a8a285a381a941
private theorem box17503_2_gram983_checked : box17503_2_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram983_run (by decide +kernel)

private def box17503_2_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram982_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a150a1a25193a853a851a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram984_run0 : Option (Grid 11) := box17503_2_gram984_run0Rows.map Grid.ofRows
private theorem box17503_2_gram984_run0_eq : (box17503_2_gram982_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a150a1a25193a853a851a8918484a1a081)) = box17503_2_gram984_run0 := by decide +kernel

private def box17503_2_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram984_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a1))).map Grid.toRows)
private def box17503_2_gram984_run8 : Option (Grid 11) := box17503_2_gram984_run8Rows.map Grid.ofRows
private theorem box17503_2_gram984_run8_eq : (box17503_2_gram984_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a1)) = box17503_2_gram984_run8 := by decide +kernel

private def box17503_2_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram984_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285))).map Grid.toRows)
private def box17503_2_gram984_run16 : Option (Grid 11) := box17503_2_gram984_run16Rows.map Grid.ofRows
private theorem box17503_2_gram984_run16_eq : (box17503_2_gram984_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285)) = box17503_2_gram984_run16 := by decide +kernel

private theorem box17503_2_gram984_run : box17503_2_gram982_right.bind (run row17503Orientation.signs 22 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a150a1a25193a853a851a8918484a1a081) = box17503_2_gram984_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a150a1a25193a853a851a8918484a1a081 box17503_2_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a1 box17503_2_gram984_run8_eq (box17503_2_gram984_run16_eq))

def box17503_2_gram984 : Tree 11 := .close 22 0x84104098905292a8a2859285a94182a0a28582a050a89183954354a150a1a25193a853a851a8918484a1a081
private theorem box17503_2_gram984_checked : box17503_2_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram982_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram984_run (by decide +kernel)

def box17503_2_gram982 : Tree 11 := .split 16 0x918393a8a94182a0918393814381a25151a8918484a140a1a381a081a3719031 8 10 (-27658051774160) box17503_2_gram983 box17503_2_gram984
private theorem box17503_2_gram982_checked : box17503_2_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram981_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram982_run box17503_2_gram982_left_eq box17503_2_gram982_right_eq box17503_2_gram983_checked box17503_2_gram984_checked

private def box17503_2_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram981_right.bind (run row17503Orientation.signs 5 0x84a1a081a371a0419031))).map Grid.toRows)
private def box17503_2_gram985_run0 : Option (Grid 11) := box17503_2_gram985_run0Rows.map Grid.ofRows
private theorem box17503_2_gram985_run0_eq : (box17503_2_gram981_right.bind (run row17503Orientation.signs 5 0x84a1a081a371a0419031)) = box17503_2_gram985_run0 := by decide +kernel

private theorem box17503_2_gram985_run : box17503_2_gram981_right.bind (run row17503Orientation.signs 5 0x84a1a081a371a0419031) = box17503_2_gram985_run0 :=
  box17503_2_gram985_run0_eq

private def box17503_2_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram985_run0 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram985_left : Option (Grid 11) := box17503_2_gram985_leftRows.map Grid.ofRows
private theorem box17503_2_gram985_left_eq : splitChild? row17503Orientation.signs box17503_2_gram985_run0 0 0 8 10 (-27658051774160) false = box17503_2_gram985_left := by decide +kernel

private def box17503_2_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram985_run0 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram985_right : Option (Grid 11) := box17503_2_gram985_rightRows.map Grid.ofRows
private theorem box17503_2_gram985_right_eq : splitChild? row17503Orientation.signs box17503_2_gram985_run0 0 0 8 10 (-27658051774160) true = box17503_2_gram985_right := by decide +kernel

private def box17503_2_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram985_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a091a454a1a251a94153a851a891a49183a941))).map Grid.toRows)
private def box17503_2_gram986_run0 : Option (Grid 11) := box17503_2_gram986_run0Rows.map Grid.ofRows
private theorem box17503_2_gram986_run0_eq : (box17503_2_gram985_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a091a454a1a251a94153a851a891a49183a941)) = box17503_2_gram986_run0 := by decide +kernel

private def box17503_2_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram986_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a091a4))).map Grid.toRows)
private def box17503_2_gram986_run8 : Option (Grid 11) := box17503_2_gram986_run8Rows.map Grid.ofRows
private theorem box17503_2_gram986_run8_eq : (box17503_2_gram986_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a091a4)) = box17503_2_gram986_run8 := by decide +kernel

private def box17503_2_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram986_run8.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0))).map Grid.toRows)
private def box17503_2_gram986_run16 : Option (Grid 11) := box17503_2_gram986_run16Rows.map Grid.ofRows
private theorem box17503_2_gram986_run16_eq : (box17503_2_gram986_run8.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0)) = box17503_2_gram986_run16 := by decide +kernel

private theorem box17503_2_gram986_run : box17503_2_gram985_left.bind (run row17503Orientation.signs 20 0x93a8a285a94182a0a285918382a093a8a285a94182a091a454a1a251a94153a851a891a49183a941) = box17503_2_gram986_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a285a94182a0a285918382a093a8a285a94182a091a454a1a251a94153a851a891a49183a941 box17503_2_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a285a94182a0a285918382a093a8a285a94182a091a4 box17503_2_gram986_run8_eq (box17503_2_gram986_run16_eq))

private def box17503_2_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram986_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram986_left : Option (Grid 11) := box17503_2_gram986_leftRows.map Grid.ofRows
private theorem box17503_2_gram986_left_eq : splitChild? row17503Orientation.signs box17503_2_gram986_run16 0 0 1 8 (158043378044919) false = box17503_2_gram986_left := by decide +kernel

private def box17503_2_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram986_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram986_right : Option (Grid 11) := box17503_2_gram986_rightRows.map Grid.ofRows
private theorem box17503_2_gram986_right_eq : splitChild? row17503Orientation.signs box17503_2_gram986_run16 0 0 1 8 (158043378044919) true = box17503_2_gram986_right := by decide +kernel

private def box17503_2_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram986_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a9439543438182a093a8a381a0818031))).map Grid.toRows)
private def box17503_2_gram987_run0 : Option (Grid 11) := box17503_2_gram987_run0Rows.map Grid.ofRows
private theorem box17503_2_gram987_run0_eq : (box17503_2_gram986_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a9439543438182a093a8a381a0818031)) = box17503_2_gram987_run0 := by decide +kernel

private def box17503_2_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram987_run0.bind (run row17503Orientation.signs 5 0x82a992a8a298a2859285))).map Grid.toRows)
private def box17503_2_gram987_run8 : Option (Grid 11) := box17503_2_gram987_run8Rows.map Grid.ofRows
private theorem box17503_2_gram987_run8_eq : (box17503_2_gram987_run0.bind (run row17503Orientation.signs 5 0x82a992a8a298a2859285)) = box17503_2_gram987_run8 := by decide +kernel

private theorem box17503_2_gram987_run : box17503_2_gram986_left.bind (run row17503Orientation.signs 13 0x82a992a8a298a2859285a9439543438182a093a8a381a0818031) = box17503_2_gram987_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a992a8a298a2859285a9439543438182a093a8a381a0818031 box17503_2_gram987_run0_eq (box17503_2_gram987_run8_eq)

def box17503_2_gram987 : Tree 11 := .close 13 0x82a992a8a298a2859285a9439543438182a093a8a381a0818031
private theorem box17503_2_gram987_checked : box17503_2_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram986_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram987_run (by decide +kernel)

private def box17503_2_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram986_right.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a9439543504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram988_run0 : Option (Grid 11) := box17503_2_gram988_run0Rows.map Grid.ofRows
private theorem box17503_2_gram988_run0_eq : (box17503_2_gram986_right.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a9439543504384a140a1a3814381a0818031)) = box17503_2_gram988_run0 := by decide +kernel

private def box17503_2_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram988_run0.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a943))).map Grid.toRows)
private def box17503_2_gram988_run8 : Option (Grid 11) := box17503_2_gram988_run8Rows.map Grid.ofRows
private theorem box17503_2_gram988_run8_eq : (box17503_2_gram988_run0.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a943)) = box17503_2_gram988_run8 := by decide +kernel

private def box17503_2_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram988_run8.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a1))).map Grid.toRows)
private def box17503_2_gram988_run16 : Option (Grid 11) := box17503_2_gram988_run16Rows.map Grid.ofRows
private theorem box17503_2_gram988_run16_eq : (box17503_2_gram988_run8.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a1)) = box17503_2_gram988_run16 := by decide +kernel

private def box17503_2_gram988_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram988_run16.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a84298))).map Grid.toRows)
private def box17503_2_gram988_run24 : Option (Grid 11) := box17503_2_gram988_run24Rows.map Grid.ofRows
private theorem box17503_2_gram988_run24_eq : (box17503_2_gram988_run16.bind (run row17503Orientation.signs 8 0x932132903240913021309320431032a993a890a84298)) = box17503_2_gram988_run24 := by decide +kernel

private def box17503_2_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram988_run24.bind (run row17503Orientation.signs 3 0x932132903240))).map Grid.toRows)
private def box17503_2_gram988_run32 : Option (Grid 11) := box17503_2_gram988_run32Rows.map Grid.ofRows
private theorem box17503_2_gram988_run32_eq : (box17503_2_gram988_run24.bind (run row17503Orientation.signs 3 0x932132903240)) = box17503_2_gram988_run32 := by decide +kernel

private theorem box17503_2_gram988_run : box17503_2_gram986_right.bind (run row17503Orientation.signs 35 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a9439543504384a140a1a3814381a0818031) = box17503_2_gram988_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a9439543504384a140a1a3814381a0818031 box17503_2_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a943 box17503_2_gram988_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a1 box17503_2_gram988_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x932132903240913021309320431032a993a890a84298 box17503_2_gram988_run24_eq (box17503_2_gram988_run32_eq))))

def box17503_2_gram988 : Tree 11 := .close 35 0x932132903240913021309320431032a993a890a842984098a285928591a4a9439543905254a182a093a853a892a851a850a89285a9439543504384a140a1a3814381a0818031
private theorem box17503_2_gram988_checked : box17503_2_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram986_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram988_run (by decide +kernel)

def box17503_2_gram986 : Tree 11 := .split 20 0x93a8a285a94182a0a285918382a093a8a285a94182a091a454a1a251a94153a851a891a49183a941 1 8 (158043378044919) box17503_2_gram987 box17503_2_gram988
private theorem box17503_2_gram986_checked : box17503_2_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram985_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram986_run box17503_2_gram986_left_eq box17503_2_gram986_right_eq box17503_2_gram987_checked box17503_2_gram988_checked

private def box17503_2_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram985_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a054a150a1a25153a851a89184a081))).map Grid.toRows)
private def box17503_2_gram989_run0 : Option (Grid 11) := box17503_2_gram989_run0Rows.map Grid.ofRows
private theorem box17503_2_gram989_run0_eq : (box17503_2_gram985_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a054a150a1a25153a851a89184a081)) = box17503_2_gram989_run0 := by decide +kernel

private def box17503_2_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram989_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a285))).map Grid.toRows)
private def box17503_2_gram989_run8 : Option (Grid 11) := box17503_2_gram989_run8Rows.map Grid.ofRows
private theorem box17503_2_gram989_run8_eq : (box17503_2_gram989_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a285)) = box17503_2_gram989_run8 := by decide +kernel

private theorem box17503_2_gram989_run : box17503_2_gram985_right.bind (run row17503Orientation.signs 16 0x93a8a285a94182a0a285918382a0a28582a054a150a1a25153a851a89184a081) = box17503_2_gram989_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a285a94182a0a285918382a0a28582a054a150a1a25153a851a89184a081 box17503_2_gram989_run0_eq (box17503_2_gram989_run8_eq)

private def box17503_2_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram989_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram989_left : Option (Grid 11) := box17503_2_gram989_leftRows.map Grid.ofRows
private theorem box17503_2_gram989_left_eq : splitChild? row17503Orientation.signs box17503_2_gram989_run8 0 0 1 8 (158043378044919) false = box17503_2_gram989_left := by decide +kernel

private def box17503_2_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram989_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram989_right : Option (Grid 11) := box17503_2_gram989_rightRows.map Grid.ofRows
private theorem box17503_2_gram989_right_eq : splitChild? row17503Orientation.signs box17503_2_gram989_run8 0 0 1 8 (158043378044919) true = box17503_2_gram989_right := by decide +kernel

private def box17503_2_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram989_left.bind (run row17503Orientation.signs 8 0x90529231213032a993a890a850a89184a943954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram990_run0 : Option (Grid 11) := box17503_2_gram990_run0Rows.map Grid.ofRows
private theorem box17503_2_gram990_run0_eq : (box17503_2_gram989_left.bind (run row17503Orientation.signs 8 0x90529231213032a993a890a850a89184a943954384a1a3814381a0818031)) = box17503_2_gram990_run0 := by decide +kernel

private def box17503_2_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram990_run0.bind (run row17503Orientation.signs 7 0x90529231213032a993a890a850a8))).map Grid.toRows)
private def box17503_2_gram990_run8 : Option (Grid 11) := box17503_2_gram990_run8Rows.map Grid.ofRows
private theorem box17503_2_gram990_run8_eq : (box17503_2_gram990_run0.bind (run row17503Orientation.signs 7 0x90529231213032a993a890a850a8)) = box17503_2_gram990_run8 := by decide +kernel

private theorem box17503_2_gram990_run : box17503_2_gram989_left.bind (run row17503Orientation.signs 15 0x90529231213032a993a890a850a89184a943954384a1a3814381a0818031) = box17503_2_gram990_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90529231213032a993a890a850a89184a943954384a1a3814381a0818031 box17503_2_gram990_run0_eq (box17503_2_gram990_run8_eq)

def box17503_2_gram990 : Tree 11 := .close 15 0x90529231213032a993a890a850a89184a943954384a1a3814381a0818031
private theorem box17503_2_gram990_checked : box17503_2_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram989_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram990_run (by decide +kernel)

private def box17503_2_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram989_right.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram991_run0 : Option (Grid 11) := box17503_2_gram991_run0Rows.map Grid.ofRows
private theorem box17503_2_gram991_run0_eq : (box17503_2_gram989_right.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031)) = box17503_2_gram991_run0 := by decide +kernel

private def box17503_2_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram991_run0.bind (run row17503Orientation.signs 3 0x905292a890a8))).map Grid.toRows)
private def box17503_2_gram991_run8 : Option (Grid 11) := box17503_2_gram991_run8Rows.map Grid.ofRows
private theorem box17503_2_gram991_run8_eq : (box17503_2_gram991_run0.bind (run row17503Orientation.signs 3 0x905292a890a8)) = box17503_2_gram991_run8 := by decide +kernel

private theorem box17503_2_gram991_run : box17503_2_gram989_right.bind (run row17503Orientation.signs 11 0x905292a890a850a89285a9439543a3814381a0818031) = box17503_2_gram991_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a890a850a89285a9439543a3814381a0818031 box17503_2_gram991_run0_eq (box17503_2_gram991_run8_eq)

def box17503_2_gram991 : Tree 11 := .close 11 0x905292a890a850a89285a9439543a3814381a0818031
private theorem box17503_2_gram991_checked : box17503_2_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram989_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram991_run (by decide +kernel)

def box17503_2_gram989 : Tree 11 := .split 16 0x93a8a285a94182a0a285918382a0a28582a054a150a1a25153a851a89184a081 1 8 (158043378044919) box17503_2_gram990 box17503_2_gram991
private theorem box17503_2_gram989_checked : box17503_2_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram989_run box17503_2_gram989_left_eq box17503_2_gram989_right_eq box17503_2_gram990_checked box17503_2_gram991_checked

def box17503_2_gram985 : Tree 11 := .split 5 0x84a1a081a371a0419031 8 10 (-27658051774160) box17503_2_gram986 box17503_2_gram989
private theorem box17503_2_gram985_checked : box17503_2_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram981_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram985_run box17503_2_gram985_left_eq box17503_2_gram985_right_eq box17503_2_gram986_checked box17503_2_gram989_checked

def box17503_2_gram981 : Tree 11 := .split 7 0x938184a5918354a151a451a88031 1 10 (156772880508141) box17503_2_gram982 box17503_2_gram985
private theorem box17503_2_gram981_checked : box17503_2_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram981_run box17503_2_gram981_left_eq box17503_2_gram981_right_eq box17503_2_gram982_checked box17503_2_gram985_checked

private def box17503_2_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram980_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183))).map Grid.toRows)
private def box17503_2_gram992_run0 : Option (Grid 11) := box17503_2_gram992_run0Rows.map Grid.ofRows
private theorem box17503_2_gram992_run0_eq : (box17503_2_gram980_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183)) = box17503_2_gram992_run0 := by decide +kernel

private theorem box17503_2_gram992_run : box17503_2_gram980_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183) = box17503_2_gram992_run0 :=
  box17503_2_gram992_run0_eq

private def box17503_2_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram992_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram992_left : Option (Grid 11) := box17503_2_gram992_leftRows.map Grid.ofRows
private theorem box17503_2_gram992_left_eq : splitChild? row17503Orientation.signs box17503_2_gram992_run0 0 0 1 10 (156772880508141) false = box17503_2_gram992_left := by decide +kernel

private def box17503_2_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram992_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram992_right : Option (Grid 11) := box17503_2_gram992_rightRows.map Grid.ofRows
private theorem box17503_2_gram992_right_eq : splitChild? row17503Orientation.signs box17503_2_gram992_run0 0 0 1 10 (156772880508141) true = box17503_2_gram992_right := by decide +kernel

private def box17503_2_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram992_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371))).map Grid.toRows)
private def box17503_2_gram993_run0 : Option (Grid 11) := box17503_2_gram993_run0Rows.map Grid.ofRows
private theorem box17503_2_gram993_run0_eq : (box17503_2_gram992_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371)) = box17503_2_gram993_run0 := by decide +kernel

private theorem box17503_2_gram993_run : box17503_2_gram992_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371) = box17503_2_gram993_run0 :=
  box17503_2_gram993_run0_eq

private def box17503_2_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram993_run0 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram993_left : Option (Grid 11) := box17503_2_gram993_leftRows.map Grid.ofRows
private theorem box17503_2_gram993_left_eq : splitChild? row17503Orientation.signs box17503_2_gram993_run0 0 0 8 10 (-27658051774160) false = box17503_2_gram993_left := by decide +kernel

private def box17503_2_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram993_run0 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram993_right : Option (Grid 11) := box17503_2_gram993_rightRows.map Grid.ofRows
private theorem box17503_2_gram993_right_eq : splitChild? row17503Orientation.signs box17503_2_gram993_run0 0 0 8 10 (-27658051774160) true = box17503_2_gram993_right := by decide +kernel

private def box17503_2_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram993_left.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a25193a851a454a1a94153a851a89183))).map Grid.toRows)
private def box17503_2_gram994_run0 : Option (Grid 11) := box17503_2_gram994_run0Rows.map Grid.ofRows
private theorem box17503_2_gram994_run0_eq : (box17503_2_gram993_left.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a25193a851a454a1a94153a851a89183)) = box17503_2_gram994_run0 := by decide +kernel

private def box17503_2_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram994_run0.bind (run row17503Orientation.signs 4 0x93a8a94191a49183))).map Grid.toRows)
private def box17503_2_gram994_run8 : Option (Grid 11) := box17503_2_gram994_run8Rows.map Grid.ofRows
private theorem box17503_2_gram994_run8_eq : (box17503_2_gram994_run0.bind (run row17503Orientation.signs 4 0x93a8a94191a49183)) = box17503_2_gram994_run8 := by decide +kernel

private theorem box17503_2_gram994_run : box17503_2_gram993_left.bind (run row17503Orientation.signs 12 0x93a8a94191a49183a25193a851a454a1a94153a851a89183) = box17503_2_gram994_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a94191a49183a25193a851a454a1a94153a851a89183 box17503_2_gram994_run0_eq (box17503_2_gram994_run8_eq)

private def box17503_2_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram994_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram994_left : Option (Grid 11) := box17503_2_gram994_leftRows.map Grid.ofRows
private theorem box17503_2_gram994_left_eq : splitChild? row17503Orientation.signs box17503_2_gram994_run8 0 0 1 8 (183019345433864) false = box17503_2_gram994_left := by decide +kernel

private def box17503_2_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram994_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram994_right : Option (Grid 11) := box17503_2_gram994_rightRows.map Grid.ofRows
private theorem box17503_2_gram994_right_eq : splitChild? row17503Orientation.signs box17503_2_gram994_run8 0 0 1 8 (183019345433864) true = box17503_2_gram994_right := by decide +kernel

private def box17503_2_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram994_left.bind (run row17503Orientation.signs 8 0x8094409390525042429882959285425182a095a850a8a985a9439543504384a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_2_gram995_run0 : Option (Grid 11) := box17503_2_gram995_run0Rows.map Grid.ofRows
private theorem box17503_2_gram995_run0_eq : (box17503_2_gram994_left.bind (run row17503Orientation.signs 8 0x8094409390525042429882959285425182a095a850a8a985a9439543504384a140a1a3814381a08190318031)) = box17503_2_gram995_run0 := by decide +kernel

private def box17503_2_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram995_run0.bind (run row17503Orientation.signs 8 0x8094409390525042429882959285425182a095a850a8a985a9439543))).map Grid.toRows)
private def box17503_2_gram995_run8 : Option (Grid 11) := box17503_2_gram995_run8Rows.map Grid.ofRows
private theorem box17503_2_gram995_run8_eq : (box17503_2_gram995_run0.bind (run row17503Orientation.signs 8 0x8094409390525042429882959285425182a095a850a8a985a9439543)) = box17503_2_gram995_run8 := by decide +kernel

private def box17503_2_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram995_run8.bind (run row17503Orientation.signs 6 0x809440939052504242988295))).map Grid.toRows)
private def box17503_2_gram995_run16 : Option (Grid 11) := box17503_2_gram995_run16Rows.map Grid.ofRows
private theorem box17503_2_gram995_run16_eq : (box17503_2_gram995_run8.bind (run row17503Orientation.signs 6 0x809440939052504242988295)) = box17503_2_gram995_run16 := by decide +kernel

private theorem box17503_2_gram995_run : box17503_2_gram994_left.bind (run row17503Orientation.signs 22 0x8094409390525042429882959285425182a095a850a8a985a9439543504384a140a1a3814381a08190318031) = box17503_2_gram995_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094409390525042429882959285425182a095a850a8a985a9439543504384a140a1a3814381a08190318031 box17503_2_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390525042429882959285425182a095a850a8a985a9439543 box17503_2_gram995_run8_eq (box17503_2_gram995_run16_eq))

def box17503_2_gram995 : Tree 11 := .close 22 0x8094409390525042429882959285425182a095a850a8a985a9439543504384a140a1a3814381a08190318031
private theorem box17503_2_gram995_checked : box17503_2_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram994_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram995_run (by decide +kernel)

private def box17503_2_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram994_right.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943954384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram996_run0 : Option (Grid 11) := box17503_2_gram996_run0Rows.map Grid.ofRows
private theorem box17503_2_gram996_run0_eq : (box17503_2_gram994_right.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943954384a150a140a1a3814381a0818031)) = box17503_2_gram996_run0 := by decide +kernel

private def box17503_2_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram996_run0.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943))).map Grid.toRows)
private def box17503_2_gram996_run8 : Option (Grid 11) := box17503_2_gram996_run8Rows.map Grid.ofRows
private theorem box17503_2_gram996_run8_eq : (box17503_2_gram996_run0.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943)) = box17503_2_gram996_run8 := by decide +kernel

private def box17503_2_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram996_run8.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031))).map Grid.toRows)
private def box17503_2_gram996_run16 : Option (Grid 11) := box17503_2_gram996_run16Rows.map Grid.ofRows
private theorem box17503_2_gram996_run16_eq : (box17503_2_gram996_run8.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031)) = box17503_2_gram996_run16 := by decide +kernel

private def box17503_2_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram996_run16.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4))).map Grid.toRows)
private def box17503_2_gram996_run24 : Option (Grid 11) := box17503_2_gram996_run24Rows.map Grid.ofRows
private theorem box17503_2_gram996_run24_eq : (box17503_2_gram996_run16.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4)) = box17503_2_gram996_run24 := by decide +kernel

private def box17503_2_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram996_run24.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a8))).map Grid.toRows)
private def box17503_2_gram996_run32 : Option (Grid 11) := box17503_2_gram996_run32Rows.map Grid.ofRows
private theorem box17503_2_gram996_run32_eq : (box17503_2_gram996_run24.bind (run row17503Orientation.signs 8 0x4098809440939052438192518490215095a8)) = box17503_2_gram996_run32 := by decide +kernel

private def box17503_2_gram996_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram996_run32.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_2_gram996_run40 : Option (Grid 11) := box17503_2_gram996_run40Rows.map Grid.ofRows
private theorem box17503_2_gram996_run40_eq : (box17503_2_gram996_run32.bind (run row17503Orientation.signs 1 0x4098)) = box17503_2_gram996_run40 := by decide +kernel

private theorem box17503_2_gram996_run : box17503_2_gram994_right.bind (run row17503Orientation.signs 41 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943954384a150a140a1a3814381a0818031) = box17503_2_gram996_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943954384a150a140a1a3814381a0818031 box17503_2_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943 box17503_2_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031 box17503_2_gram996_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4 box17503_2_gram996_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809440939052438192518490215095a8 box17503_2_gram996_run32_eq (box17503_2_gram996_run40_eq)))))

def box17503_2_gram996 : Tree 11 := .close 41 0x4098809440939052438192518490215095a893a892a85098409882a5829591a451a4a943905254a192a14381a251a9419031215095a893a851a850a8a9859183a943954384a150a140a1a3814381a0818031
private theorem box17503_2_gram996_checked : box17503_2_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram996_run (by decide +kernel)

def box17503_2_gram994 : Tree 11 := .split 12 0x93a8a94191a49183a25193a851a454a1a94153a851a89183 1 8 (183019345433864) box17503_2_gram995 box17503_2_gram996
private theorem box17503_2_gram994_checked : box17503_2_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram993_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram994_run box17503_2_gram994_left_eq box17503_2_gram994_right_eq box17503_2_gram995_checked box17503_2_gram996_checked

private def box17503_2_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram993_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918393a8a941903151a89183))).map Grid.toRows)
private def box17503_2_gram997_run0 : Option (Grid 11) := box17503_2_gram997_run0Rows.map Grid.ofRows
private theorem box17503_2_gram997_run0_eq : (box17503_2_gram993_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918393a8a941903151a89183)) = box17503_2_gram997_run0 := by decide +kernel

private def box17503_2_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram997_run0.bind (run row17503Orientation.signs 2 0x93a8a251))).map Grid.toRows)
private def box17503_2_gram997_run8 : Option (Grid 11) := box17503_2_gram997_run8Rows.map Grid.ofRows
private theorem box17503_2_gram997_run8_eq : (box17503_2_gram997_run0.bind (run row17503Orientation.signs 2 0x93a8a251)) = box17503_2_gram997_run8 := by decide +kernel

private theorem box17503_2_gram997_run : box17503_2_gram993_right.bind (run row17503Orientation.signs 10 0x93a8a251a94151a4918393a8a941903151a89183) = box17503_2_gram997_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a251a94151a4918393a8a941903151a89183 box17503_2_gram997_run0_eq (box17503_2_gram997_run8_eq)

private def box17503_2_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram997_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram997_left : Option (Grid 11) := box17503_2_gram997_leftRows.map Grid.ofRows
private theorem box17503_2_gram997_left_eq : splitChild? row17503Orientation.signs box17503_2_gram997_run8 0 0 1 8 (183019345433864) false = box17503_2_gram997_left := by decide +kernel

private def box17503_2_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram997_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram997_right : Option (Grid 11) := box17503_2_gram997_rightRows.map Grid.ofRows
private theorem box17503_2_gram997_right_eq : splitChild? row17503Orientation.signs box17503_2_gram997_run8 0 0 1 8 (183019345433864) true = box17503_2_gram997_right := by decide +kernel

private def box17503_2_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram997_left.bind (run row17503Orientation.signs 8 0x80948493409390524381408192858493954354a182a093a853a851a890a850a884a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram998_run0 : Option (Grid 11) := box17503_2_gram998_run0Rows.map Grid.ofRows
private theorem box17503_2_gram998_run0_eq : (box17503_2_gram997_left.bind (run row17503Orientation.signs 8 0x80948493409390524381408192858493954354a182a093a853a851a890a850a884a1a3814381a08150818031)) = box17503_2_gram998_run0 := by decide +kernel

private def box17503_2_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram998_run0.bind (run row17503Orientation.signs 8 0x80948493409390524381408192858493954354a182a093a853a851a8))).map Grid.toRows)
private def box17503_2_gram998_run8 : Option (Grid 11) := box17503_2_gram998_run8Rows.map Grid.ofRows
private theorem box17503_2_gram998_run8_eq : (box17503_2_gram998_run0.bind (run row17503Orientation.signs 8 0x80948493409390524381408192858493954354a182a093a853a851a8)) = box17503_2_gram998_run8 := by decide +kernel

private def box17503_2_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram998_run8.bind (run row17503Orientation.signs 6 0x809484934093905243814081))).map Grid.toRows)
private def box17503_2_gram998_run16 : Option (Grid 11) := box17503_2_gram998_run16Rows.map Grid.ofRows
private theorem box17503_2_gram998_run16_eq : (box17503_2_gram998_run8.bind (run row17503Orientation.signs 6 0x809484934093905243814081)) = box17503_2_gram998_run16 := by decide +kernel

private theorem box17503_2_gram998_run : box17503_2_gram997_left.bind (run row17503Orientation.signs 22 0x80948493409390524381408192858493954354a182a093a853a851a890a850a884a1a3814381a08150818031) = box17503_2_gram998_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80948493409390524381408192858493954354a182a093a853a851a890a850a884a1a3814381a08150818031 box17503_2_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80948493409390524381408192858493954354a182a093a853a851a8 box17503_2_gram998_run8_eq (box17503_2_gram998_run16_eq))

def box17503_2_gram998 : Tree 11 := .close 22 0x80948493409390524381408192858493954354a182a093a853a851a890a850a884a1a3814381a08150818031
private theorem box17503_2_gram998_checked : box17503_2_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram997_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram998_run (by decide +kernel)

private def box17503_2_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram997_right.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram999_run0 : Option (Grid 11) := box17503_2_gram999_run0Rows.map Grid.ofRows
private theorem box17503_2_gram999_run0_eq : (box17503_2_gram997_right.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a08150818031)) = box17503_2_gram999_run0 := by decide +kernel

private def box17503_2_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram999_run0.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183))).map Grid.toRows)
private def box17503_2_gram999_run8 : Option (Grid 11) := box17503_2_gram999_run8Rows.map Grid.ofRows
private theorem box17503_2_gram999_run8_eq : (box17503_2_gram999_run0.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183)) = box17503_2_gram999_run8 := by decide +kernel

private def box17503_2_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram999_run8.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a941))).map Grid.toRows)
private def box17503_2_gram999_run16 : Option (Grid 11) := box17503_2_gram999_run16Rows.map Grid.ofRows
private theorem box17503_2_gram999_run16_eq : (box17503_2_gram999_run8.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a892858493954354a14381a941)) = box17503_2_gram999_run16 := by decide +kernel

private def box17503_2_gram999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram999_run16.bind (run row17503Orientation.signs 5 0x80948493409390524381))).map Grid.toRows)
private def box17503_2_gram999_run24 : Option (Grid 11) := box17503_2_gram999_run24Rows.map Grid.ofRows
private theorem box17503_2_gram999_run24_eq : (box17503_2_gram999_run16.bind (run row17503Orientation.signs 5 0x80948493409390524381)) = box17503_2_gram999_run24 := by decide +kernel

private theorem box17503_2_gram999_run : box17503_2_gram997_right.bind (run row17503Orientation.signs 29 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a08150818031) = box17503_2_gram999_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a08150818031 box17503_2_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183 box17503_2_gram999_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094849340939052438195a893a892858493954354a14381a941 box17503_2_gram999_run16_eq (box17503_2_gram999_run24_eq)))

def box17503_2_gram999 : Tree 11 := .close 29 0x8094849340939052438195a893a892858493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a08150818031
private theorem box17503_2_gram999_checked : box17503_2_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram997_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram999_run (by decide +kernel)

def box17503_2_gram997 : Tree 11 := .split 10 0x93a8a251a94151a4918393a8a941903151a89183 1 8 (183019345433864) box17503_2_gram998 box17503_2_gram999
private theorem box17503_2_gram997_checked : box17503_2_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram993_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram997_run box17503_2_gram997_left_eq box17503_2_gram997_right_eq box17503_2_gram998_checked box17503_2_gram999_checked

def box17503_2_gram993 : Tree 11 := .split 4 0x84a184a554a1a371 8 10 (-27658051774160) box17503_2_gram994 box17503_2_gram997
private theorem box17503_2_gram993_checked : box17503_2_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram992_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram993_run box17503_2_gram993_left_eq box17503_2_gram993_right_eq box17503_2_gram994_checked box17503_2_gram997_checked

private def box17503_2_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram992_right.bind (run row17503Orientation.signs 8 0x93a8a94191a451a49183438193a884a554a1a94151a4918354a1a371))).map Grid.toRows)
private def box17503_2_gram1000_run0 : Option (Grid 11) := box17503_2_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1000_run0_eq : (box17503_2_gram992_right.bind (run row17503Orientation.signs 8 0x93a8a94191a451a49183438193a884a554a1a94151a4918354a1a371)) = box17503_2_gram1000_run0 := by decide +kernel

private def box17503_2_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1000_run0.bind (run row17503Orientation.signs 6 0x93a8a94191a451a491834381))).map Grid.toRows)
private def box17503_2_gram1000_run8 : Option (Grid 11) := box17503_2_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1000_run8_eq : (box17503_2_gram1000_run0.bind (run row17503Orientation.signs 6 0x93a8a94191a451a491834381)) = box17503_2_gram1000_run8 := by decide +kernel

private theorem box17503_2_gram1000_run : box17503_2_gram992_right.bind (run row17503Orientation.signs 14 0x93a8a94191a451a49183438193a884a554a1a94151a4918354a1a371) = box17503_2_gram1000_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a94191a451a49183438193a884a554a1a94151a4918354a1a371 box17503_2_gram1000_run0_eq (box17503_2_gram1000_run8_eq)

private def box17503_2_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1000_run8 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram1000_left : Option (Grid 11) := box17503_2_gram1000_leftRows.map Grid.ofRows
private theorem box17503_2_gram1000_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1000_run8 0 0 8 10 (-27658051774160) false = box17503_2_gram1000_left := by decide +kernel

private def box17503_2_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1000_run8 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram1000_right : Option (Grid 11) := box17503_2_gram1000_rightRows.map Grid.ofRows
private theorem box17503_2_gram1000_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1000_run8 0 0 8 10 (-27658051774160) true = box17503_2_gram1000_right := by decide +kernel

private def box17503_2_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1000_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a49183))).map Grid.toRows)
private def box17503_2_gram1001_run0 : Option (Grid 11) := box17503_2_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run0_eq : (box17503_2_gram1000_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a49183)) = box17503_2_gram1001_run0 := by decide +kernel

private def box17503_2_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a491839543))).map Grid.toRows)
private def box17503_2_gram1001_run8 : Option (Grid 11) := box17503_2_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run8_eq : (box17503_2_gram1001_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a491839543)) = box17503_2_gram1001_run8 := by decide +kernel

private def box17503_2_gram1001_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a941))).map Grid.toRows)
private def box17503_2_gram1001_run16 : Option (Grid 11) := box17503_2_gram1001_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run16_eq : (box17503_2_gram1001_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a941)) = box17503_2_gram1001_run16 := by decide +kernel

private def box17503_2_gram1001_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941))).map Grid.toRows)
private def box17503_2_gram1001_run24 : Option (Grid 11) := box17503_2_gram1001_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run24_eq : (box17503_2_gram1001_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941)) = box17503_2_gram1001_run24 := by decide +kernel

private def box17503_2_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a8))).map Grid.toRows)
private def box17503_2_gram1001_run32 : Option (Grid 11) := box17503_2_gram1001_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run32_eq : (box17503_2_gram1001_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a8)) = box17503_2_gram1001_run32 := by decide +kernel

private def box17503_2_gram1001_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150))).map Grid.toRows)
private def box17503_2_gram1001_run40 : Option (Grid 11) := box17503_2_gram1001_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run40_eq : (box17503_2_gram1001_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150)) = box17503_2_gram1001_run40 := by decide +kernel

private def box17503_2_gram1001_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1001_run40.bind (run row17503Orientation.signs 5 0x321032a921a993a892a8))).map Grid.toRows)
private def box17503_2_gram1001_run48 : Option (Grid 11) := box17503_2_gram1001_run48Rows.map Grid.ofRows
private theorem box17503_2_gram1001_run48_eq : (box17503_2_gram1001_run40.bind (run row17503Orientation.signs 5 0x321032a921a993a892a8)) = box17503_2_gram1001_run48 := by decide +kernel

private theorem box17503_2_gram1001_run : box17503_2_gram1000_left.bind (run row17503Orientation.signs 53 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a49183) = box17503_2_gram1001_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a49183 box17503_2_gram1001_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a491839543 box17503_2_gram1001_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a941 box17503_2_gram1001_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941 box17503_2_gram1001_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a8 box17503_2_gram1001_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150 box17503_2_gram1001_run40_eq (box17503_2_gram1001_run48_eq))))))

def box17503_2_gram1001 : Tree 11 := .close 53 0x321032a921a993a892a8a29882a5829591a4a391a251a9412150913093a850989052a941903195a893a892a85098829591a490525081a251a941903195a8928591a451a4918354a1a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a49183
private theorem box17503_2_gram1001_checked : box17503_2_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1000_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1001_run (by decide +kernel)

private def box17503_2_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1000_right.bind (run row17503Orientation.signs 8 0x51a493a882a554a1a251a94153a851a891a4918384a1))).map Grid.toRows)
private def box17503_2_gram1002_run0 : Option (Grid 11) := box17503_2_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1002_run0_eq : (box17503_2_gram1000_right.bind (run row17503Orientation.signs 8 0x51a493a882a554a1a251a94153a851a891a4918384a1)) = box17503_2_gram1002_run0 := by decide +kernel

private def box17503_2_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1002_run0.bind (run row17503Orientation.signs 3 0x51a493a882a5))).map Grid.toRows)
private def box17503_2_gram1002_run8 : Option (Grid 11) := box17503_2_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1002_run8_eq : (box17503_2_gram1002_run0.bind (run row17503Orientation.signs 3 0x51a493a882a5)) = box17503_2_gram1002_run8 := by decide +kernel

private theorem box17503_2_gram1002_run : box17503_2_gram1000_right.bind (run row17503Orientation.signs 11 0x51a493a882a554a1a251a94153a851a891a4918384a1) = box17503_2_gram1002_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a493a882a554a1a251a94153a851a891a4918384a1 box17503_2_gram1002_run0_eq (box17503_2_gram1002_run8_eq)

private def box17503_2_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1002_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram1002_left : Option (Grid 11) := box17503_2_gram1002_leftRows.map Grid.ofRows
private theorem box17503_2_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1002_run8 0 0 1 8 (183019345433864) false = box17503_2_gram1002_left := by decide +kernel

private def box17503_2_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1002_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram1002_right : Option (Grid 11) := box17503_2_gram1002_rightRows.map Grid.ofRows
private theorem box17503_2_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1002_run8 0 0 1 8 (183019345433864) true = box17503_2_gram1002_right := by decide +kernel

private def box17503_2_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1002_left.bind (run row17503Orientation.signs 8 0x80944093905295a89285a943954382a053a850a884a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_2_gram1003_run0 : Option (Grid 11) := box17503_2_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1003_run0_eq : (box17503_2_gram1002_left.bind (run row17503Orientation.signs 8 0x80944093905295a89285a943954382a053a850a884a140a1a3814381a081508190318031)) = box17503_2_gram1003_run0 := by decide +kernel

private def box17503_2_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1003_run0.bind (run row17503Orientation.signs 8 0x80944093905295a89285a943954382a053a850a8))).map Grid.toRows)
private def box17503_2_gram1003_run8 : Option (Grid 11) := box17503_2_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1003_run8_eq : (box17503_2_gram1003_run0.bind (run row17503Orientation.signs 8 0x80944093905295a89285a943954382a053a850a8)) = box17503_2_gram1003_run8 := by decide +kernel

private def box17503_2_gram1003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1003_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_2_gram1003_run16 : Option (Grid 11) := box17503_2_gram1003_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1003_run16_eq : (box17503_2_gram1003_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_2_gram1003_run16 := by decide +kernel

private theorem box17503_2_gram1003_run : box17503_2_gram1002_left.bind (run row17503Orientation.signs 18 0x80944093905295a89285a943954382a053a850a884a140a1a3814381a081508190318031) = box17503_2_gram1003_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80944093905295a89285a943954382a053a850a884a140a1a3814381a081508190318031 box17503_2_gram1003_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905295a89285a943954382a053a850a8 box17503_2_gram1003_run8_eq (box17503_2_gram1003_run16_eq))

def box17503_2_gram1003 : Tree 11 := .close 18 0x80944093905295a89285a943954382a053a850a884a140a1a3814381a081508190318031
private theorem box17503_2_gram1003_checked : box17503_2_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1002_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1003_run (by decide +kernel)

private def box17503_2_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1002_right.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183a943954340a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram1004_run0 : Option (Grid 11) := box17503_2_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1004_run0_eq : (box17503_2_gram1002_right.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183a943954340a1a3814381a08150818031)) = box17503_2_gram1004_run0 := by decide +kernel

private def box17503_2_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1004_run0.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183))).map Grid.toRows)
private def box17503_2_gram1004_run8 : Option (Grid 11) := box17503_2_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1004_run8_eq : (box17503_2_gram1004_run0.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183)) = box17503_2_gram1004_run8 := by decide +kernel

private def box17503_2_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1004_run8.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031))).map Grid.toRows)
private def box17503_2_gram1004_run16 : Option (Grid 11) := box17503_2_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1004_run16_eq : (box17503_2_gram1004_run8.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031)) = box17503_2_gram1004_run16 := by decide +kernel

private def box17503_2_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1004_run16.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943))).map Grid.toRows)
private def box17503_2_gram1004_run24 : Option (Grid 11) := box17503_2_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1004_run24_eq : (box17503_2_gram1004_run16.bind (run row17503Orientation.signs 8 0x84208410421082a992a82198409884a582a58295928584939183a943)) = box17503_2_gram1004_run24 := by decide +kernel

private def box17503_2_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1004_run24.bind (run row17503Orientation.signs 6 0x84208410421082a992a82198))).map Grid.toRows)
private def box17503_2_gram1004_run32 : Option (Grid 11) := box17503_2_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1004_run32_eq : (box17503_2_gram1004_run24.bind (run row17503Orientation.signs 6 0x84208410421082a992a82198)) = box17503_2_gram1004_run32 := by decide +kernel

private theorem box17503_2_gram1004_run : box17503_2_gram1002_right.bind (run row17503Orientation.signs 38 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183a943954340a1a3814381a08150818031) = box17503_2_gram1004_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183a943954340a1a3814381a08150818031 box17503_2_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183 box17503_2_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031 box17503_2_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x84208410421082a992a82198409884a582a58295928584939183a943 box17503_2_gram1004_run24_eq (box17503_2_gram1004_run32_eq))))

def box17503_2_gram1004 : Tree 11 := .close 38 0x84208410421082a992a82198409884a582a58295928584939183a943905254a192a14381a251425190315031215095a893a851a891a48493a2939183a943954340a1a3814381a08150818031
private theorem box17503_2_gram1004_checked : box17503_2_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1002_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1004_run (by decide +kernel)

def box17503_2_gram1002 : Tree 11 := .split 11 0x51a493a882a554a1a251a94153a851a891a4918384a1 1 8 (183019345433864) box17503_2_gram1003 box17503_2_gram1004
private theorem box17503_2_gram1002_checked : box17503_2_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1000_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1002_run box17503_2_gram1002_left_eq box17503_2_gram1002_right_eq box17503_2_gram1003_checked box17503_2_gram1004_checked

def box17503_2_gram1000 : Tree 11 := .split 14 0x93a8a94191a451a49183438193a884a554a1a94151a4918354a1a371 8 10 (-27658051774160) box17503_2_gram1001 box17503_2_gram1002
private theorem box17503_2_gram1000_checked : box17503_2_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1000_run box17503_2_gram1000_left_eq box17503_2_gram1000_right_eq box17503_2_gram1001_checked box17503_2_gram1002_checked

def box17503_2_gram992 : Tree 11 := .split 4 0x51a4938151a89183 1 10 (156772880508141) box17503_2_gram993 box17503_2_gram1000
private theorem box17503_2_gram992_checked : box17503_2_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram980_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram992_run box17503_2_gram992_left_eq box17503_2_gram992_right_eq box17503_2_gram993_checked box17503_2_gram1000_checked

def box17503_2_gram980 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram981 box17503_2_gram992
theorem box17503_2_gram980_checked : box17503_2_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram979_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram980_run box17503_2_gram980_left_eq box17503_2_gram980_right_eq box17503_2_gram981_checked box17503_2_gram992_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
