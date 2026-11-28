module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram156_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_4_gram157_run0 : Option (Grid 11) := box17503_4_gram157_run0Rows.map Grid.ofRows
private theorem box17503_4_gram157_run0_eq : (box17503_4_gram156_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_4_gram157_run0 := by decide +kernel

private theorem box17503_4_gram157_run : box17503_4_gram156_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_4_gram157_run0 :=
  box17503_4_gram157_run0_eq

private def box17503_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram157_run0 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram157_left : Option (Grid 11) := box17503_4_gram157_leftRows.map Grid.ofRows
private theorem box17503_4_gram157_left_eq : splitChild? row17503Orientation.signs box17503_4_gram157_run0 0 0 1 10 (68207780939866) false = box17503_4_gram157_left := by decide +kernel

private def box17503_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram157_run0 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram157_right : Option (Grid 11) := box17503_4_gram157_rightRows.map Grid.ofRows
private theorem box17503_4_gram157_right_eq : splitChild? row17503Orientation.signs box17503_4_gram157_run0 0 0 1 10 (68207780939866) true = box17503_4_gram157_right := by decide +kernel

private def box17503_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram157_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_4_gram158_run0 : Option (Grid 11) := box17503_4_gram158_run0Rows.map Grid.ofRows
private theorem box17503_4_gram158_run0_eq : (box17503_4_gram157_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_4_gram158_run0 := by decide +kernel

private theorem box17503_4_gram158_run : box17503_4_gram157_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_4_gram158_run0 :=
  box17503_4_gram158_run0_eq

private def box17503_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram158_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram158_left : Option (Grid 11) := box17503_4_gram158_leftRows.map Grid.ofRows
private theorem box17503_4_gram158_left_eq : splitChild? row17503Orientation.signs box17503_4_gram158_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram158_left := by decide +kernel

private def box17503_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram158_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram158_right : Option (Grid 11) := box17503_4_gram158_rightRows.map Grid.ofRows
private theorem box17503_4_gram158_right_eq : splitChild? row17503Orientation.signs box17503_4_gram158_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram158_right := by decide +kernel

private def box17503_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram158_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_4_gram159_run0 : Option (Grid 11) := box17503_4_gram159_run0Rows.map Grid.ofRows
private theorem box17503_4_gram159_run0_eq : (box17503_4_gram158_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_4_gram159_run0 := by decide +kernel

private theorem box17503_4_gram159_run : box17503_4_gram158_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_4_gram159_run0 :=
  box17503_4_gram159_run0_eq

private def box17503_4_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram159_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram159_left : Option (Grid 11) := box17503_4_gram159_leftRows.map Grid.ofRows
private theorem box17503_4_gram159_left_eq : splitChild? row17503Orientation.signs box17503_4_gram159_run0 0 0 1 8 (121934801418028) false = box17503_4_gram159_left := by decide +kernel

private def box17503_4_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram159_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram159_right : Option (Grid 11) := box17503_4_gram159_rightRows.map Grid.ofRows
private theorem box17503_4_gram159_right_eq : splitChild? row17503Orientation.signs box17503_4_gram159_run0 0 0 1 8 (121934801418028) true = box17503_4_gram159_right := by decide +kernel

private def box17503_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram159_left.bind (run row17503Orientation.signs 8 0xa820a21021a8a087a285a085708350a287a182a1a08187318031))).map Grid.toRows)
private def box17503_4_gram160_run0 : Option (Grid 11) := box17503_4_gram160_run0Rows.map Grid.ofRows
private theorem box17503_4_gram160_run0_eq : (box17503_4_gram159_left.bind (run row17503Orientation.signs 8 0xa820a21021a8a087a285a085708350a287a182a1a08187318031)) = box17503_4_gram160_run0 := by decide +kernel

private def box17503_4_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram160_run0.bind (run row17503Orientation.signs 5 0xa820a21021a8a087a285))).map Grid.toRows)
private def box17503_4_gram160_run8 : Option (Grid 11) := box17503_4_gram160_run8Rows.map Grid.ofRows
private theorem box17503_4_gram160_run8_eq : (box17503_4_gram160_run0.bind (run row17503Orientation.signs 5 0xa820a21021a8a087a285)) = box17503_4_gram160_run8 := by decide +kernel

private theorem box17503_4_gram160_run : box17503_4_gram159_left.bind (run row17503Orientation.signs 13 0xa820a21021a8a087a285a085708350a287a182a1a08187318031) = box17503_4_gram160_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa820a21021a8a087a285a085708350a287a182a1a08187318031 box17503_4_gram160_run0_eq (box17503_4_gram160_run8_eq)

def box17503_4_gram160 : Tree 11 := .close 13 0xa820a21021a8a087a285a085708350a287a182a1a08187318031
private theorem box17503_4_gram160_checked : box17503_4_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram160_run (by decide +kernel)

private def box17503_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram159_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97474a182a197817481a25172515187718387a175a175a851a887a35183a3818031))).map Grid.toRows)
private def box17503_4_gram161_run0 : Option (Grid 11) := box17503_4_gram161_run0Rows.map Grid.ofRows
private theorem box17503_4_gram161_run0_eq : (box17503_4_gram159_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97474a182a197817481a25172515187718387a175a175a851a887a35183a3818031)) = box17503_4_gram161_run0 := by decide +kernel

private def box17503_4_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram161_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97474a182a197817481a251725151877183))).map Grid.toRows)
private def box17503_4_gram161_run8 : Option (Grid 11) := box17503_4_gram161_run8Rows.map Grid.ofRows
private theorem box17503_4_gram161_run8_eq : (box17503_4_gram161_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97474a182a197817481a251725151877183)) = box17503_4_gram161_run8 := by decide +kernel

private def box17503_4_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram161_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a974))).map Grid.toRows)
private def box17503_4_gram161_run16 : Option (Grid 11) := box17503_4_gram161_run16Rows.map Grid.ofRows
private theorem box17503_4_gram161_run16_eq : (box17503_4_gram161_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a974)) = box17503_4_gram161_run16 := by decide +kernel

private theorem box17503_4_gram161_run : box17503_4_gram159_right.bind (run row17503Orientation.signs 24 0x218021308210321021a99276a285a97474a182a197817481a25172515187718387a175a175a851a887a35183a3818031) = box17503_4_gram161_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x218021308210321021a99276a285a97474a182a197817481a25172515187718387a175a175a851a887a35183a3818031 box17503_4_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x218021308210321021a99276a285a97474a182a197817481a251725151877183 box17503_4_gram161_run8_eq (box17503_4_gram161_run16_eq))

def box17503_4_gram161 : Tree 11 := .close 24 0x218021308210321021a99276a285a97474a182a197817481a25172515187718387a175a175a851a887a35183a3818031
private theorem box17503_4_gram161_checked : box17503_4_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram159_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram161_run (by decide +kernel)

def box17503_4_gram159 : Tree 11 := .split 3 0x53a882a5a285 1 8 (121934801418028) box17503_4_gram160 box17503_4_gram161
private theorem box17503_4_gram159_checked : box17503_4_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram158_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram159_run box17503_4_gram159_left_eq box17503_4_gram159_right_eq box17503_4_gram160_checked box17503_4_gram161_checked

private def box17503_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram158_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_4_gram162_run0 : Option (Grid 11) := box17503_4_gram162_run0Rows.map Grid.ofRows
private theorem box17503_4_gram162_run0_eq : (box17503_4_gram158_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381)) = box17503_4_gram162_run0 := by decide +kernel

private theorem box17503_4_gram162_run : box17503_4_gram158_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381) = box17503_4_gram162_run0 :=
  box17503_4_gram162_run0_eq

private def box17503_4_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram162_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram162_left : Option (Grid 11) := box17503_4_gram162_leftRows.map Grid.ofRows
private theorem box17503_4_gram162_left_eq : splitChild? row17503Orientation.signs box17503_4_gram162_run0 0 0 1 8 (121934801418028) false = box17503_4_gram162_left := by decide +kernel

private def box17503_4_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram162_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram162_right : Option (Grid 11) := box17503_4_gram162_rightRows.map Grid.ofRows
private theorem box17503_4_gram162_right_eq : splitChild? row17503Orientation.signs box17503_4_gram162_run0 0 0 1 8 (121934801418028) true = box17503_4_gram162_right := by decide +kernel

private def box17503_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram162_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_4_gram163_run0 : Option (Grid 11) := box17503_4_gram163_run0Rows.map Grid.ofRows
private theorem box17503_4_gram163_run0_eq : (box17503_4_gram162_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_4_gram163_run0 := by decide +kernel

private theorem box17503_4_gram163_run : box17503_4_gram162_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_4_gram163_run0 :=
  box17503_4_gram163_run0_eq

def box17503_4_gram163 : Tree 11 := .close 2 0x87a18731
private theorem box17503_4_gram163_checked : box17503_4_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram162_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram163_run (by decide +kernel)

private def box17503_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram162_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8a285918487a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram164_run0 : Option (Grid 11) := box17503_4_gram164_run0Rows.map Grid.ofRows
private theorem box17503_4_gram164_run0_eq : (box17503_4_gram162_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8a285918487a384a182a1a381a0818031)) = box17503_4_gram164_run0 := by decide +kernel

private def box17503_4_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram164_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8))).map Grid.toRows)
private def box17503_4_gram164_run8 : Option (Grid 11) := box17503_4_gram164_run8Rows.map Grid.ofRows
private theorem box17503_4_gram164_run8_eq : (box17503_4_gram164_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8)) = box17503_4_gram164_run8 := by decide +kernel

private def box17503_4_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram164_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a1))).map Grid.toRows)
private def box17503_4_gram164_run16 : Option (Grid 11) := box17503_4_gram164_run16Rows.map Grid.ofRows
private theorem box17503_4_gram164_run16_eq : (box17503_4_gram164_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a974708387a1)) = box17503_4_gram164_run16 := by decide +kernel

private def box17503_4_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram164_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_4_gram164_run24 : Option (Grid 11) := box17503_4_gram164_run24Rows.map Grid.ofRows
private theorem box17503_4_gram164_run24_eq : (box17503_4_gram164_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_4_gram164_run24 := by decide +kernel

private theorem box17503_4_gram164_run : box17503_4_gram162_right.bind (run row17503Orientation.signs 25 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8a285918487a384a182a1a381a0818031) = box17503_4_gram164_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8a285918487a384a182a1a381a0818031 box17503_4_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8 box17503_4_gram164_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a0879276a2857285a974708387a1 box17503_4_gram164_run16_eq (box17503_4_gram164_run24_eq)))

def box17503_4_gram164 : Tree 11 := .close 25 0xa21021a9a0879276a2857285a974708387a175a174a197817481873182a071a851a8a285918487a384a182a1a381a0818031
private theorem box17503_4_gram164_checked : box17503_4_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram162_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram164_run (by decide +kernel)

def box17503_4_gram162 : Tree 11 := .split 7 0xa28582a1a25151a8518353a8a381 1 8 (121934801418028) box17503_4_gram163 box17503_4_gram164
private theorem box17503_4_gram162_checked : box17503_4_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram158_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram162_run box17503_4_gram162_left_eq box17503_4_gram162_right_eq box17503_4_gram163_checked box17503_4_gram164_checked

def box17503_4_gram158 : Tree 11 := .split 3 0xa041408184a1 8 10 (-119471492268052) box17503_4_gram159 box17503_4_gram162
private theorem box17503_4_gram158_checked : box17503_4_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram157_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram158_run box17503_4_gram158_left_eq box17503_4_gram158_right_eq box17503_4_gram159_checked box17503_4_gram162_checked

private def box17503_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram157_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram165_run0 : Option (Grid 11) := box17503_4_gram165_run0Rows.map Grid.ofRows
private theorem box17503_4_gram165_run0_eq : (box17503_4_gram157_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram165_run0 := by decide +kernel

private theorem box17503_4_gram165_run : box17503_4_gram157_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram165_run0 :=
  box17503_4_gram165_run0_eq

private def box17503_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram165_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram165_left : Option (Grid 11) := box17503_4_gram165_leftRows.map Grid.ofRows
private theorem box17503_4_gram165_left_eq : splitChild? row17503Orientation.signs box17503_4_gram165_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram165_left := by decide +kernel

private def box17503_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram165_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram165_right : Option (Grid 11) := box17503_4_gram165_rightRows.map Grid.ofRows
private theorem box17503_4_gram165_right_eq : splitChild? row17503Orientation.signs box17503_4_gram165_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram165_right := by decide +kernel

private def box17503_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram165_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1))).map Grid.toRows)
private def box17503_4_gram166_run0 : Option (Grid 11) := box17503_4_gram166_run0Rows.map Grid.ofRows
private theorem box17503_4_gram166_run0_eq : (box17503_4_gram165_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1)) = box17503_4_gram166_run0 := by decide +kernel

private theorem box17503_4_gram166_run : box17503_4_gram165_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1) = box17503_4_gram166_run0 :=
  box17503_4_gram166_run0_eq

private def box17503_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram166_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram166_left : Option (Grid 11) := box17503_4_gram166_leftRows.map Grid.ofRows
private theorem box17503_4_gram166_left_eq : splitChild? row17503Orientation.signs box17503_4_gram166_run0 0 0 1 8 (121934801418028) false = box17503_4_gram166_left := by decide +kernel

private def box17503_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram166_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram166_right : Option (Grid 11) := box17503_4_gram166_rightRows.map Grid.ofRows
private theorem box17503_4_gram166_right_eq : splitChild? row17503Orientation.signs box17503_4_gram166_run0 0 0 1 8 (121934801418028) true = box17503_4_gram166_right := by decide +kernel

private def box17503_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram166_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a851a887a3518384a1a381a08187318031))).map Grid.toRows)
private def box17503_4_gram167_run0 : Option (Grid 11) := box17503_4_gram167_run0Rows.map Grid.ofRows
private theorem box17503_4_gram167_run0_eq : (box17503_4_gram166_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a851a887a3518384a1a381a08187318031)) = box17503_4_gram167_run0 := by decide +kernel

private def box17503_4_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram167_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a8))).map Grid.toRows)
private def box17503_4_gram167_run8 : Option (Grid 11) := box17503_4_gram167_run8Rows.map Grid.ofRows
private theorem box17503_4_gram167_run8_eq : (box17503_4_gram167_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a8)) = box17503_4_gram167_run8 := by decide +kernel

private def box17503_4_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram167_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a0))).map Grid.toRows)
private def box17503_4_gram167_run16 : Option (Grid 11) := box17503_4_gram167_run16Rows.map Grid.ofRows
private theorem box17503_4_gram167_run16_eq : (box17503_4_gram167_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a0)) = box17503_4_gram167_run16 := by decide +kernel

private def box17503_4_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram167_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a974))).map Grid.toRows)
private def box17503_4_gram167_run24 : Option (Grid 11) := box17503_4_gram167_run24Rows.map Grid.ofRows
private theorem box17503_4_gram167_run24_eq : (box17503_4_gram167_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28572859184a974)) = box17503_4_gram167_run24 := by decide +kernel

private def box17503_4_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram167_run24.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_4_gram167_run32 : Option (Grid 11) := box17503_4_gram167_run32Rows.map Grid.ofRows
private theorem box17503_4_gram167_run32_eq : (box17503_4_gram167_run24.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_4_gram167_run32 := by decide +kernel

private theorem box17503_4_gram167_run : box17503_4_gram166_left.bind (run row17503Orientation.signs 34 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a851a887a3518384a1a381a08187318031) = box17503_4_gram167_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a851a887a3518384a1a381a08187318031 box17503_4_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a8 box17503_4_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a0 box17503_4_gram167_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a99276a28572859184a974 box17503_4_gram167_run24_eq (box17503_4_gram167_run32_eq))))

def box17503_4_gram167 : Tree 11 := .close 34 0x218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a0877183708387a175a1408175a851a887a3518384a1a381a08187318031
private theorem box17503_4_gram167_checked : box17503_4_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram167_run (by decide +kernel)

private def box17503_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram166_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_4_gram168_run0 : Option (Grid 11) := box17503_4_gram168_run0Rows.map Grid.ofRows
private theorem box17503_4_gram168_run0_eq : (box17503_4_gram166_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_4_gram168_run0 := by decide +kernel

private theorem box17503_4_gram168_run : box17503_4_gram166_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_4_gram168_run0 :=
  box17503_4_gram168_run0_eq

private def box17503_4_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram168_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram168_left : Option (Grid 11) := box17503_4_gram168_leftRows.map Grid.ofRows
private theorem box17503_4_gram168_left_eq : splitChild? row17503Orientation.signs box17503_4_gram168_run0 0 0 1 10 (81023708771912) false = box17503_4_gram168_left := by decide +kernel

private def box17503_4_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram168_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram168_right : Option (Grid 11) := box17503_4_gram168_rightRows.map Grid.ofRows
private theorem box17503_4_gram168_right_eq : splitChild? row17503Orientation.signs box17503_4_gram168_run0 0 0 1 10 (81023708771912) true = box17503_4_gram168_right := by decide +kernel

private def box17503_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram168_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a17481512051a850a887a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram169_run0 : Option (Grid 11) := box17503_4_gram169_run0Rows.map Grid.ofRows
private theorem box17503_4_gram169_run0_eq : (box17503_4_gram168_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a17481512051a850a887a384a1a381a081)) = box17503_4_gram169_run0 := by decide +kernel

private def box17503_4_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram169_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a1))).map Grid.toRows)
private def box17503_4_gram169_run8 : Option (Grid 11) := box17503_4_gram169_run8Rows.map Grid.ofRows
private theorem box17503_4_gram169_run8_eq : (box17503_4_gram169_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a1)) = box17503_4_gram169_run8 := by decide +kernel

private def box17503_4_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram169_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a2517031))).map Grid.toRows)
private def box17503_4_gram169_run16 : Option (Grid 11) := box17503_4_gram169_run16Rows.map Grid.ofRows
private theorem box17503_4_gram169_run16_eq : (box17503_4_gram169_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a2517031)) = box17503_4_gram169_run16 := by decide +kernel

private def box17503_4_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram169_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187))).map Grid.toRows)
private def box17503_4_gram169_run24 : Option (Grid 11) := box17503_4_gram169_run24Rows.map Grid.ofRows
private theorem box17503_4_gram169_run24_eq : (box17503_4_gram169_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a082705187)) = box17503_4_gram169_run24 := by decide +kernel

private theorem box17503_4_gram169_run : box17503_4_gram168_left.bind (run row17503Orientation.signs 32 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a17481512051a850a887a384a1a381a081) = box17503_4_gram169_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a17481512051a850a887a384a1a381a081 box17503_4_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a1 box17503_4_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a2517031 box17503_4_gram169_run16_eq (box17503_4_gram169_run24_eq)))

def box17503_4_gram169 : Tree 11 := .close 32 0xa21021a99276a285725182a082705187a974a07375a172a19781a371a251703151a8518771a49184708387a175a174a17481512051a850a887a384a1a381a081
private theorem box17503_4_gram169_checked : box17503_4_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram169_run (by decide +kernel)

private def box17503_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram168_right.bind (run row17503Orientation.signs 4 0x51a487a3a381a371))).map Grid.toRows)
private def box17503_4_gram170_run0 : Option (Grid 11) := box17503_4_gram170_run0Rows.map Grid.ofRows
private theorem box17503_4_gram170_run0_eq : (box17503_4_gram168_right.bind (run row17503Orientation.signs 4 0x51a487a3a381a371)) = box17503_4_gram170_run0 := by decide +kernel

private theorem box17503_4_gram170_run : box17503_4_gram168_right.bind (run row17503Orientation.signs 4 0x51a487a3a381a371) = box17503_4_gram170_run0 :=
  box17503_4_gram170_run0_eq

private def box17503_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram170_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram170_left : Option (Grid 11) := box17503_4_gram170_leftRows.map Grid.ofRows
private theorem box17503_4_gram170_left_eq : splitChild? row17503Orientation.signs box17503_4_gram170_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram170_left := by decide +kernel

private def box17503_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram170_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram170_right : Option (Grid 11) := box17503_4_gram170_rightRows.map Grid.ofRows
private theorem box17503_4_gram170_right_eq : splitChild? row17503Orientation.signs box17503_4_gram170_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram170_right := by decide +kernel

private def box17503_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram170_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a174a174819041918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram171_run0 : Option (Grid 11) := box17503_4_gram171_run0Rows.map Grid.ofRows
private theorem box17503_4_gram171_run0_eq : (box17503_4_gram170_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a174a174819041918487a384a1a381a081)) = box17503_4_gram171_run0 := by decide +kernel

private def box17503_4_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram171_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a1))).map Grid.toRows)
private def box17503_4_gram171_run8 : Option (Grid 11) := box17503_4_gram171_run8Rows.map Grid.ofRows
private theorem box17503_4_gram171_run8_eq : (box17503_4_gram171_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a1)) = box17503_4_gram171_run8 := by decide +kernel

private def box17503_4_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram171_run8.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a28582a0))).map Grid.toRows)
private def box17503_4_gram171_run16 : Option (Grid 11) := box17503_4_gram171_run16Rows.map Grid.ofRows
private theorem box17503_4_gram171_run16_eq : (box17503_4_gram171_run8.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a28582a0)) = box17503_4_gram171_run16 := by decide +kernel

private theorem box17503_4_gram171_run : box17503_4_gram170_left.bind (run row17503Orientation.signs 23 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a174a174819041918487a384a1a381a081) = box17503_4_gram171_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a174a174819041918487a384a1a381a081 box17503_4_gram171_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a1 box17503_4_gram171_run8_eq (box17503_4_gram171_run16_eq))

def box17503_4_gram171 : Tree 11 := .close 23 0x312021a932a8927672a5a28582a075a19781a251a98051a8518771a487a174a174819041918487a384a1a381a081
private theorem box17503_4_gram171_checked : box17503_4_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram171_run (by decide +kernel)

private def box17503_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram170_right.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a075a851a850a8918487a184a140a1a081))).map Grid.toRows)
private def box17503_4_gram172_run0 : Option (Grid 11) := box17503_4_gram172_run0Rows.map Grid.ofRows
private theorem box17503_4_gram172_run0_eq : (box17503_4_gram170_right.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a075a851a850a8918487a184a140a1a081)) = box17503_4_gram172_run0 := by decide +kernel

private def box17503_4_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram172_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a0))).map Grid.toRows)
private def box17503_4_gram172_run8 : Option (Grid 11) := box17503_4_gram172_run8Rows.map Grid.ofRows
private theorem box17503_4_gram172_run8_eq : (box17503_4_gram172_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a0)) = box17503_4_gram172_run8 := by decide +kernel

private def box17503_4_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram172_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a974))).map Grid.toRows)
private def box17503_4_gram172_run16 : Option (Grid 11) := box17503_4_gram172_run16Rows.map Grid.ofRows
private theorem box17503_4_gram172_run16_eq : (box17503_4_gram172_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a974)) = box17503_4_gram172_run16 := by decide +kernel

private def box17503_4_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram172_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120))).map Grid.toRows)
private def box17503_4_gram172_run24 : Option (Grid 11) := box17503_4_gram172_run24Rows.map Grid.ofRows
private theorem box17503_4_gram172_run24_eq : (box17503_4_gram172_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a1a2919381a371a2514251a92121305120)) = box17503_4_gram172_run24 := by decide +kernel

private def box17503_4_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram172_run24.bind (run row17503Orientation.signs 4 0xa942a93292a142a1))).map Grid.toRows)
private def box17503_4_gram172_run32 : Option (Grid 11) := box17503_4_gram172_run32Rows.map Grid.ofRows
private theorem box17503_4_gram172_run32_eq : (box17503_4_gram172_run24.bind (run row17503Orientation.signs 4 0xa942a93292a142a1)) = box17503_4_gram172_run32 := by decide +kernel

private theorem box17503_4_gram172_run : box17503_4_gram170_right.bind (run row17503Orientation.signs 36 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a075a851a850a8918487a184a140a1a081) = box17503_4_gram172_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a075a851a850a8918487a184a140a1a081 box17503_4_gram172_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a0 box17503_4_gram172_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a974 box17503_4_gram172_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa942a93292a142a1a2919381a371a2514251a92121305120 box17503_4_gram172_run24_eq (box17503_4_gram172_run32_eq))))

def box17503_4_gram172 : Tree 11 := .close 36 0xa942a93292a142a1a2919381a371a2514251a92121305120321021a942985187927671a49184a97475a174a182a197817481a251725184a075a851a850a8918487a184a140a1a081
private theorem box17503_4_gram172_checked : box17503_4_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram172_run (by decide +kernel)

def box17503_4_gram170 : Tree 11 := .split 4 0x51a487a3a381a371 8 10 (-132287420100098) box17503_4_gram171 box17503_4_gram172
private theorem box17503_4_gram170_checked : box17503_4_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram168_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram170_run box17503_4_gram170_left_eq box17503_4_gram170_right_eq box17503_4_gram171_checked box17503_4_gram172_checked

def box17503_4_gram168 : Tree 11 := .split 3 0xa083a3818031 1 10 (81023708771912) box17503_4_gram169 box17503_4_gram170
private theorem box17503_4_gram168_checked : box17503_4_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram166_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram168_run box17503_4_gram168_left_eq box17503_4_gram168_right_eq box17503_4_gram169_checked box17503_4_gram170_checked

def box17503_4_gram166 : Tree 11 := .split 6 0xa041408175a853a882a584a1 1 8 (121934801418028) box17503_4_gram167 box17503_4_gram168
private theorem box17503_4_gram166_checked : box17503_4_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram166_run box17503_4_gram166_left_eq box17503_4_gram166_right_eq box17503_4_gram167_checked box17503_4_gram168_checked

private def box17503_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram165_right.bind (run row17503Orientation.signs 4 0xa041408153a884a1))).map Grid.toRows)
private def box17503_4_gram173_run0 : Option (Grid 11) := box17503_4_gram173_run0Rows.map Grid.ofRows
private theorem box17503_4_gram173_run0_eq : (box17503_4_gram165_right.bind (run row17503Orientation.signs 4 0xa041408153a884a1)) = box17503_4_gram173_run0 := by decide +kernel

private theorem box17503_4_gram173_run : box17503_4_gram165_right.bind (run row17503Orientation.signs 4 0xa041408153a884a1) = box17503_4_gram173_run0 :=
  box17503_4_gram173_run0_eq

private def box17503_4_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram173_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram173_left : Option (Grid 11) := box17503_4_gram173_leftRows.map Grid.ofRows
private theorem box17503_4_gram173_left_eq : splitChild? row17503Orientation.signs box17503_4_gram173_run0 0 0 1 8 (121934801418028) false = box17503_4_gram173_left := by decide +kernel

private def box17503_4_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram173_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram173_right : Option (Grid 11) := box17503_4_gram173_rightRows.map Grid.ofRows
private theorem box17503_4_gram173_right_eq : splitChild? row17503Orientation.signs box17503_4_gram173_run0 0 0 1 8 (121934801418028) true = box17503_4_gram173_right := by decide +kernel

private def box17503_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram173_left.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a08187318031))).map Grid.toRows)
private def box17503_4_gram174_run0 : Option (Grid 11) := box17503_4_gram174_run0Rows.map Grid.ofRows
private theorem box17503_4_gram174_run0_eq : (box17503_4_gram173_left.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a08187318031)) = box17503_4_gram174_run0 := by decide +kernel

private def box17503_4_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram174_run0.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a8))).map Grid.toRows)
private def box17503_4_gram174_run8 : Option (Grid 11) := box17503_4_gram174_run8Rows.map Grid.ofRows
private theorem box17503_4_gram174_run8_eq : (box17503_4_gram174_run0.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a8)) = box17503_4_gram174_run8 := by decide +kernel

private def box17503_4_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram174_run8.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a0879184718370838173))).map Grid.toRows)
private def box17503_4_gram174_run16 : Option (Grid 11) := box17503_4_gram174_run16Rows.map Grid.ofRows
private theorem box17503_4_gram174_run16_eq : (box17503_4_gram174_run8.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a850a8a1875187a0879184718370838173)) = box17503_4_gram174_run16 := by decide +kernel

private def box17503_4_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram174_run16.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a8))).map Grid.toRows)
private def box17503_4_gram174_run24 : Option (Grid 11) := box17503_4_gram174_run24Rows.map Grid.ofRows
private theorem box17503_4_gram174_run24_eq : (box17503_4_gram174_run16.bind (run row17503Orientation.signs 8 0x976292a1a9819781a871a25172518731215075a8)) = box17503_4_gram174_run24 := by decide +kernel

private def box17503_4_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram174_run24.bind (run row17503Orientation.signs 2 0x976292a1))).map Grid.toRows)
private def box17503_4_gram174_run32 : Option (Grid 11) := box17503_4_gram174_run32Rows.map Grid.ofRows
private theorem box17503_4_gram174_run32_eq : (box17503_4_gram174_run24.bind (run row17503Orientation.signs 2 0x976292a1)) = box17503_4_gram174_run32 := by decide +kernel

private theorem box17503_4_gram174_run : box17503_4_gram173_left.bind (run row17503Orientation.signs 34 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a08187318031) = box17503_4_gram174_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a08187318031 box17503_4_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a8 box17503_4_gram174_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x976292a1a9819781a871a25172518731215075a850a8a1875187a0879184718370838173 box17503_4_gram174_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x976292a1a9819781a871a25172518731215075a8 box17503_4_gram174_run24_eq (box17503_4_gram174_run32_eq))))

def box17503_4_gram174 : Tree 11 := .close 34 0x976292a1a9819781a871a25172518731215075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a08187318031
private theorem box17503_4_gram174_checked : box17503_4_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram174_run (by decide +kernel)

private def box17503_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram173_right.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031))).map Grid.toRows)
private def box17503_4_gram175_run0 : Option (Grid 11) := box17503_4_gram175_run0Rows.map Grid.ofRows
private theorem box17503_4_gram175_run0_eq : (box17503_4_gram173_right.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031)) = box17503_4_gram175_run0 := by decide +kernel

private def box17503_4_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram175_run0.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a14081))).map Grid.toRows)
private def box17503_4_gram175_run8 : Option (Grid 11) := box17503_4_gram175_run8Rows.map Grid.ofRows
private theorem box17503_4_gram175_run8_eq : (box17503_4_gram175_run0.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a14081)) = box17503_4_gram175_run8 := by decide +kernel

private def box17503_4_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram175_run8.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a8))).map Grid.toRows)
private def box17503_4_gram175_run16 : Option (Grid 11) := box17503_4_gram175_run16Rows.map Grid.ofRows
private theorem box17503_4_gram175_run16_eq : (box17503_4_gram175_run8.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a8)) = box17503_4_gram175_run16 := by decide +kernel

private def box17503_4_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram175_run16.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a1))).map Grid.toRows)
private def box17503_4_gram175_run24 : Option (Grid 11) := box17503_4_gram175_run24Rows.map Grid.ofRows
private theorem box17503_4_gram175_run24_eq : (box17503_4_gram175_run16.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a1)) = box17503_4_gram175_run24 := by decide +kernel

private def box17503_4_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram175_run24.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a95187))).map Grid.toRows)
private def box17503_4_gram175_run32 : Option (Grid 11) := box17503_4_gram175_run32Rows.map Grid.ofRows
private theorem box17503_4_gram175_run32_eq : (box17503_4_gram175_run24.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142512130321021a95187)) = box17503_4_gram175_run32 := by decide +kernel

private def box17503_4_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram175_run32.bind (run row17503Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box17503_4_gram175_run40 : Option (Grid 11) := box17503_4_gram175_run40Rows.map Grid.ofRows
private theorem box17503_4_gram175_run40_eq : (box17503_4_gram175_run32.bind (run row17503Orientation.signs 2 0x91839342)) = box17503_4_gram175_run40 := by decide +kernel

private theorem box17503_4_gram175_run : box17503_4_gram173_right.bind (run row17503Orientation.signs 42 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031) = box17503_4_gram175_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031 box17503_4_gram175_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a14081 box17503_4_gram175_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a8 box17503_4_gram175_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a1 box17503_4_gram175_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9183934242a14381a25142512130321021a95187 box17503_4_gram175_run32_eq (box17503_4_gram175_run40_eq)))))

def box17503_4_gram175 : Tree 11 := .close 42 0x9183934242a14381a25142512130321021a9518742969276a2859184a97475a174a154a182a19781a251725184a0748075a851a85187a087918471835183708387a1408184a075a887a384a1a381a08140818031
private theorem box17503_4_gram175_checked : box17503_4_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram175_run (by decide +kernel)

def box17503_4_gram173 : Tree 11 := .split 4 0xa041408153a884a1 1 8 (121934801418028) box17503_4_gram174 box17503_4_gram175
private theorem box17503_4_gram173_checked : box17503_4_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram173_run box17503_4_gram173_left_eq box17503_4_gram173_right_eq box17503_4_gram174_checked box17503_4_gram175_checked

def box17503_4_gram165 : Tree 11 := .split 1 0xa371 8 10 (-119471492268052) box17503_4_gram166 box17503_4_gram173
private theorem box17503_4_gram165_checked : box17503_4_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram157_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram165_run box17503_4_gram165_left_eq box17503_4_gram165_right_eq box17503_4_gram166_checked box17503_4_gram173_checked

def box17503_4_gram157 : Tree 11 := .split 2 0x40314381 1 10 (68207780939866) box17503_4_gram158 box17503_4_gram165
theorem box17503_4_gram157_checked : box17503_4_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram156_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram157_run box17503_4_gram157_left_eq box17503_4_gram157_right_eq box17503_4_gram158_checked box17503_4_gram165_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
