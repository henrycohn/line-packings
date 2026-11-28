module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram255_right.bind (run row12112Orientation.signs 12 0x213042103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_14_gram367_run0 : Option (Grid 12) := box12112_14_gram367_run0Rows.map Grid.ofRows
private theorem box12112_14_gram367_run0_eq : (box12112_14_gram255_right.bind (run row12112Orientation.signs 12 0x213042103210213032102130321021303210213032102130)) = box12112_14_gram367_run0 := by decide +kernel

private theorem box12112_14_gram367_run : box12112_14_gram255_right.bind (run row12112Orientation.signs 12 0x213042103210213032102130321021303210213032102130) = box12112_14_gram367_run0 :=
  box12112_14_gram367_run0_eq

private def box12112_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram367_run0 0 0 3 6 (-32707587308029) false).map Grid.toRows)
private def box12112_14_gram367_left : Option (Grid 12) := box12112_14_gram367_leftRows.map Grid.ofRows
private theorem box12112_14_gram367_left_eq : splitChild? row12112Orientation.signs box12112_14_gram367_run0 0 0 3 6 (-32707587308029) false = box12112_14_gram367_left := by decide +kernel

private def box12112_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram367_run0 0 0 3 6 (-32707587308029) true).map Grid.toRows)
private def box12112_14_gram367_right : Option (Grid 12) := box12112_14_gram367_rightRows.map Grid.ofRows
private theorem box12112_14_gram367_right_eq : splitChild? row12112Orientation.signs box12112_14_gram367_run0 0 0 3 6 (-32707587308029) true = box12112_14_gram367_right := by decide +kernel

private theorem box12112_14_gram368_run : box12112_14_gram367_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram367_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram367_left

private def box12112_14_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram367_left 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram368_left : Option (Grid 12) := box12112_14_gram368_leftRows.map Grid.ofRows
private theorem box12112_14_gram368_left_eq : splitChild? row12112Orientation.signs box12112_14_gram367_left 0 0 2 8 (-67499614214713) false = box12112_14_gram368_left := by decide +kernel

private def box12112_14_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram367_left 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram368_right : Option (Grid 12) := box12112_14_gram368_rightRows.map Grid.ofRows
private theorem box12112_14_gram368_right_eq : splitChild? row12112Orientation.signs box12112_14_gram367_left 0 0 2 8 (-67499614214713) true = box12112_14_gram368_right := by decide +kernel

private def box12112_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram368_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_14_gram369_run0 : Option (Grid 12) := box12112_14_gram369_run0Rows.map Grid.ofRows
private theorem box12112_14_gram369_run0_eq : (box12112_14_gram368_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_14_gram369_run0 := by decide +kernel

private theorem box12112_14_gram369_run : box12112_14_gram368_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_14_gram369_run0 :=
  box12112_14_gram369_run0_eq

private def box12112_14_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram369_run0 0 0 3 6 (-56614301424177) false).map Grid.toRows)
private def box12112_14_gram369_left : Option (Grid 12) := box12112_14_gram369_leftRows.map Grid.ofRows
private theorem box12112_14_gram369_left_eq : splitChild? row12112Orientation.signs box12112_14_gram369_run0 0 0 3 6 (-56614301424177) false = box12112_14_gram369_left := by decide +kernel

private def box12112_14_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram369_run0 0 0 3 6 (-56614301424177) true).map Grid.toRows)
private def box12112_14_gram369_right : Option (Grid 12) := box12112_14_gram369_rightRows.map Grid.ofRows
private theorem box12112_14_gram369_right_eq : splitChild? row12112Orientation.signs box12112_14_gram369_run0 0 0 3 6 (-56614301424177) true = box12112_14_gram369_right := by decide +kernel

private def box12112_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram369_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532))).map Grid.toRows)
private def box12112_14_gram370_run0 : Option (Grid 12) := box12112_14_gram370_run0Rows.map Grid.ofRows
private theorem box12112_14_gram370_run0_eq : (box12112_14_gram369_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532)) = box12112_14_gram370_run0 := by decide +kernel

private theorem box12112_14_gram370_run : box12112_14_gram369_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532) = box12112_14_gram370_run0 :=
  box12112_14_gram370_run0_eq

def box12112_14_gram370 : Tree 12 := .close 6 0x829692869285956286326532
private theorem box12112_14_gram370_checked : box12112_14_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram370_run (by decide +kernel)

private def box12112_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram369_right.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_14_gram371_run0 : Option (Grid 12) := box12112_14_gram371_run0Rows.map Grid.ofRows
private theorem box12112_14_gram371_run0_eq : (box12112_14_gram369_right.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_14_gram371_run0 := by decide +kernel

private theorem box12112_14_gram371_run : box12112_14_gram369_right.bind (run row12112Orientation.signs 2 0x92717263) = box12112_14_gram371_run0 :=
  box12112_14_gram371_run0_eq

private def box12112_14_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram371_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram371_left : Option (Grid 12) := box12112_14_gram371_leftRows.map Grid.ofRows
private theorem box12112_14_gram371_left_eq : splitChild? row12112Orientation.signs box12112_14_gram371_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram371_left := by decide +kernel

private def box12112_14_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram371_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram371_right : Option (Grid 12) := box12112_14_gram371_rightRows.map Grid.ofRows
private theorem box12112_14_gram371_right_eq : splitChild? row12112Orientation.signs box12112_14_gram371_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram371_right := by decide +kernel

private def box12112_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram371_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_14_gram372_run0 : Option (Grid 12) := box12112_14_gram372_run0Rows.map Grid.ofRows
private theorem box12112_14_gram372_run0_eq : (box12112_14_gram371_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_14_gram372_run0 := by decide +kernel

private theorem box12112_14_gram372_run : box12112_14_gram371_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_14_gram372_run0 :=
  box12112_14_gram372_run0_eq

def box12112_14_gram372 : Tree 12 := .close 2 0x82968632
private theorem box12112_14_gram372_checked : box12112_14_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram372_run (by decide +kernel)

private def box12112_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram371_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032))).map Grid.toRows)
private def box12112_14_gram373_run0 : Option (Grid 12) := box12112_14_gram373_run0Rows.map Grid.ofRows
private theorem box12112_14_gram373_run0_eq : (box12112_14_gram371_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032)) = box12112_14_gram373_run0 := by decide +kernel

private theorem box12112_14_gram373_run : box12112_14_gram371_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032) = box12112_14_gram373_run0 :=
  box12112_14_gram373_run0_eq

private def box12112_14_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram373_run0 0 0 3 6 (-44660944366103) false).map Grid.toRows)
private def box12112_14_gram373_left : Option (Grid 12) := box12112_14_gram373_leftRows.map Grid.ofRows
private theorem box12112_14_gram373_left_eq : splitChild? row12112Orientation.signs box12112_14_gram373_run0 0 0 3 6 (-44660944366103) false = box12112_14_gram373_left := by decide +kernel

private def box12112_14_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram373_run0 0 0 3 6 (-44660944366103) true).map Grid.toRows)
private def box12112_14_gram373_right : Option (Grid 12) := box12112_14_gram373_rightRows.map Grid.ofRows
private theorem box12112_14_gram373_right_eq : splitChild? row12112Orientation.signs box12112_14_gram373_run0 0 0 3 6 (-44660944366103) true = box12112_14_gram373_right := by decide +kernel

private def box12112_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram373_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_14_gram374_run0 : Option (Grid 12) := box12112_14_gram374_run0Rows.map Grid.ofRows
private theorem box12112_14_gram374_run0_eq : (box12112_14_gram373_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_14_gram374_run0 := by decide +kernel

private theorem box12112_14_gram374_run : box12112_14_gram373_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_14_gram374_run0 :=
  box12112_14_gram374_run0_eq

def box12112_14_gram374 : Tree 12 := .close 2 0x82968632
private theorem box12112_14_gram374_checked : box12112_14_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram374_run (by decide +kernel)

private def box12112_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram373_right.bind (run row12112Orientation.signs 29 0x21969286918661946483618382638163849143919271869061989086806391829082936290628690928680639062869092868673906276326032))).map Grid.toRows)
private def box12112_14_gram375_run0 : Option (Grid 12) := box12112_14_gram375_run0Rows.map Grid.ofRows
private theorem box12112_14_gram375_run0_eq : (box12112_14_gram373_right.bind (run row12112Orientation.signs 29 0x21969286918661946483618382638163849143919271869061989086806391829082936290628690928680639062869092868673906276326032)) = box12112_14_gram375_run0 := by decide +kernel

private theorem box12112_14_gram375_run : box12112_14_gram373_right.bind (run row12112Orientation.signs 29 0x21969286918661946483618382638163849143919271869061989086806391829082936290628690928680639062869092868673906276326032) = box12112_14_gram375_run0 :=
  box12112_14_gram375_run0_eq

def box12112_14_gram375 : Tree 12 := .close 29 0x21969286918661946483618382638163849143919271869061989086806391829082936290628690928680639062869092868673906276326032
private theorem box12112_14_gram375_checked : box12112_14_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram375_run (by decide +kernel)

def box12112_14_gram373 : Tree 12 := .split 12 0x927190719182928686737632703290217283718381328032 3 6 (-44660944366103) box12112_14_gram374 box12112_14_gram375
private theorem box12112_14_gram373_checked : box12112_14_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram373_run box12112_14_gram373_left_eq box12112_14_gram373_right_eq box12112_14_gram374_checked box12112_14_gram375_checked

def box12112_14_gram371 : Tree 12 := .split 2 0x92717263 2 8 (-90676120585679) box12112_14_gram372 box12112_14_gram373
private theorem box12112_14_gram371_checked : box12112_14_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram371_run box12112_14_gram371_left_eq box12112_14_gram371_right_eq box12112_14_gram372_checked box12112_14_gram373_checked

def box12112_14_gram369 : Tree 12 := .split 3 0x927172838632 3 6 (-56614301424177) box12112_14_gram370 box12112_14_gram371
private theorem box12112_14_gram369_checked : box12112_14_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram369_run box12112_14_gram369_left_eq box12112_14_gram369_right_eq box12112_14_gram370_checked box12112_14_gram371_checked

private def box12112_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram368_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_14_gram376_run0 : Option (Grid 12) := box12112_14_gram376_run0Rows.map Grid.ofRows
private theorem box12112_14_gram376_run0_eq : (box12112_14_gram368_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_14_gram376_run0 := by decide +kernel

private theorem box12112_14_gram376_run : box12112_14_gram368_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_14_gram376_run0 :=
  box12112_14_gram376_run0_eq

def box12112_14_gram376 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_14_gram376_checked : box12112_14_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram376_run (by decide +kernel)

def box12112_14_gram368 : Tree 12 := .split 0 0x0 2 8 (-67499614214713) box12112_14_gram369 box12112_14_gram376
private theorem box12112_14_gram368_checked : box12112_14_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram368_run box12112_14_gram368_left_eq box12112_14_gram368_right_eq box12112_14_gram369_checked box12112_14_gram376_checked

private def box12112_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram367_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_14_gram377_run0 : Option (Grid 12) := box12112_14_gram377_run0Rows.map Grid.ofRows
private theorem box12112_14_gram377_run0_eq : (box12112_14_gram367_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_14_gram377_run0 := by decide +kernel

private theorem box12112_14_gram377_run : box12112_14_gram367_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_14_gram377_run0 :=
  box12112_14_gram377_run0_eq

private def box12112_14_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram377_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram377_left : Option (Grid 12) := box12112_14_gram377_leftRows.map Grid.ofRows
private theorem box12112_14_gram377_left_eq : splitChild? row12112Orientation.signs box12112_14_gram377_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram377_left := by decide +kernel

private def box12112_14_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram377_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram377_right : Option (Grid 12) := box12112_14_gram377_rightRows.map Grid.ofRows
private theorem box12112_14_gram377_right_eq : splitChild? row12112Orientation.signs box12112_14_gram377_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram377_right := by decide +kernel

private def box12112_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram377_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_14_gram378_run0 : Option (Grid 12) := box12112_14_gram378_run0Rows.map Grid.ofRows
private theorem box12112_14_gram378_run0_eq : (box12112_14_gram377_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_14_gram378_run0 := by decide +kernel

private theorem box12112_14_gram378_run : box12112_14_gram377_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_14_gram378_run0 :=
  box12112_14_gram378_run0_eq

private def box12112_14_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram378_run0 0 0 3 6 (-8800873191882) false).map Grid.toRows)
private def box12112_14_gram378_left : Option (Grid 12) := box12112_14_gram378_leftRows.map Grid.ofRows
private theorem box12112_14_gram378_left_eq : splitChild? row12112Orientation.signs box12112_14_gram378_run0 0 0 3 6 (-8800873191882) false = box12112_14_gram378_left := by decide +kernel

private def box12112_14_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram378_run0 0 0 3 6 (-8800873191882) true).map Grid.toRows)
private def box12112_14_gram378_right : Option (Grid 12) := box12112_14_gram378_rightRows.map Grid.ofRows
private theorem box12112_14_gram378_right_eq : splitChild? row12112Orientation.signs box12112_14_gram378_run0 0 0 3 6 (-8800873191882) true = box12112_14_gram378_right := by decide +kernel

private def box12112_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram378_left.bind (run row12112Orientation.signs 3 0x918372639362))).map Grid.toRows)
private def box12112_14_gram379_run0 : Option (Grid 12) := box12112_14_gram379_run0Rows.map Grid.ofRows
private theorem box12112_14_gram379_run0_eq : (box12112_14_gram378_left.bind (run row12112Orientation.signs 3 0x918372639362)) = box12112_14_gram379_run0 := by decide +kernel

private theorem box12112_14_gram379_run : box12112_14_gram378_left.bind (run row12112Orientation.signs 3 0x918372639362) = box12112_14_gram379_run0 :=
  box12112_14_gram379_run0_eq

private def box12112_14_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram379_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram379_left : Option (Grid 12) := box12112_14_gram379_leftRows.map Grid.ofRows
private theorem box12112_14_gram379_left_eq : splitChild? row12112Orientation.signs box12112_14_gram379_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram379_left := by decide +kernel

private def box12112_14_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram379_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram379_right : Option (Grid 12) := box12112_14_gram379_rightRows.map Grid.ofRows
private theorem box12112_14_gram379_right_eq : splitChild? row12112Orientation.signs box12112_14_gram379_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram379_right := by decide +kernel

private def box12112_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram379_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632))).map Grid.toRows)
private def box12112_14_gram380_run0 : Option (Grid 12) := box12112_14_gram380_run0Rows.map Grid.ofRows
private theorem box12112_14_gram380_run0_eq : (box12112_14_gram379_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632)) = box12112_14_gram380_run0 := by decide +kernel

private theorem box12112_14_gram380_run : box12112_14_gram379_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632) = box12112_14_gram380_run0 :=
  box12112_14_gram380_run0_eq

def box12112_14_gram380 : Tree 12 := .close 6 0x829686328296927172838632
private theorem box12112_14_gram380_checked : box12112_14_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram380_run (by decide +kernel)

private def box12112_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram379_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132))).map Grid.toRows)
private def box12112_14_gram381_run0 : Option (Grid 12) := box12112_14_gram381_run0Rows.map Grid.ofRows
private theorem box12112_14_gram381_run0_eq : (box12112_14_gram379_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132)) = box12112_14_gram381_run0 := by decide +kernel

private theorem box12112_14_gram381_run : box12112_14_gram379_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132) = box12112_14_gram381_run0 :=
  box12112_14_gram381_run0_eq

private def box12112_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram381_run0 0 0 3 6 (-20754230249956) false).map Grid.toRows)
private def box12112_14_gram381_left : Option (Grid 12) := box12112_14_gram381_leftRows.map Grid.ofRows
private theorem box12112_14_gram381_left_eq : splitChild? row12112Orientation.signs box12112_14_gram381_run0 0 0 3 6 (-20754230249956) false = box12112_14_gram381_left := by decide +kernel

private def box12112_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram381_run0 0 0 3 6 (-20754230249956) true).map Grid.toRows)
private def box12112_14_gram381_right : Option (Grid 12) := box12112_14_gram381_rightRows.map Grid.ofRows
private theorem box12112_14_gram381_right_eq : splitChild? row12112Orientation.signs box12112_14_gram381_run0 0 0 3 6 (-20754230249956) true = box12112_14_gram381_right := by decide +kernel

private def box12112_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram381_left.bind (run row12112Orientation.signs 32 0x8654648354838491439143818461869090866194806391829082869064809286806390628491927186909286806391829062869092869063806393628690928690638063936286909286906380639362927190718690906391829362613092868063863265326032))).map Grid.toRows)
private def box12112_14_gram382_run0 : Option (Grid 12) := box12112_14_gram382_run0Rows.map Grid.ofRows
private theorem box12112_14_gram382_run0_eq : (box12112_14_gram381_left.bind (run row12112Orientation.signs 32 0x8654648354838491439143818461869090866194806391829082869064809286806390628491927186909286806391829062869092869063806393628690928690638063936286909286906380639362927190718690906391829362613092868063863265326032)) = box12112_14_gram382_run0 := by decide +kernel

private def box12112_14_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram382_run0.bind (run row12112Orientation.signs 20 0x86546483548384914391438184618690908661948063918290828690648092868063906284919271))).map Grid.toRows)
private def box12112_14_gram382_run32 : Option (Grid 12) := box12112_14_gram382_run32Rows.map Grid.ofRows
private theorem box12112_14_gram382_run32_eq : (box12112_14_gram382_run0.bind (run row12112Orientation.signs 20 0x86546483548384914391438184618690908661948063918290828690648092868063906284919271)) = box12112_14_gram382_run32 := by decide +kernel

private theorem box12112_14_gram382_run : box12112_14_gram381_left.bind (run row12112Orientation.signs 52 0x8654648354838491439143818461869090866194806391829082869064809286806390628491927186909286806391829062869092869063806393628690928690638063936286909286906380639362927190718690906391829362613092868063863265326032) = box12112_14_gram382_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x8654648354838491439143818461869090866194806391829082869064809286806390628491927186909286806391829062869092869063806393628690928690638063936286909286906380639362927190718690906391829362613092868063863265326032 box12112_14_gram382_run0_eq (box12112_14_gram382_run32_eq)

def box12112_14_gram382 : Tree 12 := .close 52 0x8654648354838491439143818461869090866194806391829082869064809286806390628491927186909286806391829062869092869063806393628690928690638063936286909286906380639362927190718690906391829362613092868063863265326032
private theorem box12112_14_gram382_checked : box12112_14_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram382_run (by decide +kernel)

private def box12112_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram381_right.bind (run row12112Orientation.signs 3 0x613260326130))).map Grid.toRows)
private def box12112_14_gram383_run0 : Option (Grid 12) := box12112_14_gram383_run0Rows.map Grid.ofRows
private theorem box12112_14_gram383_run0_eq : (box12112_14_gram381_right.bind (run row12112Orientation.signs 3 0x613260326130)) = box12112_14_gram383_run0 := by decide +kernel

private theorem box12112_14_gram383_run : box12112_14_gram381_right.bind (run row12112Orientation.signs 3 0x613260326130) = box12112_14_gram383_run0 :=
  box12112_14_gram383_run0_eq

private def box12112_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram383_run0 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram383_left : Option (Grid 12) := box12112_14_gram383_leftRows.map Grid.ofRows
private theorem box12112_14_gram383_left_eq : splitChild? row12112Orientation.signs box12112_14_gram383_run0 0 0 2 8 (-79087867400196) false = box12112_14_gram383_left := by decide +kernel

private def box12112_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram383_run0 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram383_right : Option (Grid 12) := box12112_14_gram383_rightRows.map Grid.ofRows
private theorem box12112_14_gram383_right_eq : splitChild? row12112Orientation.signs box12112_14_gram383_run0 0 0 2 8 (-79087867400196) true = box12112_14_gram383_right := by decide +kernel

private def box12112_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram383_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868692918290829072927190719286728371838063918286328132))).map Grid.toRows)
private def box12112_14_gram384_run0 : Option (Grid 12) := box12112_14_gram384_run0Rows.map Grid.ofRows
private theorem box12112_14_gram384_run0_eq : (box12112_14_gram383_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868692918290829072927190719286728371838063918286328132)) = box12112_14_gram384_run0 := by decide +kernel

private theorem box12112_14_gram384_run : box12112_14_gram383_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868692918290829072927190719286728371838063918286328132) = box12112_14_gram384_run0 :=
  box12112_14_gram384_run0_eq

def box12112_14_gram384 : Tree 12 := .close 19 0x8491846186906480619890868692918290829072927190719286728371838063918286328132
private theorem box12112_14_gram384_checked : box12112_14_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram384_run (by decide +kernel)

private def box12112_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram383_right.bind (run row12112Orientation.signs 10 0x9184849184616194918264809286806386328132))).map Grid.toRows)
private def box12112_14_gram385_run0 : Option (Grid 12) := box12112_14_gram385_run0Rows.map Grid.ofRows
private theorem box12112_14_gram385_run0_eq : (box12112_14_gram383_right.bind (run row12112Orientation.signs 10 0x9184849184616194918264809286806386328132)) = box12112_14_gram385_run0 := by decide +kernel

private theorem box12112_14_gram385_run : box12112_14_gram383_right.bind (run row12112Orientation.signs 10 0x9184849184616194918264809286806386328132) = box12112_14_gram385_run0 :=
  box12112_14_gram385_run0_eq

def box12112_14_gram385 : Tree 12 := .close 10 0x9184849184616194918264809286806386328132
private theorem box12112_14_gram385_checked : box12112_14_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram385_run (by decide +kernel)

def box12112_14_gram383 : Tree 12 := .split 3 0x613260326130 2 8 (-79087867400196) box12112_14_gram384 box12112_14_gram385
private theorem box12112_14_gram383_checked : box12112_14_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram383_run box12112_14_gram383_left_eq box12112_14_gram383_right_eq box12112_14_gram384_checked box12112_14_gram385_checked

def box12112_14_gram381 : Tree 12 := .split 10 0x9071867376327032927190217283718391828132 3 6 (-20754230249956) box12112_14_gram382 box12112_14_gram383
private theorem box12112_14_gram381_checked : box12112_14_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram381_run box12112_14_gram381_left_eq box12112_14_gram381_right_eq box12112_14_gram382_checked box12112_14_gram383_checked

def box12112_14_gram379 : Tree 12 := .split 3 0x918372639362 2 8 (-90676120585679) box12112_14_gram380 box12112_14_gram381
private theorem box12112_14_gram379_checked : box12112_14_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram379_run box12112_14_gram379_left_eq box12112_14_gram379_right_eq box12112_14_gram380_checked box12112_14_gram381_checked

private def box12112_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram378_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_14_gram386_run0 : Option (Grid 12) := box12112_14_gram386_run0Rows.map Grid.ofRows
private theorem box12112_14_gram386_run0_eq : (box12112_14_gram378_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_14_gram386_run0 := by decide +kernel

private theorem box12112_14_gram386_run : box12112_14_gram378_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_14_gram386_run0 :=
  box12112_14_gram386_run0_eq

private def box12112_14_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram386_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram386_left : Option (Grid 12) := box12112_14_gram386_leftRows.map Grid.ofRows
private theorem box12112_14_gram386_left_eq : splitChild? row12112Orientation.signs box12112_14_gram386_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram386_left := by decide +kernel

private def box12112_14_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram386_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram386_right : Option (Grid 12) := box12112_14_gram386_rightRows.map Grid.ofRows
private theorem box12112_14_gram386_right_eq : splitChild? row12112Orientation.signs box12112_14_gram386_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram386_right := by decide +kernel

private def box12112_14_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram386_left.bind (run row12112Orientation.signs 5 0x90219271728386328132))).map Grid.toRows)
private def box12112_14_gram387_run0 : Option (Grid 12) := box12112_14_gram387_run0Rows.map Grid.ofRows
private theorem box12112_14_gram387_run0_eq : (box12112_14_gram386_left.bind (run row12112Orientation.signs 5 0x90219271728386328132)) = box12112_14_gram387_run0 := by decide +kernel

private theorem box12112_14_gram387_run : box12112_14_gram386_left.bind (run row12112Orientation.signs 5 0x90219271728386328132) = box12112_14_gram387_run0 :=
  box12112_14_gram387_run0_eq

private def box12112_14_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram387_run0 0 0 3 6 (3152483866192) false).map Grid.toRows)
private def box12112_14_gram387_left : Option (Grid 12) := box12112_14_gram387_leftRows.map Grid.ofRows
private theorem box12112_14_gram387_left_eq : splitChild? row12112Orientation.signs box12112_14_gram387_run0 0 0 3 6 (3152483866192) false = box12112_14_gram387_left := by decide +kernel

private def box12112_14_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram387_run0 0 0 3 6 (3152483866192) true).map Grid.toRows)
private def box12112_14_gram387_right : Option (Grid 12) := box12112_14_gram387_rightRows.map Grid.ofRows
private theorem box12112_14_gram387_right_eq : splitChild? row12112Orientation.signs box12112_14_gram387_run0 0 0 3 6 (3152483866192) true = box12112_14_gram387_right := by decide +kernel

private def box12112_14_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram387_left.bind (run row12112Orientation.signs 32 0x632161306198609891838163806390829362905286909286906380639582936292719071869092869183718372638163806390718690706390717683918386739063706393628632763261326032))).map Grid.toRows)
private def box12112_14_gram388_run0 : Option (Grid 12) := box12112_14_gram388_run0Rows.map Grid.ofRows
private theorem box12112_14_gram388_run0_eq : (box12112_14_gram387_left.bind (run row12112Orientation.signs 32 0x632161306198609891838163806390829362905286909286906380639582936292719071869092869183718372638163806390718690706390717683918386739063706393628632763261326032)) = box12112_14_gram388_run0 := by decide +kernel

private def box12112_14_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram388_run0.bind (run row12112Orientation.signs 7 0x6321613061986098918381638063))).map Grid.toRows)
private def box12112_14_gram388_run32 : Option (Grid 12) := box12112_14_gram388_run32Rows.map Grid.ofRows
private theorem box12112_14_gram388_run32_eq : (box12112_14_gram388_run0.bind (run row12112Orientation.signs 7 0x6321613061986098918381638063)) = box12112_14_gram388_run32 := by decide +kernel

private theorem box12112_14_gram388_run : box12112_14_gram387_left.bind (run row12112Orientation.signs 39 0x632161306198609891838163806390829362905286909286906380639582936292719071869092869183718372638163806390718690706390717683918386739063706393628632763261326032) = box12112_14_gram388_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x632161306198609891838163806390829362905286909286906380639582936292719071869092869183718372638163806390718690706390717683918386739063706393628632763261326032 box12112_14_gram388_run0_eq (box12112_14_gram388_run32_eq)

def box12112_14_gram388 : Tree 12 := .close 39 0x632161306198609891838163806390829362905286909286906380639582936292719071869092869183718372638163806390718690706390717683918386739063706393628632763261326032
private theorem box12112_14_gram388_checked : box12112_14_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram388_run (by decide +kernel)

private def box12112_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram387_right.bind (run row12112Orientation.signs 14 0x76837263806386908063869090719063706376839183867393626032))).map Grid.toRows)
private def box12112_14_gram389_run0 : Option (Grid 12) := box12112_14_gram389_run0Rows.map Grid.ofRows
private theorem box12112_14_gram389_run0_eq : (box12112_14_gram387_right.bind (run row12112Orientation.signs 14 0x76837263806386908063869090719063706376839183867393626032)) = box12112_14_gram389_run0 := by decide +kernel

private theorem box12112_14_gram389_run : box12112_14_gram387_right.bind (run row12112Orientation.signs 14 0x76837263806386908063869090719063706376839183867393626032) = box12112_14_gram389_run0 :=
  box12112_14_gram389_run0_eq

private def box12112_14_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram389_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram389_left : Option (Grid 12) := box12112_14_gram389_leftRows.map Grid.ofRows
private theorem box12112_14_gram389_left_eq : splitChild? row12112Orientation.signs box12112_14_gram389_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram389_left := by decide +kernel

private def box12112_14_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram389_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram389_right : Option (Grid 12) := box12112_14_gram389_rightRows.map Grid.ofRows
private theorem box12112_14_gram389_right_eq : splitChild? row12112Orientation.signs box12112_14_gram389_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram389_right := by decide +kernel

private def box12112_14_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram389_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728386329271))).map Grid.toRows)
private def box12112_14_gram390_run0 : Option (Grid 12) := box12112_14_gram390_run0Rows.map Grid.ofRows
private theorem box12112_14_gram390_run0_eq : (box12112_14_gram389_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728386329271)) = box12112_14_gram390_run0 := by decide +kernel

private theorem box12112_14_gram390_run : box12112_14_gram389_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728386329271) = box12112_14_gram390_run0 :=
  box12112_14_gram390_run0_eq

def box12112_14_gram390 : Tree 12 := .close 9 0x986286329271869082969286728386329271
private theorem box12112_14_gram390_checked : box12112_14_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram390_run (by decide +kernel)

private def box12112_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram389_right.bind (run row12112Orientation.signs 32 0x61946481648061988491403186909183906380639362439186909286918393829362813292719071869092869183817390638063936271329271869092867283726380638690))).map Grid.toRows)
private def box12112_14_gram391_run0 : Option (Grid 12) := box12112_14_gram391_run0Rows.map Grid.ofRows
private theorem box12112_14_gram391_run0_eq : (box12112_14_gram389_right.bind (run row12112Orientation.signs 32 0x61946481648061988491403186909183906380639362439186909286918393829362813292719071869092869183817390638063936271329271869092867283726380638690)) = box12112_14_gram391_run0 := by decide +kernel

private def box12112_14_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram391_run0.bind (run row12112Orientation.signs 3 0x619464816480))).map Grid.toRows)
private def box12112_14_gram391_run32 : Option (Grid 12) := box12112_14_gram391_run32Rows.map Grid.ofRows
private theorem box12112_14_gram391_run32_eq : (box12112_14_gram391_run0.bind (run row12112Orientation.signs 3 0x619464816480)) = box12112_14_gram391_run32 := by decide +kernel

private theorem box12112_14_gram391_run : box12112_14_gram389_right.bind (run row12112Orientation.signs 35 0x61946481648061988491403186909183906380639362439186909286918393829362813292719071869092869183817390638063936271329271869092867283726380638690) = box12112_14_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x61946481648061988491403186909183906380639362439186909286918393829362813292719071869092869183817390638063936271329271869092867283726380638690 box12112_14_gram391_run0_eq (box12112_14_gram391_run32_eq)

def box12112_14_gram391 : Tree 12 := .close 35 0x61946481648061988491403186909183906380639362439186909286918393829362813292719071869092869183817390638063936271329271869092867283726380638690
private theorem box12112_14_gram391_checked : box12112_14_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram391_run (by decide +kernel)

def box12112_14_gram389 : Tree 12 := .split 14 0x76837263806386908063869090719063706376839183867393626032 2 8 (-102264373771162) box12112_14_gram390 box12112_14_gram391
private theorem box12112_14_gram389_checked : box12112_14_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram389_run box12112_14_gram389_left_eq box12112_14_gram389_right_eq box12112_14_gram390_checked box12112_14_gram391_checked

def box12112_14_gram387 : Tree 12 := .split 5 0x90219271728386328132 3 6 (3152483866192) box12112_14_gram388 box12112_14_gram389
private theorem box12112_14_gram387_checked : box12112_14_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram387_run box12112_14_gram387_left_eq box12112_14_gram387_right_eq box12112_14_gram388_checked box12112_14_gram389_checked

private def box12112_14_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram386_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b2767683863286737632728372818132))).map Grid.toRows)
private def box12112_14_gram392_run0 : Option (Grid 12) := box12112_14_gram392_run0Rows.map Grid.ofRows
private theorem box12112_14_gram392_run0_eq : (box12112_14_gram386_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b2767683863286737632728372818132)) = box12112_14_gram392_run0 := by decide +kernel

private theorem box12112_14_gram392_run : box12112_14_gram386_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b2767683863286737632728372818132) = box12112_14_gram392_run0 :=
  box12112_14_gram392_run0_eq

private def box12112_14_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram392_run0 0 0 3 6 (3152483866192) false).map Grid.toRows)
private def box12112_14_gram392_left : Option (Grid 12) := box12112_14_gram392_leftRows.map Grid.ofRows
private theorem box12112_14_gram392_left_eq : splitChild? row12112Orientation.signs box12112_14_gram392_run0 0 0 3 6 (3152483866192) false = box12112_14_gram392_left := by decide +kernel

private def box12112_14_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram392_run0 0 0 3 6 (3152483866192) true).map Grid.toRows)
private def box12112_14_gram392_right : Option (Grid 12) := box12112_14_gram392_rightRows.map Grid.ofRows
private theorem box12112_14_gram392_right_eq : splitChild? row12112Orientation.signs box12112_14_gram392_run0 0 0 3 6 (3152483866192) true = box12112_14_gram392_right := by decide +kernel

private def box12112_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram392_left.bind (run row12112Orientation.signs 8 0xb873b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_14_gram393_run0 : Option (Grid 12) := box12112_14_gram393_run0Rows.map Grid.ofRows
private theorem box12112_14_gram393_run0_eq : (box12112_14_gram392_left.bind (run row12112Orientation.signs 8 0xb873b263b372b263b372b263b372b263)) = box12112_14_gram393_run0 := by decide +kernel

private theorem box12112_14_gram393_run : box12112_14_gram392_left.bind (run row12112Orientation.signs 8 0xb873b263b372b263b372b263b372b263) = box12112_14_gram393_run0 :=
  box12112_14_gram393_run0_eq

private def box12112_14_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram393_run0 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram393_left : Option (Grid 12) := box12112_14_gram393_leftRows.map Grid.ofRows
private theorem box12112_14_gram393_left_eq : splitChild? row12112Orientation.signs box12112_14_gram393_run0 0 0 2 8 (-79087867400196) false = box12112_14_gram393_left := by decide +kernel

private def box12112_14_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram393_run0 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram393_right : Option (Grid 12) := box12112_14_gram393_rightRows.map Grid.ofRows
private theorem box12112_14_gram393_right_eq : splitChild? row12112Orientation.signs box12112_14_gram393_run0 0 0 2 8 (-79087867400196) true = box12112_14_gram393_right := by decide +kernel

private def box12112_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram393_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132))).map Grid.toRows)
private def box12112_14_gram394_run0 : Option (Grid 12) := box12112_14_gram394_run0Rows.map Grid.ofRows
private theorem box12112_14_gram394_run0_eq : (box12112_14_gram393_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132)) = box12112_14_gram394_run0 := by decide +kernel

private theorem box12112_14_gram394_run : box12112_14_gram393_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132) = box12112_14_gram394_run0 :=
  box12112_14_gram394_run0_eq

def box12112_14_gram394 : Tree 12 := .close 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132
private theorem box12112_14_gram394_checked : box12112_14_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram394_run (by decide +kernel)

private def box12112_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram393_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b38792867183b86365825382518286328132))).map Grid.toRows)
private def box12112_14_gram395_run0 : Option (Grid 12) := box12112_14_gram395_run0Rows.map Grid.ofRows
private theorem box12112_14_gram395_run0_eq : (box12112_14_gram393_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b38792867183b86365825382518286328132)) = box12112_14_gram395_run0 := by decide +kernel

private theorem box12112_14_gram395_run : box12112_14_gram393_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b38792867183b86365825382518286328132) = box12112_14_gram395_run0 :=
  box12112_14_gram395_run0_eq

def box12112_14_gram395 : Tree 12 := .close 14 0x21b7b1a5a194b5639182b38792867183b86365825382518286328132
private theorem box12112_14_gram395_checked : box12112_14_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram395_run (by decide +kernel)

def box12112_14_gram393 : Tree 12 := .split 8 0xb873b263b372b263b372b263b372b263 2 8 (-79087867400196) box12112_14_gram394 box12112_14_gram395
private theorem box12112_14_gram393_checked : box12112_14_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram393_run box12112_14_gram393_left_eq box12112_14_gram393_right_eq box12112_14_gram394_checked box12112_14_gram395_checked

private def box12112_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram392_right.bind (run row12112Orientation.signs 32 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132))).map Grid.toRows)
private def box12112_14_gram396_run0 : Option (Grid 12) := box12112_14_gram396_run0Rows.map Grid.ofRows
private theorem box12112_14_gram396_run0_eq : (box12112_14_gram392_right.bind (run row12112Orientation.signs 32 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132)) = box12112_14_gram396_run0 := by decide +kernel

private def box12112_14_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram396_run0.bind (run row12112Orientation.signs 9 0xb387b873b863b263b387b873b863b387b873))).map Grid.toRows)
private def box12112_14_gram396_run32 : Option (Grid 12) := box12112_14_gram396_run32Rows.map Grid.ofRows
private theorem box12112_14_gram396_run32_eq : (box12112_14_gram396_run0.bind (run row12112Orientation.signs 9 0xb387b873b863b263b387b873b863b387b873)) = box12112_14_gram396_run32 := by decide +kernel

private theorem box12112_14_gram396_run : box12112_14_gram392_right.bind (run row12112Orientation.signs 41 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132) = box12112_14_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132 box12112_14_gram396_run0_eq (box12112_14_gram396_run32_eq)

private def box12112_14_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram396_run32 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram396_left : Option (Grid 12) := box12112_14_gram396_leftRows.map Grid.ofRows
private theorem box12112_14_gram396_left_eq : splitChild? row12112Orientation.signs box12112_14_gram396_run32 0 0 2 8 (-79087867400196) false = box12112_14_gram396_left := by decide +kernel

private def box12112_14_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram396_run32 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram396_right : Option (Grid 12) := box12112_14_gram396_rightRows.map Grid.ofRows
private theorem box12112_14_gram396_right_eq : splitChild? row12112Orientation.signs box12112_14_gram396_run32 0 0 2 8 (-79087867400196) true = box12112_14_gram396_right := by decide +kernel

private def box12112_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram396_left.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152b132a2b15461a25151bab387b1a5b873b563b263a182b372b172a251b821b321a8b5b1a5a19472837183b563b26365825382918251828632b1328132))).map Grid.toRows)
private def box12112_14_gram397_run0 : Option (Grid 12) := box12112_14_gram397_run0Rows.map Grid.ofRows
private theorem box12112_14_gram397_run0_eq : (box12112_14_gram396_left.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152b132a2b15461a25151bab387b1a5b873b563b263a182b372b172a251b821b321a8b5b1a5a19472837183b563b26365825382918251828632b1328132)) = box12112_14_gram397_run0 := by decide +kernel

private def box12112_14_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram397_run0.bind (run row12112Orientation.signs 2 0xa154a1b2))).map Grid.toRows)
private def box12112_14_gram397_run32 : Option (Grid 12) := box12112_14_gram397_run32Rows.map Grid.ofRows
private theorem box12112_14_gram397_run32_eq : (box12112_14_gram397_run0.bind (run row12112Orientation.signs 2 0xa154a1b2)) = box12112_14_gram397_run32 := by decide +kernel

private theorem box12112_14_gram397_run : box12112_14_gram396_left.bind (run row12112Orientation.signs 34 0xa154a1b2b1a2a152b132a2b15461a25151bab387b1a5b873b563b263a182b372b172a251b821b321a8b5b1a5a19472837183b563b26365825382918251828632b1328132) = box12112_14_gram397_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa154a1b2b1a2a152b132a2b15461a25151bab387b1a5b873b563b263a182b372b172a251b821b321a8b5b1a5a19472837183b563b26365825382918251828632b1328132 box12112_14_gram397_run0_eq (box12112_14_gram397_run32_eq)

def box12112_14_gram397 : Tree 12 := .close 34 0xa154a1b2b1a2a152b132a2b15461a25151bab387b1a5b873b563b263a182b372b172a251b821b321a8b5b1a5a19472837183b563b26365825382918251828632b1328132
private theorem box12112_14_gram397_checked : box12112_14_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram397_run (by decide +kernel)

private def box12112_14_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram396_right.bind (run row12112Orientation.signs 9 0x619491849182846164808063608286328132))).map Grid.toRows)
private def box12112_14_gram398_run0 : Option (Grid 12) := box12112_14_gram398_run0Rows.map Grid.ofRows
private theorem box12112_14_gram398_run0_eq : (box12112_14_gram396_right.bind (run row12112Orientation.signs 9 0x619491849182846164808063608286328132)) = box12112_14_gram398_run0 := by decide +kernel

private theorem box12112_14_gram398_run : box12112_14_gram396_right.bind (run row12112Orientation.signs 9 0x619491849182846164808063608286328132) = box12112_14_gram398_run0 :=
  box12112_14_gram398_run0_eq

def box12112_14_gram398 : Tree 12 := .close 9 0x619491849182846164808063608286328132
private theorem box12112_14_gram398_checked : box12112_14_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram398_run (by decide +kernel)

def box12112_14_gram396 : Tree 12 := .split 41 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132 2 8 (-79087867400196) box12112_14_gram397 box12112_14_gram398
private theorem box12112_14_gram396_checked : box12112_14_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram396_run box12112_14_gram396_left_eq box12112_14_gram396_right_eq box12112_14_gram397_checked box12112_14_gram398_checked

def box12112_14_gram392 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b2767683863286737632728372818132 3 6 (3152483866192) box12112_14_gram393 box12112_14_gram396
private theorem box12112_14_gram392_checked : box12112_14_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram392_run box12112_14_gram392_left_eq box12112_14_gram392_right_eq box12112_14_gram393_checked box12112_14_gram396_checked

def box12112_14_gram386 : Tree 12 := .split 2 0xb1626130 2 8 (-90676120585679) box12112_14_gram387 box12112_14_gram392
private theorem box12112_14_gram386_checked : box12112_14_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram386_run box12112_14_gram386_left_eq box12112_14_gram386_right_eq box12112_14_gram387_checked box12112_14_gram392_checked

def box12112_14_gram378 : Tree 12 := .split 3 0x927172838132 3 6 (-8800873191882) box12112_14_gram379 box12112_14_gram386
private theorem box12112_14_gram378_checked : box12112_14_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram378_run box12112_14_gram378_left_eq box12112_14_gram378_right_eq box12112_14_gram379_checked box12112_14_gram386_checked

private def box12112_14_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram377_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_14_gram399_run0 : Option (Grid 12) := box12112_14_gram399_run0Rows.map Grid.ofRows
private theorem box12112_14_gram399_run0_eq : (box12112_14_gram377_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_14_gram399_run0 := by decide +kernel

private theorem box12112_14_gram399_run : box12112_14_gram377_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_14_gram399_run0 :=
  box12112_14_gram399_run0_eq

def box12112_14_gram399 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_14_gram399_checked : box12112_14_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram399_run (by decide +kernel)

def box12112_14_gram377 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-67499614214713) box12112_14_gram378 box12112_14_gram399
private theorem box12112_14_gram377_checked : box12112_14_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram377_run box12112_14_gram377_left_eq box12112_14_gram377_right_eq box12112_14_gram378_checked box12112_14_gram399_checked

def box12112_14_gram367 : Tree 12 := .split 12 0x213042103210213032102130321021303210213032102130 3 6 (-32707587308029) box12112_14_gram368 box12112_14_gram377
theorem box12112_14_gram367_checked : box12112_14_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram367_run box12112_14_gram367_left_eq box12112_14_gram367_right_eq box12112_14_gram368_checked box12112_14_gram377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
