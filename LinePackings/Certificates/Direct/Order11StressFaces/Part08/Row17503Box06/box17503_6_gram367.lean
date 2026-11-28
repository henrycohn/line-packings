module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram367_run : box17503_6_gram366_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram366_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram366_left

private def box17503_6_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram366_left 0 0 8 10 (-146347924167766) false).map Grid.toRows)
private def box17503_6_gram367_left : Option (Grid 11) := box17503_6_gram367_leftRows.map Grid.ofRows
private theorem box17503_6_gram367_left_eq : splitChild? row17503Orientation.signs box17503_6_gram366_left 0 0 8 10 (-146347924167766) false = box17503_6_gram367_left := by decide +kernel

private def box17503_6_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram366_left 0 0 8 10 (-146347924167766) true).map Grid.toRows)
private def box17503_6_gram367_right : Option (Grid 11) := box17503_6_gram367_rightRows.map Grid.ofRows
private theorem box17503_6_gram367_right_eq : splitChild? row17503Orientation.signs box17503_6_gram366_left 0 0 8 10 (-146347924167766) true = box17503_6_gram367_right := by decide +kernel

private def box17503_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram367_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_6_gram368_run0 : Option (Grid 11) := box17503_6_gram368_run0Rows.map Grid.ofRows
private theorem box17503_6_gram368_run0_eq : (box17503_6_gram367_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_6_gram368_run0 := by decide +kernel

private theorem box17503_6_gram368_run : box17503_6_gram367_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_6_gram368_run0 :=
  box17503_6_gram368_run0_eq

private def box17503_6_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram368_run0 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram368_left : Option (Grid 11) := box17503_6_gram368_leftRows.map Grid.ofRows
private theorem box17503_6_gram368_left_eq : splitChild? row17503Orientation.signs box17503_6_gram368_run0 0 0 1 8 (49364742922310) false = box17503_6_gram368_left := by decide +kernel

private def box17503_6_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram368_run0 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram368_right : Option (Grid 11) := box17503_6_gram368_rightRows.map Grid.ofRows
private theorem box17503_6_gram368_right_eq : splitChild? row17503Orientation.signs box17503_6_gram368_run0 0 0 1 8 (49364742922310) true = box17503_6_gram368_right := by decide +kernel

private def box17503_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram368_left.bind (run row17503Orientation.signs 3 0x867187312180))).map Grid.toRows)
private def box17503_6_gram369_run0 : Option (Grid 11) := box17503_6_gram369_run0Rows.map Grid.ofRows
private theorem box17503_6_gram369_run0_eq : (box17503_6_gram368_left.bind (run row17503Orientation.signs 3 0x867187312180)) = box17503_6_gram369_run0 := by decide +kernel

private theorem box17503_6_gram369_run : box17503_6_gram368_left.bind (run row17503Orientation.signs 3 0x867187312180) = box17503_6_gram369_run0 :=
  box17503_6_gram369_run0_eq

private def box17503_6_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram369_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram369_left : Option (Grid 11) := box17503_6_gram369_leftRows.map Grid.ofRows
private theorem box17503_6_gram369_left_eq : splitChild? row17503Orientation.signs box17503_6_gram369_run0 0 0 1 10 (120908491555488) false = box17503_6_gram369_left := by decide +kernel

private def box17503_6_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram369_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram369_right : Option (Grid 11) := box17503_6_gram369_rightRows.map Grid.ofRows
private theorem box17503_6_gram369_right_eq : splitChild? row17503Orientation.signs box17503_6_gram369_run0 0 0 1 10 (120908491555488) true = box17503_6_gram369_right := by decide +kernel

private def box17503_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram369_left.bind (run row17503Orientation.signs 8 0x92a49062428092a44281a98042a1a041904142106084408184a1))).map Grid.toRows)
private def box17503_6_gram370_run0 : Option (Grid 11) := box17503_6_gram370_run0Rows.map Grid.ofRows
private theorem box17503_6_gram370_run0_eq : (box17503_6_gram369_left.bind (run row17503Orientation.signs 8 0x92a49062428092a44281a98042a1a041904142106084408184a1)) = box17503_6_gram370_run0 := by decide +kernel

private def box17503_6_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram370_run0.bind (run row17503Orientation.signs 5 0x92a49062428092a44281))).map Grid.toRows)
private def box17503_6_gram370_run8 : Option (Grid 11) := box17503_6_gram370_run8Rows.map Grid.ofRows
private theorem box17503_6_gram370_run8_eq : (box17503_6_gram370_run0.bind (run row17503Orientation.signs 5 0x92a49062428092a44281)) = box17503_6_gram370_run8 := by decide +kernel

private theorem box17503_6_gram370_run : box17503_6_gram369_left.bind (run row17503Orientation.signs 13 0x92a49062428092a44281a98042a1a041904142106084408184a1) = box17503_6_gram370_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92a49062428092a44281a98042a1a041904142106084408184a1 box17503_6_gram370_run0_eq (box17503_6_gram370_run8_eq)

private def box17503_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram370_run8 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram370_left : Option (Grid 11) := box17503_6_gram370_leftRows.map Grid.ofRows
private theorem box17503_6_gram370_left_eq : splitChild? row17503Orientation.signs box17503_6_gram370_run8 0 0 8 10 (-171787356780043) false = box17503_6_gram370_left := by decide +kernel

private def box17503_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram370_run8 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram370_right : Option (Grid 11) := box17503_6_gram370_rightRows.map Grid.ofRows
private theorem box17503_6_gram370_right_eq : splitChild? row17503Orientation.signs box17503_6_gram370_run8 0 0 8 10 (-171787356780043) true = box17503_6_gram370_right := by decide +kernel

private def box17503_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram370_left.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280642092a4608490624281408184a0a980))).map Grid.toRows)
private def box17503_6_gram371_run0 : Option (Grid 11) := box17503_6_gram371_run0Rows.map Grid.ofRows
private theorem box17503_6_gram371_run0_eq : (box17503_6_gram370_left.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280642092a4608490624281408184a0a980)) = box17503_6_gram371_run0 := by decide +kernel

private def box17503_6_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram371_run0.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280))).map Grid.toRows)
private def box17503_6_gram371_run8 : Option (Grid 11) := box17503_6_gram371_run8Rows.map Grid.ofRows
private theorem box17503_6_gram371_run8_eq : (box17503_6_gram371_run0.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280)) = box17503_6_gram371_run8 := by decide +kernel

private def box17503_6_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram371_run8.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a4))).map Grid.toRows)
private def box17503_6_gram371_run16 : Option (Grid 11) := box17503_6_gram371_run16Rows.map Grid.ofRows
private theorem box17503_6_gram371_run16_eq : (box17503_6_gram371_run8.bind (run row17503Orientation.signs 8 0x8420429682a592a4408184a04280a940a2406420429692a4)) = box17503_6_gram371_run16 := by decide +kernel

private def box17503_6_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram371_run16.bind (run row17503Orientation.signs 4 0x8420429682a592a4))).map Grid.toRows)
private def box17503_6_gram371_run24 : Option (Grid 11) := box17503_6_gram371_run24Rows.map Grid.ofRows
private theorem box17503_6_gram371_run24_eq : (box17503_6_gram371_run16.bind (run row17503Orientation.signs 4 0x8420429682a592a4)) = box17503_6_gram371_run24 := by decide +kernel

private theorem box17503_6_gram371_run : box17503_6_gram370_left.bind (run row17503Orientation.signs 28 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280642092a4608490624281408184a0a980) = box17503_6_gram371_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280642092a4608490624281408184a0a980 box17503_6_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280 box17503_6_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8420429682a592a4408184a04280a940a2406420429692a4 box17503_6_gram371_run16_eq (box17503_6_gram371_run24_eq)))

def box17503_6_gram371 : Tree 11 := .close 28 0x8420429682a592a4408184a04280a940a2406420429692a460849062a0814081a04184a0a9804280642092a4608490624281408184a0a980
private theorem box17503_6_gram371_checked : box17503_6_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram370_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram371_run (by decide +kernel)

private def box17503_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram370_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_6_gram372_run0 : Option (Grid 11) := box17503_6_gram372_run0Rows.map Grid.ofRows
private theorem box17503_6_gram372_run0_eq : (box17503_6_gram370_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_6_gram372_run0 := by decide +kernel

private theorem box17503_6_gram372_run : box17503_6_gram370_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_6_gram372_run0 :=
  box17503_6_gram372_run0_eq

def box17503_6_gram372 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_6_gram372_checked : box17503_6_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram370_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram372_run (by decide +kernel)

def box17503_6_gram370 : Tree 11 := .split 13 0x92a49062428092a44281a98042a1a041904142106084408184a1 8 10 (-171787356780043) box17503_6_gram371 box17503_6_gram372
private theorem box17503_6_gram370_checked : box17503_6_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram369_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram370_run box17503_6_gram370_left_eq box17503_6_gram370_right_eq box17503_6_gram371_checked box17503_6_gram372_checked

private def box17503_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram369_right.bind (run row17503Orientation.signs 6 0xa980a0419041408191a484a1))).map Grid.toRows)
private def box17503_6_gram373_run0 : Option (Grid 11) := box17503_6_gram373_run0Rows.map Grid.ofRows
private theorem box17503_6_gram373_run0_eq : (box17503_6_gram369_right.bind (run row17503Orientation.signs 6 0xa980a0419041408191a484a1)) = box17503_6_gram373_run0 := by decide +kernel

private theorem box17503_6_gram373_run : box17503_6_gram369_right.bind (run row17503Orientation.signs 6 0xa980a0419041408191a484a1) = box17503_6_gram373_run0 :=
  box17503_6_gram373_run0_eq

private def box17503_6_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram373_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram373_left : Option (Grid 11) := box17503_6_gram373_leftRows.map Grid.ofRows
private theorem box17503_6_gram373_left_eq : splitChild? row17503Orientation.signs box17503_6_gram373_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram373_left := by decide +kernel

private def box17503_6_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram373_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram373_right : Option (Grid 11) := box17503_6_gram373_rightRows.map Grid.ofRows
private theorem box17503_6_gram373_right_eq : splitChild? row17503Orientation.signs box17503_6_gram373_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram373_right := by decide +kernel

private def box17503_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram373_left.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a980428042814081a041904184a042106084408184a0))).map Grid.toRows)
private def box17503_6_gram374_run0 : Option (Grid 11) := box17503_6_gram374_run0Rows.map Grid.ofRows
private theorem box17503_6_gram374_run0_eq : (box17503_6_gram373_left.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a980428042814081a041904184a042106084408184a0)) = box17503_6_gram374_run0 := by decide +kernel

private def box17503_6_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram374_run0.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a98042804281))).map Grid.toRows)
private def box17503_6_gram374_run8 : Option (Grid 11) := box17503_6_gram374_run8Rows.map Grid.ofRows
private theorem box17503_6_gram374_run8_eq : (box17503_6_gram374_run0.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a98042804281)) = box17503_6_gram374_run8 := by decide +kernel

private def box17503_6_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram374_run8.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0))).map Grid.toRows)
private def box17503_6_gram374_run16 : Option (Grid 11) := box17503_6_gram374_run16Rows.map Grid.ofRows
private theorem box17503_6_gram374_run16_eq : (box17503_6_gram374_run8.bind (run row17503Orientation.signs 8 0x429664829281867182406420429692a46194408184a0)) = box17503_6_gram374_run16 := by decide +kernel

private def box17503_6_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram374_run16.bind (run row17503Orientation.signs 3 0x429664829281))).map Grid.toRows)
private def box17503_6_gram374_run24 : Option (Grid 11) := box17503_6_gram374_run24Rows.map Grid.ofRows
private theorem box17503_6_gram374_run24_eq : (box17503_6_gram374_run16.bind (run row17503Orientation.signs 3 0x429664829281)) = box17503_6_gram374_run24 := by decide +kernel

private theorem box17503_6_gram374_run : box17503_6_gram373_left.bind (run row17503Orientation.signs 27 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a980428042814081a041904184a042106084408184a0) = box17503_6_gram374_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a980428042814081a041904184a042106084408184a0 box17503_6_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a98042804281 box17503_6_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429664829281867182406420429692a46194408184a0 box17503_6_gram374_run16_eq (box17503_6_gram374_run24_eq)))

def box17503_6_gram374 : Tree 11 := .close 27 0x429664829281867182406420429692a46194408184a0428064204081a04184a0a980428042814081a041904184a042106084408184a0
private theorem box17503_6_gram374_checked : box17503_6_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram373_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram374_run (by decide +kernel)

private def box17503_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram373_right.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_6_gram375_run0 : Option (Grid 11) := box17503_6_gram375_run0Rows.map Grid.ofRows
private theorem box17503_6_gram375_run0_eq : (box17503_6_gram373_right.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_6_gram375_run0 := by decide +kernel

private theorem box17503_6_gram375_run : box17503_6_gram373_right.bind (run row17503Orientation.signs 1 0x92a1) = box17503_6_gram375_run0 :=
  box17503_6_gram375_run0_eq

private def box17503_6_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram375_run0 0 0 1 8 (24721068510642) false).map Grid.toRows)
private def box17503_6_gram375_left : Option (Grid 11) := box17503_6_gram375_leftRows.map Grid.ofRows
private theorem box17503_6_gram375_left_eq : splitChild? row17503Orientation.signs box17503_6_gram375_run0 0 0 1 8 (24721068510642) false = box17503_6_gram375_left := by decide +kernel

private def box17503_6_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram375_run0 0 0 1 8 (24721068510642) true).map Grid.toRows)
private def box17503_6_gram375_right : Option (Grid 11) := box17503_6_gram375_rightRows.map Grid.ofRows
private theorem box17503_6_gram375_right_eq : splitChild? row17503Orientation.signs box17503_6_gram375_run0 0 0 1 8 (24721068510642) true = box17503_6_gram375_right := by decide +kernel

private def box17503_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram375_left.bind (run row17503Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box17503_6_gram376_run0 : Option (Grid 11) := box17503_6_gram376_run0Rows.map Grid.ofRows
private theorem box17503_6_gram376_run0_eq : (box17503_6_gram375_left.bind (run row17503Orientation.signs 3 0x81a787a18731)) = box17503_6_gram376_run0 := by decide +kernel

private theorem box17503_6_gram376_run : box17503_6_gram375_left.bind (run row17503Orientation.signs 3 0x81a787a18731) = box17503_6_gram376_run0 :=
  box17503_6_gram376_run0_eq

def box17503_6_gram376 : Tree 11 := .close 3 0x81a787a18731
private theorem box17503_6_gram376_checked : box17503_6_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram376_run (by decide +kernel)

private def box17503_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram375_right.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a882a5a285918482549062605292814281408184a0421050a86084a08140818031))).map Grid.toRows)
private def box17503_6_gram377_run0 : Option (Grid 11) := box17503_6_gram377_run0Rows.map Grid.ofRows
private theorem box17503_6_gram377_run0_eq : (box17503_6_gram375_right.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a882a5a285918482549062605292814281408184a0421050a86084a08140818031)) = box17503_6_gram377_run0 := by decide +kernel

private def box17503_6_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram377_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a882a5a285918482549062605292814281))).map Grid.toRows)
private def box17503_6_gram377_run8 : Option (Grid 11) := box17503_6_gram377_run8Rows.map Grid.ofRows
private theorem box17503_6_gram377_run8_eq : (box17503_6_gram377_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a940821021a882a5a285918482549062605292814281)) = box17503_6_gram377_run8 := by decide +kernel

private def box17503_6_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram377_run8.bind (run row17503Orientation.signs 6 0xa921a2802180a940821021a8))).map Grid.toRows)
private def box17503_6_gram377_run16 : Option (Grid 11) := box17503_6_gram377_run16Rows.map Grid.ofRows
private theorem box17503_6_gram377_run16_eq : (box17503_6_gram377_run8.bind (run row17503Orientation.signs 6 0xa921a2802180a940821021a8)) = box17503_6_gram377_run16 := by decide +kernel

private theorem box17503_6_gram377_run : box17503_6_gram375_right.bind (run row17503Orientation.signs 22 0xa921a2802180a940821021a882a5a285918482549062605292814281408184a0421050a86084a08140818031) = box17503_6_gram377_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa921a2802180a940821021a882a5a285918482549062605292814281408184a0421050a86084a08140818031 box17503_6_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a2802180a940821021a882a5a285918482549062605292814281 box17503_6_gram377_run8_eq (box17503_6_gram377_run16_eq))

def box17503_6_gram377 : Tree 11 := .close 22 0xa921a2802180a940821021a882a5a285918482549062605292814281408184a0421050a86084a08140818031
private theorem box17503_6_gram377_checked : box17503_6_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram375_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram377_run (by decide +kernel)

def box17503_6_gram375 : Tree 11 := .split 1 0x92a1 1 8 (24721068510642) box17503_6_gram376 box17503_6_gram377
private theorem box17503_6_gram375_checked : box17503_6_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram373_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram375_run box17503_6_gram375_left_eq box17503_6_gram375_right_eq box17503_6_gram376_checked box17503_6_gram377_checked

def box17503_6_gram373 : Tree 11 := .split 6 0xa980a0419041408191a484a1 8 10 (-171787356780043) box17503_6_gram374 box17503_6_gram375
private theorem box17503_6_gram373_checked : box17503_6_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram369_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram373_run box17503_6_gram373_left_eq box17503_6_gram373_right_eq box17503_6_gram374_checked box17503_6_gram375_checked

def box17503_6_gram369 : Tree 11 := .split 3 0x867187312180 1 10 (120908491555488) box17503_6_gram370 box17503_6_gram373
private theorem box17503_6_gram369_checked : box17503_6_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram368_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram369_run box17503_6_gram369_left_eq box17503_6_gram369_right_eq box17503_6_gram370_checked box17503_6_gram373_checked

private def box17503_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram368_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_6_gram378_run0 : Option (Grid 11) := box17503_6_gram378_run0Rows.map Grid.ofRows
private theorem box17503_6_gram378_run0_eq : (box17503_6_gram368_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_6_gram378_run0 := by decide +kernel

private theorem box17503_6_gram378_run : box17503_6_gram368_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_6_gram378_run0 :=
  box17503_6_gram378_run0_eq

private def box17503_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram378_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram378_left : Option (Grid 11) := box17503_6_gram378_leftRows.map Grid.ofRows
private theorem box17503_6_gram378_left_eq : splitChild? row17503Orientation.signs box17503_6_gram378_run0 0 0 1 10 (120908491555488) false = box17503_6_gram378_left := by decide +kernel

private def box17503_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram378_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram378_right : Option (Grid 11) := box17503_6_gram378_rightRows.map Grid.ofRows
private theorem box17503_6_gram378_right_eq : splitChild? row17503Orientation.signs box17503_6_gram378_run0 0 0 1 10 (120908491555488) true = box17503_6_gram378_right := by decide +kernel

private def box17503_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram378_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1))).map Grid.toRows)
private def box17503_6_gram379_run0 : Option (Grid 11) := box17503_6_gram379_run0Rows.map Grid.ofRows
private theorem box17503_6_gram379_run0_eq : (box17503_6_gram378_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1)) = box17503_6_gram379_run0 := by decide +kernel

private theorem box17503_6_gram379_run : box17503_6_gram378_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1) = box17503_6_gram379_run0 :=
  box17503_6_gram379_run0_eq

private def box17503_6_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram379_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram379_left : Option (Grid 11) := box17503_6_gram379_leftRows.map Grid.ofRows
private theorem box17503_6_gram379_left_eq : splitChild? row17503Orientation.signs box17503_6_gram379_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram379_left := by decide +kernel

private def box17503_6_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram379_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram379_right : Option (Grid 11) := box17503_6_gram379_rightRows.map Grid.ofRows
private theorem box17503_6_gram379_right_eq : splitChild? row17503Orientation.signs box17503_6_gram379_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram379_right := by decide +kernel

private def box17503_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram379_left.bind (run row17503Orientation.signs 6 0x4280a041904184a0408184a0))).map Grid.toRows)
private def box17503_6_gram380_run0 : Option (Grid 11) := box17503_6_gram380_run0Rows.map Grid.ofRows
private theorem box17503_6_gram380_run0_eq : (box17503_6_gram379_left.bind (run row17503Orientation.signs 6 0x4280a041904184a0408184a0)) = box17503_6_gram380_run0 := by decide +kernel

private theorem box17503_6_gram380_run : box17503_6_gram379_left.bind (run row17503Orientation.signs 6 0x4280a041904184a0408184a0) = box17503_6_gram380_run0 :=
  box17503_6_gram380_run0_eq

private def box17503_6_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram380_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram380_left : Option (Grid 11) := box17503_6_gram380_leftRows.map Grid.ofRows
private theorem box17503_6_gram380_left_eq : splitChild? row17503Orientation.signs box17503_6_gram380_run0 0 0 1 8 (74008417333978) false = box17503_6_gram380_left := by decide +kernel

private def box17503_6_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram380_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram380_right : Option (Grid 11) := box17503_6_gram380_rightRows.map Grid.ofRows
private theorem box17503_6_gram380_right_eq : splitChild? row17503Orientation.signs box17503_6_gram380_run0 0 0 1 8 (74008417333978) true = box17503_6_gram380_right := by decide +kernel

private def box17503_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram380_left.bind (run row17503Orientation.signs 8 0x427672a1a28142802180824064207296429682a5a28592a482546052a9804280642050a8908484a174a17481a08140818031))).map Grid.toRows)
private def box17503_6_gram381_run0 : Option (Grid 11) := box17503_6_gram381_run0Rows.map Grid.ofRows
private theorem box17503_6_gram381_run0_eq : (box17503_6_gram380_left.bind (run row17503Orientation.signs 8 0x427672a1a28142802180824064207296429682a5a28592a482546052a9804280642050a8908484a174a17481a08140818031)) = box17503_6_gram381_run0 := by decide +kernel

private def box17503_6_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram381_run0.bind (run row17503Orientation.signs 8 0x427672a1a28142802180824064207296429682a5a28592a482546052a98042806420))).map Grid.toRows)
private def box17503_6_gram381_run8 : Option (Grid 11) := box17503_6_gram381_run8Rows.map Grid.ofRows
private theorem box17503_6_gram381_run8_eq : (box17503_6_gram381_run0.bind (run row17503Orientation.signs 8 0x427672a1a28142802180824064207296429682a5a28592a482546052a98042806420)) = box17503_6_gram381_run8 := by decide +kernel

private def box17503_6_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram381_run8.bind (run row17503Orientation.signs 8 0x427672a1a281428021808240642072964296))).map Grid.toRows)
private def box17503_6_gram381_run16 : Option (Grid 11) := box17503_6_gram381_run16Rows.map Grid.ofRows
private theorem box17503_6_gram381_run16_eq : (box17503_6_gram381_run8.bind (run row17503Orientation.signs 8 0x427672a1a281428021808240642072964296)) = box17503_6_gram381_run16 := by decide +kernel

private def box17503_6_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram381_run16.bind (run row17503Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17503_6_gram381_run24 : Option (Grid 11) := box17503_6_gram381_run24Rows.map Grid.ofRows
private theorem box17503_6_gram381_run24_eq : (box17503_6_gram381_run16.bind (run row17503Orientation.signs 1 0x4276)) = box17503_6_gram381_run24 := by decide +kernel

private theorem box17503_6_gram381_run : box17503_6_gram380_left.bind (run row17503Orientation.signs 25 0x427672a1a28142802180824064207296429682a5a28592a482546052a9804280642050a8908484a174a17481a08140818031) = box17503_6_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x427672a1a28142802180824064207296429682a5a28592a482546052a9804280642050a8908484a174a17481a08140818031 box17503_6_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x427672a1a28142802180824064207296429682a5a28592a482546052a98042806420 box17503_6_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x427672a1a281428021808240642072964296 box17503_6_gram381_run16_eq (box17503_6_gram381_run24_eq)))

def box17503_6_gram381 : Tree 11 := .close 25 0x427672a1a28142802180824064207296429682a5a28592a482546052a9804280642050a8908484a174a17481a08140818031
private theorem box17503_6_gram381_checked : box17503_6_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram381_run (by decide +kernel)

private def box17503_6_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram380_right.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5a285908474a17481a081408182318031))).map Grid.toRows)
private def box17503_6_gram382_run0 : Option (Grid 11) := box17503_6_gram382_run0Rows.map Grid.ofRows
private theorem box17503_6_gram382_run0_eq : (box17503_6_gram380_right.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5a285908474a17481a081408182318031)) = box17503_6_gram382_run0 := by decide +kernel

private def box17503_6_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram382_run0.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5))).map Grid.toRows)
private def box17503_6_gram382_run8 : Option (Grid 11) := box17503_6_gram382_run8Rows.map Grid.ofRows
private theorem box17503_6_gram382_run8_eq : (box17503_6_gram382_run0.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5)) = box17503_6_gram382_run8 := by decide +kernel

private def box17503_6_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram382_run8.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a2))).map Grid.toRows)
private def box17503_6_gram382_run16 : Option (Grid 11) := box17503_6_gram382_run16Rows.map Grid.ofRows
private theorem box17503_6_gram382_run16_eq : (box17503_6_gram382_run8.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a2)) = box17503_6_gram382_run16 := by decide +kernel

private def box17503_6_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram382_run16.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231))).map Grid.toRows)
private def box17503_6_gram382_run24 : Option (Grid 11) := box17503_6_gram382_run24Rows.map Grid.ofRows
private theorem box17503_6_gram382_run24_eq : (box17503_6_gram382_run16.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231)) = box17503_6_gram382_run24 := by decide +kernel

private def box17503_6_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram382_run24.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a285))).map Grid.toRows)
private def box17503_6_gram382_run32 : Option (Grid 11) := box17503_6_gram382_run32Rows.map Grid.ofRows
private theorem box17503_6_gram382_run32_eq : (box17503_6_gram382_run24.bind (run row17503Orientation.signs 8 0x9862864292a1867187214280218082408420642061207296427682a5a285)) = box17503_6_gram382_run32 := by decide +kernel

private def box17503_6_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram382_run32.bind (run row17503Orientation.signs 7 0x9862864292a18671872142802180))).map Grid.toRows)
private def box17503_6_gram382_run40 : Option (Grid 11) := box17503_6_gram382_run40Rows.map Grid.ofRows
private theorem box17503_6_gram382_run40_eq : (box17503_6_gram382_run32.bind (run row17503Orientation.signs 7 0x9862864292a18671872142802180)) = box17503_6_gram382_run40 := by decide +kernel

private theorem box17503_6_gram382_run : box17503_6_gram380_right.bind (run row17503Orientation.signs 47 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5a285908474a17481a081408182318031) = box17503_6_gram382_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5a285908474a17481a081408182318031 box17503_6_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5 box17503_6_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a2 box17503_6_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231 box17503_6_gram382_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9862864292a1867187214280218082408420642061207296427682a5a285 box17503_6_gram382_run32_eq (box17503_6_gram382_run40_eq)))))

def box17503_6_gram382 : Tree 11 := .close 47 0x9862864292a1867187214280218082408420642061207296427682a5a2856194608491a28692976292a172a18231a980218064203210729682a5a28591a292a190a18231a9804280218091a882a5a285908474a17481a081408182318031
private theorem box17503_6_gram382_checked : box17503_6_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram380_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram382_run (by decide +kernel)

def box17503_6_gram380 : Tree 11 := .split 6 0x4280a041904184a0408184a0 1 8 (74008417333978) box17503_6_gram381 box17503_6_gram382
private theorem box17503_6_gram380_checked : box17503_6_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram379_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram380_run box17503_6_gram380_left_eq box17503_6_gram380_right_eq box17503_6_gram381_checked box17503_6_gram382_checked

private theorem box17503_6_gram383_run : box17503_6_gram379_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram379_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram379_right

private def box17503_6_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram379_right 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram383_left : Option (Grid 11) := box17503_6_gram383_leftRows.map Grid.ofRows
private theorem box17503_6_gram383_left_eq : splitChild? row17503Orientation.signs box17503_6_gram379_right 0 0 1 8 (74008417333978) false = box17503_6_gram383_left := by decide +kernel

private def box17503_6_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram379_right 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram383_right : Option (Grid 11) := box17503_6_gram383_rightRows.map Grid.ofRows
private theorem box17503_6_gram383_right_eq : splitChild? row17503Orientation.signs box17503_6_gram379_right 0 0 1 8 (74008417333978) true = box17503_6_gram383_right := by decide +kernel

private def box17503_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram383_left.bind (run row17503Orientation.signs 8 0xa28121808120821021a882a5a28582a12180a2404281a0814081803184a02180))).map Grid.toRows)
private def box17503_6_gram384_run0 : Option (Grid 11) := box17503_6_gram384_run0Rows.map Grid.ofRows
private theorem box17503_6_gram384_run0_eq : (box17503_6_gram383_left.bind (run row17503Orientation.signs 8 0xa28121808120821021a882a5a28582a12180a2404281a0814081803184a02180)) = box17503_6_gram384_run0 := by decide +kernel

private def box17503_6_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram384_run0.bind (run row17503Orientation.signs 8 0xa28121808120821021a882a5a28582a1))).map Grid.toRows)
private def box17503_6_gram384_run8 : Option (Grid 11) := box17503_6_gram384_run8Rows.map Grid.ofRows
private theorem box17503_6_gram384_run8_eq : (box17503_6_gram384_run0.bind (run row17503Orientation.signs 8 0xa28121808120821021a882a5a28582a1)) = box17503_6_gram384_run8 := by decide +kernel

private theorem box17503_6_gram384_run : box17503_6_gram383_left.bind (run row17503Orientation.signs 16 0xa28121808120821021a882a5a28582a12180a2404281a0814081803184a02180) = box17503_6_gram384_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28121808120821021a882a5a28582a12180a2404281a0814081803184a02180 box17503_6_gram384_run0_eq (box17503_6_gram384_run8_eq)

def box17503_6_gram384 : Tree 11 := .close 16 0xa28121808120821021a882a5a28582a12180a2404281a0814081803184a02180
private theorem box17503_6_gram384_checked : box17503_6_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram384_run (by decide +kernel)

private def box17503_6_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram383_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980218082a5a285918484a1a08182318031))).map Grid.toRows)
private def box17503_6_gram385_run0 : Option (Grid 11) := box17503_6_gram385_run0Rows.map Grid.ofRows
private theorem box17503_6_gram385_run0_eq : (box17503_6_gram383_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980218082a5a285918484a1a08182318031)) = box17503_6_gram385_run0 := by decide +kernel

private def box17503_6_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram385_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980))).map Grid.toRows)
private def box17503_6_gram385_run8 : Option (Grid 11) := box17503_6_gram385_run8Rows.map Grid.ofRows
private theorem box17503_6_gram385_run8_eq : (box17503_6_gram385_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980)) = box17503_6_gram385_run8 := by decide +kernel

private def box17503_6_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram385_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a9802180))).map Grid.toRows)
private def box17503_6_gram385_run16 : Option (Grid 11) := box17503_6_gram385_run16Rows.map Grid.ofRows
private theorem box17503_6_gram385_run16_eq : (box17503_6_gram385_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a2976292a172a182a0a9802180)) = box17503_6_gram385_run16 := by decide +kernel

private def box17503_6_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram385_run16.bind (run row17503Orientation.signs 4 0x219821a772969276))).map Grid.toRows)
private def box17503_6_gram385_run24 : Option (Grid 11) := box17503_6_gram385_run24Rows.map Grid.ofRows
private theorem box17503_6_gram385_run24_eq : (box17503_6_gram385_run16.bind (run row17503Orientation.signs 4 0x219821a772969276)) = box17503_6_gram385_run24 := by decide +kernel

private theorem box17503_6_gram385_run : box17503_6_gram383_right.bind (run row17503Orientation.signs 28 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980218082a5a285918484a1a08182318031) = box17503_6_gram385_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980218082a5a285918484a1a08182318031 box17503_6_gram385_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980 box17503_6_gram385_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219821a772969276a28591a2976292a172a182a0a9802180 box17503_6_gram385_run16_eq (box17503_6_gram385_run24_eq)))

def box17503_6_gram385 : Tree 11 := .close 28 0x219821a772969276a28591a2976292a172a182a0a980218082a5a28590a4a082a281408182a0a980218082a5a285918484a1a08182318031
private theorem box17503_6_gram385_checked : box17503_6_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram383_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram385_run (by decide +kernel)

def box17503_6_gram383 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram384 box17503_6_gram385
private theorem box17503_6_gram383_checked : box17503_6_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram379_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram383_run box17503_6_gram383_left_eq box17503_6_gram383_right_eq box17503_6_gram384_checked box17503_6_gram385_checked

def box17503_6_gram379 : Tree 11 := .split 5 0x42a1a0414210408184a1 8 10 (-171787356780043) box17503_6_gram380 box17503_6_gram383
private theorem box17503_6_gram379_checked : box17503_6_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram378_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram379_run box17503_6_gram379_left_eq box17503_6_gram379_right_eq box17503_6_gram380_checked box17503_6_gram383_checked

private def box17503_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram378_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1))).map Grid.toRows)
private def box17503_6_gram386_run0 : Option (Grid 11) := box17503_6_gram386_run0Rows.map Grid.ofRows
private theorem box17503_6_gram386_run0_eq : (box17503_6_gram378_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1)) = box17503_6_gram386_run0 := by decide +kernel

private theorem box17503_6_gram386_run : box17503_6_gram378_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1) = box17503_6_gram386_run0 :=
  box17503_6_gram386_run0_eq

private def box17503_6_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram386_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram386_left : Option (Grid 11) := box17503_6_gram386_leftRows.map Grid.ofRows
private theorem box17503_6_gram386_left_eq : splitChild? row17503Orientation.signs box17503_6_gram386_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram386_left := by decide +kernel

private def box17503_6_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram386_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram386_right : Option (Grid 11) := box17503_6_gram386_rightRows.map Grid.ofRows
private theorem box17503_6_gram386_right_eq : splitChild? row17503Orientation.signs box17503_6_gram386_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram386_right := by decide +kernel

private def box17503_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram386_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0))).map Grid.toRows)
private def box17503_6_gram387_run0 : Option (Grid 11) := box17503_6_gram387_run0Rows.map Grid.ofRows
private theorem box17503_6_gram387_run0_eq : (box17503_6_gram386_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0)) = box17503_6_gram387_run0 := by decide +kernel

private theorem box17503_6_gram387_run : box17503_6_gram386_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0) = box17503_6_gram387_run0 :=
  box17503_6_gram387_run0_eq

private def box17503_6_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram387_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram387_left : Option (Grid 11) := box17503_6_gram387_leftRows.map Grid.ofRows
private theorem box17503_6_gram387_left_eq : splitChild? row17503Orientation.signs box17503_6_gram387_run0 0 0 1 8 (74008417333978) false = box17503_6_gram387_left := by decide +kernel

private def box17503_6_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram387_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram387_right : Option (Grid 11) := box17503_6_gram387_rightRows.map Grid.ofRows
private theorem box17503_6_gram387_right_eq : splitChild? row17503Orientation.signs box17503_6_gram387_run0 0 0 1 8 (74008417333978) true = box17503_6_gram387_right := by decide +kernel

private def box17503_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram387_left.bind (run row17503Orientation.signs 8 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a98042802180642084a142819081408180312180))).map Grid.toRows)
private def box17503_6_gram388_run0 : Option (Grid 11) := box17503_6_gram388_run0Rows.map Grid.ofRows
private theorem box17503_6_gram388_run0_eq : (box17503_6_gram387_left.bind (run row17503Orientation.signs 8 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a98042802180642084a142819081408180312180)) = box17503_6_gram388_run0 := by decide +kernel

private def box17503_6_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram388_run0.bind (run row17503Orientation.signs 8 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a9804280))).map Grid.toRows)
private def box17503_6_gram388_run8 : Option (Grid 11) := box17503_6_gram388_run8Rows.map Grid.ofRows
private theorem box17503_6_gram388_run8_eq : (box17503_6_gram388_run0.bind (run row17503Orientation.signs 8 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a9804280)) = box17503_6_gram388_run8 := by decide +kernel

private def box17503_6_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram388_run8.bind (run row17503Orientation.signs 8 0x427674a174817281726184a04280218082406420612072964296))).map Grid.toRows)
private def box17503_6_gram388_run16 : Option (Grid 11) := box17503_6_gram388_run16Rows.map Grid.ofRows
private theorem box17503_6_gram388_run16_eq : (box17503_6_gram388_run8.bind (run row17503Orientation.signs 8 0x427674a174817281726184a04280218082406420612072964296)) = box17503_6_gram388_run16 := by decide +kernel

private def box17503_6_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram388_run16.bind (run row17503Orientation.signs 5 0x427674a1748172817261))).map Grid.toRows)
private def box17503_6_gram388_run24 : Option (Grid 11) := box17503_6_gram388_run24Rows.map Grid.ofRows
private theorem box17503_6_gram388_run24_eq : (box17503_6_gram388_run16.bind (run row17503Orientation.signs 5 0x427674a1748172817261)) = box17503_6_gram388_run24 := by decide +kernel

private theorem box17503_6_gram388_run : box17503_6_gram387_left.bind (run row17503Orientation.signs 29 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a98042802180642084a142819081408180312180) = box17503_6_gram388_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a98042802180642084a142819081408180312180 box17503_6_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a9804280 box17503_6_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x427674a174817281726184a04280218082406420612072964296 box17503_6_gram388_run16_eq (box17503_6_gram388_run24_eq)))

def box17503_6_gram388 : Tree 11 := .close 29 0x427674a174817281726184a0428021808240642061207296429682a5a28592a461948254a041a98042802180642084a142819081408180312180
private theorem box17503_6_gram388_checked : box17503_6_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram387_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram388_run (by decide +kernel)

private def box17503_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram387_right.bind (run row17503Orientation.signs 8 0x862121808240842061204296619491a2869292a182312180321064a982a5a2858231a9802180a081908182318031))).map Grid.toRows)
private def box17503_6_gram389_run0 : Option (Grid 11) := box17503_6_gram389_run0Rows.map Grid.ofRows
private theorem box17503_6_gram389_run0_eq : (box17503_6_gram387_right.bind (run row17503Orientation.signs 8 0x862121808240842061204296619491a2869292a182312180321064a982a5a2858231a9802180a081908182318031)) = box17503_6_gram389_run0 := by decide +kernel

private def box17503_6_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram389_run0.bind (run row17503Orientation.signs 8 0x862121808240842061204296619491a2869292a182312180321064a982a5))).map Grid.toRows)
private def box17503_6_gram389_run8 : Option (Grid 11) := box17503_6_gram389_run8Rows.map Grid.ofRows
private theorem box17503_6_gram389_run8_eq : (box17503_6_gram389_run0.bind (run row17503Orientation.signs 8 0x862121808240842061204296619491a2869292a182312180321064a982a5)) = box17503_6_gram389_run8 := by decide +kernel

private def box17503_6_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram389_run8.bind (run row17503Orientation.signs 7 0x8621218082408420612042966194))).map Grid.toRows)
private def box17503_6_gram389_run16 : Option (Grid 11) := box17503_6_gram389_run16Rows.map Grid.ofRows
private theorem box17503_6_gram389_run16_eq : (box17503_6_gram389_run8.bind (run row17503Orientation.signs 7 0x8621218082408420612042966194)) = box17503_6_gram389_run16 := by decide +kernel

private theorem box17503_6_gram389_run : box17503_6_gram387_right.bind (run row17503Orientation.signs 23 0x862121808240842061204296619491a2869292a182312180321064a982a5a2858231a9802180a081908182318031) = box17503_6_gram389_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x862121808240842061204296619491a2869292a182312180321064a982a5a2858231a9802180a081908182318031 box17503_6_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x862121808240842061204296619491a2869292a182312180321064a982a5 box17503_6_gram389_run8_eq (box17503_6_gram389_run16_eq))

def box17503_6_gram389 : Tree 11 := .close 23 0x862121808240842061204296619491a2869292a182312180321064a982a5a2858231a9802180a081908182318031
private theorem box17503_6_gram389_checked : box17503_6_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram389_run (by decide +kernel)

def box17503_6_gram387 : Tree 11 := .split 6 0x84a0a041904191a8408184a0 1 8 (74008417333978) box17503_6_gram388 box17503_6_gram389
private theorem box17503_6_gram387_checked : box17503_6_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram387_run box17503_6_gram387_left_eq box17503_6_gram387_right_eq box17503_6_gram388_checked box17503_6_gram389_checked

private def box17503_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram386_right.bind (run row17503Orientation.signs 2 0x53a8a321))).map Grid.toRows)
private def box17503_6_gram390_run0 : Option (Grid 11) := box17503_6_gram390_run0Rows.map Grid.ofRows
private theorem box17503_6_gram390_run0_eq : (box17503_6_gram386_right.bind (run row17503Orientation.signs 2 0x53a8a321)) = box17503_6_gram390_run0 := by decide +kernel

private theorem box17503_6_gram390_run : box17503_6_gram386_right.bind (run row17503Orientation.signs 2 0x53a8a321) = box17503_6_gram390_run0 :=
  box17503_6_gram390_run0_eq

private def box17503_6_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram390_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram390_left : Option (Grid 11) := box17503_6_gram390_leftRows.map Grid.ofRows
private theorem box17503_6_gram390_left_eq : splitChild? row17503Orientation.signs box17503_6_gram390_run0 0 0 1 8 (74008417333978) false = box17503_6_gram390_left := by decide +kernel

private def box17503_6_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram390_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram390_right : Option (Grid 11) := box17503_6_gram390_rightRows.map Grid.ofRows
private theorem box17503_6_gram390_right_eq : splitChild? row17503Orientation.signs box17503_6_gram390_run0 0 0 1 8 (74008417333978) true = box17503_6_gram390_right := by decide +kernel

private def box17503_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram390_left.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a0814081a0414280518384a1978140818031))).map Grid.toRows)
private def box17503_6_gram391_run0 : Option (Grid 11) := box17503_6_gram391_run0Rows.map Grid.ofRows
private theorem box17503_6_gram391_run0_eq : (box17503_6_gram390_left.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a0814081a0414280518384a1978140818031)) = box17503_6_gram391_run0 := by decide +kernel

private def box17503_6_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram391_run0.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a081))).map Grid.toRows)
private def box17503_6_gram391_run8 : Option (Grid 11) := box17503_6_gram391_run8Rows.map Grid.ofRows
private theorem box17503_6_gram391_run8_eq : (box17503_6_gram391_run0.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a081)) = box17503_6_gram391_run8 := by decide +kernel

private def box17503_6_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram391_run8.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a0))).map Grid.toRows)
private def box17503_6_gram391_run16 : Option (Grid 11) := box17503_6_gram391_run16Rows.map Grid.ofRows
private theorem box17503_6_gram391_run16_eq : (box17503_6_gram391_run8.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a0)) = box17503_6_gram391_run16 := by decide +kernel

private def box17503_6_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram391_run16.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5))).map Grid.toRows)
private def box17503_6_gram391_run24 : Option (Grid 11) := box17503_6_gram391_run24Rows.map Grid.ofRows
private theorem box17503_6_gram391_run24_eq : (box17503_6_gram391_run16.bind (run row17503Orientation.signs 8 0x816486926482618292818671872121808240642061207296429682a5)) = box17503_6_gram391_run24 := by decide +kernel

private def box17503_6_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram391_run24.bind (run row17503Orientation.signs 6 0x816486926482618292818671))).map Grid.toRows)
private def box17503_6_gram391_run32 : Option (Grid 11) := box17503_6_gram391_run32Rows.map Grid.ofRows
private theorem box17503_6_gram391_run32_eq : (box17503_6_gram391_run24.bind (run row17503Orientation.signs 6 0x816486926482618292818671)) = box17503_6_gram391_run32 := by decide +kernel

private theorem box17503_6_gram391_run : box17503_6_gram390_left.bind (run row17503Orientation.signs 38 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a0814081a0414280518384a1978140818031) = box17503_6_gram391_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a0814081a0414280518384a1978140818031 box17503_6_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a081 box17503_6_gram391_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a0 box17503_6_gram391_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x816486926482618292818671872121808240642061207296429682a5 box17503_6_gram391_run24_eq (box17503_6_gram391_run32_eq))))

def box17503_6_gram391 : Tree 11 := .close 38 0x816486926482618292818671872121808240642061207296429682a5a2856194918460529281408184a082a02180642050a882a5a285825454a1a0814081a0414280518384a1978140818031
private theorem box17503_6_gram391_checked : box17503_6_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram391_run (by decide +kernel)

private def box17503_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram390_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a882a5a28584a1a981a081408182318031))).map Grid.toRows)
private def box17503_6_gram392_run0 : Option (Grid 11) := box17503_6_gram392_run0Rows.map Grid.ofRows
private theorem box17503_6_gram392_run0_eq : (box17503_6_gram390_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a882a5a28584a1a981a081408182318031)) = box17503_6_gram392_run0 := by decide +kernel

private def box17503_6_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram392_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a8))).map Grid.toRows)
private def box17503_6_gram392_run8 : Option (Grid 11) := box17503_6_gram392_run8Rows.map Grid.ofRows
private theorem box17503_6_gram392_run8_eq : (box17503_6_gram392_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a8)) = box17503_6_gram392_run8 := by decide +kernel

private def box17503_6_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram392_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5))).map Grid.toRows)
private def box17503_6_gram392_run16 : Option (Grid 11) := box17503_6_gram392_run16Rows.map Grid.ofRows
private theorem box17503_6_gram392_run16_eq : (box17503_6_gram392_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5)) = box17503_6_gram392_run16 := by decide +kernel

private def box17503_6_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram392_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2))).map Grid.toRows)
private def box17503_6_gram392_run24 : Option (Grid 11) := box17503_6_gram392_run24Rows.map Grid.ofRows
private theorem box17503_6_gram392_run24_eq : (box17503_6_gram392_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2)) = box17503_6_gram392_run24 := by decide +kernel

private def box17503_6_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram392_run24.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a1))).map Grid.toRows)
private def box17503_6_gram392_run32 : Option (Grid 11) := box17503_6_gram392_run32Rows.map Grid.ofRows
private theorem box17503_6_gram392_run32_eq : (box17503_6_gram392_run24.bind (run row17503Orientation.signs 8 0x2176619491a272a1a941648021806120a28591a28692605292a1)) = box17503_6_gram392_run32 := by decide +kernel

private def box17503_6_gram392_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram392_run32.bind (run row17503Orientation.signs 5 0x2176619491a272a1a941))).map Grid.toRows)
private def box17503_6_gram392_run40 : Option (Grid 11) := box17503_6_gram392_run40Rows.map Grid.ofRows
private theorem box17503_6_gram392_run40_eq : (box17503_6_gram392_run32.bind (run row17503Orientation.signs 5 0x2176619491a272a1a941)) = box17503_6_gram392_run40 := by decide +kernel

private theorem box17503_6_gram392_run : box17503_6_gram390_right.bind (run row17503Orientation.signs 45 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a882a5a28584a1a981a081408182318031) = box17503_6_gram392_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a882a5a28584a1a981a081408182318031 box17503_6_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a8 box17503_6_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5 box17503_6_gram392_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2 box17503_6_gram392_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619491a272a1a941648021806120a28591a28692605292a1 box17503_6_gram392_run32_eq (box17503_6_gram392_run40_eq)))))

def box17503_6_gram392 : Tree 11 := .close 45 0x2176619491a272a1a941648021806120a28591a28692605292a18231a9802180321050a882a5a28591a2a08290a1a0418231a9802180321082a5a28590a4a0824081a0418231218091a882a5a28584a1a981a081408182318031
private theorem box17503_6_gram392_checked : box17503_6_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram390_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram392_run (by decide +kernel)

def box17503_6_gram390 : Tree 11 := .split 2 0x53a8a321 1 8 (74008417333978) box17503_6_gram391 box17503_6_gram392
private theorem box17503_6_gram390_checked : box17503_6_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram390_run box17503_6_gram390_left_eq box17503_6_gram390_right_eq box17503_6_gram391_checked box17503_6_gram392_checked

def box17503_6_gram386 : Tree 11 := .split 6 0x42a1a0414210408191a484a1 8 10 (-171787356780043) box17503_6_gram387 box17503_6_gram390
private theorem box17503_6_gram386_checked : box17503_6_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram386_run box17503_6_gram386_left_eq box17503_6_gram386_right_eq box17503_6_gram387_checked box17503_6_gram390_checked

def box17503_6_gram378 : Tree 11 := .split 3 0x321021808031 1 10 (120908491555488) box17503_6_gram379 box17503_6_gram386
private theorem box17503_6_gram378_checked : box17503_6_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram378_run box17503_6_gram378_left_eq box17503_6_gram378_right_eq box17503_6_gram379_checked box17503_6_gram386_checked

def box17503_6_gram368 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (49364742922310) box17503_6_gram369 box17503_6_gram378
private theorem box17503_6_gram368_checked : box17503_6_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram368_run box17503_6_gram368_left_eq box17503_6_gram368_right_eq box17503_6_gram369_checked box17503_6_gram378_checked

private theorem box17503_6_gram393_run : box17503_6_gram367_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram367_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram367_right

private def box17503_6_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram367_right 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram393_left : Option (Grid 11) := box17503_6_gram393_leftRows.map Grid.ofRows
private theorem box17503_6_gram393_left_eq : splitChild? row17503Orientation.signs box17503_6_gram367_right 0 0 1 8 (49364742922310) false = box17503_6_gram393_left := by decide +kernel

private def box17503_6_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram367_right 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram393_right : Option (Grid 11) := box17503_6_gram393_rightRows.map Grid.ofRows
private theorem box17503_6_gram393_right_eq : splitChild? row17503Orientation.signs box17503_6_gram367_right 0 0 1 8 (49364742922310) true = box17503_6_gram393_right := by decide +kernel

private def box17503_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram393_left.bind (run row17503Orientation.signs 2 0x70818731))).map Grid.toRows)
private def box17503_6_gram394_run0 : Option (Grid 11) := box17503_6_gram394_run0Rows.map Grid.ofRows
private theorem box17503_6_gram394_run0_eq : (box17503_6_gram393_left.bind (run row17503Orientation.signs 2 0x70818731)) = box17503_6_gram394_run0 := by decide +kernel

private theorem box17503_6_gram394_run : box17503_6_gram393_left.bind (run row17503Orientation.signs 2 0x70818731) = box17503_6_gram394_run0 :=
  box17503_6_gram394_run0_eq

private def box17503_6_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram394_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram394_left : Option (Grid 11) := box17503_6_gram394_leftRows.map Grid.ofRows
private theorem box17503_6_gram394_left_eq : splitChild? row17503Orientation.signs box17503_6_gram394_run0 0 0 1 10 (120908491555488) false = box17503_6_gram394_left := by decide +kernel

private def box17503_6_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram394_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram394_right : Option (Grid 11) := box17503_6_gram394_rightRows.map Grid.ofRows
private theorem box17503_6_gram394_right_eq : splitChild? row17503Orientation.signs box17503_6_gram394_run0 0 0 1 10 (120908491555488) true = box17503_6_gram394_right := by decide +kernel

private def box17503_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram394_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_6_gram395_run0 : Option (Grid 11) := box17503_6_gram395_run0Rows.map Grid.ofRows
private theorem box17503_6_gram395_run0_eq : (box17503_6_gram394_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_6_gram395_run0 := by decide +kernel

private theorem box17503_6_gram395_run : box17503_6_gram394_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_6_gram395_run0 :=
  box17503_6_gram395_run0_eq

def box17503_6_gram395 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_6_gram395_checked : box17503_6_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram395_run (by decide +kernel)

private def box17503_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram394_right.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041843184a021a0431040a1a081a071a041))).map Grid.toRows)
private def box17503_6_gram396_run0 : Option (Grid 11) := box17503_6_gram396_run0Rows.map Grid.ofRows
private theorem box17503_6_gram396_run0_eq : (box17503_6_gram394_right.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041843184a021a0431040a1a081a071a041)) = box17503_6_gram396_run0 := by decide +kernel

private def box17503_6_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram396_run0.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041))).map Grid.toRows)
private def box17503_6_gram396_run8 : Option (Grid 11) := box17503_6_gram396_run8Rows.map Grid.ofRows
private theorem box17503_6_gram396_run8_eq : (box17503_6_gram396_run0.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041)) = box17503_6_gram396_run8 := by decide +kernel

private def box17503_6_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram396_run8.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a3419041804184314031612043108210))).map Grid.toRows)
private def box17503_6_gram396_run16 : Option (Grid 11) := box17503_6_gram396_run16Rows.map Grid.ofRows
private theorem box17503_6_gram396_run16_eq : (box17503_6_gram396_run8.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a3419041804184314031612043108210)) = box17503_6_gram396_run16 := by decide +kernel

private def box17503_6_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram396_run16.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671))).map Grid.toRows)
private def box17503_6_gram396_run24 : Option (Grid 11) := box17503_6_gram396_run24Rows.map Grid.ofRows
private theorem box17503_6_gram396_run24_eq : (box17503_6_gram396_run16.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671)) = box17503_6_gram396_run24 := by decide +kernel

private def box17503_6_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram396_run24.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a0))).map Grid.toRows)
private def box17503_6_gram396_run32 : Option (Grid 11) := box17503_6_gram396_run32Rows.map Grid.ofRows
private theorem box17503_6_gram396_run32_eq : (box17503_6_gram396_run24.bind (run row17503Orientation.signs 8 0x9084906292819271804184319231403184a082a032a0)) = box17503_6_gram396_run32 := by decide +kernel

private def box17503_6_gram396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram396_run32.bind (run row17503Orientation.signs 3 0x908490629281))).map Grid.toRows)
private def box17503_6_gram396_run40 : Option (Grid 11) := box17503_6_gram396_run40Rows.map Grid.ofRows
private theorem box17503_6_gram396_run40_eq : (box17503_6_gram396_run32.bind (run row17503Orientation.signs 3 0x908490629281)) = box17503_6_gram396_run40 := by decide +kernel

private theorem box17503_6_gram396_run : box17503_6_gram394_right.bind (run row17503Orientation.signs 43 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041843184a021a0431040a1a081a071a041) = box17503_6_gram396_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041843184a021a0431040a1a081a071a041 box17503_6_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041 box17503_6_gram396_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a3419041804184314031612043108210 box17503_6_gram396_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671 box17503_6_gram396_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9084906292819271804184319231403184a082a032a0 box17503_6_gram396_run32_eq (box17503_6_gram396_run40_eq)))))

def box17503_6_gram396 : Tree 11 := .close 43 0x9084906292819271804184319231403184a082a032a021304310a28593849184608497818671a341904180418431403161204310821032106194918460844381408186718041843184a021a0431040a1a081a071a041
private theorem box17503_6_gram396_checked : box17503_6_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram394_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram396_run (by decide +kernel)

def box17503_6_gram394 : Tree 11 := .split 2 0x70818731 1 10 (120908491555488) box17503_6_gram395 box17503_6_gram396
private theorem box17503_6_gram394_checked : box17503_6_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram393_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram394_run box17503_6_gram394_left_eq box17503_6_gram394_right_eq box17503_6_gram395_checked box17503_6_gram396_checked

private def box17503_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram393_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram397_run0 : Option (Grid 11) := box17503_6_gram397_run0Rows.map Grid.ofRows
private theorem box17503_6_gram397_run0_eq : (box17503_6_gram393_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram397_run0 := by decide +kernel

private theorem box17503_6_gram397_run : box17503_6_gram393_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram397_run0 :=
  box17503_6_gram397_run0_eq

private def box17503_6_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram397_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram397_left : Option (Grid 11) := box17503_6_gram397_leftRows.map Grid.ofRows
private theorem box17503_6_gram397_left_eq : splitChild? row17503Orientation.signs box17503_6_gram397_run0 0 0 1 10 (120908491555488) false = box17503_6_gram397_left := by decide +kernel

private def box17503_6_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram397_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram397_right : Option (Grid 11) := box17503_6_gram397_rightRows.map Grid.ofRows
private theorem box17503_6_gram397_right_eq : splitChild? row17503Orientation.signs box17503_6_gram397_run0 0 0 1 10 (120908491555488) true = box17503_6_gram397_right := by decide +kernel

private theorem box17503_6_gram398_run : box17503_6_gram397_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram397_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram397_left

private def box17503_6_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram397_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram398_left : Option (Grid 11) := box17503_6_gram398_leftRows.map Grid.ofRows
private theorem box17503_6_gram398_left_eq : splitChild? row17503Orientation.signs box17503_6_gram397_left 0 0 8 10 (-120908491555489) false = box17503_6_gram398_left := by decide +kernel

private def box17503_6_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram397_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram398_right : Option (Grid 11) := box17503_6_gram398_rightRows.map Grid.ofRows
private theorem box17503_6_gram398_right_eq : splitChild? row17503Orientation.signs box17503_6_gram397_left 0 0 8 10 (-120908491555489) true = box17503_6_gram398_right := by decide +kernel

private def box17503_6_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram398_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_6_gram399_run0 : Option (Grid 11) := box17503_6_gram399_run0Rows.map Grid.ofRows
private theorem box17503_6_gram399_run0_eq : (box17503_6_gram398_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a041408182a5a28584a1)) = box17503_6_gram399_run0 := by decide +kernel

private def box17503_6_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram399_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_6_gram399_run8 : Option (Grid 11) := box17503_6_gram399_run8Rows.map Grid.ofRows
private theorem box17503_6_gram399_run8_eq : (box17503_6_gram399_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_6_gram399_run8 := by decide +kernel

private theorem box17503_6_gram399_run : box17503_6_gram398_left.bind (run row17503Orientation.signs 10 0x408184a0408184a0a081a041408182a5a28584a1) = box17503_6_gram399_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0408184a0a081a041408182a5a28584a1 box17503_6_gram399_run0_eq (box17503_6_gram399_run8_eq)

private def box17503_6_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram399_run8 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram399_left : Option (Grid 11) := box17503_6_gram399_leftRows.map Grid.ofRows
private theorem box17503_6_gram399_left_eq : splitChild? row17503Orientation.signs box17503_6_gram399_run8 0 0 1 8 (74008417333978) false = box17503_6_gram399_left := by decide +kernel

private def box17503_6_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram399_run8 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram399_right : Option (Grid 11) := box17503_6_gram399_rightRows.map Grid.ofRows
private theorem box17503_6_gram399_right_eq : splitChild? row17503Orientation.signs box17503_6_gram399_run8 0 0 1 8 (74008417333978) true = box17503_6_gram399_right := by decide +kernel

private def box17503_6_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram399_left.bind (run row17503Orientation.signs 8 0xa28121808120821021a8a28582a180312180))).map Grid.toRows)
private def box17503_6_gram400_run0 : Option (Grid 11) := box17503_6_gram400_run0Rows.map Grid.ofRows
private theorem box17503_6_gram400_run0_eq : (box17503_6_gram399_left.bind (run row17503Orientation.signs 8 0xa28121808120821021a8a28582a180312180)) = box17503_6_gram400_run0 := by decide +kernel

private def box17503_6_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram400_run0.bind (run row17503Orientation.signs 1 0xa281))).map Grid.toRows)
private def box17503_6_gram400_run8 : Option (Grid 11) := box17503_6_gram400_run8Rows.map Grid.ofRows
private theorem box17503_6_gram400_run8_eq : (box17503_6_gram400_run0.bind (run row17503Orientation.signs 1 0xa281)) = box17503_6_gram400_run8 := by decide +kernel

private theorem box17503_6_gram400_run : box17503_6_gram399_left.bind (run row17503Orientation.signs 9 0xa28121808120821021a8a28582a180312180) = box17503_6_gram400_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28121808120821021a8a28582a180312180 box17503_6_gram400_run0_eq (box17503_6_gram400_run8_eq)

def box17503_6_gram400 : Tree 11 := .close 9 0xa28121808120821021a8a28582a180312180
private theorem box17503_6_gram400_checked : box17503_6_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram399_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram400_run (by decide +kernel)

private def box17503_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram399_right.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a04280612042106052408184a0a980218050a8a0814081803184a0))).map Grid.toRows)
private def box17503_6_gram401_run0 : Option (Grid 11) := box17503_6_gram401_run0Rows.map Grid.ofRows
private theorem box17503_6_gram401_run0_eq : (box17503_6_gram399_right.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a04280612042106052408184a0a980218050a8a0814081803184a0)) = box17503_6_gram401_run0 := by decide +kernel

private def box17503_6_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram401_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a042806120421060524081))).map Grid.toRows)
private def box17503_6_gram401_run8 : Option (Grid 11) := box17503_6_gram401_run8Rows.map Grid.ofRows
private theorem box17503_6_gram401_run8_eq : (box17503_6_gram401_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a042806120421060524081)) = box17503_6_gram401_run8 := by decide +kernel

private def box17503_6_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram401_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184))).map Grid.toRows)
private def box17503_6_gram401_run16 : Option (Grid 11) := box17503_6_gram401_run16Rows.map Grid.ofRows
private theorem box17503_6_gram401_run16_eq : (box17503_6_gram401_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184)) = box17503_6_gram401_run16 := by decide +kernel

private def box17503_6_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram401_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281))).map Grid.toRows)
private def box17503_6_gram401_run24 : Option (Grid 11) := box17503_6_gram401_run24Rows.map Grid.ofRows
private theorem box17503_6_gram401_run24_eq : (box17503_6_gram401_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619491a2976272a1a981a281)) = box17503_6_gram401_run24 := by decide +kernel

private def box17503_6_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram401_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_6_gram401_run32 : Option (Grid 11) := box17503_6_gram401_run32Rows.map Grid.ofRows
private theorem box17503_6_gram401_run32_eq : (box17503_6_gram401_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_6_gram401_run32 := by decide +kernel

private theorem box17503_6_gram401_run : box17503_6_gram399_right.bind (run row17503Orientation.signs 34 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a04280612042106052408184a0a980218050a8a0814081803184a0) = box17503_6_gram401_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a04280612042106052408184a0a980218050a8a0814081803184a0 box17503_6_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a042806120421060524081 box17503_6_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184 box17503_6_gram401_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772962176a285619491a2976272a1a981a281 box17503_6_gram401_run24_eq (box17503_6_gram401_run32_eq))))

def box17503_6_gram401 : Tree 11 := .close 34 0x21a772962176a285619491a2976272a1a981a281928182a02180642021a8a28592a49184825484a042a04280612042106052408184a0a980218050a8a0814081803184a0
private theorem box17503_6_gram401_checked : box17503_6_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram399_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram401_run (by decide +kernel)

def box17503_6_gram399 : Tree 11 := .split 10 0x408184a0408184a0a081a041408182a5a28584a1 1 8 (74008417333978) box17503_6_gram400 box17503_6_gram401
private theorem box17503_6_gram399_checked : box17503_6_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram398_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram399_run box17503_6_gram399_left_eq box17503_6_gram399_right_eq box17503_6_gram400_checked box17503_6_gram401_checked

private theorem box17503_6_gram402_run : box17503_6_gram398_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram398_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram398_right

private def box17503_6_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram398_right 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram402_left : Option (Grid 11) := box17503_6_gram402_leftRows.map Grid.ofRows
private theorem box17503_6_gram402_left_eq : splitChild? row17503Orientation.signs box17503_6_gram398_right 0 0 1 8 (74008417333978) false = box17503_6_gram402_left := by decide +kernel

private def box17503_6_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram398_right 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram402_right : Option (Grid 11) := box17503_6_gram402_rightRows.map Grid.ofRows
private theorem box17503_6_gram402_right_eq : splitChild? row17503Orientation.signs box17503_6_gram398_right 0 0 1 8 (74008417333978) true = box17503_6_gram402_right := by decide +kernel

private def box17503_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram402_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_6_gram403_run0 : Option (Grid 11) := box17503_6_gram403_run0Rows.map Grid.ofRows
private theorem box17503_6_gram403_run0_eq : (box17503_6_gram402_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_6_gram403_run0 := by decide +kernel

private theorem box17503_6_gram403_run : box17503_6_gram402_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_6_gram403_run0 :=
  box17503_6_gram403_run0_eq

def box17503_6_gram403 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_6_gram403_checked : box17503_6_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram403_run (by decide +kernel)

private def box17503_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram402_right.bind (run row17503Orientation.signs 8 0x408184a087a350a2a381a08140818031))).map Grid.toRows)
private def box17503_6_gram404_run0 : Option (Grid 11) := box17503_6_gram404_run0Rows.map Grid.ofRows
private theorem box17503_6_gram404_run0_eq : (box17503_6_gram402_right.bind (run row17503Orientation.signs 8 0x408184a087a350a2a381a08140818031)) = box17503_6_gram404_run0 := by decide +kernel

private theorem box17503_6_gram404_run : box17503_6_gram402_right.bind (run row17503Orientation.signs 8 0x408184a087a350a2a381a08140818031) = box17503_6_gram404_run0 :=
  box17503_6_gram404_run0_eq

private def box17503_6_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram404_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram404_left : Option (Grid 11) := box17503_6_gram404_leftRows.map Grid.ofRows
private theorem box17503_6_gram404_left_eq : splitChild? row17503Orientation.signs box17503_6_gram404_run0 0 0 1 10 (108188775249349) false = box17503_6_gram404_left := by decide +kernel

private def box17503_6_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram404_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram404_right : Option (Grid 11) := box17503_6_gram404_rightRows.map Grid.ofRows
private theorem box17503_6_gram404_right_eq : splitChild? row17503Orientation.signs box17503_6_gram404_run0 0 0 1 10 (108188775249349) true = box17503_6_gram404_right := by decide +kernel

private def box17503_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram404_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_6_gram405_run0 : Option (Grid 11) := box17503_6_gram405_run0Rows.map Grid.ofRows
private theorem box17503_6_gram405_run0_eq : (box17503_6_gram404_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_6_gram405_run0 := by decide +kernel

private theorem box17503_6_gram405_run : box17503_6_gram404_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_6_gram405_run0 :=
  box17503_6_gram405_run0_eq

def box17503_6_gram405 : Tree 11 := .close 2 0x817387a1
private theorem box17503_6_gram405_checked : box17503_6_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram404_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram405_run (by decide +kernel)

private def box17503_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram404_right.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8a3875187a08791a471837083817387a1))).map Grid.toRows)
private def box17503_6_gram406_run0 : Option (Grid 11) := box17503_6_gram406_run0Rows.map Grid.ofRows
private theorem box17503_6_gram406_run0_eq : (box17503_6_gram404_right.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8a3875187a08791a471837083817387a1)) = box17503_6_gram406_run0 := by decide +kernel

private def box17503_6_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram406_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram406_run8 : Option (Grid 11) := box17503_6_gram406_run8Rows.map Grid.ofRows
private theorem box17503_6_gram406_run8_eq : (box17503_6_gram406_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8)) = box17503_6_gram406_run8 := by decide +kernel

private def box17503_6_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram406_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381))).map Grid.toRows)
private def box17503_6_gram406_run16 : Option (Grid 11) := box17503_6_gram406_run16Rows.map Grid.ofRows
private theorem box17503_6_gram406_run16_eq : (box17503_6_gram406_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381)) = box17503_6_gram406_run16 := by decide +kernel

private theorem box17503_6_gram406_run : box17503_6_gram404_right.bind (run row17503Orientation.signs 24 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8a3875187a08791a471837083817387a1) = box17503_6_gram406_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8a3875187a08791a471837083817387a1 box17503_6_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8 box17503_6_gram406_run8_eq (box17503_6_gram406_run16_eq))

def box17503_6_gram406 : Tree 11 := .close 24 0x927692857285954354a1978193814381873184a082a0a25075a853a851a850a8a3875187a08791a471837083817387a1
private theorem box17503_6_gram406_checked : box17503_6_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram404_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram406_run (by decide +kernel)

def box17503_6_gram404 : Tree 11 := .split 8 0x408184a087a350a2a381a08140818031 1 10 (108188775249349) box17503_6_gram405 box17503_6_gram406
private theorem box17503_6_gram404_checked : box17503_6_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram402_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram404_run box17503_6_gram404_left_eq box17503_6_gram404_right_eq box17503_6_gram405_checked box17503_6_gram406_checked

def box17503_6_gram402 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram403 box17503_6_gram404
private theorem box17503_6_gram402_checked : box17503_6_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram402_run box17503_6_gram402_left_eq box17503_6_gram402_right_eq box17503_6_gram403_checked box17503_6_gram404_checked

def box17503_6_gram398 : Tree 11 := .split 0 0x0 8 10 (-120908491555489) box17503_6_gram399 box17503_6_gram402
private theorem box17503_6_gram398_checked : box17503_6_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram398_run box17503_6_gram398_left_eq box17503_6_gram398_right_eq box17503_6_gram399_checked box17503_6_gram402_checked

private def box17503_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram397_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram407_run0 : Option (Grid 11) := box17503_6_gram407_run0Rows.map Grid.ofRows
private theorem box17503_6_gram407_run0_eq : (box17503_6_gram397_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram407_run0 := by decide +kernel

private theorem box17503_6_gram407_run : box17503_6_gram397_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_6_gram407_run0 :=
  box17503_6_gram407_run0_eq

private def box17503_6_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram407_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram407_left : Option (Grid 11) := box17503_6_gram407_leftRows.map Grid.ofRows
private theorem box17503_6_gram407_left_eq : splitChild? row17503Orientation.signs box17503_6_gram407_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram407_left := by decide +kernel

private def box17503_6_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram407_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram407_right : Option (Grid 11) := box17503_6_gram407_rightRows.map Grid.ofRows
private theorem box17503_6_gram407_right_eq : splitChild? row17503Orientation.signs box17503_6_gram407_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram407_right := by decide +kernel

private def box17503_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram407_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1))).map Grid.toRows)
private def box17503_6_gram408_run0 : Option (Grid 11) := box17503_6_gram408_run0Rows.map Grid.ofRows
private theorem box17503_6_gram408_run0_eq : (box17503_6_gram407_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1)) = box17503_6_gram408_run0 := by decide +kernel

private theorem box17503_6_gram408_run : box17503_6_gram407_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1) = box17503_6_gram408_run0 :=
  box17503_6_gram408_run0_eq

private def box17503_6_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram408_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram408_left : Option (Grid 11) := box17503_6_gram408_leftRows.map Grid.ofRows
private theorem box17503_6_gram408_left_eq : splitChild? row17503Orientation.signs box17503_6_gram408_run0 0 0 1 8 (74008417333978) false = box17503_6_gram408_left := by decide +kernel

private def box17503_6_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram408_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram408_right : Option (Grid 11) := box17503_6_gram408_rightRows.map Grid.ofRows
private theorem box17503_6_gram408_right_eq : splitChild? row17503Orientation.signs box17503_6_gram408_run0 0 0 1 8 (74008417333978) true = box17503_6_gram408_right := by decide +kernel

private def box17503_6_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram408_left.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081904184a0218050a850a2a08140818031))).map Grid.toRows)
private def box17503_6_gram409_run0 : Option (Grid 11) := box17503_6_gram409_run0Rows.map Grid.ofRows
private theorem box17503_6_gram409_run0_eq : (box17503_6_gram408_left.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081904184a0218050a850a2a08140818031)) = box17503_6_gram409_run0 := by decide +kernel

private def box17503_6_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram409_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081))).map Grid.toRows)
private def box17503_6_gram409_run8 : Option (Grid 11) := box17503_6_gram409_run8Rows.map Grid.ofRows
private theorem box17503_6_gram409_run8_eq : (box17503_6_gram409_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081)) = box17503_6_gram409_run8 := by decide +kernel

private def box17503_6_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram409_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081))).map Grid.toRows)
private def box17503_6_gram409_run16 : Option (Grid 11) := box17503_6_gram409_run16Rows.map Grid.ofRows
private theorem box17503_6_gram409_run16_eq : (box17503_6_gram409_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a290a28091802180a940a285918490848254905292814081)) = box17503_6_gram409_run16 := by decide +kernel

private def box17503_6_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram409_run16.bind (run row17503Orientation.signs 7 0x982192a082a0a290a28091802180))).map Grid.toRows)
private def box17503_6_gram409_run24 : Option (Grid 11) := box17503_6_gram409_run24Rows.map Grid.ofRows
private theorem box17503_6_gram409_run24_eq : (box17503_6_gram409_run16.bind (run row17503Orientation.signs 7 0x982192a082a0a290a28091802180)) = box17503_6_gram409_run24 := by decide +kernel

private theorem box17503_6_gram409_run : box17503_6_gram408_left.bind (run row17503Orientation.signs 31 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081904184a0218050a850a2a08140818031) = box17503_6_gram409_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081904184a0218050a850a2a08140818031 box17503_6_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081 box17503_6_gram409_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x982192a082a0a290a28091802180a940a285918490848254905292814081 box17503_6_gram409_run16_eq (box17503_6_gram409_run24_eq)))

def box17503_6_gram409 : Tree 11 := .close 31 0x982192a082a0a290a28091802180a940a285918490848254905292814081924184a0958042804210918490844081904184a0218050a850a2a08140818031
private theorem box17503_6_gram409_checked : box17503_6_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram408_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram409_run (by decide +kernel)

private def box17503_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram408_right.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a04210321050a8a0814081a041218084a140818031))).map Grid.toRows)
private def box17503_6_gram410_run0 : Option (Grid 11) := box17503_6_gram410_run0Rows.map Grid.ofRows
private theorem box17503_6_gram410_run0_eq : (box17503_6_gram408_right.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a04210321050a8a0814081a041218084a140818031)) = box17503_6_gram410_run0 := by decide +kernel

private def box17503_6_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram410_run0.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a042103210))).map Grid.toRows)
private def box17503_6_gram410_run8 : Option (Grid 11) := box17503_6_gram410_run8Rows.map Grid.ofRows
private theorem box17503_6_gram410_run8_eq : (box17503_6_gram410_run0.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a042103210)) = box17503_6_gram410_run8 := by decide +kernel

private def box17503_6_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram410_run8.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a285))).map Grid.toRows)
private def box17503_6_gram410_run16 : Option (Grid 11) := box17503_6_gram410_run16Rows.map Grid.ofRows
private theorem box17503_6_gram410_run16_eq : (box17503_6_gram410_run8.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a285)) = box17503_6_gram410_run16 := by decide +kernel

private def box17503_6_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram410_run16.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a021806420))).map Grid.toRows)
private def box17503_6_gram410_run24 : Option (Grid 11) := box17503_6_gram410_run24Rows.map Grid.ofRows
private theorem box17503_6_gram410_run24_eq : (box17503_6_gram410_run16.bind (run row17503Orientation.signs 8 0xa27172612180824042982176a285619491a272a1928182a021806420)) = box17503_6_gram410_run24 := by decide +kernel

private def box17503_6_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram410_run24.bind (run row17503Orientation.signs 6 0xa27172612180824042982176))).map Grid.toRows)
private def box17503_6_gram410_run32 : Option (Grid 11) := box17503_6_gram410_run32Rows.map Grid.ofRows
private theorem box17503_6_gram410_run32_eq : (box17503_6_gram410_run24.bind (run row17503Orientation.signs 6 0xa27172612180824042982176)) = box17503_6_gram410_run32 := by decide +kernel

private theorem box17503_6_gram410_run : box17503_6_gram408_right.bind (run row17503Orientation.signs 38 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a04210321050a8a0814081a041218084a140818031) = box17503_6_gram410_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a04210321050a8a0814081a041218084a140818031 box17503_6_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a042103210 box17503_6_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a285 box17503_6_gram410_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa27172612180824042982176a285619491a272a1928182a021806420 box17503_6_gram410_run24_eq (box17503_6_gram410_run32_eq))))

def box17503_6_gram410 : Tree 11 := .close 38 0xa27172612180824042982176a285619491a272a1928182a0218064206120a28592a484a082a0a9804280a2856052428140819041823184a04210321050a8a0814081a041218084a140818031
private theorem box17503_6_gram410_checked : box17503_6_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram408_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram410_run (by decide +kernel)

def box17503_6_gram408 : Tree 11 := .split 5 0xa041408182a5a28584a1 1 8 (74008417333978) box17503_6_gram409 box17503_6_gram410
private theorem box17503_6_gram408_checked : box17503_6_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram407_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram408_run box17503_6_gram408_left_eq box17503_6_gram408_right_eq box17503_6_gram409_checked box17503_6_gram410_checked

private def box17503_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram407_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram411_run0 : Option (Grid 11) := box17503_6_gram411_run0Rows.map Grid.ofRows
private theorem box17503_6_gram411_run0_eq : (box17503_6_gram407_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram411_run0 := by decide +kernel

private theorem box17503_6_gram411_run : box17503_6_gram407_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram411_run0 :=
  box17503_6_gram411_run0_eq

private def box17503_6_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram411_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram411_left : Option (Grid 11) := box17503_6_gram411_leftRows.map Grid.ofRows
private theorem box17503_6_gram411_left_eq : splitChild? row17503Orientation.signs box17503_6_gram411_run0 0 0 1 8 (74008417333978) false = box17503_6_gram411_left := by decide +kernel

private def box17503_6_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram411_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram411_right : Option (Grid 11) := box17503_6_gram411_rightRows.map Grid.ofRows
private theorem box17503_6_gram411_right_eq : splitChild? row17503Orientation.signs box17503_6_gram411_run0 0 0 1 8 (74008417333978) true = box17503_6_gram411_right := by decide +kernel

private def box17503_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram411_left.bind (run row17503Orientation.signs 8 0x90529281923121a09580321021a8a2859384918490844081904184a082a0a250431050a850a240a1a0818031))).map Grid.toRows)
private def box17503_6_gram412_run0 : Option (Grid 11) := box17503_6_gram412_run0Rows.map Grid.ofRows
private theorem box17503_6_gram412_run0_eq : (box17503_6_gram411_left.bind (run row17503Orientation.signs 8 0x90529281923121a09580321021a8a2859384918490844081904184a082a0a250431050a850a240a1a0818031)) = box17503_6_gram412_run0 := by decide +kernel

private def box17503_6_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram412_run0.bind (run row17503Orientation.signs 8 0x90529281923121a09580321021a8a2859384918490844081904184a0))).map Grid.toRows)
private def box17503_6_gram412_run8 : Option (Grid 11) := box17503_6_gram412_run8Rows.map Grid.ofRows
private theorem box17503_6_gram412_run8_eq : (box17503_6_gram412_run0.bind (run row17503Orientation.signs 8 0x90529281923121a09580321021a8a2859384918490844081904184a0)) = box17503_6_gram412_run8 := by decide +kernel

private def box17503_6_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram412_run8.bind (run row17503Orientation.signs 6 0x90529281923121a095803210))).map Grid.toRows)
private def box17503_6_gram412_run16 : Option (Grid 11) := box17503_6_gram412_run16Rows.map Grid.ofRows
private theorem box17503_6_gram412_run16_eq : (box17503_6_gram412_run8.bind (run row17503Orientation.signs 6 0x90529281923121a095803210)) = box17503_6_gram412_run16 := by decide +kernel

private theorem box17503_6_gram412_run : box17503_6_gram411_left.bind (run row17503Orientation.signs 22 0x90529281923121a09580321021a8a2859384918490844081904184a082a0a250431050a850a240a1a0818031) = box17503_6_gram412_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90529281923121a09580321021a8a2859384918490844081904184a082a0a250431050a850a240a1a0818031 box17503_6_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90529281923121a09580321021a8a2859384918490844081904184a0 box17503_6_gram412_run8_eq (box17503_6_gram412_run16_eq))

def box17503_6_gram412 : Tree 11 := .close 22 0x90529281923121a09580321021a8a2859384918490844081904184a082a0a250431050a850a240a1a0818031
private theorem box17503_6_gram412_checked : box17503_6_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram411_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram412_run (by decide +kernel)

private def box17503_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram411_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031))).map Grid.toRows)
private def box17503_6_gram413_run0 : Option (Grid 11) := box17503_6_gram413_run0Rows.map Grid.ofRows
private theorem box17503_6_gram413_run0_eq : (box17503_6_gram411_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031)) = box17503_6_gram413_run0 := by decide +kernel

private theorem box17503_6_gram413_run : box17503_6_gram411_right.bind (run row17503Orientation.signs 8 0x4081904184a051a050a8a08140818031) = box17503_6_gram413_run0 :=
  box17503_6_gram413_run0_eq

private def box17503_6_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram413_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram413_left : Option (Grid 11) := box17503_6_gram413_leftRows.map Grid.ofRows
private theorem box17503_6_gram413_left_eq : splitChild? row17503Orientation.signs box17503_6_gram413_run0 0 0 1 10 (133628207861626) false = box17503_6_gram413_left := by decide +kernel

private def box17503_6_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram413_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram413_right : Option (Grid 11) := box17503_6_gram413_rightRows.map Grid.ofRows
private theorem box17503_6_gram413_right_eq : splitChild? row17503Orientation.signs box17503_6_gram413_run0 0 0 1 10 (133628207861626) true = box17503_6_gram413_right := by decide +kernel

private def box17503_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram413_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9819276a2859781827187319580723070a891849084718387a1408184a087a350a2a381a081))).map Grid.toRows)
private def box17503_6_gram414_run0 : Option (Grid 11) := box17503_6_gram414_run0Rows.map Grid.ofRows
private theorem box17503_6_gram414_run0_eq : (box17503_6_gram413_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9819276a2859781827187319580723070a891849084718387a1408184a087a350a2a381a081)) = box17503_6_gram414_run0 := by decide +kernel

private def box17503_6_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram414_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819276a2859781827187319580723070a891849084))).map Grid.toRows)
private def box17503_6_gram414_run8 : Option (Grid 11) := box17503_6_gram414_run8Rows.map Grid.ofRows
private theorem box17503_6_gram414_run8_eq : (box17503_6_gram414_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819276a2859781827187319580723070a891849084)) = box17503_6_gram414_run8 := by decide +kernel

private def box17503_6_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram414_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a9819276a285))).map Grid.toRows)
private def box17503_6_gram414_run16 : Option (Grid 11) := box17503_6_gram414_run16Rows.map Grid.ofRows
private theorem box17503_6_gram414_run16_eq : (box17503_6_gram414_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a9819276a285)) = box17503_6_gram414_run16 := by decide +kernel

private theorem box17503_6_gram414_run : box17503_6_gram413_left.bind (run row17503Orientation.signs 22 0x8094905292a1a9819276a2859781827187319580723070a891849084718387a1408184a087a350a2a381a081) = box17503_6_gram414_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a1a9819276a2859781827187319580723070a891849084718387a1408184a087a350a2a381a081 box17503_6_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a9819276a2859781827187319580723070a891849084 box17503_6_gram414_run8_eq (box17503_6_gram414_run16_eq))

def box17503_6_gram414 : Tree 11 := .close 22 0x8094905292a1a9819276a2859781827187319580723070a891849084718387a1408184a087a350a2a381a081
private theorem box17503_6_gram414_checked : box17503_6_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram414_run (by decide +kernel)

private def box17503_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram413_right.bind (run row17503Orientation.signs 3 0x408184a0a041))).map Grid.toRows)
private def box17503_6_gram415_run0 : Option (Grid 11) := box17503_6_gram415_run0Rows.map Grid.ofRows
private theorem box17503_6_gram415_run0_eq : (box17503_6_gram413_right.bind (run row17503Orientation.signs 3 0x408184a0a041)) = box17503_6_gram415_run0 := by decide +kernel

private theorem box17503_6_gram415_run : box17503_6_gram413_right.bind (run row17503Orientation.signs 3 0x408184a0a041) = box17503_6_gram415_run0 :=
  box17503_6_gram415_run0_eq

private def box17503_6_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram415_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram415_left : Option (Grid 11) := box17503_6_gram415_leftRows.map Grid.ofRows
private theorem box17503_6_gram415_left_eq : splitChild? row17503Orientation.signs box17503_6_gram415_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram415_left := by decide +kernel

private def box17503_6_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram415_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram415_right : Option (Grid 11) := box17503_6_gram415_rightRows.map Grid.ofRows
private theorem box17503_6_gram415_right_eq : splitChild? row17503Orientation.signs box17503_6_gram415_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram415_right := by decide +kernel

private def box17503_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram415_left.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a0958051a850a8a285908487a3a381408184a0))).map Grid.toRows)
private def box17503_6_gram416_run0 : Option (Grid 11) := box17503_6_gram416_run0Rows.map Grid.ofRows
private theorem box17503_6_gram416_run0_eq : (box17503_6_gram415_left.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a0958051a850a8a285908487a3a381408184a0)) = box17503_6_gram416_run0 := by decide +kernel

private def box17503_6_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a09580))).map Grid.toRows)
private def box17503_6_gram416_run8 : Option (Grid 11) := box17503_6_gram416_run8Rows.map Grid.ofRows
private theorem box17503_6_gram416_run8_eq : (box17503_6_gram416_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a09580)) = box17503_6_gram416_run8 := by decide +kernel

private def box17503_6_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a02150))).map Grid.toRows)
private def box17503_6_gram416_run16 : Option (Grid 11) := box17503_6_gram416_run16Rows.map Grid.ofRows
private theorem box17503_6_gram416_run16_eq : (box17503_6_gram416_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a02150)) = box17503_6_gram416_run16 := by decide +kernel

private def box17503_6_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a28597819381))).map Grid.toRows)
private def box17503_6_gram416_run24 : Option (Grid 11) := box17503_6_gram416_run24Rows.map Grid.ofRows
private theorem box17503_6_gram416_run24_eq : (box17503_6_gram416_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a28597819381)) = box17503_6_gram416_run24 := by decide +kernel

private def box17503_6_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run24.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a2858271))).map Grid.toRows)
private def box17503_6_gram416_run32 : Option (Grid 11) := box17503_6_gram416_run32Rows.map Grid.ofRows
private theorem box17503_6_gram416_run32_eq : (box17503_6_gram416_run24.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a2858271)) = box17503_6_gram416_run32 := by decide +kernel

private def box17503_6_gram416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run32.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271))).map Grid.toRows)
private def box17503_6_gram416_run40 : Option (Grid 11) := box17503_6_gram416_run40Rows.map Grid.ofRows
private theorem box17503_6_gram416_run40_eq : (box17503_6_gram416_run32.bind (run row17503Orientation.signs 8 0x321032a921a9927672a5a28582a0a2858271)) = box17503_6_gram416_run40 := by decide +kernel

private def box17503_6_gram416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram416_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_6_gram416_run48 : Option (Grid 11) := box17503_6_gram416_run48Rows.map Grid.ofRows
private theorem box17503_6_gram416_run48_eq : (box17503_6_gram416_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_6_gram416_run48 := by decide +kernel

private theorem box17503_6_gram416_run : box17503_6_gram415_left.bind (run row17503Orientation.signs 49 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a0958051a850a8a285908487a3a381408184a0) = box17503_6_gram416_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a0958051a850a8a285908487a3a381408184a0 box17503_6_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a09580 box17503_6_gram416_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a02150 box17503_6_gram416_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a28597819381 box17503_6_gram416_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a2858271 box17503_6_gram416_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927672a5a28582a0a2858271 box17503_6_gram416_run40_eq (box17503_6_gram416_run48_eq))))))

def box17503_6_gram416 : Tree 11 := .close 49 0x321032a921a9927672a5a28582a0a2858271729692a1a2858271729692a1a285827121505198729692a1a981a2859781938182717296918492a1a981978184a0215075a851989184718387a1408184a0958051a850a8a285908487a3a381408184a0
private theorem box17503_6_gram416_checked : box17503_6_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram415_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram416_run (by decide +kernel)

private def box17503_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram415_right.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a0215075a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_6_gram417_run0 : Option (Grid 11) := box17503_6_gram417_run0Rows.map Grid.ofRows
private theorem box17503_6_gram417_run0_eq : (box17503_6_gram415_right.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a0215075a851a850a887a3a381a081408184a0)) = box17503_6_gram417_run0 := by decide +kernel

private def box17503_6_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram417_run0.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a02150))).map Grid.toRows)
private def box17503_6_gram417_run8 : Option (Grid 11) := box17503_6_gram417_run8Rows.map Grid.ofRows
private theorem box17503_6_gram417_run8_eq : (box17503_6_gram417_run0.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a02150)) = box17503_6_gram417_run8 := by decide +kernel

private def box17503_6_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram417_run8.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a0958091849084))).map Grid.toRows)
private def box17503_6_gram417_run16 : Option (Grid 11) := box17503_6_gram417_run16Rows.map Grid.ofRows
private theorem box17503_6_gram417_run16_eq : (box17503_6_gram417_run8.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859781873182a0958091849084)) = box17503_6_gram417_run16 := by decide +kernel

private def box17503_6_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram417_run16.bind (run row17503Orientation.signs 4 0xa28772969276a285))).map Grid.toRows)
private def box17503_6_gram417_run24 : Option (Grid 11) := box17503_6_gram417_run24Rows.map Grid.ofRows
private theorem box17503_6_gram417_run24_eq : (box17503_6_gram417_run16.bind (run row17503Orientation.signs 4 0xa28772969276a285)) = box17503_6_gram417_run24 := by decide +kernel

private theorem box17503_6_gram417_run : box17503_6_gram415_right.bind (run row17503Orientation.signs 28 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a0215075a851a850a887a3a381a081408184a0) = box17503_6_gram417_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a0215075a851a850a887a3a381a081408184a0 box17503_6_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a02150 box17503_6_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28772969276a285928572859781873182a0958091849084 box17503_6_gram417_run16_eq (box17503_6_gram417_run24_eq)))

def box17503_6_gram417 : Tree 11 := .close 28 0xa28772969276a285928572859781873182a095809184908471839062605287a14081a25184a0215075a851a850a887a3a381a081408184a0
private theorem box17503_6_gram417_checked : box17503_6_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram417_run (by decide +kernel)

def box17503_6_gram415 : Tree 11 := .split 3 0x408184a0a041 8 10 (-108188775249351) box17503_6_gram416 box17503_6_gram417
private theorem box17503_6_gram415_checked : box17503_6_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram413_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram415_run box17503_6_gram415_left_eq box17503_6_gram415_right_eq box17503_6_gram416_checked box17503_6_gram417_checked

def box17503_6_gram413 : Tree 11 := .split 8 0x4081904184a051a050a8a08140818031 1 10 (133628207861626) box17503_6_gram414 box17503_6_gram415
private theorem box17503_6_gram413_checked : box17503_6_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram411_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram413_run box17503_6_gram413_left_eq box17503_6_gram413_right_eq box17503_6_gram414_checked box17503_6_gram415_checked

def box17503_6_gram411 : Tree 11 := .split 1 0xa041 1 8 (74008417333978) box17503_6_gram412 box17503_6_gram413
private theorem box17503_6_gram411_checked : box17503_6_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram407_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram411_run box17503_6_gram411_left_eq box17503_6_gram411_right_eq box17503_6_gram412_checked box17503_6_gram413_checked

def box17503_6_gram407 : Tree 11 := .split 1 0x91a4 8 10 (-120908491555489) box17503_6_gram408 box17503_6_gram411
private theorem box17503_6_gram407_checked : box17503_6_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram397_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram407_run box17503_6_gram407_left_eq box17503_6_gram407_right_eq box17503_6_gram408_checked box17503_6_gram411_checked

def box17503_6_gram397 : Tree 11 := .split 1 0x8031 1 10 (120908491555488) box17503_6_gram398 box17503_6_gram407
private theorem box17503_6_gram397_checked : box17503_6_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram393_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram397_run box17503_6_gram397_left_eq box17503_6_gram397_right_eq box17503_6_gram398_checked box17503_6_gram407_checked

def box17503_6_gram393 : Tree 11 := .split 0 0x0 1 8 (49364742922310) box17503_6_gram394 box17503_6_gram397
private theorem box17503_6_gram393_checked : box17503_6_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram393_run box17503_6_gram393_left_eq box17503_6_gram393_right_eq box17503_6_gram394_checked box17503_6_gram397_checked

def box17503_6_gram367 : Tree 11 := .split 0 0x0 8 10 (-146347924167766) box17503_6_gram368 box17503_6_gram393
theorem box17503_6_gram367_checked : box17503_6_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram367_run box17503_6_gram367_left_eq box17503_6_gram367_right_eq box17503_6_gram368_checked box17503_6_gram393_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
