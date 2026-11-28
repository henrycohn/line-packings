module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram2_right.bind (run row5674Orientation.signs 8 0x90639132903260322130321082b5b29390639321213032102130321021303296))).map Grid.toRows)
private def box5674_6_gram50_run0 : Option (Grid 12) := box5674_6_gram50_run0Rows.map Grid.ofRows
private theorem box5674_6_gram50_run0_eq : (box5674_6_gram2_right.bind (run row5674Orientation.signs 8 0x90639132903260322130321082b5b29390639321213032102130321021303296)) = box5674_6_gram50_run0 := by decide +kernel

private def box5674_6_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram50_run0.bind (run row5674Orientation.signs 8 0x90639132903260322130321082b5b293))).map Grid.toRows)
private def box5674_6_gram50_run8 : Option (Grid 12) := box5674_6_gram50_run8Rows.map Grid.ofRows
private theorem box5674_6_gram50_run8_eq : (box5674_6_gram50_run0.bind (run row5674Orientation.signs 8 0x90639132903260322130321082b5b293)) = box5674_6_gram50_run8 := by decide +kernel

private theorem box5674_6_gram50_run : box5674_6_gram2_right.bind (run row5674Orientation.signs 16 0x90639132903260322130321082b5b29390639321213032102130321021303296) = box5674_6_gram50_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x90639132903260322130321082b5b29390639321213032102130321021303296 box5674_6_gram50_run0_eq (box5674_6_gram50_run8_eq)

private def box5674_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram50_run8 0 0 7 9 (-159796477886777) false).map Grid.toRows)
private def box5674_6_gram50_left : Option (Grid 12) := box5674_6_gram50_leftRows.map Grid.ofRows
private theorem box5674_6_gram50_left_eq : splitChild? row5674Orientation.signs box5674_6_gram50_run8 0 0 7 9 (-159796477886777) false = box5674_6_gram50_left := by decide +kernel

private def box5674_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram50_run8 0 0 7 9 (-159796477886777) true).map Grid.toRows)
private def box5674_6_gram50_right : Option (Grid 12) := box5674_6_gram50_rightRows.map Grid.ofRows
private theorem box5674_6_gram50_right_eq : splitChild? row5674Orientation.signs box5674_6_gram50_run8 0 0 7 9 (-159796477886777) true = box5674_6_gram50_right := by decide +kernel

private def box5674_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram50_left.bind (run row5674Orientation.signs 8 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295a2b3ba9395b8b9328192749898a7a397))).map Grid.toRows)
private def box5674_6_gram51_run0 : Option (Grid 12) := box5674_6_gram51_run0Rows.map Grid.ofRows
private theorem box5674_6_gram51_run0_eq : (box5674_6_gram50_left.bind (run row5674Orientation.signs 8 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295a2b3ba9395b8b9328192749898a7a397)) = box5674_6_gram51_run0 := by decide +kernel

private def box5674_6_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram51_run0.bind (run row5674Orientation.signs 8 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295))).map Grid.toRows)
private def box5674_6_gram51_run8 : Option (Grid 12) := box5674_6_gram51_run8Rows.map Grid.ofRows
private theorem box5674_6_gram51_run8_eq : (box5674_6_gram51_run0.bind (run row5674Orientation.signs 8 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295)) = box5674_6_gram51_run8 := by decide +kernel

private def box5674_6_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram51_run8.bind (run row5674Orientation.signs 6 0xb184a2b3b497a295ba93b162))).map Grid.toRows)
private def box5674_6_gram51_run16 : Option (Grid 12) := box5674_6_gram51_run16Rows.map Grid.ofRows
private theorem box5674_6_gram51_run16_eq : (box5674_6_gram51_run8.bind (run row5674Orientation.signs 6 0xb184a2b3b497a295ba93b162)) = box5674_6_gram51_run16 := by decide +kernel

private theorem box5674_6_gram51_run : box5674_6_gram50_left.bind (run row5674Orientation.signs 22 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295a2b3ba9395b8b9328192749898a7a397) = box5674_6_gram51_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295a2b3ba9395b8b9328192749898a7a397 box5674_6_gram51_run0_eq (run_from_eq row5674Orientation.signs 8 6 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295 box5674_6_gram51_run8_eq (box5674_6_gram51_run16_eq))

private def box5674_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram51_run16 0 0 1 9 (72205235382694) false).map Grid.toRows)
private def box5674_6_gram51_left : Option (Grid 12) := box5674_6_gram51_leftRows.map Grid.ofRows
private theorem box5674_6_gram51_left_eq : splitChild? row5674Orientation.signs box5674_6_gram51_run16 0 0 1 9 (72205235382694) false = box5674_6_gram51_left := by decide +kernel

private def box5674_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram51_run16 0 0 1 9 (72205235382694) true).map Grid.toRows)
private def box5674_6_gram51_right : Option (Grid 12) := box5674_6_gram51_rightRows.map Grid.ofRows
private theorem box5674_6_gram51_right_eq : splitChild? row5674Orientation.signs box5674_6_gram51_run16 0 0 1 9 (72205235382694) true = box5674_6_gram51_right := by decide +kernel

private def box5674_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram51_left.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193a3b28192b162ba52b9329132b2919321))).map Grid.toRows)
private def box5674_6_gram52_run0 : Option (Grid 12) := box5674_6_gram52_run0Rows.map Grid.ofRows
private theorem box5674_6_gram52_run0_eq : (box5674_6_gram51_left.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193a3b28192b162ba52b9329132b2919321)) = box5674_6_gram52_run0 := by decide +kernel

private def box5674_6_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram52_run0.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193))).map Grid.toRows)
private def box5674_6_gram52_run8 : Option (Grid 12) := box5674_6_gram52_run8Rows.map Grid.ofRows
private theorem box5674_6_gram52_run8_eq : (box5674_6_gram52_run0.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193)) = box5674_6_gram52_run8 := by decide +kernel

private def box5674_6_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram52_run8.bind (run row5674Orientation.signs 6 0x21a3a293a3b2a1b2b162ba32))).map Grid.toRows)
private def box5674_6_gram52_run16 : Option (Grid 12) := box5674_6_gram52_run16Rows.map Grid.ofRows
private theorem box5674_6_gram52_run16_eq : (box5674_6_gram52_run8.bind (run row5674Orientation.signs 6 0x21a3a293a3b2a1b2b162ba32)) = box5674_6_gram52_run16 := by decide +kernel

private theorem box5674_6_gram52_run : box5674_6_gram51_left.bind (run row5674Orientation.signs 22 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193a3b28192b162ba52b9329132b2919321) = box5674_6_gram52_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193a3b28192b162ba52b9329132b2919321 box5674_6_gram52_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193 box5674_6_gram52_run8_eq (box5674_6_gram52_run16_eq))

def box5674_6_gram52 : Tree 12 := .close 22 0x21a3a293a3b2a1b2b162ba32a132b2619321a397b184a2b3ba93a193a3b28192b162ba52b9329132b2919321
private theorem box5674_6_gram52_checked : box5674_6_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram52_run (by decide +kernel)

private def box5674_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram51_right.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b2914091b921))).map Grid.toRows)
private def box5674_6_gram53_run0 : Option (Grid 12) := box5674_6_gram53_run0Rows.map Grid.ofRows
private theorem box5674_6_gram53_run0_eq : (box5674_6_gram51_right.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b2914091b921)) = box5674_6_gram53_run0 := by decide +kernel

private def box5674_6_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210))).map Grid.toRows)
private def box5674_6_gram53_run8 : Option (Grid 12) := box5674_6_gram53_run8Rows.map Grid.ofRows
private theorem box5674_6_gram53_run8_eq : (box5674_6_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210)) = box5674_6_gram53_run8 := by decide +kernel

private theorem box5674_6_gram53_run : box5674_6_gram51_right.bind (run row5674Orientation.signs 16 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b2914091b921) = box5674_6_gram53_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b2914091b921 box5674_6_gram53_run0_eq (box5674_6_gram53_run8_eq)

def box5674_6_gram53 : Tree 12 := .close 16 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b2914091b921
private theorem box5674_6_gram53_checked : box5674_6_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram53_run (by decide +kernel)

def box5674_6_gram51 : Tree 12 := .split 22 0xb184a2b3b497a295ba93b162b93295b8b2a3ba93b932a2b3b2a3a295a2b3ba9395b8b9328192749898a7a397 1 9 (72205235382694) box5674_6_gram52 box5674_6_gram53
private theorem box5674_6_gram51_checked : box5674_6_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram51_run box5674_6_gram51_left_eq box5674_6_gram51_right_eq box5674_6_gram52_checked box5674_6_gram53_checked

private theorem box5674_6_gram54_run : box5674_6_gram50_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram50_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram50_right

private def box5674_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram50_right 0 0 1 9 (72205235382694) false).map Grid.toRows)
private def box5674_6_gram54_left : Option (Grid 12) := box5674_6_gram54_leftRows.map Grid.ofRows
private theorem box5674_6_gram54_left_eq : splitChild? row5674Orientation.signs box5674_6_gram50_right 0 0 1 9 (72205235382694) false = box5674_6_gram54_left := by decide +kernel

private def box5674_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram50_right 0 0 1 9 (72205235382694) true).map Grid.toRows)
private def box5674_6_gram54_right : Option (Grid 12) := box5674_6_gram54_rightRows.map Grid.ofRows
private theorem box5674_6_gram54_right_eq : splitChild? row5674Orientation.signs box5674_6_gram50_right 0 0 1 9 (72205235382694) true = box5674_6_gram54_right := by decide +kernel

private def box5674_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram54_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32a295a2b3ba93a39795b6b396b293b9329321))).map Grid.toRows)
private def box5674_6_gram55_run0 : Option (Grid 12) := box5674_6_gram55_run0Rows.map Grid.ofRows
private theorem box5674_6_gram55_run0_eq : (box5674_6_gram54_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32a295a2b3ba93a39795b6b396b293b9329321)) = box5674_6_gram55_run0 := by decide +kernel

private def box5674_6_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram55_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32a295))).map Grid.toRows)
private def box5674_6_gram55_run8 : Option (Grid 12) := box5674_6_gram55_run8Rows.map Grid.ofRows
private theorem box5674_6_gram55_run8_eq : (box5674_6_gram55_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32a295)) = box5674_6_gram55_run8 := by decide +kernel

private def box5674_6_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram55_run8.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_6_gram55_run16 : Option (Grid 12) := box5674_6_gram55_run16Rows.map Grid.ofRows
private theorem box5674_6_gram55_run16_eq : (box5674_6_gram55_run8.bind (run row5674Orientation.signs 1 0xba32)) = box5674_6_gram55_run16 := by decide +kernel

private theorem box5674_6_gram55_run : box5674_6_gram54_left.bind (run row5674Orientation.signs 17 0xba323296b2a592a5a2b3b2a3b3a2ba32a295a2b3ba93a39795b6b396b293b9329321) = box5674_6_gram55_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xba323296b2a592a5a2b3b2a3b3a2ba32a295a2b3ba93a39795b6b396b293b9329321 box5674_6_gram55_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3b3a2ba32a295 box5674_6_gram55_run8_eq (box5674_6_gram55_run16_eq))

def box5674_6_gram55 : Tree 12 := .close 17 0xba323296b2a592a5a2b3b2a3b3a2ba32a295a2b3ba93a39795b6b396b293b9329321
private theorem box5674_6_gram55_checked : box5674_6_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram55_run (by decide +kernel)

private def box5674_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b932a397))).map Grid.toRows)
private def box5674_6_gram56_run0 : Option (Grid 12) := box5674_6_gram56_run0Rows.map Grid.ofRows
private theorem box5674_6_gram56_run0_eq : (box5674_6_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b932a397)) = box5674_6_gram56_run0 := by decide +kernel

private theorem box5674_6_gram56_run : box5674_6_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b932a397) = box5674_6_gram56_run0 :=
  box5674_6_gram56_run0_eq

private def box5674_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram56_run0 0 0 3 9 (-97913483961702) false).map Grid.toRows)
private def box5674_6_gram56_left : Option (Grid 12) := box5674_6_gram56_leftRows.map Grid.ofRows
private theorem box5674_6_gram56_left_eq : splitChild? row5674Orientation.signs box5674_6_gram56_run0 0 0 3 9 (-97913483961702) false = box5674_6_gram56_left := by decide +kernel

private def box5674_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram56_run0 0 0 3 9 (-97913483961702) true).map Grid.toRows)
private def box5674_6_gram56_right : Option (Grid 12) := box5674_6_gram56_rightRows.map Grid.ofRows
private theorem box5674_6_gram56_right_eq : splitChild? row5674Orientation.signs box5674_6_gram56_run0 0 0 3 9 (-97913483961702) true = box5674_6_gram56_right := by decide +kernel

private def box5674_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram56_left.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091a397b396a2b3ba93b2939063b9324391))).map Grid.toRows)
private def box5674_6_gram57_run0 : Option (Grid 12) := box5674_6_gram57_run0Rows.map Grid.ofRows
private theorem box5674_6_gram57_run0_eq : (box5674_6_gram56_left.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091a397b396a2b3ba93b2939063b9324391)) = box5674_6_gram57_run0 := by decide +kernel

private def box5674_6_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram57_run0.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091))).map Grid.toRows)
private def box5674_6_gram57_run8 : Option (Grid 12) := box5674_6_gram57_run8Rows.map Grid.ofRows
private theorem box5674_6_gram57_run8_eq : (box5674_6_gram57_run0.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091)) = box5674_6_gram57_run8 := by decide +kernel

private def box5674_6_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram57_run8.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295))).map Grid.toRows)
private def box5674_6_gram57_run16 : Option (Grid 12) := box5674_6_gram57_run16Rows.map Grid.ofRows
private theorem box5674_6_gram57_run16_eq : (box5674_6_gram57_run8.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b194a2b3ba32b430b396a295)) = box5674_6_gram57_run16 := by decide +kernel

private def box5674_6_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram57_run16.bind (run row5674Orientation.signs 3 0x321021b63296))).map Grid.toRows)
private def box5674_6_gram57_run24 : Option (Grid 12) := box5674_6_gram57_run24Rows.map Grid.ofRows
private theorem box5674_6_gram57_run24_eq : (box5674_6_gram57_run16.bind (run row5674Orientation.signs 3 0x321021b63296)) = box5674_6_gram57_run24 := by decide +kernel

private theorem box5674_6_gram57_run : box5674_6_gram56_left.bind (run row5674Orientation.signs 27 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091a397b396a2b3ba93b2939063b9324391) = box5674_6_gram57_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091a397b396a2b3ba93b2939063b9324391 box5674_6_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091 box5674_6_gram57_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b63296b2a592a5b194a2b3ba32b430b396a295 box5674_6_gram57_run16_eq (box5674_6_gram57_run24_eq)))

def box5674_6_gram57 : Tree 12 := .close 27 0x321021b63296b2a592a5b194a2b3ba32b430b396a295a2b3b2a3ba93a3b295a2b062b9324091a397b396a2b3ba93b2939063b9324391
private theorem box5674_6_gram57_checked : box5674_6_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram57_run (by decide +kernel)

private def box5674_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram56_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932))).map Grid.toRows)
private def box5674_6_gram58_run0 : Option (Grid 12) := box5674_6_gram58_run0Rows.map Grid.ofRows
private theorem box5674_6_gram58_run0_eq : (box5674_6_gram56_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932)) = box5674_6_gram58_run0 := by decide +kernel

private theorem box5674_6_gram58_run : box5674_6_gram56_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932) = box5674_6_gram58_run0 :=
  box5674_6_gram58_run0_eq

def box5674_6_gram58 : Tree 12 := .close 7 0xba32a3973296a295ba939263b932
private theorem box5674_6_gram58_checked : box5674_6_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram58_run (by decide +kernel)

def box5674_6_gram56 : Tree 12 := .split 4 0xa29595b6b932a397 3 9 (-97913483961702) box5674_6_gram57 box5674_6_gram58
private theorem box5674_6_gram56_checked : box5674_6_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram56_run box5674_6_gram56_left_eq box5674_6_gram56_right_eq box5674_6_gram57_checked box5674_6_gram58_checked

def box5674_6_gram54 : Tree 12 := .split 0 0x0 1 9 (72205235382694) box5674_6_gram55 box5674_6_gram56
private theorem box5674_6_gram54_checked : box5674_6_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram54_run box5674_6_gram54_left_eq box5674_6_gram54_right_eq box5674_6_gram55_checked box5674_6_gram56_checked

def box5674_6_gram50 : Tree 12 := .split 16 0x90639132903260322130321082b5b29390639321213032102130321021303296 7 9 (-159796477886777) box5674_6_gram51 box5674_6_gram54
theorem box5674_6_gram50_checked : box5674_6_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram50_run box5674_6_gram50_left_eq box5674_6_gram50_right_eq box5674_6_gram51_checked box5674_6_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
