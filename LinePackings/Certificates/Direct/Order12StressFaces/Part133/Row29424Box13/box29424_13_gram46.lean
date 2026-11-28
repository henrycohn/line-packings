module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.Bounds

/-! # Gram checks for row 29424 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram45_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_13_gram46_run0 : Option (Grid 12) := box29424_13_gram46_run0Rows.map Grid.ofRows
private theorem box29424_13_gram46_run0_eq : (box29424_13_gram45_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_13_gram46_run0 := by decide +kernel

private theorem box29424_13_gram46_run : box29424_13_gram45_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_13_gram46_run0 :=
  box29424_13_gram46_run0_eq

private def box29424_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram46_run0 0 0 2 4 (-119142115076111) false).map Grid.toRows)
private def box29424_13_gram46_left : Option (Grid 12) := box29424_13_gram46_leftRows.map Grid.ofRows
private theorem box29424_13_gram46_left_eq : splitChild? row29424Orientation.signs box29424_13_gram46_run0 0 0 2 4 (-119142115076111) false = box29424_13_gram46_left := by decide +kernel

private def box29424_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram46_run0 0 0 2 4 (-119142115076111) true).map Grid.toRows)
private def box29424_13_gram46_right : Option (Grid 12) := box29424_13_gram46_rightRows.map Grid.ofRows
private theorem box29424_13_gram46_right_eq : splitChild? row29424Orientation.signs box29424_13_gram46_run0 0 0 2 4 (-119142115076111) true = box29424_13_gram46_right := by decide +kernel

private def box29424_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram46_left.bind (run row29424Orientation.signs 27 0x9132928191329281a670a098617421749083a682a072834081407140a287607470828672847287428764764283213240814021408420))).map Grid.toRows)
private def box29424_13_gram47_run0 : Option (Grid 12) := box29424_13_gram47_run0Rows.map Grid.ofRows
private theorem box29424_13_gram47_run0_eq : (box29424_13_gram46_left.bind (run row29424Orientation.signs 27 0x9132928191329281a670a098617421749083a682a072834081407140a287607470828672847287428764764283213240814021408420)) = box29424_13_gram47_run0 := by decide +kernel

private theorem box29424_13_gram47_run : box29424_13_gram46_left.bind (run row29424Orientation.signs 27 0x9132928191329281a670a098617421749083a682a072834081407140a287607470828672847287428764764283213240814021408420) = box29424_13_gram47_run0 :=
  box29424_13_gram47_run0_eq

private def box29424_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram47_run0 0 0 0 8 (179459543405102) false).map Grid.toRows)
private def box29424_13_gram47_left : Option (Grid 12) := box29424_13_gram47_leftRows.map Grid.ofRows
private theorem box29424_13_gram47_left_eq : splitChild? row29424Orientation.signs box29424_13_gram47_run0 0 0 0 8 (179459543405102) false = box29424_13_gram47_left := by decide +kernel

private def box29424_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram47_run0 0 0 0 8 (179459543405102) true).map Grid.toRows)
private def box29424_13_gram47_right : Option (Grid 12) := box29424_13_gram47_rightRows.map Grid.ofRows
private theorem box29424_13_gram47_right_eq : splitChild? row29424Orientation.signs box29424_13_gram47_run0 0 0 0 8 (179459543405102) true = box29424_13_gram47_right := by decide +kernel

private def box29424_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram47_left.bind (run row29424Orientation.signs 32 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470a098a087b496b196b1656174217490439782a0729732913290329681658194819281b8619421734071408130a287978270828742913292813280834081408420))).map Grid.toRows)
private def box29424_13_gram48_run0 : Option (Grid 12) := box29424_13_gram48_run0Rows.map Grid.ofRows
private theorem box29424_13_gram48_run0_eq : (box29424_13_gram47_left.bind (run row29424Orientation.signs 32 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470a098a087b496b196b1656174217490439782a0729732913290329681658194819281b8619421734071408130a287978270828742913292813280834081408420)) = box29424_13_gram48_run0 := by decide +kernel

private def box29424_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram48_run0.bind (run row29424Orientation.signs 27 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470))).map Grid.toRows)
private def box29424_13_gram48_run32 : Option (Grid 12) := box29424_13_gram48_run32Rows.map Grid.ofRows
private theorem box29424_13_gram48_run32_eq : (box29424_13_gram48_run0.bind (run row29424Orientation.signs 27 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470)) = box29424_13_gram48_run32 := by decide +kernel

private theorem box29424_13_gram48_run : box29424_13_gram47_left.bind (run row29424Orientation.signs 59 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470a098a087b496b196b1656174217490439782a0729732913290329681658194819281b8619421734071408130a287978270828742913292813280834081408420) = box29424_13_gram48_run32 :=
  run_from_eq row29424Orientation.signs 32 27 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470a098a087b496b196b1656174217490439782a0729732913290329681658194819281b8619421734071408130a287978270828742913292813280834081408420 box29424_13_gram48_run0_eq (box29424_13_gram48_run32_eq)

def box29424_13_gram48 : Tree 12 := .close 59 0x9062903296b1329160919231903191b6b1a5ba84b8919681a470a198b496a1b5b165ba84a084913265b1b891968192819421a970a470a098a087b496b196b1656174217490439782a0729732913290329681658194819281b8619421734071408130a287978270828742913292813280834081408420
private theorem box29424_13_gram48_checked : box29424_13_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram48_run (by decide +kernel)

private def box29424_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram47_right.bind (run row29424Orientation.signs 23 0x904397829732913294819281734071408130a098a687904397827082913290329481928132808340814084208320))).map Grid.toRows)
private def box29424_13_gram49_run0 : Option (Grid 12) := box29424_13_gram49_run0Rows.map Grid.ofRows
private theorem box29424_13_gram49_run0_eq : (box29424_13_gram47_right.bind (run row29424Orientation.signs 23 0x904397829732913294819281734071408130a098a687904397827082913290329481928132808340814084208320)) = box29424_13_gram49_run0 := by decide +kernel

private theorem box29424_13_gram49_run : box29424_13_gram47_right.bind (run row29424Orientation.signs 23 0x904397829732913294819281734071408130a098a687904397827082913290329481928132808340814084208320) = box29424_13_gram49_run0 :=
  box29424_13_gram49_run0_eq

private def box29424_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram49_run0 0 0 2 4 (-127279391358330) false).map Grid.toRows)
private def box29424_13_gram49_left : Option (Grid 12) := box29424_13_gram49_leftRows.map Grid.ofRows
private theorem box29424_13_gram49_left_eq : splitChild? row29424Orientation.signs box29424_13_gram49_run0 0 0 2 4 (-127279391358330) false = box29424_13_gram49_left := by decide +kernel

private def box29424_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram49_run0 0 0 2 4 (-127279391358330) true).map Grid.toRows)
private def box29424_13_gram49_right : Option (Grid 12) := box29424_13_gram49_rightRows.map Grid.ofRows
private theorem box29424_13_gram49_right_eq : splitChild? row29424Orientation.signs box29424_13_gram49_run0 0 0 2 4 (-127279391358330) true = box29424_13_gram49_right := by decide +kernel

private def box29424_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram49_left.bind (run row29424Orientation.signs 6 0x412042878764867276428420))).map Grid.toRows)
private def box29424_13_gram50_run0 : Option (Grid 12) := box29424_13_gram50_run0Rows.map Grid.ofRows
private theorem box29424_13_gram50_run0_eq : (box29424_13_gram49_left.bind (run row29424Orientation.signs 6 0x412042878764867276428420)) = box29424_13_gram50_run0 := by decide +kernel

private theorem box29424_13_gram50_run : box29424_13_gram49_left.bind (run row29424Orientation.signs 6 0x412042878764867276428420) = box29424_13_gram50_run0 :=
  box29424_13_gram50_run0_eq

def box29424_13_gram50 : Tree 12 := .close 6 0x412042878764867276428420
private theorem box29424_13_gram50_checked : box29424_13_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram50_run (by decide +kernel)

private def box29424_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram49_right.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196a08461742174904397329132968194819281b86194213280a970a4708340734081407140a486a086b165a6846584617421746074867284727062874276426042))).map Grid.toRows)
private def box29424_13_gram51_run0 : Option (Grid 12) := box29424_13_gram51_run0Rows.map Grid.ofRows
private theorem box29424_13_gram51_run0_eq : (box29424_13_gram49_right.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196a08461742174904397329132968194819281b86194213280a970a4708340734081407140a486a086b165a6846584617421746074867284727062874276426042)) = box29424_13_gram51_run0 := by decide +kernel

private def box29424_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram51_run0.bind (run row29424Orientation.signs 30 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196))).map Grid.toRows)
private def box29424_13_gram51_run32 : Option (Grid 12) := box29424_13_gram51_run32Rows.map Grid.ofRows
private theorem box29424_13_gram51_run32_eq : (box29424_13_gram51_run0.bind (run row29424Orientation.signs 30 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196)) = box29424_13_gram51_run32 := by decide +kernel

private theorem box29424_13_gram51_run : box29424_13_gram49_right.bind (run row29424Orientation.signs 62 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196a08461742174904397329132968194819281b86194213280a970a4708340734081407140a486a086b165a6846584617421746074867284727062874276426042) = box29424_13_gram51_run32 :=
  run_from_eq row29424Orientation.signs 32 30 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196a08461742174904397329132968194819281b86194213280a970a4708340734081407140a486a086b165a6846584617421746074867284727062874276426042 box29424_13_gram51_run0_eq (box29424_13_gram51_run32_eq)

def box29424_13_gram51 : Tree 12 := .close 62 0x923191b6b1a5ba849672b8919681b861a47097a8a198b496a1b5b1a5ba84a08496729132b8919681948192819421a970a470813097a8a198b496b196a08461742174904397329132968194819281b86194213280a970a4708340734081407140a486a086b165a6846584617421746074867284727062874276426042
private theorem box29424_13_gram51_checked : box29424_13_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram51_run (by decide +kernel)

def box29424_13_gram49 : Tree 12 := .split 23 0x904397829732913294819281734071408130a098a687904397827082913290329481928132808340814084208320 2 4 (-127279391358330) box29424_13_gram50 box29424_13_gram51
private theorem box29424_13_gram49_checked : box29424_13_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram49_run box29424_13_gram49_left_eq box29424_13_gram49_right_eq box29424_13_gram50_checked box29424_13_gram51_checked

def box29424_13_gram47 : Tree 12 := .split 27 0x9132928191329281a670a098617421749083a682a072834081407140a287607470828672847287428764764283213240814021408420 0 8 (179459543405102) box29424_13_gram48 box29424_13_gram49
private theorem box29424_13_gram47_checked : box29424_13_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram47_run box29424_13_gram47_left_eq box29424_13_gram47_right_eq box29424_13_gram48_checked box29424_13_gram49_checked

private def box29424_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram46_right.bind (run row29424Orientation.signs 21 0x632160213240976152613241962173402140617421747062604296819731734071406174607476427042))).map Grid.toRows)
private def box29424_13_gram52_run0 : Option (Grid 12) := box29424_13_gram52_run0Rows.map Grid.ofRows
private theorem box29424_13_gram52_run0_eq : (box29424_13_gram46_right.bind (run row29424Orientation.signs 21 0x632160213240976152613241962173402140617421747062604296819731734071406174607476427042)) = box29424_13_gram52_run0 := by decide +kernel

private theorem box29424_13_gram52_run : box29424_13_gram46_right.bind (run row29424Orientation.signs 21 0x632160213240976152613241962173402140617421747062604296819731734071406174607476427042) = box29424_13_gram52_run0 :=
  box29424_13_gram52_run0_eq

private def box29424_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram52_run0 0 0 0 8 (179459543405102) false).map Grid.toRows)
private def box29424_13_gram52_left : Option (Grid 12) := box29424_13_gram52_leftRows.map Grid.ofRows
private theorem box29424_13_gram52_left_eq : splitChild? row29424Orientation.signs box29424_13_gram52_run0 0 0 0 8 (179459543405102) false = box29424_13_gram52_left := by decide +kernel

private def box29424_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram52_run0 0 0 0 8 (179459543405102) true).map Grid.toRows)
private def box29424_13_gram52_right : Option (Grid 12) := box29424_13_gram52_rightRows.map Grid.ofRows
private theorem box29424_13_gram52_right_eq : splitChild? row29424Orientation.signs box29424_13_gram52_run0 0 0 0 8 (179459543405102) true = box29424_13_gram52_right := by decide +kernel

private def box29424_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram52_left.bind (run row29424Orientation.signs 20 0xa970a098a970a09890439421a082973292817340b1656584a2847082913292818740814084208320))).map Grid.toRows)
private def box29424_13_gram53_run0 : Option (Grid 12) := box29424_13_gram53_run0Rows.map Grid.ofRows
private theorem box29424_13_gram53_run0_eq : (box29424_13_gram52_left.bind (run row29424Orientation.signs 20 0xa970a098a970a09890439421a082973292817340b1656584a2847082913292818740814084208320)) = box29424_13_gram53_run0 := by decide +kernel

private theorem box29424_13_gram53_run : box29424_13_gram52_left.bind (run row29424Orientation.signs 20 0xa970a098a970a09890439421a082973292817340b1656584a2847082913292818740814084208320) = box29424_13_gram53_run0 :=
  box29424_13_gram53_run0_eq

private def box29424_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram53_run0 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram53_left : Option (Grid 12) := box29424_13_gram53_leftRows.map Grid.ofRows
private theorem box29424_13_gram53_left_eq : splitChild? row29424Orientation.signs box29424_13_gram53_run0 0 0 2 4 (-111004838793892) false = box29424_13_gram53_left := by decide +kernel

private def box29424_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram53_run0 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram53_right : Option (Grid 12) := box29424_13_gram53_rightRows.map Grid.ofRows
private theorem box29424_13_gram53_right_eq : splitChild? row29424Orientation.signs box29424_13_gram53_run0 0 0 2 4 (-111004838793892) true = box29424_13_gram53_right := by decide +kernel

private def box29424_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram53_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b3927162913296819281b26186216321a3707340a398a198a098b396b19661747082967271627062874276426042973291329032928183403240814021408420))).map Grid.toRows)
private def box29424_13_gram54_run0 : Option (Grid 12) := box29424_13_gram54_run0Rows.map Grid.ofRows
private theorem box29424_13_gram54_run0_eq : (box29424_13_gram53_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b3927162913296819281b26186216321a3707340a398a198a098b396b19661747082967271627062874276426042973291329032928183403240814021408420)) = box29424_13_gram54_run0 := by decide +kernel

private def box29424_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram54_run0.bind (run row29424Orientation.signs 5 0x91b6b1a56174ba73b763))).map Grid.toRows)
private def box29424_13_gram54_run32 : Option (Grid 12) := box29424_13_gram54_run32Rows.map Grid.ofRows
private theorem box29424_13_gram54_run32_eq : (box29424_13_gram54_run0.bind (run row29424Orientation.signs 5 0x91b6b1a56174ba73b763)) = box29424_13_gram54_run32 := by decide +kernel

private theorem box29424_13_gram54_run : box29424_13_gram53_left.bind (run row29424Orientation.signs 37 0x91b6b1a56174ba73b763b3927162913296819281b26186216321a3707340a398a198a098b396b19661747082967271627062874276426042973291329032928183403240814021408420) = box29424_13_gram54_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0x91b6b1a56174ba73b763b3927162913296819281b26186216321a3707340a398a198a098b396b19661747082967271627062874276426042973291329032928183403240814021408420 box29424_13_gram54_run0_eq (box29424_13_gram54_run32_eq)

def box29424_13_gram54 : Tree 12 := .close 37 0x91b6b1a56174ba73b763b3927162913296819281b26186216321a3707340a398a198a098b396b19661747082967271627062874276426042973291329032928183403240814021408420
private theorem box29424_13_gram54_checked : box29424_13_gram54.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram54_run (by decide +kernel)

private def box29424_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram53_right.bind (run row29424Orientation.signs 27 0x91b6b1a56174ba73b7639621a3707340a398a198a098b396706276426042913290329681928196218621632183403240814021408420))).map Grid.toRows)
private def box29424_13_gram55_run0 : Option (Grid 12) := box29424_13_gram55_run0Rows.map Grid.ofRows
private theorem box29424_13_gram55_run0_eq : (box29424_13_gram53_right.bind (run row29424Orientation.signs 27 0x91b6b1a56174ba73b7639621a3707340a398a198a098b396706276426042913290329681928196218621632183403240814021408420)) = box29424_13_gram55_run0 := by decide +kernel

private theorem box29424_13_gram55_run : box29424_13_gram53_right.bind (run row29424Orientation.signs 27 0x91b6b1a56174ba73b7639621a3707340a398a198a098b396706276426042913290329681928196218621632183403240814021408420) = box29424_13_gram55_run0 :=
  box29424_13_gram55_run0_eq

def box29424_13_gram55 : Tree 12 := .close 27 0x91b6b1a56174ba73b7639621a3707340a398a198a098b396706276426042913290329681928196218621632183403240814021408420
private theorem box29424_13_gram55_checked : box29424_13_gram55.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram55_run (by decide +kernel)

def box29424_13_gram53 : Tree 12 := .split 20 0xa970a098a970a09890439421a082973292817340b1656584a2847082913292818740814084208320 2 4 (-111004838793892) box29424_13_gram54 box29424_13_gram55
private theorem box29424_13_gram53_checked : box29424_13_gram53.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram53_run box29424_13_gram53_left_eq box29424_13_gram53_right_eq box29424_13_gram54_checked box29424_13_gram55_checked

private def box29424_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram52_right.bind (run row29424Orientation.signs 32 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521904390829732913252619421a97065b9a098b396b1969281a47196219521a186a0829082a6729732913290329281a28491329281528186218140813084208320))).map Grid.toRows)
private def box29424_13_gram56_run0 : Option (Grid 12) := box29424_13_gram56_run0Rows.map Grid.ofRows
private theorem box29424_13_gram56_run0_eq : (box29424_13_gram52_right.bind (run row29424Orientation.signs 32 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521904390829732913252619421a97065b9a098b396b1969281a47196219521a186a0829082a6729732913290329281a28491329281528186218140813084208320)) = box29424_13_gram56_run0 := by decide +kernel

private def box29424_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram56_run0.bind (run row29424Orientation.signs 26 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521))).map Grid.toRows)
private def box29424_13_gram56_run32 : Option (Grid 12) := box29424_13_gram56_run32Rows.map Grid.ofRows
private theorem box29424_13_gram56_run32_eq : (box29424_13_gram56_run0.bind (run row29424Orientation.signs 26 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521)) = box29424_13_gram56_run32 := by decide +kernel

private theorem box29424_13_gram56_run : box29424_13_gram52_right.bind (run row29424Orientation.signs 58 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521904390829732913252619421a97065b9a098b396b1969281a47196219521a186a0829082a6729732913290329281a28491329281528186218140813084208320) = box29424_13_gram56_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521904390829732913252619421a97065b9a098b396b1969281a47196219521a186a0829082a6729732913290329281a28491329281528186218140813084208320 box29424_13_gram56_run0_eq (box29424_13_gram56_run32_eq)

private def box29424_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram56_run32 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram56_left : Option (Grid 12) := box29424_13_gram56_leftRows.map Grid.ofRows
private theorem box29424_13_gram56_left_eq : splitChild? row29424Orientation.signs box29424_13_gram56_run32 0 0 2 4 (-111004838793892) false = box29424_13_gram56_left := by decide +kernel

private def box29424_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram56_run32 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram56_right : Option (Grid 12) := box29424_13_gram56_rightRows.map Grid.ofRows
private theorem box29424_13_gram56_right_eq : splitChild? row29424Orientation.signs box29424_13_gram56_run32 0 0 2 4 (-111004838793892) true = box29424_13_gram56_right := by decide +kernel

private def box29424_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram56_left.bind (run row29424Orientation.signs 32 0x75b3b7a375a3ba53b392b762b2919281b361b2615321a37073406340a398b196b1a5a0846174ba73b763b39283929672b7627162706276426042973291329281b26152616321a3403240814021408420))).map Grid.toRows)
private def box29424_13_gram57_run0 : Option (Grid 12) := box29424_13_gram57_run0Rows.map Grid.ofRows
private theorem box29424_13_gram57_run0_eq : (box29424_13_gram56_left.bind (run row29424Orientation.signs 32 0x75b3b7a375a3ba53b392b762b2919281b361b2615321a37073406340a398b196b1a5a0846174ba73b763b39283929672b7627162706276426042973291329281b26152616321a3403240814021408420)) = box29424_13_gram57_run0 := by decide +kernel

private def box29424_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram57_run0.bind (run row29424Orientation.signs 8 0x75b3b7a375a3ba53b392b762b2919281))).map Grid.toRows)
private def box29424_13_gram57_run32 : Option (Grid 12) := box29424_13_gram57_run32Rows.map Grid.ofRows
private theorem box29424_13_gram57_run32_eq : (box29424_13_gram57_run0.bind (run row29424Orientation.signs 8 0x75b3b7a375a3ba53b392b762b2919281)) = box29424_13_gram57_run32 := by decide +kernel

private theorem box29424_13_gram57_run : box29424_13_gram56_left.bind (run row29424Orientation.signs 40 0x75b3b7a375a3ba53b392b762b2919281b361b2615321a37073406340a398b196b1a5a0846174ba73b763b39283929672b7627162706276426042973291329281b26152616321a3403240814021408420) = box29424_13_gram57_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x75b3b7a375a3ba53b392b762b2919281b361b2615321a37073406340a398b196b1a5a0846174ba73b763b39283929672b7627162706276426042973291329281b26152616321a3403240814021408420 box29424_13_gram57_run0_eq (box29424_13_gram57_run32_eq)

def box29424_13_gram57 : Tree 12 := .close 40 0x75b3b7a375a3ba53b392b762b2919281b361b2615321a37073406340a398b196b1a5a0846174ba73b763b39283929672b7627162706276426042973291329281b26152616321a3403240814021408420
private theorem box29424_13_gram57_checked : box29424_13_gram57.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram57_run (by decide +kernel)

private def box29424_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram56_right.bind (run row29424Orientation.signs 23 0x916296b1928191b6b1a56174ba73b763b39271627642913296819281b261962186216321a3403240814021408420))).map Grid.toRows)
private def box29424_13_gram58_run0 : Option (Grid 12) := box29424_13_gram58_run0Rows.map Grid.ofRows
private theorem box29424_13_gram58_run0_eq : (box29424_13_gram56_right.bind (run row29424Orientation.signs 23 0x916296b1928191b6b1a56174ba73b763b39271627642913296819281b261962186216321a3403240814021408420)) = box29424_13_gram58_run0 := by decide +kernel

private theorem box29424_13_gram58_run : box29424_13_gram56_right.bind (run row29424Orientation.signs 23 0x916296b1928191b6b1a56174ba73b763b39271627642913296819281b261962186216321a3403240814021408420) = box29424_13_gram58_run0 :=
  box29424_13_gram58_run0_eq

def box29424_13_gram58 : Tree 12 := .close 23 0x916296b1928191b6b1a56174ba73b763b39271627642913296819281b261962186216321a3403240814021408420
private theorem box29424_13_gram58_checked : box29424_13_gram58.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram58_run (by decide +kernel)

def box29424_13_gram56 : Tree 12 := .split 58 0xa086b165a651a67065b9a0869521a670a0865261a65165b99521526165b9a398a19896219521a970a6705261a47065b9a0989521904390829732913252619421a97065b9a098b396b1969281a47196219521a186a0829082a6729732913290329281a28491329281528186218140813084208320 2 4 (-111004838793892) box29424_13_gram57 box29424_13_gram58
private theorem box29424_13_gram56_checked : box29424_13_gram56.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram56_run box29424_13_gram56_left_eq box29424_13_gram56_right_eq box29424_13_gram57_checked box29424_13_gram58_checked

def box29424_13_gram52 : Tree 12 := .split 21 0x632160213240976152613241962173402140617421747062604296819731734071406174607476427042 0 8 (179459543405102) box29424_13_gram53 box29424_13_gram56
private theorem box29424_13_gram52_checked : box29424_13_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram52_run box29424_13_gram52_left_eq box29424_13_gram52_right_eq box29424_13_gram53_checked box29424_13_gram56_checked

def box29424_13_gram46 : Tree 12 := .split 3 0x847287608130 2 4 (-119142115076111) box29424_13_gram47 box29424_13_gram52
theorem box29424_13_gram46_checked : box29424_13_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram46_run box29424_13_gram46_left_eq box29424_13_gram46_right_eq box29424_13_gram47_checked box29424_13_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
