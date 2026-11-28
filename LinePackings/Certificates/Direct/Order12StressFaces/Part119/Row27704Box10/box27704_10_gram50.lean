module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

/-! # Gram checks for row 27704 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_10_gram50_run : box27704_10_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram0_right

private def box27704_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram0_right 0 0 2 3 (89150401939056) false).map Grid.toRows)
private def box27704_10_gram50_left : Option (Grid 12) := box27704_10_gram50_leftRows.map Grid.ofRows
private theorem box27704_10_gram50_left_eq : splitChild? row27704Orientation.signs box27704_10_gram0_right 0 0 2 3 (89150401939056) false = box27704_10_gram50_left := by decide +kernel

private def box27704_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram0_right 0 0 2 3 (89150401939056) true).map Grid.toRows)
private def box27704_10_gram50_right : Option (Grid 12) := box27704_10_gram50_rightRows.map Grid.ofRows
private theorem box27704_10_gram50_right_eq : splitChild? row27704Orientation.signs box27704_10_gram0_right 0 0 2 3 (89150401939056) true = box27704_10_gram50_right := by decide +kernel

private theorem box27704_10_gram51_run : box27704_10_gram50_left.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram50_left :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram50_left

private def box27704_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram50_left 0 0 0 8 (163038303686166) false).map Grid.toRows)
private def box27704_10_gram51_left : Option (Grid 12) := box27704_10_gram51_leftRows.map Grid.ofRows
private theorem box27704_10_gram51_left_eq : splitChild? row27704Orientation.signs box27704_10_gram50_left 0 0 0 8 (163038303686166) false = box27704_10_gram51_left := by decide +kernel

private def box27704_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram50_left 0 0 0 8 (163038303686166) true).map Grid.toRows)
private def box27704_10_gram51_right : Option (Grid 12) := box27704_10_gram51_rightRows.map Grid.ofRows
private theorem box27704_10_gram51_right_eq : splitChild? row27704Orientation.signs box27704_10_gram50_left 0 0 0 8 (163038303686166) true = box27704_10_gram51_right := by decide +kernel

private def box27704_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram51_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_10_gram52_run0 : Option (Grid 12) := box27704_10_gram52_run0Rows.map Grid.ofRows
private theorem box27704_10_gram52_run0_eq : (box27704_10_gram51_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_10_gram52_run0 := by decide +kernel

private theorem box27704_10_gram52_run : box27704_10_gram51_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_10_gram52_run0 :=
  box27704_10_gram52_run0_eq

private def box27704_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram52_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box27704_10_gram52_left : Option (Grid 12) := box27704_10_gram52_leftRows.map Grid.ofRows
private theorem box27704_10_gram52_left_eq : splitChild? row27704Orientation.signs box27704_10_gram52_run0 0 0 2 3 (56778060401653) false = box27704_10_gram52_left := by decide +kernel

private def box27704_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram52_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box27704_10_gram52_right : Option (Grid 12) := box27704_10_gram52_rightRows.map Grid.ofRows
private theorem box27704_10_gram52_right_eq : splitChild? row27704Orientation.signs box27704_10_gram52_run0 0 0 2 3 (56778060401653) true = box27704_10_gram52_right := by decide +kernel

private def box27704_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram52_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130))).map Grid.toRows)
private def box27704_10_gram53_run0 : Option (Grid 12) := box27704_10_gram53_run0Rows.map Grid.ofRows
private theorem box27704_10_gram53_run0_eq : (box27704_10_gram52_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130)) = box27704_10_gram53_run0 := by decide +kernel

private theorem box27704_10_gram53_run : box27704_10_gram52_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130) = box27704_10_gram53_run0 :=
  box27704_10_gram53_run0_eq

private def box27704_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram53_run0 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box27704_10_gram53_left : Option (Grid 12) := box27704_10_gram53_leftRows.map Grid.ofRows
private theorem box27704_10_gram53_left_eq : splitChild? row27704Orientation.signs box27704_10_gram53_run0 0 0 0 8 (140631616471862) false = box27704_10_gram53_left := by decide +kernel

private def box27704_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram53_run0 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box27704_10_gram53_right : Option (Grid 12) := box27704_10_gram53_rightRows.map Grid.ofRows
private theorem box27704_10_gram53_right_eq : splitChild? row27704Orientation.signs box27704_10_gram53_run0 0 0 0 8 (140631616471862) true = box27704_10_gram53_right := by decide +kernel

private def box27704_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram53_left.bind (run row27704Orientation.signs 8 0x4081953184909083b481438091808130))).map Grid.toRows)
private def box27704_10_gram54_run0 : Option (Grid 12) := box27704_10_gram54_run0Rows.map Grid.ofRows
private theorem box27704_10_gram54_run0_eq : (box27704_10_gram53_left.bind (run row27704Orientation.signs 8 0x4081953184909083b481438091808130)) = box27704_10_gram54_run0 := by decide +kernel

private theorem box27704_10_gram54_run : box27704_10_gram53_left.bind (run row27704Orientation.signs 8 0x4081953184909083b481438091808130) = box27704_10_gram54_run0 :=
  box27704_10_gram54_run0_eq

private def box27704_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram54_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box27704_10_gram54_left : Option (Grid 12) := box27704_10_gram54_leftRows.map Grid.ofRows
private theorem box27704_10_gram54_left_eq : splitChild? row27704Orientation.signs box27704_10_gram54_run0 0 0 2 3 (40591889632951) false = box27704_10_gram54_left := by decide +kernel

private def box27704_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram54_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box27704_10_gram54_right : Option (Grid 12) := box27704_10_gram54_rightRows.map Grid.ofRows
private theorem box27704_10_gram54_right_eq : splitChild? row27704Orientation.signs box27704_10_gram54_run0 0 0 2 3 (40591889632951) true = box27704_10_gram54_right := by decide +kernel

private def box27704_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram54_left.bind (run row27704Orientation.signs 22 0x9283b4824281b4508250a1b5ba8185415410b053b132b0325032b451b051542152b3b263b132823052302130))).map Grid.toRows)
private def box27704_10_gram55_run0 : Option (Grid 12) := box27704_10_gram55_run0Rows.map Grid.ofRows
private theorem box27704_10_gram55_run0_eq : (box27704_10_gram54_left.bind (run row27704Orientation.signs 22 0x9283b4824281b4508250a1b5ba8185415410b053b132b0325032b451b051542152b3b263b132823052302130)) = box27704_10_gram55_run0 := by decide +kernel

private theorem box27704_10_gram55_run : box27704_10_gram54_left.bind (run row27704Orientation.signs 22 0x9283b4824281b4508250a1b5ba8185415410b053b132b0325032b451b051542152b3b263b132823052302130) = box27704_10_gram55_run0 :=
  box27704_10_gram55_run0_eq

private def box27704_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram55_run0 0 0 0 8 (129428272864710) false).map Grid.toRows)
private def box27704_10_gram55_left : Option (Grid 12) := box27704_10_gram55_leftRows.map Grid.ofRows
private theorem box27704_10_gram55_left_eq : splitChild? row27704Orientation.signs box27704_10_gram55_run0 0 0 0 8 (129428272864710) false = box27704_10_gram55_left := by decide +kernel

private def box27704_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram55_run0 0 0 0 8 (129428272864710) true).map Grid.toRows)
private def box27704_10_gram55_right : Option (Grid 12) := box27704_10_gram55_rightRows.map Grid.ofRows
private theorem box27704_10_gram55_right_eq : splitChild? row27704Orientation.signs box27704_10_gram55_run0 0 0 0 8 (129428272864710) true = box27704_10_gram55_right := by decide +kernel

private def box27704_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram55_left.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b09842a7b296a1b5b482b1827182ba81a481a28142814081854154b08490b950b45082509540923054109083b482b182428140818541952154b08490918082308130))).map Grid.toRows)
private def box27704_10_gram56_run0 : Option (Grid 12) := box27704_10_gram56_run0Rows.map Grid.ofRows
private theorem box27704_10_gram56_run0_eq : (box27704_10_gram55_left.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b09842a7b296a1b5b482b1827182ba81a481a28142814081854154b08490b950b45082509540923054109083b482b182428140818541952154b08490918082308130)) = box27704_10_gram56_run0 := by decide +kernel

private def box27704_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram56_run0.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b098))).map Grid.toRows)
private def box27704_10_gram56_run32 : Option (Grid 12) := box27704_10_gram56_run32Rows.map Grid.ofRows
private theorem box27704_10_gram56_run32_eq : (box27704_10_gram56_run0.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b098)) = box27704_10_gram56_run32 := by decide +kernel

private def box27704_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram56_run32.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0))).map Grid.toRows)
private def box27704_10_gram56_run64 : Option (Grid 12) := box27704_10_gram56_run64Rows.map Grid.ofRows
private theorem box27704_10_gram56_run64_eq : (box27704_10_gram56_run32.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0)) = box27704_10_gram56_run64 := by decide +kernel

private def box27704_10_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram56_run64.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381))).map Grid.toRows)
private def box27704_10_gram56_run96 : Option (Grid 12) := box27704_10_gram56_run96Rows.map Grid.ofRows
private theorem box27704_10_gram56_run96_eq : (box27704_10_gram56_run64.bind (run row27704Orientation.signs 32 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381)) = box27704_10_gram56_run96 := by decide +kernel

private def box27704_10_gram56_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram56_run96.bind (run row27704Orientation.signs 22 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2))).map Grid.toRows)
private def box27704_10_gram56_run128 : Option (Grid 12) := box27704_10_gram56_run128Rows.map Grid.ofRows
private theorem box27704_10_gram56_run128_eq : (box27704_10_gram56_run96.bind (run row27704Orientation.signs 22 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2)) = box27704_10_gram56_run128 := by decide +kernel

private theorem box27704_10_gram56_run : box27704_10_gram55_left.bind (run row27704Orientation.signs 150 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b09842a7b296a1b5b482b1827182ba81a481a28142814081854154b08490b950b45082509540923054109083b482b182428140818541952154b08490918082308130) = box27704_10_gram56_run128 :=
  run_from_eq row27704Orientation.signs 32 118 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b09842a7b296a1b5b482b1827182ba81a481a28142814081854154b08490b950b45082509540923054109083b482b182428140818541952154b08490918082308130 box27704_10_gram56_run0_eq (run_from_eq row27704Orientation.signs 32 86 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b098 box27704_10_gram56_run32_eq (run_from_eq row27704Orientation.signs 32 54 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0 box27704_10_gram56_run64_eq (run_from_eq row27704Orientation.signs 32 22 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381 box27704_10_gram56_run96_eq (box27704_10_gram56_run128_eq))))

def box27704_10_gram56 : Tree 12 := .close 150 0x504242815031532154b02180b4508240b420842052b8b09852a742a7b29682a582b4a27452b39283756385b2b482b3827382a47276427342b0325032a481a28142b0b950b4509540b09842a7b296a1b582b4a27465b352b392836492b482b382b182ba32b0325032a481a381a28154b042b0a490a380b950b45082509540431095b8b09842a7b296a1b5a27452b3928385b2b482b382b182ba32b0325032a481a281a0814081854154b042b0a4908490a380b950b4508250954095b8b09842a7a287b296a1b552b39283b482b182b032ba81a481a281a08140818741854154b08490b9508250954095b8b09842a7b296a1b5b482b1827182ba81a481a28142814081854154b08490b950b45082509540923054109083b482b182428140818541952154b08490918082308130
private theorem box27704_10_gram56_checked : box27704_10_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram56_run (by decide +kernel)

private def box27704_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram55_right.bind (run row27704Orientation.signs 7 0x43988490a4814081874184908130))).map Grid.toRows)
private def box27704_10_gram57_run0 : Option (Grid 12) := box27704_10_gram57_run0Rows.map Grid.ofRows
private theorem box27704_10_gram57_run0_eq : (box27704_10_gram55_right.bind (run row27704Orientation.signs 7 0x43988490a4814081874184908130)) = box27704_10_gram57_run0 := by decide +kernel

private theorem box27704_10_gram57_run : box27704_10_gram55_right.bind (run row27704Orientation.signs 7 0x43988490a4814081874184908130) = box27704_10_gram57_run0 :=
  box27704_10_gram57_run0_eq

private def box27704_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram57_run0 0 0 2 3 (32498804248600) false).map Grid.toRows)
private def box27704_10_gram57_left : Option (Grid 12) := box27704_10_gram57_leftRows.map Grid.ofRows
private theorem box27704_10_gram57_left_eq : splitChild? row27704Orientation.signs box27704_10_gram57_run0 0 0 2 3 (32498804248600) false = box27704_10_gram57_left := by decide +kernel

private def box27704_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram57_run0 0 0 2 3 (32498804248600) true).map Grid.toRows)
private def box27704_10_gram57_right : Option (Grid 12) := box27704_10_gram57_rightRows.map Grid.ofRows
private theorem box27704_10_gram57_right_eq : splitChild? row27704Orientation.signs box27704_10_gram57_run0 0 0 2 3 (32498804248600) true = box27704_10_gram57_right := by decide +kernel

private def box27704_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram57_left.bind (run row27704Orientation.signs 13 0x42a7a287a2b5ba8552b3b26385b2b382b3524281823052302130))).map Grid.toRows)
private def box27704_10_gram58_run0 : Option (Grid 12) := box27704_10_gram58_run0Rows.map Grid.ofRows
private theorem box27704_10_gram58_run0_eq : (box27704_10_gram57_left.bind (run row27704Orientation.signs 13 0x42a7a287a2b5ba8552b3b26385b2b382b3524281823052302130)) = box27704_10_gram58_run0 := by decide +kernel

private theorem box27704_10_gram58_run : box27704_10_gram57_left.bind (run row27704Orientation.signs 13 0x42a7a287a2b5ba8552b3b26385b2b382b3524281823052302130) = box27704_10_gram58_run0 :=
  box27704_10_gram58_run0_eq

def box27704_10_gram58 : Tree 12 := .close 13 0x42a7a287a2b5ba8552b3b26385b2b382b3524281823052302130
private theorem box27704_10_gram58_checked : box27704_10_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram58_run (by decide +kernel)

private def box27704_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram57_right.bind (run row27704Orientation.signs 14 0x82a5a27452b3b263a472a28142818541423154214280823052302130))).map Grid.toRows)
private def box27704_10_gram59_run0 : Option (Grid 12) := box27704_10_gram59_run0Rows.map Grid.ofRows
private theorem box27704_10_gram59_run0_eq : (box27704_10_gram57_right.bind (run row27704Orientation.signs 14 0x82a5a27452b3b263a472a28142818541423154214280823052302130)) = box27704_10_gram59_run0 := by decide +kernel

private theorem box27704_10_gram59_run : box27704_10_gram57_right.bind (run row27704Orientation.signs 14 0x82a5a27452b3b263a472a28142818541423154214280823052302130) = box27704_10_gram59_run0 :=
  box27704_10_gram59_run0_eq

def box27704_10_gram59 : Tree 12 := .close 14 0x82a5a27452b3b263a472a28142818541423154214280823052302130
private theorem box27704_10_gram59_checked : box27704_10_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram59_run (by decide +kernel)

def box27704_10_gram57 : Tree 12 := .split 7 0x43988490a4814081874184908130 2 3 (32498804248600) box27704_10_gram58 box27704_10_gram59
private theorem box27704_10_gram57_checked : box27704_10_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram57_run box27704_10_gram57_left_eq box27704_10_gram57_right_eq box27704_10_gram58_checked box27704_10_gram59_checked

def box27704_10_gram55 : Tree 12 := .split 22 0x9283b4824281b4508250a1b5ba8185415410b053b132b0325032b451b051542152b3b263b132823052302130 0 8 (129428272864710) box27704_10_gram56 box27704_10_gram57
private theorem box27704_10_gram55_checked : box27704_10_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram55_run box27704_10_gram55_left_eq box27704_10_gram55_right_eq box27704_10_gram56_checked box27704_10_gram57_checked

private def box27704_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram54_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132423182302130))).map Grid.toRows)
private def box27704_10_gram60_run0 : Option (Grid 12) := box27704_10_gram60_run0Rows.map Grid.ofRows
private theorem box27704_10_gram60_run0_eq : (box27704_10_gram54_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132423182302130)) = box27704_10_gram60_run0 := by decide +kernel

private theorem box27704_10_gram60_run : box27704_10_gram54_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132423182302130) = box27704_10_gram60_run0 :=
  box27704_10_gram60_run0_eq

def box27704_10_gram60 : Tree 12 := .close 10 0x42a7a274a472a481a281a1b5b132423182302130
private theorem box27704_10_gram60_checked : box27704_10_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram60_run (by decide +kernel)

def box27704_10_gram54 : Tree 12 := .split 8 0x4081953184909083b481438091808130 2 3 (40591889632951) box27704_10_gram55 box27704_10_gram60
private theorem box27704_10_gram54_checked : box27704_10_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram54_run box27704_10_gram54_left_eq box27704_10_gram54_right_eq box27704_10_gram55_checked box27704_10_gram60_checked

private def box27704_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram53_right.bind (run row27704Orientation.signs 32 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba814081849091409130813081939083809191409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914031914081934391409191404091913091849083849091808130))).map Grid.toRows)
private def box27704_10_gram61_run0 : Option (Grid 12) := box27704_10_gram61_run0Rows.map Grid.ofRows
private theorem box27704_10_gram61_run0_eq : (box27704_10_gram53_right.bind (run row27704Orientation.signs 32 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba814081849091409130813081939083809191409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914031914081934391409191404091913091849083849091808130)) = box27704_10_gram61_run0 := by decide +kernel

private def box27704_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram61_run0.bind (run row27704Orientation.signs 32 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba8140818490914091308130819390838091914091308193908380914081849091409130819390838091408184909140913081939083809140818490))).map Grid.toRows)
private def box27704_10_gram61_run32 : Option (Grid 12) := box27704_10_gram61_run32Rows.map Grid.ofRows
private theorem box27704_10_gram61_run32_eq : (box27704_10_gram61_run0.bind (run row27704Orientation.signs 32 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba8140818490914091308130819390838091914091308193908380914081849091409130819390838091408184909140913081939083809140818490)) = box27704_10_gram61_run32 := by decide +kernel

private def box27704_10_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram61_run32.bind (run row27704Orientation.signs 13 0xa1b581939083a0918091ba8140818490914091308130a1b58193))).map Grid.toRows)
private def box27704_10_gram61_run64 : Option (Grid 12) := box27704_10_gram61_run64Rows.map Grid.ofRows
private theorem box27704_10_gram61_run64_eq : (box27704_10_gram61_run32.bind (run row27704Orientation.signs 13 0xa1b581939083a0918091ba8140818490914091308130a1b58193)) = box27704_10_gram61_run64 := by decide +kernel

private theorem box27704_10_gram61_run : box27704_10_gram53_right.bind (run row27704Orientation.signs 77 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba814081849091409130813081939083809191409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914031914081934391409191404091913091849083849091808130) = box27704_10_gram61_run64 :=
  run_from_eq row27704Orientation.signs 32 45 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba814081849091409130813081939083809191409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914031914081934391409191404091913091849083849091808130 box27704_10_gram61_run0_eq (run_from_eq row27704Orientation.signs 32 13 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba8140818490914091308130819390838091914091308193908380914081849091409130819390838091408184909140913081939083809140818490 box27704_10_gram61_run32_eq (box27704_10_gram61_run64_eq))

private def box27704_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram61_run64 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box27704_10_gram61_left : Option (Grid 12) := box27704_10_gram61_leftRows.map Grid.ofRows
private theorem box27704_10_gram61_left_eq : splitChild? row27704Orientation.signs box27704_10_gram61_run64 0 0 2 3 (40591889632951) false = box27704_10_gram61_left := by decide +kernel

private def box27704_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram61_run64 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box27704_10_gram61_right : Option (Grid 12) := box27704_10_gram61_rightRows.map Grid.ofRows
private theorem box27704_10_gram61_right_eq : splitChild? row27704Orientation.signs box27704_10_gram61_run64 0 0 2 3 (40591889632951) true = box27704_10_gram61_right := by decide +kernel

private def box27704_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram61_left.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032a091ba814081b451b05180419531952154218490a480a380914091308130a1b552b3819392839083b263b132a091809140818490914082305230913081302130))).map Grid.toRows)
private def box27704_10_gram62_run0 : Option (Grid 12) := box27704_10_gram62_run0Rows.map Grid.ofRows
private theorem box27704_10_gram62_run0_eq : (box27704_10_gram61_left.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032a091ba814081b451b05180419531952154218490a480a380914091308130a1b552b3819392839083b263b132a091809140818490914082305230913081302130)) = box27704_10_gram62_run0 := by decide +kernel

private def box27704_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram62_run0.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032))).map Grid.toRows)
private def box27704_10_gram62_run32 : Option (Grid 12) := box27704_10_gram62_run32Rows.map Grid.ofRows
private theorem box27704_10_gram62_run32_eq : (box27704_10_gram62_run0.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032)) = box27704_10_gram62_run32 := by decide +kernel

private def box27704_10_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram62_run32.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b3))).map Grid.toRows)
private def box27704_10_gram62_run64 : Option (Grid 12) := box27704_10_gram62_run64Rows.map Grid.ofRows
private theorem box27704_10_gram62_run64_eq : (box27704_10_gram62_run32.bind (run row27704Orientation.signs 32 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b3)) = box27704_10_gram62_run64 := by decide +kernel

private def box27704_10_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram62_run64.bind (run row27704Orientation.signs 15 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b098))).map Grid.toRows)
private def box27704_10_gram62_run96 : Option (Grid 12) := box27704_10_gram62_run96Rows.map Grid.ofRows
private theorem box27704_10_gram62_run96_eq : (box27704_10_gram62_run64.bind (run row27704Orientation.signs 15 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b098)) = box27704_10_gram62_run96 := by decide +kernel

private theorem box27704_10_gram62_run : box27704_10_gram61_left.bind (run row27704Orientation.signs 111 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032a091ba814081b451b05180419531952154218490a480a380914091308130a1b552b3819392839083b263b132a091809140818490914082305230913081302130) = box27704_10_gram62_run96 :=
  run_from_eq row27704Orientation.signs 32 79 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032a091ba814081b451b05180419531952154218490a480a380914091308130a1b552b3819392839083b263b132a091809140818490914082305230913081302130 box27704_10_gram62_run0_eq (run_from_eq row27704Orientation.signs 32 47 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032 box27704_10_gram62_run32_eq (run_from_eq row27704Orientation.signs 32 15 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b3 box27704_10_gram62_run64_eq (box27704_10_gram62_run96_eq)))

def box27704_10_gram62 : Tree 12 := .close 111 0x82a552a4a274a4725432a481a281854154b042b0b450825082408130b09842a7a1b5a274a2b381939083b053ba32b4325432a4915091a28140818541804195b042b084905490a480a3809140823091308130b198b09842a7a1b5a274a2b38193b4839083ba32a4914391a091a981a2814081804195b042b0b4908490a480a380b950b4509140913081305410b09842a7a1b5a2b381939083b053b1325032a091ba814081b451b05180419531952154218490a480a380914091308130a1b552b3819392839083b263b132a091809140818490914082305230913081302130
private theorem box27704_10_gram62_checked : box27704_10_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram62_run (by decide +kernel)

private def box27704_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram61_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814231a48082302130))).map Grid.toRows)
private def box27704_10_gram63_run0 : Option (Grid 12) := box27704_10_gram63_run0Rows.map Grid.ofRows
private theorem box27704_10_gram63_run0_eq : (box27704_10_gram61_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814231a48082302130)) = box27704_10_gram63_run0 := by decide +kernel

private theorem box27704_10_gram63_run : box27704_10_gram61_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814231a48082302130) = box27704_10_gram63_run0 :=
  box27704_10_gram63_run0_eq

def box27704_10_gram63 : Tree 12 := .close 7 0x42a7a274a2814231a48082302130
private theorem box27704_10_gram63_checked : box27704_10_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram63_run (by decide +kernel)

def box27704_10_gram61 : Tree 12 := .split 77 0xa1b581939083a0918091ba8140818490914091308130a1b5819390838091ba814081849091409130813081939083809191409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914031914081934391409191404091913091849083849091808130 2 3 (40591889632951) box27704_10_gram62 box27704_10_gram63
private theorem box27704_10_gram61_checked : box27704_10_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram61_run box27704_10_gram61_left_eq box27704_10_gram61_right_eq box27704_10_gram62_checked box27704_10_gram63_checked

def box27704_10_gram53 : Tree 12 := .split 5 0xba81b13252b6b2632130 0 8 (140631616471862) box27704_10_gram54 box27704_10_gram61
private theorem box27704_10_gram53_checked : box27704_10_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram53_run box27704_10_gram53_left_eq box27704_10_gram53_right_eq box27704_10_gram54_checked box27704_10_gram61_checked

private def box27704_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram52_right.bind (run row27704Orientation.signs 7 0xba81b13282b3b263b28182302130))).map Grid.toRows)
private def box27704_10_gram64_run0 : Option (Grid 12) := box27704_10_gram64_run0Rows.map Grid.ofRows
private theorem box27704_10_gram64_run0_eq : (box27704_10_gram52_right.bind (run row27704Orientation.signs 7 0xba81b13282b3b263b28182302130)) = box27704_10_gram64_run0 := by decide +kernel

private theorem box27704_10_gram64_run : box27704_10_gram52_right.bind (run row27704Orientation.signs 7 0xba81b13282b3b263b28182302130) = box27704_10_gram64_run0 :=
  box27704_10_gram64_run0_eq

private def box27704_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram64_run0 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box27704_10_gram64_left : Option (Grid 12) := box27704_10_gram64_leftRows.map Grid.ofRows
private theorem box27704_10_gram64_left_eq : splitChild? row27704Orientation.signs box27704_10_gram64_run0 0 0 0 8 (140631616471862) false = box27704_10_gram64_left := by decide +kernel

private def box27704_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram64_run0 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box27704_10_gram64_right : Option (Grid 12) := box27704_10_gram64_rightRows.map Grid.ofRows
private theorem box27704_10_gram64_right_eq : splitChild? row27704Orientation.signs box27704_10_gram64_run0 0 0 0 8 (140631616471862) true = box27704_10_gram64_right := by decide +kernel

private def box27704_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram64_left.bind (run row27704Orientation.signs 3 0x908343808130))).map Grid.toRows)
private def box27704_10_gram65_run0 : Option (Grid 12) := box27704_10_gram65_run0Rows.map Grid.ofRows
private theorem box27704_10_gram65_run0_eq : (box27704_10_gram64_left.bind (run row27704Orientation.signs 3 0x908343808130)) = box27704_10_gram65_run0 := by decide +kernel

private theorem box27704_10_gram65_run : box27704_10_gram64_left.bind (run row27704Orientation.signs 3 0x908343808130) = box27704_10_gram65_run0 :=
  box27704_10_gram65_run0_eq

private def box27704_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram65_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box27704_10_gram65_left : Option (Grid 12) := box27704_10_gram65_leftRows.map Grid.ofRows
private theorem box27704_10_gram65_left_eq : splitChild? row27704Orientation.signs box27704_10_gram65_run0 0 0 2 3 (72964231170354) false = box27704_10_gram65_left := by decide +kernel

private def box27704_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram65_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box27704_10_gram65_right : Option (Grid 12) := box27704_10_gram65_rightRows.map Grid.ofRows
private theorem box27704_10_gram65_right_eq : splitChild? row27704Orientation.signs box27704_10_gram65_run0 0 0 2 3 (72964231170354) true = box27704_10_gram65_right := by decide +kernel

private def box27704_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram65_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428142318230))).map Grid.toRows)
private def box27704_10_gram66_run0 : Option (Grid 12) := box27704_10_gram66_run0Rows.map Grid.ofRows
private theorem box27704_10_gram66_run0_eq : (box27704_10_gram65_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428142318230)) = box27704_10_gram66_run0 := by decide +kernel

private theorem box27704_10_gram66_run : box27704_10_gram65_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428142318230) = box27704_10_gram66_run0 :=
  box27704_10_gram66_run0_eq

def box27704_10_gram66 : Tree 12 := .close 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428142318230
private theorem box27704_10_gram66_checked : box27704_10_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram66_run (by decide +kernel)

private def box27704_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram65_right.bind (run row27704Orientation.signs 27 0xa274a472a2818241a49042a7a1b5a274a082a472b132ba81a281a490a290a1b582b3b2839283a182a082b13242814231a28082302130))).map Grid.toRows)
private def box27704_10_gram67_run0 : Option (Grid 12) := box27704_10_gram67_run0Rows.map Grid.ofRows
private theorem box27704_10_gram67_run0_eq : (box27704_10_gram65_right.bind (run row27704Orientation.signs 27 0xa274a472a2818241a49042a7a1b5a274a082a472b132ba81a281a490a290a1b582b3b2839283a182a082b13242814231a28082302130)) = box27704_10_gram67_run0 := by decide +kernel

private theorem box27704_10_gram67_run : box27704_10_gram65_right.bind (run row27704Orientation.signs 27 0xa274a472a2818241a49042a7a1b5a274a082a472b132ba81a281a490a290a1b582b3b2839283a182a082b13242814231a28082302130) = box27704_10_gram67_run0 :=
  box27704_10_gram67_run0_eq

def box27704_10_gram67 : Tree 12 := .close 27 0xa274a472a2818241a49042a7a1b5a274a082a472b132ba81a281a490a290a1b582b3b2839283a182a082b13242814231a28082302130
private theorem box27704_10_gram67_checked : box27704_10_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram67_run (by decide +kernel)

def box27704_10_gram65 : Tree 12 := .split 3 0x908343808130 2 3 (72964231170354) box27704_10_gram66 box27704_10_gram67
private theorem box27704_10_gram65_checked : box27704_10_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram65_run box27704_10_gram65_left_eq box27704_10_gram65_right_eq box27704_10_gram66_checked box27704_10_gram67_checked

private def box27704_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram64_right.bind (run row27704Orientation.signs 32 0x827487a2874282a1a281849042a7a1b58193ba81a281a4809140b198a1b58193a082b1324091a28091409130b283a0839083b9824081423184904380918082308130))).map Grid.toRows)
private def box27704_10_gram68_run0 : Option (Grid 12) := box27704_10_gram68_run0Rows.map Grid.ofRows
private theorem box27704_10_gram68_run0_eq : (box27704_10_gram64_right.bind (run row27704Orientation.signs 32 0x827487a2874282a1a281849042a7a1b58193ba81a281a4809140b198a1b58193a082b1324091a28091409130b283a0839083b9824081423184904380918082308130)) = box27704_10_gram68_run0 := by decide +kernel

private def box27704_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram68_run0.bind (run row27704Orientation.signs 1 0x8274))).map Grid.toRows)
private def box27704_10_gram68_run32 : Option (Grid 12) := box27704_10_gram68_run32Rows.map Grid.ofRows
private theorem box27704_10_gram68_run32_eq : (box27704_10_gram68_run0.bind (run row27704Orientation.signs 1 0x8274)) = box27704_10_gram68_run32 := by decide +kernel

private theorem box27704_10_gram68_run : box27704_10_gram64_right.bind (run row27704Orientation.signs 33 0x827487a2874282a1a281849042a7a1b58193ba81a281a4809140b198a1b58193a082b1324091a28091409130b283a0839083b9824081423184904380918082308130) = box27704_10_gram68_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0x827487a2874282a1a281849042a7a1b58193ba81a281a4809140b198a1b58193a082b1324091a28091409130b283a0839083b9824081423184904380918082308130 box27704_10_gram68_run0_eq (box27704_10_gram68_run32_eq)

def box27704_10_gram68 : Tree 12 := .close 33 0x827487a2874282a1a281849042a7a1b58193ba81a281a4809140b198a1b58193a082b1324091a28091409130b283a0839083b9824081423184904380918082308130
private theorem box27704_10_gram68_checked : box27704_10_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram68_run (by decide +kernel)

def box27704_10_gram64 : Tree 12 := .split 7 0xba81b13282b3b263b28182302130 0 8 (140631616471862) box27704_10_gram65 box27704_10_gram68
private theorem box27704_10_gram64_checked : box27704_10_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram64_run box27704_10_gram64_left_eq box27704_10_gram64_right_eq box27704_10_gram65_checked box27704_10_gram68_checked

def box27704_10_gram52 : Tree 12 := .split 2 0xa0839083 2 3 (56778060401653) box27704_10_gram53 box27704_10_gram64
private theorem box27704_10_gram52_checked : box27704_10_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram52_run box27704_10_gram52_left_eq box27704_10_gram52_right_eq box27704_10_gram53_checked box27704_10_gram64_checked

private def box27704_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram51_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_10_gram69_run0 : Option (Grid 12) := box27704_10_gram69_run0Rows.map Grid.ofRows
private theorem box27704_10_gram69_run0_eq : (box27704_10_gram51_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_10_gram69_run0 := by decide +kernel

private theorem box27704_10_gram69_run : box27704_10_gram51_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_10_gram69_run0 :=
  box27704_10_gram69_run0_eq

private def box27704_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram69_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box27704_10_gram69_left : Option (Grid 12) := box27704_10_gram69_leftRows.map Grid.ofRows
private theorem box27704_10_gram69_left_eq : splitChild? row27704Orientation.signs box27704_10_gram69_run0 0 0 2 3 (56778060401653) false = box27704_10_gram69_left := by decide +kernel

private def box27704_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram69_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box27704_10_gram69_right : Option (Grid 12) := box27704_10_gram69_rightRows.map Grid.ofRows
private theorem box27704_10_gram69_right_eq : splitChild? row27704Orientation.signs box27704_10_gram69_run0 0 0 2 3 (56778060401653) true = box27704_10_gram69_right := by decide +kernel

private theorem box27704_10_gram70_run : box27704_10_gram69_left.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram69_left :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram69_left

private def box27704_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram69_left 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box27704_10_gram70_left : Option (Grid 12) := box27704_10_gram70_leftRows.map Grid.ofRows
private theorem box27704_10_gram70_left_eq : splitChild? row27704Orientation.signs box27704_10_gram69_left 0 0 0 8 (185444990900470) false = box27704_10_gram70_left := by decide +kernel

private def box27704_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram69_left 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box27704_10_gram70_right : Option (Grid 12) := box27704_10_gram70_rightRows.map Grid.ofRows
private theorem box27704_10_gram70_right_eq : splitChild? row27704Orientation.signs box27704_10_gram69_left 0 0 0 8 (185444990900470) true = box27704_10_gram70_right := by decide +kernel

private def box27704_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram70_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_10_gram71_run0 : Option (Grid 12) := box27704_10_gram71_run0Rows.map Grid.ofRows
private theorem box27704_10_gram71_run0_eq : (box27704_10_gram70_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_10_gram71_run0 := by decide +kernel

private theorem box27704_10_gram71_run : box27704_10_gram70_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_10_gram71_run0 :=
  box27704_10_gram71_run0_eq

def box27704_10_gram71 : Tree 12 := .close 3 0x109391808130
private theorem box27704_10_gram71_checked : box27704_10_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram71_run (by decide +kernel)

private def box27704_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram70_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_10_gram72_run0 : Option (Grid 12) := box27704_10_gram72_run0Rows.map Grid.ofRows
private theorem box27704_10_gram72_run0_eq : (box27704_10_gram70_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_10_gram72_run0 := by decide +kernel

private theorem box27704_10_gram72_run : box27704_10_gram70_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_10_gram72_run0 :=
  box27704_10_gram72_run0_eq

def box27704_10_gram72 : Tree 12 := .close 3 0x983191808130
private theorem box27704_10_gram72_checked : box27704_10_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram72_run (by decide +kernel)

def box27704_10_gram70 : Tree 12 := .split 0 0x0 0 8 (185444990900470) box27704_10_gram71 box27704_10_gram72
private theorem box27704_10_gram70_checked : box27704_10_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram70_run box27704_10_gram70_left_eq box27704_10_gram70_right_eq box27704_10_gram71_checked box27704_10_gram72_checked

private def box27704_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram69_right.bind (run row27704Orientation.signs 4 0x823032b882b38230))).map Grid.toRows)
private def box27704_10_gram73_run0 : Option (Grid 12) := box27704_10_gram73_run0Rows.map Grid.ofRows
private theorem box27704_10_gram73_run0_eq : (box27704_10_gram69_right.bind (run row27704Orientation.signs 4 0x823032b882b38230)) = box27704_10_gram73_run0 := by decide +kernel

private theorem box27704_10_gram73_run : box27704_10_gram69_right.bind (run row27704Orientation.signs 4 0x823032b882b38230) = box27704_10_gram73_run0 :=
  box27704_10_gram73_run0_eq

def box27704_10_gram73 : Tree 12 := .close 4 0x823032b882b38230
private theorem box27704_10_gram73_checked : box27704_10_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram73_run (by decide +kernel)

def box27704_10_gram69 : Tree 12 := .split 2 0x91409083 2 3 (56778060401653) box27704_10_gram70 box27704_10_gram73
private theorem box27704_10_gram69_checked : box27704_10_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram69_run box27704_10_gram69_left_eq box27704_10_gram69_right_eq box27704_10_gram70_checked box27704_10_gram73_checked

def box27704_10_gram51 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box27704_10_gram52 box27704_10_gram69
private theorem box27704_10_gram51_checked : box27704_10_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram51_run box27704_10_gram51_left_eq box27704_10_gram51_right_eq box27704_10_gram52_checked box27704_10_gram69_checked

private def box27704_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram50_right.bind (run row27704Orientation.signs 32 0xa274a472a28142314321a4902130321042a7a1b59083a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_10_gram74_run0 : Option (Grid 12) := box27704_10_gram74_run0Rows.map Grid.ofRows
private theorem box27704_10_gram74_run0_eq : (box27704_10_gram50_right.bind (run row27704Orientation.signs 32 0xa274a472a28142314321a4902130321042a7a1b59083a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130)) = box27704_10_gram74_run0 := by decide +kernel

private def box27704_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram74_run0.bind (run row27704Orientation.signs 12 0xa274a472a28142314321a4902130321042a7a1b59083a182))).map Grid.toRows)
private def box27704_10_gram74_run32 : Option (Grid 12) := box27704_10_gram74_run32Rows.map Grid.ofRows
private theorem box27704_10_gram74_run32_eq : (box27704_10_gram74_run0.bind (run row27704Orientation.signs 12 0xa274a472a28142314321a4902130321042a7a1b59083a182)) = box27704_10_gram74_run32 := by decide +kernel

private theorem box27704_10_gram74_run : box27704_10_gram50_right.bind (run row27704Orientation.signs 44 0xa274a472a28142314321a4902130321042a7a1b59083a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130) = box27704_10_gram74_run32 :=
  run_from_eq row27704Orientation.signs 32 12 0xa274a472a28142314321a4902130321042a7a1b59083a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130 box27704_10_gram74_run0_eq (box27704_10_gram74_run32_eq)

def box27704_10_gram74 : Tree 12 := .close 44 0xa274a472a28142314321a4902130321042a7a1b59083a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130
private theorem box27704_10_gram74_checked : box27704_10_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram74_run (by decide +kernel)

def box27704_10_gram50 : Tree 12 := .split 0 0x0 2 3 (89150401939056) box27704_10_gram51 box27704_10_gram74
theorem box27704_10_gram50_checked : box27704_10_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram50_run box27704_10_gram50_left_eq box27704_10_gram50_right_eq box27704_10_gram51_checked box27704_10_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
