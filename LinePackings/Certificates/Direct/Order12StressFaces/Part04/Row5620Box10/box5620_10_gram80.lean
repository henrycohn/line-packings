module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram2_right.bind (run row5620Orientation.signs 8 0x829393212130512032109184816298322130321082935062603293212130321021303296))).map Grid.toRows)
private def box5620_10_gram80_run0 : Option (Grid 12) := box5620_10_gram80_run0Rows.map Grid.ofRows
private theorem box5620_10_gram80_run0_eq : (box5620_10_gram2_right.bind (run row5620Orientation.signs 8 0x829393212130512032109184816298322130321082935062603293212130321021303296)) = box5620_10_gram80_run0 := by decide +kernel

private def box5620_10_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram80_run0.bind (run row5620Orientation.signs 8 0x8293932121305120321091848162983221303210))).map Grid.toRows)
private def box5620_10_gram80_run8 : Option (Grid 12) := box5620_10_gram80_run8Rows.map Grid.ofRows
private theorem box5620_10_gram80_run8_eq : (box5620_10_gram80_run0.bind (run row5620Orientation.signs 8 0x8293932121305120321091848162983221303210)) = box5620_10_gram80_run8 := by decide +kernel

private def box5620_10_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram80_run8.bind (run row5620Orientation.signs 2 0x82939321))).map Grid.toRows)
private def box5620_10_gram80_run16 : Option (Grid 12) := box5620_10_gram80_run16Rows.map Grid.ofRows
private theorem box5620_10_gram80_run16_eq : (box5620_10_gram80_run8.bind (run row5620Orientation.signs 2 0x82939321)) = box5620_10_gram80_run16 := by decide +kernel

private theorem box5620_10_gram80_run : box5620_10_gram2_right.bind (run row5620Orientation.signs 18 0x829393212130512032109184816298322130321082935062603293212130321021303296) = box5620_10_gram80_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x829393212130512032109184816298322130321082935062603293212130321021303296 box5620_10_gram80_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x8293932121305120321091848162983221303210 box5620_10_gram80_run8_eq (box5620_10_gram80_run16_eq))

private def box5620_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram80_run16 0 0 7 9 (-161990188302143) false).map Grid.toRows)
private def box5620_10_gram80_left : Option (Grid 12) := box5620_10_gram80_leftRows.map Grid.ofRows
private theorem box5620_10_gram80_left_eq : splitChild? row5620Orientation.signs box5620_10_gram80_run16 0 0 7 9 (-161990188302143) false = box5620_10_gram80_left := by decide +kernel

private def box5620_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram80_run16 0 0 7 9 (-161990188302143) true).map Grid.toRows)
private def box5620_10_gram80_right : Option (Grid 12) := box5620_10_gram80_rightRows.map Grid.ofRows
private theorem box5620_10_gram80_right_eq : splitChild? row5620Orientation.signs box5620_10_gram80_run16 0 0 7 9 (-161990188302143) true = box5620_10_gram80_right := by decide +kernel

private def box5620_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram80_left.bind (run row5620Orientation.signs 8 0xa2959184a19395a281629132a397a29382939321a397918481629832))).map Grid.toRows)
private def box5620_10_gram81_run0 : Option (Grid 12) := box5620_10_gram81_run0Rows.map Grid.ofRows
private theorem box5620_10_gram81_run0_eq : (box5620_10_gram80_left.bind (run row5620Orientation.signs 8 0xa2959184a19395a281629132a397a29382939321a397918481629832)) = box5620_10_gram81_run0 := by decide +kernel

private def box5620_10_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram81_run0.bind (run row5620Orientation.signs 6 0xa2959184a19395a281629132))).map Grid.toRows)
private def box5620_10_gram81_run8 : Option (Grid 12) := box5620_10_gram81_run8Rows.map Grid.ofRows
private theorem box5620_10_gram81_run8_eq : (box5620_10_gram81_run0.bind (run row5620Orientation.signs 6 0xa2959184a19395a281629132)) = box5620_10_gram81_run8 := by decide +kernel

private theorem box5620_10_gram81_run : box5620_10_gram80_left.bind (run row5620Orientation.signs 14 0xa2959184a19395a281629132a397a29382939321a397918481629832) = box5620_10_gram81_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0xa2959184a19395a281629132a397a29382939321a397918481629832 box5620_10_gram81_run0_eq (box5620_10_gram81_run8_eq)

private def box5620_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram81_run8 0 0 7 9 (-184920933208459) false).map Grid.toRows)
private def box5620_10_gram81_left : Option (Grid 12) := box5620_10_gram81_leftRows.map Grid.ofRows
private theorem box5620_10_gram81_left_eq : splitChild? row5620Orientation.signs box5620_10_gram81_run8 0 0 7 9 (-184920933208459) false = box5620_10_gram81_left := by decide +kernel

private def box5620_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram81_run8 0 0 7 9 (-184920933208459) true).map Grid.toRows)
private def box5620_10_gram81_right : Option (Grid 12) := box5620_10_gram81_rightRows.map Grid.ofRows
private theorem box5620_10_gram81_right_eq : splitChild? row5620Orientation.signs box5620_10_gram81_run8 0 0 7 9 (-184920933208459) true = box5620_10_gram81_right := by decide +kernel

private def box5620_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram81_left.bind (run row5620Orientation.signs 6 0x92a5a293952151a9a132a397))).map Grid.toRows)
private def box5620_10_gram82_run0 : Option (Grid 12) := box5620_10_gram82_run0Rows.map Grid.ofRows
private theorem box5620_10_gram82_run0_eq : (box5620_10_gram81_left.bind (run row5620Orientation.signs 6 0x92a5a293952151a9a132a397)) = box5620_10_gram82_run0 := by decide +kernel

private theorem box5620_10_gram82_run : box5620_10_gram81_left.bind (run row5620Orientation.signs 6 0x92a5a293952151a9a132a397) = box5620_10_gram82_run0 :=
  box5620_10_gram82_run0_eq

def box5620_10_gram82 : Tree 12 := .close 6 0x92a5a293952151a9a132a397
private theorem box5620_10_gram82_checked : box5620_10_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram82_run (by decide +kernel)

private def box5620_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram81_right.bind (run row5620Orientation.signs 6 0x92a5952151a9a293a132a397))).map Grid.toRows)
private def box5620_10_gram83_run0 : Option (Grid 12) := box5620_10_gram83_run0Rows.map Grid.ofRows
private theorem box5620_10_gram83_run0_eq : (box5620_10_gram81_right.bind (run row5620Orientation.signs 6 0x92a5952151a9a293a132a397)) = box5620_10_gram83_run0 := by decide +kernel

private theorem box5620_10_gram83_run : box5620_10_gram81_right.bind (run row5620Orientation.signs 6 0x92a5952151a9a293a132a397) = box5620_10_gram83_run0 :=
  box5620_10_gram83_run0_eq

def box5620_10_gram83 : Tree 12 := .close 6 0x92a5952151a9a293a132a397
private theorem box5620_10_gram83_checked : box5620_10_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram83_run (by decide +kernel)

def box5620_10_gram81 : Tree 12 := .split 14 0xa2959184a19395a281629132a397a29382939321a397918481629832 7 9 (-184920933208459) box5620_10_gram82 box5620_10_gram83
private theorem box5620_10_gram81_checked : box5620_10_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram81_run box5620_10_gram81_left_eq box5620_10_gram81_right_eq box5620_10_gram82_checked box5620_10_gram83_checked

private def box5620_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram80_right.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a063983291329321a697a3979184769381629832))).map Grid.toRows)
private def box5620_10_gram84_run0 : Option (Grid 12) := box5620_10_gram84_run0Rows.map Grid.ofRows
private theorem box5620_10_gram84_run0_eq : (box5620_10_gram80_right.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a063983291329321a697a3979184769381629832)) = box5620_10_gram84_run0 := by decide +kernel

private def box5620_10_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram84_run0.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a0639832))).map Grid.toRows)
private def box5620_10_gram84_run8 : Option (Grid 12) := box5620_10_gram84_run8Rows.map Grid.ofRows
private theorem box5620_10_gram84_run8_eq : (box5620_10_gram84_run0.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a0639832)) = box5620_10_gram84_run8 := by decide +kernel

private def box5620_10_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram84_run8.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293))).map Grid.toRows)
private def box5620_10_gram84_run16 : Option (Grid 12) := box5620_10_gram84_run16Rows.map Grid.ofRows
private theorem box5620_10_gram84_run16_eq : (box5620_10_gram84_run8.bind (run row5620Orientation.signs 8 0xa2959184906395a281628194a29382939832932191848293)) = box5620_10_gram84_run16 := by decide +kernel

private def box5620_10_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram84_run16.bind (run row5620Orientation.signs 4 0xa2959184906395a2))).map Grid.toRows)
private def box5620_10_gram84_run24 : Option (Grid 12) := box5620_10_gram84_run24Rows.map Grid.ofRows
private theorem box5620_10_gram84_run24_eq : (box5620_10_gram84_run16.bind (run row5620Orientation.signs 4 0xa2959184906395a2)) = box5620_10_gram84_run24 := by decide +kernel

private theorem box5620_10_gram84_run : box5620_10_gram80_right.bind (run row5620Orientation.signs 28 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a063983291329321a697a3979184769381629832) = box5620_10_gram84_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a063983291329321a697a3979184769381629832 box5620_10_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 12 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a0639832 box5620_10_gram84_run8_eq (run_from_eq row5620Orientation.signs 8 4 0xa2959184906395a281628194a29382939832932191848293 box5620_10_gram84_run16_eq (box5620_10_gram84_run24_eq)))

private def box5620_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram84_run24 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5620_10_gram84_left : Option (Grid 12) := box5620_10_gram84_leftRows.map Grid.ofRows
private theorem box5620_10_gram84_left_eq : splitChild? row5620Orientation.signs box5620_10_gram84_run24 0 0 7 9 (-139059443395828) false = box5620_10_gram84_left := by decide +kernel

private def box5620_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram84_run24 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5620_10_gram84_right : Option (Grid 12) := box5620_10_gram84_rightRows.map Grid.ofRows
private theorem box5620_10_gram84_right_eq : splitChild? row5620Orientation.signs box5620_10_gram84_run24 0 0 7 9 (-139059443395828) true = box5620_10_gram84_right := by decide +kernel

private def box5620_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram84_left.bind (run row5620Orientation.signs 8 0x329692a5952151a9a293a132a120a397a097))).map Grid.toRows)
private def box5620_10_gram85_run0 : Option (Grid 12) := box5620_10_gram85_run0Rows.map Grid.ofRows
private theorem box5620_10_gram85_run0_eq : (box5620_10_gram84_left.bind (run row5620Orientation.signs 8 0x329692a5952151a9a293a132a120a397a097)) = box5620_10_gram85_run0 := by decide +kernel

private def box5620_10_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram85_run0.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_10_gram85_run8 : Option (Grid 12) := box5620_10_gram85_run8Rows.map Grid.ofRows
private theorem box5620_10_gram85_run8_eq : (box5620_10_gram85_run0.bind (run row5620Orientation.signs 1 0x3296)) = box5620_10_gram85_run8 := by decide +kernel

private theorem box5620_10_gram85_run : box5620_10_gram84_left.bind (run row5620Orientation.signs 9 0x329692a5952151a9a293a132a120a397a097) = box5620_10_gram85_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x329692a5952151a9a293a132a120a397a097 box5620_10_gram85_run0_eq (box5620_10_gram85_run8_eq)

def box5620_10_gram85 : Tree 12 := .close 9 0x329692a5952151a9a293a132a120a397a097
private theorem box5620_10_gram85_checked : box5620_10_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram85_run (by decide +kernel)

private theorem box5620_10_gram86_run : box5620_10_gram84_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram84_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram84_right

private def box5620_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram84_right 0 0 1 9 (55647236320351) false).map Grid.toRows)
private def box5620_10_gram86_left : Option (Grid 12) := box5620_10_gram86_leftRows.map Grid.ofRows
private theorem box5620_10_gram86_left_eq : splitChild? row5620Orientation.signs box5620_10_gram84_right 0 0 1 9 (55647236320351) false = box5620_10_gram86_left := by decide +kernel

private def box5620_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram84_right 0 0 1 9 (55647236320351) true).map Grid.toRows)
private def box5620_10_gram86_right : Option (Grid 12) := box5620_10_gram86_rightRows.map Grid.ofRows
private theorem box5620_10_gram86_right_eq : splitChild? row5620Orientation.signs box5620_10_gram84_right 0 0 1 9 (55647236320351) true = box5620_10_gram86_right := by decide +kernel

private def box5620_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram86_left.bind (run row5620Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5620_10_gram87_run0 : Option (Grid 12) := box5620_10_gram87_run0Rows.map Grid.ofRows
private theorem box5620_10_gram87_run0_eq : (box5620_10_gram86_left.bind (run row5620Orientation.signs 1 0x9231)) = box5620_10_gram87_run0 := by decide +kernel

private theorem box5620_10_gram87_run : box5620_10_gram86_left.bind (run row5620Orientation.signs 1 0x9231) = box5620_10_gram87_run0 :=
  box5620_10_gram87_run0_eq

def box5620_10_gram87 : Tree 12 := .close 1 0x9231
private theorem box5620_10_gram87_checked : box5620_10_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram87_run (by decide +kernel)

private def box5620_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram86_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321))).map Grid.toRows)
private def box5620_10_gram88_run0 : Option (Grid 12) := box5620_10_gram88_run0Rows.map Grid.ofRows
private theorem box5620_10_gram88_run0_eq : (box5620_10_gram86_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321)) = box5620_10_gram88_run0 := by decide +kernel

private theorem box5620_10_gram88_run : box5620_10_gram86_right.bind (run row5620Orientation.signs 6 0x819481629832829198419321) = box5620_10_gram88_run0 :=
  box5620_10_gram88_run0_eq

def box5620_10_gram88 : Tree 12 := .close 6 0x819481629832829198419321
private theorem box5620_10_gram88_checked : box5620_10_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram86_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram88_run (by decide +kernel)

def box5620_10_gram86 : Tree 12 := .split 0 0x0 1 9 (55647236320351) box5620_10_gram87 box5620_10_gram88
private theorem box5620_10_gram86_checked : box5620_10_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram86_run box5620_10_gram86_left_eq box5620_10_gram86_right_eq box5620_10_gram87_checked box5620_10_gram88_checked

def box5620_10_gram84 : Tree 12 := .split 28 0xa2959184906395a281628194a29382939832932191848293816298329132932191848293a063983291329321a697a3979184769381629832 7 9 (-139059443395828) box5620_10_gram85 box5620_10_gram86
private theorem box5620_10_gram84_checked : box5620_10_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram84_run box5620_10_gram84_left_eq box5620_10_gram84_right_eq box5620_10_gram85_checked box5620_10_gram86_checked

def box5620_10_gram80 : Tree 12 := .split 18 0x829393212130512032109184816298322130321082935062603293212130321021303296 7 9 (-161990188302143) box5620_10_gram81 box5620_10_gram84
theorem box5620_10_gram80_checked : box5620_10_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram80_run box5620_10_gram80_left_eq box5620_10_gram80_right_eq box5620_10_gram81_checked box5620_10_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
