module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.Bounds

/-! # Gram checks for row 5148 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_13_gram34_run0 : Option (Grid 12) := box5148_13_gram34_run0Rows.map Grid.ofRows
private theorem box5148_13_gram34_run0_eq : (box5148_13_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_13_gram34_run0 := by decide +kernel

private theorem box5148_13_gram34_run : box5148_13_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_13_gram34_run0 :=
  box5148_13_gram34_run0_eq

private def box5148_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram34_run0 0 0 2 10 (163640562402261) false).map Grid.toRows)
private def box5148_13_gram34_left : Option (Grid 12) := box5148_13_gram34_leftRows.map Grid.ofRows
private theorem box5148_13_gram34_left_eq : splitChild? row5148Orientation.signs box5148_13_gram34_run0 0 0 2 10 (163640562402261) false = box5148_13_gram34_left := by decide +kernel

private def box5148_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram34_run0 0 0 2 10 (163640562402261) true).map Grid.toRows)
private def box5148_13_gram34_right : Option (Grid 12) := box5148_13_gram34_rightRows.map Grid.ofRows
private theorem box5148_13_gram34_right_eq : splitChild? row5148Orientation.signs box5148_13_gram34_run0 0 0 2 10 (163640562402261) true = box5148_13_gram34_right := by decide +kernel

private def box5148_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram34_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2))).map Grid.toRows)
private def box5148_13_gram35_run0 : Option (Grid 12) := box5148_13_gram35_run0Rows.map Grid.ofRows
private theorem box5148_13_gram35_run0_eq : (box5148_13_gram34_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2)) = box5148_13_gram35_run0 := by decide +kernel

private theorem box5148_13_gram35_run : box5148_13_gram34_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2) = box5148_13_gram35_run0 :=
  box5148_13_gram35_run0_eq

private def box5148_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram35_run0 0 0 2 3 (86627610960889) false).map Grid.toRows)
private def box5148_13_gram35_left : Option (Grid 12) := box5148_13_gram35_leftRows.map Grid.ofRows
private theorem box5148_13_gram35_left_eq : splitChild? row5148Orientation.signs box5148_13_gram35_run0 0 0 2 3 (86627610960889) false = box5148_13_gram35_left := by decide +kernel

private def box5148_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram35_run0 0 0 2 3 (86627610960889) true).map Grid.toRows)
private def box5148_13_gram35_right : Option (Grid 12) := box5148_13_gram35_rightRows.map Grid.ofRows
private theorem box5148_13_gram35_right_eq : splitChild? row5148Orientation.signs box5148_13_gram35_run0 0 0 2 3 (86627610960889) true = box5148_13_gram35_right := by decide +kernel

private def box5148_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram35_left.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a13260323261b1732163a6b2b362ba326132))).map Grid.toRows)
private def box5148_13_gram36_run0 : Option (Grid 12) := box5148_13_gram36_run0Rows.map Grid.ofRows
private theorem box5148_13_gram36_run0_eq : (box5148_13_gram35_left.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a13260323261b1732163a6b2b362ba326132)) = box5148_13_gram36_run0 := by decide +kernel

private def box5148_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram36_run0.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a132))).map Grid.toRows)
private def box5148_13_gram36_run8 : Option (Grid 12) := box5148_13_gram36_run8Rows.map Grid.ofRows
private theorem box5148_13_gram36_run8_eq : (box5148_13_gram36_run0.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a132)) = box5148_13_gram36_run8 := by decide +kernel

private def box5148_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram36_run8.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130))).map Grid.toRows)
private def box5148_13_gram36_run16 : Option (Grid 12) := box5148_13_gram36_run16Rows.map Grid.ofRows
private theorem box5148_13_gram36_run16_eq : (box5148_13_gram36_run8.bind (run row5148Orientation.signs 8 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130)) = box5148_13_gram36_run16 := by decide +kernel

private def box5148_13_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram36_run16.bind (run row5148Orientation.signs 4 0xa320a0b7b0a7b0a6))).map Grid.toRows)
private def box5148_13_gram36_run24 : Option (Grid 12) := box5148_13_gram36_run24Rows.map Grid.ofRows
private theorem box5148_13_gram36_run24_eq : (box5148_13_gram36_run16.bind (run row5148Orientation.signs 4 0xa320a0b7b0a7b0a6)) = box5148_13_gram36_run24 := by decide +kernel

private theorem box5148_13_gram36_run : box5148_13_gram35_left.bind (run row5148Orientation.signs 28 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a13260323261b1732163a6b2b362ba326132) = box5148_13_gram36_run24 :=
  run_from_eq row5148Orientation.signs 8 20 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a13260323261b1732163a6b2b362ba326132 box5148_13_gram36_run0_eq (run_from_eq row5148Orientation.signs 8 12 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a132 box5148_13_gram36_run8_eq (run_from_eq row5148Orientation.signs 8 4 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130 box5148_13_gram36_run16_eq (box5148_13_gram36_run24_eq)))

def box5148_13_gram36 : Tree 12 := .close 28 0xa320a0b7b0a7b0a6a062ba326032a6b1ba613261a6306130a0b7b1a3b063b362a062ba32b132a13260323261b1732163a6b2b362ba326132
private theorem box5148_13_gram36_checked : box5148_13_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram36_run (by decide +kernel)

private def box5148_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram35_right.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130))).map Grid.toRows)
private def box5148_13_gram37_run0 : Option (Grid 12) := box5148_13_gram37_run0Rows.map Grid.ofRows
private theorem box5148_13_gram37_run0_eq : (box5148_13_gram35_right.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130)) = box5148_13_gram37_run0 := by decide +kernel

private def box5148_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram37_run0.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263))).map Grid.toRows)
private def box5148_13_gram37_run8 : Option (Grid 12) := box5148_13_gram37_run8Rows.map Grid.ofRows
private theorem box5148_13_gram37_run8_eq : (box5148_13_gram37_run0.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263)) = box5148_13_gram37_run8 := by decide +kernel

private def box5148_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram37_run8.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032))).map Grid.toRows)
private def box5148_13_gram37_run16 : Option (Grid 12) := box5148_13_gram37_run16Rows.map Grid.ofRows
private theorem box5148_13_gram37_run16_eq : (box5148_13_gram37_run8.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032)) = box5148_13_gram37_run16 := by decide +kernel

private def box5148_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram37_run16.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a43140314321))).map Grid.toRows)
private def box5148_13_gram37_run24 : Option (Grid 12) := box5148_13_gram37_run24Rows.map Grid.ofRows
private theorem box5148_13_gram37_run24_eq : (box5148_13_gram37_run16.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a43140314321)) = box5148_13_gram37_run24 := by decide +kernel

private def box5148_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram37_run24.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a4324031432142303210))).map Grid.toRows)
private def box5148_13_gram37_run32 : Option (Grid 12) := box5148_13_gram37_run32Rows.map Grid.ofRows
private theorem box5148_13_gram37_run32_eq : (box5148_13_gram37_run24.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a8a483a4324031432142303210)) = box5148_13_gram37_run32 := by decide +kernel

private def box5148_13_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram37_run32.bind (run row5148Orientation.signs 4 0xa48343a2a4324321))).map Grid.toRows)
private def box5148_13_gram37_run40 : Option (Grid 12) := box5148_13_gram37_run40Rows.map Grid.ofRows
private theorem box5148_13_gram37_run40_eq : (box5148_13_gram37_run32.bind (run row5148Orientation.signs 4 0xa48343a2a4324321)) = box5148_13_gram37_run40 := by decide +kernel

private theorem box5148_13_gram37_run : box5148_13_gram35_right.bind (run row5148Orientation.signs 44 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130) = box5148_13_gram37_run40 :=
  run_from_eq row5148Orientation.signs 8 36 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130 box5148_13_gram37_run0_eq (run_from_eq row5148Orientation.signs 8 28 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263 box5148_13_gram37_run8_eq (run_from_eq row5148Orientation.signs 8 20 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032 box5148_13_gram37_run16_eq (run_from_eq row5148Orientation.signs 8 12 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a43140314321 box5148_13_gram37_run24_eq (run_from_eq row5148Orientation.signs 8 4 0xa48343a2a4324321423042a8a483a4324031432142303210 box5148_13_gram37_run32_eq (box5148_13_gram37_run40_eq)))))

def box5148_13_gram37 : Tree 12 := .close 44 0xa48343a2a4324321423042a8a483a432403143214230321042a840a3a4838263a032a4314031432121304210321042a88263a062a1326032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130
private theorem box5148_13_gram37_checked : box5148_13_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram37_run (by decide +kernel)

def box5148_13_gram35 : Tree 12 := .split 3 0x71a3a162a6b2 2 3 (86627610960889) box5148_13_gram36 box5148_13_gram37
private theorem box5148_13_gram35_checked : box5148_13_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram35_run box5148_13_gram35_left_eq box5148_13_gram35_right_eq box5148_13_gram36_checked box5148_13_gram37_checked

private def box5148_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram34_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_13_gram38_run0 : Option (Grid 12) := box5148_13_gram38_run0Rows.map Grid.ofRows
private theorem box5148_13_gram38_run0_eq : (box5148_13_gram34_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_13_gram38_run0 := by decide +kernel

private theorem box5148_13_gram38_run : box5148_13_gram34_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_13_gram38_run0 :=
  box5148_13_gram38_run0_eq

private def box5148_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram38_run0 0 0 2 3 (86627610960889) false).map Grid.toRows)
private def box5148_13_gram38_left : Option (Grid 12) := box5148_13_gram38_leftRows.map Grid.ofRows
private theorem box5148_13_gram38_left_eq : splitChild? row5148Orientation.signs box5148_13_gram38_run0 0 0 2 3 (86627610960889) false = box5148_13_gram38_left := by decide +kernel

private def box5148_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram38_run0 0 0 2 3 (86627610960889) true).map Grid.toRows)
private def box5148_13_gram38_right : Option (Grid 12) := box5148_13_gram38_rightRows.map Grid.ofRows
private theorem box5148_13_gram38_right_eq : splitChild? row5148Orientation.signs box5148_13_gram38_run0 0 0 2 3 (86627610960889) true = box5148_13_gram38_right := by decide +kernel

private def box5148_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram38_left.bind (run row5148Orientation.signs 8 0x8263b3623261613021308062603232616130213082636032326161302130603232612130))).map Grid.toRows)
private def box5148_13_gram39_run0 : Option (Grid 12) := box5148_13_gram39_run0Rows.map Grid.ofRows
private theorem box5148_13_gram39_run0_eq : (box5148_13_gram38_left.bind (run row5148Orientation.signs 8 0x8263b3623261613021308062603232616130213082636032326161302130603232612130)) = box5148_13_gram39_run0 := by decide +kernel

private def box5148_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram39_run0.bind (run row5148Orientation.signs 8 0x8263b36232616130213080626032326161302130))).map Grid.toRows)
private def box5148_13_gram39_run8 : Option (Grid 12) := box5148_13_gram39_run8Rows.map Grid.ofRows
private theorem box5148_13_gram39_run8_eq : (box5148_13_gram39_run0.bind (run row5148Orientation.signs 8 0x8263b36232616130213080626032326161302130)) = box5148_13_gram39_run8 := by decide +kernel

private def box5148_13_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram39_run8.bind (run row5148Orientation.signs 2 0x8263b362))).map Grid.toRows)
private def box5148_13_gram39_run16 : Option (Grid 12) := box5148_13_gram39_run16Rows.map Grid.ofRows
private theorem box5148_13_gram39_run16_eq : (box5148_13_gram39_run8.bind (run row5148Orientation.signs 2 0x8263b362)) = box5148_13_gram39_run16 := by decide +kernel

private theorem box5148_13_gram39_run : box5148_13_gram38_left.bind (run row5148Orientation.signs 18 0x8263b3623261613021308062603232616130213082636032326161302130603232612130) = box5148_13_gram39_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x8263b3623261613021308062603232616130213082636032326161302130603232612130 box5148_13_gram39_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x8263b36232616130213080626032326161302130 box5148_13_gram39_run8_eq (box5148_13_gram39_run16_eq))

private def box5148_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram39_run16 0 0 3 10 (-57123958304348) false).map Grid.toRows)
private def box5148_13_gram39_left : Option (Grid 12) := box5148_13_gram39_leftRows.map Grid.ofRows
private theorem box5148_13_gram39_left_eq : splitChild? row5148Orientation.signs box5148_13_gram39_run16 0 0 3 10 (-57123958304348) false = box5148_13_gram39_left := by decide +kernel

private def box5148_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram39_run16 0 0 3 10 (-57123958304348) true).map Grid.toRows)
private def box5148_13_gram39_right : Option (Grid 12) := box5148_13_gram39_rightRows.map Grid.ofRows
private theorem box5148_13_gram39_right_eq : splitChild? row5148Orientation.signs box5148_13_gram39_run16 0 0 3 10 (-57123958304348) true = box5148_13_gram39_right := by decide +kernel

private def box5148_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram39_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_13_gram40_run0 : Option (Grid 12) := box5148_13_gram40_run0Rows.map Grid.ofRows
private theorem box5148_13_gram40_run0_eq : (box5148_13_gram39_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_13_gram40_run0 := by decide +kernel

private theorem box5148_13_gram40_run : box5148_13_gram39_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_13_gram40_run0 :=
  box5148_13_gram40_run0_eq

private def box5148_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram40_run0 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram40_left : Option (Grid 12) := box5148_13_gram40_leftRows.map Grid.ofRows
private theorem box5148_13_gram40_left_eq : splitChild? row5148Orientation.signs box5148_13_gram40_run0 0 0 2 10 (186300274118917) false = box5148_13_gram40_left := by decide +kernel

private def box5148_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram40_run0 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram40_right : Option (Grid 12) := box5148_13_gram40_rightRows.map Grid.ofRows
private theorem box5148_13_gram40_right_eq : splitChild? row5148Orientation.signs box5148_13_gram40_run0 0 0 2 10 (186300274118917) true = box5148_13_gram40_right := by decide +kernel

private def box5148_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram40_left.bind (run row5148Orientation.signs 8 0xa53253bab5a8b3a753a7ba87b586b8a385a375a353a25362ba32b832b3a785a265a2ba32))).map Grid.toRows)
private def box5148_13_gram41_run0 : Option (Grid 12) := box5148_13_gram41_run0Rows.map Grid.ofRows
private theorem box5148_13_gram41_run0_eq : (box5148_13_gram40_left.bind (run row5148Orientation.signs 8 0xa53253bab5a8b3a753a7ba87b586b8a385a375a353a25362ba32b832b3a785a265a2ba32)) = box5148_13_gram41_run0 := by decide +kernel

private def box5148_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram41_run0.bind (run row5148Orientation.signs 8 0xa53253bab5a8b3a753a7ba87b586b8a385a375a3))).map Grid.toRows)
private def box5148_13_gram41_run8 : Option (Grid 12) := box5148_13_gram41_run8Rows.map Grid.ofRows
private theorem box5148_13_gram41_run8_eq : (box5148_13_gram41_run0.bind (run row5148Orientation.signs 8 0xa53253bab5a8b3a753a7ba87b586b8a385a375a3)) = box5148_13_gram41_run8 := by decide +kernel

private def box5148_13_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram41_run8.bind (run row5148Orientation.signs 2 0xa53253ba))).map Grid.toRows)
private def box5148_13_gram41_run16 : Option (Grid 12) := box5148_13_gram41_run16Rows.map Grid.ofRows
private theorem box5148_13_gram41_run16_eq : (box5148_13_gram41_run8.bind (run row5148Orientation.signs 2 0xa53253ba)) = box5148_13_gram41_run16 := by decide +kernel

private theorem box5148_13_gram41_run : box5148_13_gram40_left.bind (run row5148Orientation.signs 18 0xa53253bab5a8b3a753a7ba87b586b8a385a375a353a25362ba32b832b3a785a265a2ba32) = box5148_13_gram41_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0xa53253bab5a8b3a753a7ba87b586b8a385a375a353a25362ba32b832b3a785a265a2ba32 box5148_13_gram41_run0_eq (run_from_eq row5148Orientation.signs 8 2 0xa53253bab5a8b3a753a7ba87b586b8a385a375a3 box5148_13_gram41_run8_eq (box5148_13_gram41_run16_eq))

def box5148_13_gram41 : Tree 12 := .close 18 0xa53253bab5a8b3a753a7ba87b586b8a385a375a353a25362ba32b832b3a785a265a2ba32
private theorem box5148_13_gram41_checked : box5148_13_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram41_run (by decide +kernel)

private def box5148_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram40_right.bind (run row5148Orientation.signs 8 0x32a553a2a35253a7758085a353a25362506285a265a2a652a632))).map Grid.toRows)
private def box5148_13_gram42_run0 : Option (Grid 12) := box5148_13_gram42_run0Rows.map Grid.ofRows
private theorem box5148_13_gram42_run0_eq : (box5148_13_gram40_right.bind (run row5148Orientation.signs 8 0x32a553a2a35253a7758085a353a25362506285a265a2a652a632)) = box5148_13_gram42_run0 := by decide +kernel

private def box5148_13_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram42_run0.bind (run row5148Orientation.signs 5 0x32a553a2a35253a77580))).map Grid.toRows)
private def box5148_13_gram42_run8 : Option (Grid 12) := box5148_13_gram42_run8Rows.map Grid.ofRows
private theorem box5148_13_gram42_run8_eq : (box5148_13_gram42_run0.bind (run row5148Orientation.signs 5 0x32a553a2a35253a77580)) = box5148_13_gram42_run8 := by decide +kernel

private theorem box5148_13_gram42_run : box5148_13_gram40_right.bind (run row5148Orientation.signs 13 0x32a553a2a35253a7758085a353a25362506285a265a2a652a632) = box5148_13_gram42_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x32a553a2a35253a7758085a353a25362506285a265a2a652a632 box5148_13_gram42_run0_eq (box5148_13_gram42_run8_eq)

def box5148_13_gram42 : Tree 12 := .close 13 0x32a553a2a35253a7758085a353a25362506285a265a2a652a632
private theorem box5148_13_gram42_checked : box5148_13_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram42_run (by decide +kernel)

def box5148_13_gram40 : Tree 12 := .split 1 0x87a3 2 10 (186300274118917) box5148_13_gram41 box5148_13_gram42
private theorem box5148_13_gram40_checked : box5148_13_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram40_run box5148_13_gram40_left_eq box5148_13_gram40_right_eq box5148_13_gram41_checked box5148_13_gram42_checked

private theorem box5148_13_gram43_run : box5148_13_gram39_right.bind (run row5148Orientation.signs 0 0x0) = box5148_13_gram39_right :=
  run_from_zero row5148Orientation.signs 0 box5148_13_gram39_right

private def box5148_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram39_right 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram43_left : Option (Grid 12) := box5148_13_gram43_leftRows.map Grid.ofRows
private theorem box5148_13_gram43_left_eq : splitChild? row5148Orientation.signs box5148_13_gram39_right 0 0 2 10 (186300274118917) false = box5148_13_gram43_left := by decide +kernel

private def box5148_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram39_right 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram43_right : Option (Grid 12) := box5148_13_gram43_rightRows.map Grid.ofRows
private theorem box5148_13_gram43_right_eq : splitChild? row5148Orientation.signs box5148_13_gram39_right 0 0 2 10 (186300274118917) true = box5148_13_gram43_right := by decide +kernel

private def box5148_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram43_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_13_gram44_run0 : Option (Grid 12) := box5148_13_gram44_run0Rows.map Grid.ofRows
private theorem box5148_13_gram44_run0_eq : (box5148_13_gram43_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_13_gram44_run0 := by decide +kernel

private theorem box5148_13_gram44_run : box5148_13_gram43_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_13_gram44_run0 :=
  box5148_13_gram44_run0_eq

def box5148_13_gram44 : Tree 12 := .close 2 0x328682a3
private theorem box5148_13_gram44_checked : box5148_13_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram44_run (by decide +kernel)

private def box5148_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram43_right.bind (run row5148Orientation.signs 8 0x82bab2a3ba82b382ba32b832328682a3))).map Grid.toRows)
private def box5148_13_gram45_run0 : Option (Grid 12) := box5148_13_gram45_run0Rows.map Grid.ofRows
private theorem box5148_13_gram45_run0_eq : (box5148_13_gram43_right.bind (run row5148Orientation.signs 8 0x82bab2a3ba82b382ba32b832328682a3)) = box5148_13_gram45_run0 := by decide +kernel

private theorem box5148_13_gram45_run : box5148_13_gram43_right.bind (run row5148Orientation.signs 8 0x82bab2a3ba82b382ba32b832328682a3) = box5148_13_gram45_run0 :=
  box5148_13_gram45_run0_eq

def box5148_13_gram45 : Tree 12 := .close 8 0x82bab2a3ba82b382ba32b832328682a3
private theorem box5148_13_gram45_checked : box5148_13_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram45_run (by decide +kernel)

def box5148_13_gram43 : Tree 12 := .split 0 0x0 2 10 (186300274118917) box5148_13_gram44 box5148_13_gram45
private theorem box5148_13_gram43_checked : box5148_13_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram43_run box5148_13_gram43_left_eq box5148_13_gram43_right_eq box5148_13_gram44_checked box5148_13_gram45_checked

def box5148_13_gram39 : Tree 12 := .split 18 0x8263b3623261613021308062603232616130213082636032326161302130603232612130 3 10 (-57123958304348) box5148_13_gram40 box5148_13_gram43
private theorem box5148_13_gram39_checked : box5148_13_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram39_run box5148_13_gram39_left_eq box5148_13_gram39_right_eq box5148_13_gram40_checked box5148_13_gram43_checked

private def box5148_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram38_right.bind (run row5148Orientation.signs 8 0x4381816280626132603232108263b3622130321021303210213032102130))).map Grid.toRows)
private def box5148_13_gram46_run0 : Option (Grid 12) := box5148_13_gram46_run0Rows.map Grid.ofRows
private theorem box5148_13_gram46_run0_eq : (box5148_13_gram38_right.bind (run row5148Orientation.signs 8 0x4381816280626132603232108263b3622130321021303210213032102130)) = box5148_13_gram46_run0 := by decide +kernel

private def box5148_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram46_run0.bind (run row5148Orientation.signs 7 0x4381816280626132603232108263))).map Grid.toRows)
private def box5148_13_gram46_run8 : Option (Grid 12) := box5148_13_gram46_run8Rows.map Grid.ofRows
private theorem box5148_13_gram46_run8_eq : (box5148_13_gram46_run0.bind (run row5148Orientation.signs 7 0x4381816280626132603232108263)) = box5148_13_gram46_run8 := by decide +kernel

private theorem box5148_13_gram46_run : box5148_13_gram38_right.bind (run row5148Orientation.signs 15 0x4381816280626132603232108263b3622130321021303210213032102130) = box5148_13_gram46_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x4381816280626132603232108263b3622130321021303210213032102130 box5148_13_gram46_run0_eq (box5148_13_gram46_run8_eq)

private def box5148_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram46_run8 0 0 3 10 (-57123958304348) false).map Grid.toRows)
private def box5148_13_gram46_left : Option (Grid 12) := box5148_13_gram46_leftRows.map Grid.ofRows
private theorem box5148_13_gram46_left_eq : splitChild? row5148Orientation.signs box5148_13_gram46_run8 0 0 3 10 (-57123958304348) false = box5148_13_gram46_left := by decide +kernel

private def box5148_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram46_run8 0 0 3 10 (-57123958304348) true).map Grid.toRows)
private def box5148_13_gram46_right : Option (Grid 12) := box5148_13_gram46_rightRows.map Grid.ofRows
private theorem box5148_13_gram46_right_eq : splitChild? row5148Orientation.signs box5148_13_gram46_run8 0 0 3 10 (-57123958304348) true = box5148_13_gram46_right := by decide +kernel

private def box5148_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram46_left.bind (run row5148Orientation.signs 4 0x421087a3a4834031))).map Grid.toRows)
private def box5148_13_gram47_run0 : Option (Grid 12) := box5148_13_gram47_run0Rows.map Grid.ofRows
private theorem box5148_13_gram47_run0_eq : (box5148_13_gram46_left.bind (run row5148Orientation.signs 4 0x421087a3a4834031)) = box5148_13_gram47_run0 := by decide +kernel

private theorem box5148_13_gram47_run : box5148_13_gram46_left.bind (run row5148Orientation.signs 4 0x421087a3a4834031) = box5148_13_gram47_run0 :=
  box5148_13_gram47_run0_eq

private def box5148_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram47_run0 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram47_left : Option (Grid 12) := box5148_13_gram47_leftRows.map Grid.ofRows
private theorem box5148_13_gram47_left_eq : splitChild? row5148Orientation.signs box5148_13_gram47_run0 0 0 2 10 (186300274118917) false = box5148_13_gram47_left := by decide +kernel

private def box5148_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram47_run0 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram47_right : Option (Grid 12) := box5148_13_gram47_rightRows.map Grid.ofRows
private theorem box5148_13_gram47_right_eq : splitChild? row5148Orientation.signs box5148_13_gram47_run0 0 0 2 10 (186300274118917) true = box5148_13_gram47_right := by decide +kernel

private def box5148_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram47_left.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a0324031432142a885a265a2a162a062a632))).map Grid.toRows)
private def box5148_13_gram48_run0 : Option (Grid 12) := box5148_13_gram48_run0Rows.map Grid.ofRows
private theorem box5148_13_gram48_run0_eq : (box5148_13_gram47_left.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a0324031432142a885a265a2a162a062a632)) = box5148_13_gram48_run0 := by decide +kernel

private def box5148_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram48_run0.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a032))).map Grid.toRows)
private def box5148_13_gram48_run8 : Option (Grid 12) := box5148_13_gram48_run8Rows.map Grid.ofRows
private theorem box5148_13_gram48_run8_eq : (box5148_13_gram48_run0.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a032)) = box5148_13_gram48_run8 := by decide +kernel

private def box5148_13_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram48_run8.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321))).map Grid.toRows)
private def box5148_13_gram48_run16 : Option (Grid 12) := box5148_13_gram48_run16Rows.map Grid.ofRows
private theorem box5148_13_gram48_run16_eq : (box5148_13_gram48_run8.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321)) = box5148_13_gram48_run16 := by decide +kernel

private def box5148_13_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram48_run16.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a4314031))).map Grid.toRows)
private def box5148_13_gram48_run24 : Option (Grid 12) := box5148_13_gram48_run24Rows.map Grid.ofRows
private theorem box5148_13_gram48_run24_eq : (box5148_13_gram48_run16.bind (run row5148Orientation.signs 8 0x3241213032a542a3a4834321423042a853a740a3a483a4314031)) = box5148_13_gram48_run24 := by decide +kernel

private def box5148_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram48_run24.bind (run row5148Orientation.signs 5 0x3241213032a542a3a483))).map Grid.toRows)
private def box5148_13_gram48_run32 : Option (Grid 12) := box5148_13_gram48_run32Rows.map Grid.ofRows
private theorem box5148_13_gram48_run32_eq : (box5148_13_gram48_run24.bind (run row5148Orientation.signs 5 0x3241213032a542a3a483)) = box5148_13_gram48_run32 := by decide +kernel

private theorem box5148_13_gram48_run : box5148_13_gram47_left.bind (run row5148Orientation.signs 37 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a0324031432142a885a265a2a162a062a632) = box5148_13_gram48_run32 :=
  run_from_eq row5148Orientation.signs 8 29 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a0324031432142a885a265a2a162a062a632 box5148_13_gram48_run0_eq (run_from_eq row5148Orientation.signs 8 21 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a032 box5148_13_gram48_run8_eq (run_from_eq row5148Orientation.signs 8 13 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321 box5148_13_gram48_run16_eq (run_from_eq row5148Orientation.signs 8 5 0x3241213032a542a3a4834321423042a853a740a3a483a4314031 box5148_13_gram48_run24_eq (box5148_13_gram48_run32_eq))))

def box5148_13_gram48 : Tree 12 := .close 37 0x3241213032a542a3a4834321423042a853a740a3a483a431403143217580421042a885a3a43140314321421053a775a353a253625062a132a0324031432142a885a265a2a162a062a632
private theorem box5148_13_gram48_checked : box5148_13_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram48_run (by decide +kernel)

private def box5148_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram47_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652))).map Grid.toRows)
private def box5148_13_gram49_run0 : Option (Grid 12) := box5148_13_gram49_run0Rows.map Grid.ofRows
private theorem box5148_13_gram49_run0_eq : (box5148_13_gram47_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652)) = box5148_13_gram49_run0 := by decide +kernel

private theorem box5148_13_gram49_run : box5148_13_gram47_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652) = box5148_13_gram49_run0 :=
  box5148_13_gram49_run0_eq

private def box5148_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram49_run0 0 0 3 10 (-71844791405358) false).map Grid.toRows)
private def box5148_13_gram49_left : Option (Grid 12) := box5148_13_gram49_leftRows.map Grid.ofRows
private theorem box5148_13_gram49_left_eq : splitChild? row5148Orientation.signs box5148_13_gram49_run0 0 0 3 10 (-71844791405358) false = box5148_13_gram49_left := by decide +kernel

private def box5148_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram49_run0 0 0 3 10 (-71844791405358) true).map Grid.toRows)
private def box5148_13_gram49_right : Option (Grid 12) := box5148_13_gram49_rightRows.map Grid.ofRows
private theorem box5148_13_gram49_right_eq : splitChild? row5148Orientation.signs box5148_13_gram49_run0 0 0 3 10 (-71844791405358) true = box5148_13_gram49_right := by decide +kernel

private def box5148_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram49_left.bind (run row5148Orientation.signs 8 0x4031432142a853a7a431758085a3536280625062a13287a382a365a2a162a632))).map Grid.toRows)
private def box5148_13_gram50_run0 : Option (Grid 12) := box5148_13_gram50_run0Rows.map Grid.ofRows
private theorem box5148_13_gram50_run0_eq : (box5148_13_gram49_left.bind (run row5148Orientation.signs 8 0x4031432142a853a7a431758085a3536280625062a13287a382a365a2a162a632)) = box5148_13_gram50_run0 := by decide +kernel

private def box5148_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram50_run0.bind (run row5148Orientation.signs 8 0x4031432142a853a7a431758085a35362))).map Grid.toRows)
private def box5148_13_gram50_run8 : Option (Grid 12) := box5148_13_gram50_run8Rows.map Grid.ofRows
private theorem box5148_13_gram50_run8_eq : (box5148_13_gram50_run0.bind (run row5148Orientation.signs 8 0x4031432142a853a7a431758085a35362)) = box5148_13_gram50_run8 := by decide +kernel

private theorem box5148_13_gram50_run : box5148_13_gram49_left.bind (run row5148Orientation.signs 16 0x4031432142a853a7a431758085a3536280625062a13287a382a365a2a162a632) = box5148_13_gram50_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x4031432142a853a7a431758085a3536280625062a13287a382a365a2a162a632 box5148_13_gram50_run0_eq (box5148_13_gram50_run8_eq)

private def box5148_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram50_run8 0 0 2 10 (197630129977245) false).map Grid.toRows)
private def box5148_13_gram50_left : Option (Grid 12) := box5148_13_gram50_leftRows.map Grid.ofRows
private theorem box5148_13_gram50_left_eq : splitChild? row5148Orientation.signs box5148_13_gram50_run8 0 0 2 10 (197630129977245) false = box5148_13_gram50_left := by decide +kernel

private def box5148_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram50_run8 0 0 2 10 (197630129977245) true).map Grid.toRows)
private def box5148_13_gram50_right : Option (Grid 12) := box5148_13_gram50_rightRows.map Grid.ofRows
private theorem box5148_13_gram50_right_eq : splitChild? row5148Orientation.signs box5148_13_gram50_run8 0 0 2 10 (197630129977245) true = box5148_13_gram50_right := by decide +kernel

private def box5148_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram50_left.bind (run row5148Orientation.signs 5 0xa53253a7758385a353a2))).map Grid.toRows)
private def box5148_13_gram51_run0 : Option (Grid 12) := box5148_13_gram51_run0Rows.map Grid.ofRows
private theorem box5148_13_gram51_run0_eq : (box5148_13_gram50_left.bind (run row5148Orientation.signs 5 0xa53253a7758385a353a2)) = box5148_13_gram51_run0 := by decide +kernel

private theorem box5148_13_gram51_run : box5148_13_gram50_left.bind (run row5148Orientation.signs 5 0xa53253a7758385a353a2) = box5148_13_gram51_run0 :=
  box5148_13_gram51_run0_eq

def box5148_13_gram51 : Tree 12 := .close 5 0xa53253a7758385a353a2
private theorem box5148_13_gram51_checked : box5148_13_gram51.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram51_run (by decide +kernel)

private def box5148_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram50_right.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a4314031432142a882a365a2a162a062a652a6324210))).map Grid.toRows)
private def box5148_13_gram52_run0 : Option (Grid 12) := box5148_13_gram52_run0Rows.map Grid.ofRows
private theorem box5148_13_gram52_run0_eq : (box5148_13_gram50_right.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a4314031432142a882a365a2a162a062a652a6324210)) = box5148_13_gram52_run0 := by decide +kernel

private def box5148_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram52_run0.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a43140314321))).map Grid.toRows)
private def box5148_13_gram52_run8 : Option (Grid 12) := box5148_13_gram52_run8Rows.map Grid.ofRows
private theorem box5148_13_gram52_run8_eq : (box5148_13_gram52_run0.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a43140314321)) = box5148_13_gram52_run8 := by decide +kernel

private def box5148_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram52_run8.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a7))).map Grid.toRows)
private def box5148_13_gram52_run16 : Option (Grid 12) := box5148_13_gram52_run16Rows.map Grid.ofRows
private theorem box5148_13_gram52_run16_eq : (box5148_13_gram52_run8.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a7)) = box5148_13_gram52_run16 := by decide +kernel

private def box5148_13_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram52_run16.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a483825380626152605285325132))).map Grid.toRows)
private def box5148_13_gram52_run24 : Option (Grid 12) := box5148_13_gram52_run24Rows.map Grid.ofRows
private theorem box5148_13_gram52_run24_eq : (box5148_13_gram52_run16.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a832a5a483825380626152605285325132)) = box5148_13_gram52_run24 := by decide +kernel

private def box5148_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram52_run24.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a8))).map Grid.toRows)
private def box5148_13_gram52_run32 : Option (Grid 12) := box5148_13_gram52_run32Rows.map Grid.ofRows
private theorem box5148_13_gram52_run32_eq : (box5148_13_gram52_run24.bind (run row5148Orientation.signs 8 0x6042426140316421432142306130213042a840a8)) = box5148_13_gram52_run32 := by decide +kernel

private def box5148_13_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram52_run32.bind (run row5148Orientation.signs 2 0x60424261))).map Grid.toRows)
private def box5148_13_gram52_run40 : Option (Grid 12) := box5148_13_gram52_run40Rows.map Grid.ofRows
private theorem box5148_13_gram52_run40_eq : (box5148_13_gram52_run32.bind (run row5148Orientation.signs 2 0x60424261)) = box5148_13_gram52_run40 := by decide +kernel

private theorem box5148_13_gram52_run : box5148_13_gram50_right.bind (run row5148Orientation.signs 42 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a4314031432142a882a365a2a162a062a652a6324210) = box5148_13_gram52_run40 :=
  run_from_eq row5148Orientation.signs 8 34 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a4314031432142a882a365a2a162a062a652a6324210 box5148_13_gram52_run0_eq (run_from_eq row5148Orientation.signs 8 26 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a43140314321 box5148_13_gram52_run8_eq (run_from_eq row5148Orientation.signs 8 18 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a7 box5148_13_gram52_run16_eq (run_from_eq row5148Orientation.signs 8 10 0x6042426140316421432142306130213042a840a832a5a483825380626152605285325132 box5148_13_gram52_run24_eq (run_from_eq row5148Orientation.signs 8 2 0x6042426140316421432142306130213042a840a8 box5148_13_gram52_run32_eq (box5148_13_gram52_run40_eq)))))

def box5148_13_gram52 : Tree 12 := .close 42 0x6042426140316421432142306130213042a840a832a5a4838253806261526052853251325032403143214230512064a842a853a750a7758385a253a25362a4314031432142a882a365a2a162a062a652a6324210
private theorem box5148_13_gram52_checked : box5148_13_gram52.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram52_run (by decide +kernel)

def box5148_13_gram50 : Tree 12 := .split 16 0x4031432142a853a7a431758085a3536280625062a13287a382a365a2a162a632 2 10 (197630129977245) box5148_13_gram51 box5148_13_gram52
private theorem box5148_13_gram50_checked : box5148_13_gram50.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram50_run box5148_13_gram50_left_eq box5148_13_gram50_right_eq box5148_13_gram51_checked box5148_13_gram52_checked

private def box5148_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram49_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2))).map Grid.toRows)
private def box5148_13_gram53_run0 : Option (Grid 12) := box5148_13_gram53_run0Rows.map Grid.ofRows
private theorem box5148_13_gram53_run0_eq : (box5148_13_gram49_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2)) = box5148_13_gram53_run0 := by decide +kernel

private theorem box5148_13_gram53_run : box5148_13_gram49_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2) = box5148_13_gram53_run0 :=
  box5148_13_gram53_run0_eq

def box5148_13_gram53 : Tree 12 := .close 8 0xa53253a7758353a787a385a375a353a2
private theorem box5148_13_gram53_checked : box5148_13_gram53.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram53_run (by decide +kernel)

def box5148_13_gram49 : Tree 12 := .split 4 0x536285a265a2a652 3 10 (-71844791405358) box5148_13_gram50 box5148_13_gram53
private theorem box5148_13_gram49_checked : box5148_13_gram49.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram49_run box5148_13_gram49_left_eq box5148_13_gram49_right_eq box5148_13_gram50_checked box5148_13_gram53_checked

def box5148_13_gram47 : Tree 12 := .split 4 0x421087a3a4834031 2 10 (186300274118917) box5148_13_gram48 box5148_13_gram49
private theorem box5148_13_gram47_checked : box5148_13_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram47_run box5148_13_gram47_left_eq box5148_13_gram47_right_eq box5148_13_gram48_checked box5148_13_gram49_checked

private def box5148_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram46_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_13_gram54_run0 : Option (Grid 12) := box5148_13_gram54_run0Rows.map Grid.ofRows
private theorem box5148_13_gram54_run0_eq : (box5148_13_gram46_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_13_gram54_run0 := by decide +kernel

private theorem box5148_13_gram54_run : box5148_13_gram46_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_13_gram54_run0 :=
  box5148_13_gram54_run0_eq

private def box5148_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram54_run0 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram54_left : Option (Grid 12) := box5148_13_gram54_leftRows.map Grid.ofRows
private theorem box5148_13_gram54_left_eq : splitChild? row5148Orientation.signs box5148_13_gram54_run0 0 0 2 10 (186300274118917) false = box5148_13_gram54_left := by decide +kernel

private def box5148_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram54_run0 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram54_right : Option (Grid 12) := box5148_13_gram54_rightRows.map Grid.ofRows
private theorem box5148_13_gram54_right_eq : splitChild? row5148Orientation.signs box5148_13_gram54_run0 0 0 2 10 (186300274118917) true = box5148_13_gram54_right := by decide +kernel

private def box5148_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram54_left.bind (run row5148Orientation.signs 6 0xb2a3b3a2ba82b83282a3ba32))).map Grid.toRows)
private def box5148_13_gram55_run0 : Option (Grid 12) := box5148_13_gram55_run0Rows.map Grid.ofRows
private theorem box5148_13_gram55_run0_eq : (box5148_13_gram54_left.bind (run row5148Orientation.signs 6 0xb2a3b3a2ba82b83282a3ba32)) = box5148_13_gram55_run0 := by decide +kernel

private theorem box5148_13_gram55_run : box5148_13_gram54_left.bind (run row5148Orientation.signs 6 0xb2a3b3a2ba82b83282a3ba32) = box5148_13_gram55_run0 :=
  box5148_13_gram55_run0_eq

def box5148_13_gram55 : Tree 12 := .close 6 0xb2a3b3a2ba82b83282a3ba32
private theorem box5148_13_gram55_checked : box5148_13_gram55.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram55_run (by decide +kernel)

private def box5148_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram54_right.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132a4314031432142a882a3a162a652a632))).map Grid.toRows)
private def box5148_13_gram56_run0 : Option (Grid 12) := box5148_13_gram56_run0Rows.map Grid.ofRows
private theorem box5148_13_gram56_run0_eq : (box5148_13_gram54_right.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132a4314031432142a882a3a162a652a632)) = box5148_13_gram56_run0 := by decide +kernel

private def box5148_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram56_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132))).map Grid.toRows)
private def box5148_13_gram56_run8 : Option (Grid 12) := box5148_13_gram56_run8Rows.map Grid.ofRows
private theorem box5148_13_gram56_run8_eq : (box5148_13_gram56_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132)) = box5148_13_gram56_run8 := by decide +kernel

private def box5148_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram56_run8.bind (run row5148Orientation.signs 7 0x432042a3a48340314321423042a8))).map Grid.toRows)
private def box5148_13_gram56_run16 : Option (Grid 12) := box5148_13_gram56_run16Rows.map Grid.ofRows
private theorem box5148_13_gram56_run16_eq : (box5148_13_gram56_run8.bind (run row5148Orientation.signs 7 0x432042a3a48340314321423042a8)) = box5148_13_gram56_run16 := by decide +kernel

private theorem box5148_13_gram56_run : box5148_13_gram54_right.bind (run row5148Orientation.signs 23 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132a4314031432142a882a3a162a652a632) = box5148_13_gram56_run16 :=
  run_from_eq row5148Orientation.signs 8 15 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132a4314031432142a882a3a162a652a632 box5148_13_gram56_run0_eq (run_from_eq row5148Orientation.signs 8 7 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132 box5148_13_gram56_run8_eq (box5148_13_gram56_run16_eq))

def box5148_13_gram56 : Tree 12 := .close 23 0x432042a3a48340314321423042a8a483a431403143214230421042a8a132a4314031432142a882a3a162a652a632
private theorem box5148_13_gram56_checked : box5148_13_gram56.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram56_run (by decide +kernel)

def box5148_13_gram54 : Tree 12 := .split 2 0x42104031 2 10 (186300274118917) box5148_13_gram55 box5148_13_gram56
private theorem box5148_13_gram54_checked : box5148_13_gram54.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram54_run box5148_13_gram54_left_eq box5148_13_gram54_right_eq box5148_13_gram55_checked box5148_13_gram56_checked

def box5148_13_gram46 : Tree 12 := .split 15 0x4381816280626132603232108263b3622130321021303210213032102130 3 10 (-57123958304348) box5148_13_gram47 box5148_13_gram54
private theorem box5148_13_gram46_checked : box5148_13_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram46_run box5148_13_gram46_left_eq box5148_13_gram46_right_eq box5148_13_gram47_checked box5148_13_gram54_checked

def box5148_13_gram38 : Tree 12 := .split 1 0xa652 2 3 (86627610960889) box5148_13_gram39 box5148_13_gram46
private theorem box5148_13_gram38_checked : box5148_13_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram38_run box5148_13_gram38_left_eq box5148_13_gram38_right_eq box5148_13_gram39_checked box5148_13_gram46_checked

def box5148_13_gram34 : Tree 12 := .split 2 0x53a7a073 2 10 (163640562402261) box5148_13_gram35 box5148_13_gram38
theorem box5148_13_gram34_checked : box5148_13_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram34_run box5148_13_gram34_left_eq box5148_13_gram34_right_eq box5148_13_gram35_checked box5148_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
