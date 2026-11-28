module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram715_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031618343818731))).map Grid.toRows)
private def box17503_13_gram716_run0 : Option (Grid 11) := box17503_13_gram716_run0Rows.map Grid.ofRows
private theorem box17503_13_gram716_run0_eq : (box17503_13_gram715_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031618343818731)) = box17503_13_gram716_run0 := by decide +kernel

private def box17503_13_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram716_run0.bind (run row17503Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box17503_13_gram716_run8 : Option (Grid 11) := box17503_13_gram716_run8Rows.map Grid.ofRows
private theorem box17503_13_gram716_run8_eq : (box17503_13_gram716_run0.bind (run row17503Orientation.signs 2 0x40314310)) = box17503_13_gram716_run8 := by decide +kernel

private theorem box17503_13_gram716_run : box17503_13_gram715_left.bind (run row17503Orientation.signs 10 0x4031431040314310403143104031618343818731) = box17503_13_gram716_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4031431040314310403143104031618343818731 box17503_13_gram716_run0_eq (box17503_13_gram716_run8_eq)

private def box17503_13_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram716_run8 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram716_left : Option (Grid 11) := box17503_13_gram716_leftRows.map Grid.ofRows
private theorem box17503_13_gram716_left_eq : splitChild? row17503Orientation.signs box17503_13_gram716_run8 0 0 1 10 (125969007956762) false = box17503_13_gram716_left := by decide +kernel

private def box17503_13_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram716_run8 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram716_right : Option (Grid 11) := box17503_13_gram716_rightRows.map Grid.ofRows
private theorem box17503_13_gram716_right_eq : splitChild? row17503Orientation.signs box17503_13_gram716_run8 0 0 1 10 (125969007956762) true = box17503_13_gram716_right := by decide +kernel

private def box17503_13_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram716_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_13_gram717_run0 : Option (Grid 11) := box17503_13_gram717_run0Rows.map Grid.ofRows
private theorem box17503_13_gram717_run0_eq : (box17503_13_gram716_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_13_gram717_run0 := by decide +kernel

private theorem box17503_13_gram717_run : box17503_13_gram716_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_13_gram717_run0 :=
  box17503_13_gram717_run0_eq

def box17503_13_gram717 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_13_gram717_checked : box17503_13_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram716_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram717_run (by decide +kernel)

private def box17503_13_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram716_right.bind (run row17503Orientation.signs 8 0x843143109041403143104031431091a4a04140314310))).map Grid.toRows)
private def box17503_13_gram718_run0 : Option (Grid 11) := box17503_13_gram718_run0Rows.map Grid.ofRows
private theorem box17503_13_gram718_run0_eq : (box17503_13_gram716_right.bind (run row17503Orientation.signs 8 0x843143109041403143104031431091a4a04140314310)) = box17503_13_gram718_run0 := by decide +kernel

private def box17503_13_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram718_run0.bind (run row17503Orientation.signs 3 0x843143109041))).map Grid.toRows)
private def box17503_13_gram718_run8 : Option (Grid 11) := box17503_13_gram718_run8Rows.map Grid.ofRows
private theorem box17503_13_gram718_run8_eq : (box17503_13_gram718_run0.bind (run row17503Orientation.signs 3 0x843143109041)) = box17503_13_gram718_run8 := by decide +kernel

private theorem box17503_13_gram718_run : box17503_13_gram716_right.bind (run row17503Orientation.signs 11 0x843143109041403143104031431091a4a04140314310) = box17503_13_gram718_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x843143109041403143104031431091a4a04140314310 box17503_13_gram718_run0_eq (box17503_13_gram718_run8_eq)

private def box17503_13_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram718_run8 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram718_left : Option (Grid 11) := box17503_13_gram718_leftRows.map Grid.ofRows
private theorem box17503_13_gram718_left_eq : splitChild? row17503Orientation.signs box17503_13_gram718_run8 0 0 8 10 (-125969007956764) false = box17503_13_gram718_left := by decide +kernel

private def box17503_13_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram718_run8 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram718_right : Option (Grid 11) := box17503_13_gram718_rightRows.map Grid.ofRows
private theorem box17503_13_gram718_right_eq : splitChild? row17503Orientation.signs box17503_13_gram718_run8 0 0 8 10 (-125969007956764) true = box17503_13_gram718_right := by decide +kernel

private def box17503_13_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram718_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_13_gram719_run0 : Option (Grid 11) := box17503_13_gram719_run0Rows.map Grid.ofRows
private theorem box17503_13_gram719_run0_eq : (box17503_13_gram718_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_13_gram719_run0 := by decide +kernel

private theorem box17503_13_gram719_run : box17503_13_gram718_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_13_gram719_run0 :=
  box17503_13_gram719_run0_eq

private def box17503_13_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram719_run0 0 0 1 8 (31925593088901) false).map Grid.toRows)
private def box17503_13_gram719_left : Option (Grid 11) := box17503_13_gram719_leftRows.map Grid.ofRows
private theorem box17503_13_gram719_left_eq : splitChild? row17503Orientation.signs box17503_13_gram719_run0 0 0 1 8 (31925593088901) false = box17503_13_gram719_left := by decide +kernel

private def box17503_13_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram719_run0 0 0 1 8 (31925593088901) true).map Grid.toRows)
private def box17503_13_gram719_right : Option (Grid 11) := box17503_13_gram719_rightRows.map Grid.ofRows
private theorem box17503_13_gram719_right_eq : splitChild? row17503Orientation.signs box17503_13_gram719_run0 0 0 1 8 (31925593088901) true = box17503_13_gram719_right := by decide +kernel

private def box17503_13_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram719_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081408180418431))).map Grid.toRows)
private def box17503_13_gram720_run0 : Option (Grid 11) := box17503_13_gram720_run0Rows.map Grid.ofRows
private theorem box17503_13_gram720_run0_eq : (box17503_13_gram719_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081408180418431)) = box17503_13_gram720_run0 := by decide +kernel

private def box17503_13_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram720_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_13_gram720_run8 : Option (Grid 11) := box17503_13_gram720_run8Rows.map Grid.ofRows
private theorem box17503_13_gram720_run8_eq : (box17503_13_gram720_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_13_gram720_run8 := by decide +kernel

private theorem box17503_13_gram720_run : box17503_13_gram719_left.bind (run row17503Orientation.signs 9 0x8041403184a043104381a081408180418431) = box17503_13_gram720_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a043104381a081408180418431 box17503_13_gram720_run0_eq (box17503_13_gram720_run8_eq)

def box17503_13_gram720 : Tree 11 := .close 9 0x8041403184a043104381a081408180418431
private theorem box17503_13_gram720_checked : box17503_13_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram720_run (by decide +kernel)

private def box17503_13_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram719_right.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a021a0218050a89781a081408187318031))).map Grid.toRows)
private def box17503_13_gram721_run0 : Option (Grid 11) := box17503_13_gram721_run0Rows.map Grid.ofRows
private theorem box17503_13_gram721_run0_eq : (box17503_13_gram719_right.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a021a0218050a89781a081408187318031)) = box17503_13_gram721_run0 := by decide +kernel

private def box17503_13_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram721_run0.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a0))).map Grid.toRows)
private def box17503_13_gram721_run8 : Option (Grid 11) := box17503_13_gram721_run8Rows.map Grid.ofRows
private theorem box17503_13_gram721_run8_eq : (box17503_13_gram721_run0.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a0)) = box17503_13_gram721_run8 := by decide +kernel

private def box17503_13_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram721_run8.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a21042106194))).map Grid.toRows)
private def box17503_13_gram721_run16 : Option (Grid 11) := box17503_13_gram721_run16Rows.map Grid.ofRows
private theorem box17503_13_gram721_run16_eq : (box17503_13_gram721_run8.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a21042106194)) = box17503_13_gram721_run16 := by decide +kernel

private def box17503_13_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram721_run16.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0))).map Grid.toRows)
private def box17503_13_gram721_run24 : Option (Grid 11) := box17503_13_gram721_run24Rows.map Grid.ofRows
private theorem box17503_13_gram721_run24_eq : (box17503_13_gram721_run16.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0)) = box17503_13_gram721_run24 := by decide +kernel

private def box17503_13_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram721_run24.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1))).map Grid.toRows)
private def box17503_13_gram721_run32 : Option (Grid 11) := box17503_13_gram721_run32Rows.map Grid.ofRows
private theorem box17503_13_gram721_run32_eq : (box17503_13_gram721_run24.bind (run row17503Orientation.signs 8 0xa921a29091802180a9408240a92021a94296a28591849084906282a1)) = box17503_13_gram721_run32 := by decide +kernel

private def box17503_13_gram721_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram721_run32.bind (run row17503Orientation.signs 6 0xa921a29091802180a9408240))).map Grid.toRows)
private def box17503_13_gram721_run40 : Option (Grid 11) := box17503_13_gram721_run40Rows.map Grid.ofRows
private theorem box17503_13_gram721_run40_eq : (box17503_13_gram721_run32.bind (run row17503Orientation.signs 6 0xa921a29091802180a9408240)) = box17503_13_gram721_run40 := by decide +kernel

private theorem box17503_13_gram721_run : box17503_13_gram719_right.bind (run row17503Orientation.signs 46 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a021a0218050a89781a081408187318031) = box17503_13_gram721_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a021a0218050a89781a081408187318031 box17503_13_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a0 box17503_13_gram721_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a21042106194 box17503_13_gram721_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0 box17503_13_gram721_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a29091802180a9408240a92021a94296a28591849084906282a1 box17503_13_gram721_run32_eq (box17503_13_gram721_run40_eq)))))

def box17503_13_gram721 : Tree 11 := .close 46 0xa921a29091802180a9408240a92021a94296a28591849084906282a1648192814281408186719271804184a0a9806480218082406120a2104210619491849084608460524081867184a042a021a0218050a89781a081408187318031
private theorem box17503_13_gram721_checked : box17503_13_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram719_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram721_run (by decide +kernel)

def box17503_13_gram719 : Tree 11 := .split 1 0x82a5 1 8 (31925593088901) box17503_13_gram720 box17503_13_gram721
private theorem box17503_13_gram719_checked : box17503_13_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram718_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram719_run box17503_13_gram719_left_eq box17503_13_gram719_right_eq box17503_13_gram720_checked box17503_13_gram721_checked

private def box17503_13_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram718_right.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0a250a310431050a850a280a140a1a081))).map Grid.toRows)
private def box17503_13_gram722_run0 : Option (Grid 11) := box17503_13_gram722_run0Rows.map Grid.ofRows
private theorem box17503_13_gram722_run0_eq : (box17503_13_gram718_right.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0a250a310431050a850a280a140a1a081)) = box17503_13_gram722_run0 := by decide +kernel

private def box17503_13_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram722_run0.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0))).map Grid.toRows)
private def box17503_13_gram722_run8 : Option (Grid 11) := box17503_13_gram722_run8Rows.map Grid.ofRows
private theorem box17503_13_gram722_run8_eq : (box17503_13_gram722_run0.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0)) = box17503_13_gram722_run8 := by decide +kernel

private def box17503_13_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram722_run8.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a2859384))).map Grid.toRows)
private def box17503_13_gram722_run16 : Option (Grid 11) := box17503_13_gram722_run16Rows.map Grid.ofRows
private theorem box17503_13_gram722_run16_eq : (box17503_13_gram722_run8.bind (run row17503Orientation.signs 8 0x9084906260526032928180419231403184a082a032a021a050a8a2859384)) = box17503_13_gram722_run16 := by decide +kernel

private def box17503_13_gram722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram722_run16.bind (run row17503Orientation.signs 7 0x9084906260526032928180419231))).map Grid.toRows)
private def box17503_13_gram722_run24 : Option (Grid 11) := box17503_13_gram722_run24Rows.map Grid.ofRows
private theorem box17503_13_gram722_run24_eq : (box17503_13_gram722_run16.bind (run row17503Orientation.signs 7 0x9084906260526032928180419231)) = box17503_13_gram722_run24 := by decide +kernel

private theorem box17503_13_gram722_run : box17503_13_gram718_right.bind (run row17503Orientation.signs 31 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0a250a310431050a850a280a140a1a081) = box17503_13_gram722_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0a250a310431050a850a280a140a1a081 box17503_13_gram722_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0 box17503_13_gram722_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9084906260526032928180419231403184a082a032a021a050a8a2859384 box17503_13_gram722_run16_eq (box17503_13_gram722_run24_eq)))

def box17503_13_gram722 : Tree 11 := .close 31 0x9084906260526032928180419231403184a082a032a021a050a8a285938491844381a0814081804184a082a081a0a250a310431050a850a280a140a1a081
private theorem box17503_13_gram722_checked : box17503_13_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram718_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram722_run (by decide +kernel)

def box17503_13_gram718 : Tree 11 := .split 11 0x843143109041403143104031431091a4a04140314310 8 10 (-125969007956764) box17503_13_gram719 box17503_13_gram722
private theorem box17503_13_gram718_checked : box17503_13_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram716_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram718_run box17503_13_gram718_left_eq box17503_13_gram718_right_eq box17503_13_gram719_checked box17503_13_gram722_checked

def box17503_13_gram716 : Tree 11 := .split 10 0x4031431040314310403143104031618343818731 1 10 (125969007956762) box17503_13_gram717 box17503_13_gram718
theorem box17503_13_gram716_checked : box17503_13_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram715_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram716_run box17503_13_gram716_left_eq box17503_13_gram716_right_eq box17503_13_gram717_checked box17503_13_gram718_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
