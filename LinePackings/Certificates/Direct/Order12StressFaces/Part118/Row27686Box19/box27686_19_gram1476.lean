module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1424_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351))).map Grid.toRows)
private def box27686_19_gram1476_run0 : Option (Grid 12) := box27686_19_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1476_run0_eq : (box27686_19_gram1424_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351)) = box27686_19_gram1476_run0 := by decide +kernel

private theorem box27686_19_gram1476_run : box27686_19_gram1424_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351) = box27686_19_gram1476_run0 :=
  box27686_19_gram1476_run0_eq

private def box27686_19_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1476_run0 0 0 3 7 (88537680917979) false).map Grid.toRows)
private def box27686_19_gram1476_left : Option (Grid 12) := box27686_19_gram1476_leftRows.map Grid.ofRows
private theorem box27686_19_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1476_run0 0 0 3 7 (88537680917979) false = box27686_19_gram1476_left := by decide +kernel

private def box27686_19_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1476_run0 0 0 3 7 (88537680917979) true).map Grid.toRows)
private def box27686_19_gram1476_right : Option (Grid 12) := box27686_19_gram1476_rightRows.map Grid.ofRows
private theorem box27686_19_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1476_run0 0 0 3 7 (88537680917979) true = box27686_19_gram1476_right := by decide +kernel

private theorem box27686_19_gram1477_run : box27686_19_gram1476_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1476_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1476_left

private def box27686_19_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1476_left 0 0 1 10 (184529626984456) false).map Grid.toRows)
private def box27686_19_gram1477_left : Option (Grid 12) := box27686_19_gram1477_leftRows.map Grid.ofRows
private theorem box27686_19_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1476_left 0 0 1 10 (184529626984456) false = box27686_19_gram1477_left := by decide +kernel

private def box27686_19_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1476_left 0 0 1 10 (184529626984456) true).map Grid.toRows)
private def box27686_19_gram1477_right : Option (Grid 12) := box27686_19_gram1477_rightRows.map Grid.ofRows
private theorem box27686_19_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1476_left 0 0 1 10 (184529626984456) true = box27686_19_gram1477_right := by decide +kernel

private theorem box27686_19_gram1478_run : box27686_19_gram1477_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1477_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1477_left

private def box27686_19_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1477_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram1478_left : Option (Grid 12) := box27686_19_gram1478_leftRows.map Grid.ofRows
private theorem box27686_19_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1477_left 0 0 1 7 (-92719166090921) false = box27686_19_gram1478_left := by decide +kernel

private def box27686_19_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1477_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram1478_right : Option (Grid 12) := box27686_19_gram1478_rightRows.map Grid.ofRows
private theorem box27686_19_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1477_left 0 0 1 7 (-92719166090921) true = box27686_19_gram1478_right := by decide +kernel

private def box27686_19_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1478_left.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_19_gram1479_run0 : Option (Grid 12) := box27686_19_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1479_run0_eq : (box27686_19_gram1478_left.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_19_gram1479_run0 := by decide +kernel

private theorem box27686_19_gram1479_run : box27686_19_gram1478_left.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_19_gram1479_run0 :=
  box27686_19_gram1479_run0_eq

def box27686_19_gram1479 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_19_gram1479_checked : box27686_19_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1478_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1479_run (by decide +kernel)

private def box27686_19_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1478_right.bind (run row27686Orientation.signs 12 0x75a3a351537175a3a351537175a3a3515371507375a17031))).map Grid.toRows)
private def box27686_19_gram1480_run0 : Option (Grid 12) := box27686_19_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1480_run0_eq : (box27686_19_gram1478_right.bind (run row27686Orientation.signs 12 0x75a3a351537175a3a351537175a3a3515371507375a17031)) = box27686_19_gram1480_run0 := by decide +kernel

private theorem box27686_19_gram1480_run : box27686_19_gram1478_right.bind (run row27686Orientation.signs 12 0x75a3a351537175a3a351537175a3a3515371507375a17031) = box27686_19_gram1480_run0 :=
  box27686_19_gram1480_run0_eq

private def box27686_19_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1480_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1480_left : Option (Grid 12) := box27686_19_gram1480_leftRows.map Grid.ofRows
private theorem box27686_19_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1480_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1480_left := by decide +kernel

private def box27686_19_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1480_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1480_right : Option (Grid 12) := box27686_19_gram1480_rightRows.map Grid.ofRows
private theorem box27686_19_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1480_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1480_right := by decide +kernel

private def box27686_19_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1480_left.bind (run row27686Orientation.signs 32 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a397535371))).map Grid.toRows)
private def box27686_19_gram1481_run0 : Option (Grid 12) := box27686_19_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1481_run0_eq : (box27686_19_gram1480_left.bind (run row27686Orientation.signs 32 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a397535371)) = box27686_19_gram1481_run0 := by decide +kernel

private def box27686_19_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1481_run0.bind (run row27686Orientation.signs 10 0x75a3a2735371a35132a075a3a2735371a35132a0))).map Grid.toRows)
private def box27686_19_gram1481_run32 : Option (Grid 12) := box27686_19_gram1481_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1481_run32_eq : (box27686_19_gram1481_run0.bind (run row27686Orientation.signs 10 0x75a3a2735371a35132a075a3a2735371a35132a0)) = box27686_19_gram1481_run32 := by decide +kernel

private theorem box27686_19_gram1481_run : box27686_19_gram1480_left.bind (run row27686Orientation.signs 42 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a397535371) = box27686_19_gram1481_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a397535371 box27686_19_gram1481_run0_eq (box27686_19_gram1481_run32_eq)

private def box27686_19_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1481_run32 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1481_left : Option (Grid 12) := box27686_19_gram1481_leftRows.map Grid.ofRows
private theorem box27686_19_gram1481_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1481_run32 0 0 1 7 (-81242858479229) false = box27686_19_gram1481_left := by decide +kernel

private def box27686_19_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1481_run32 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1481_right : Option (Grid 12) := box27686_19_gram1481_rightRows.map Grid.ofRows
private theorem box27686_19_gram1481_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1481_run32 0 0 1 7 (-81242858479229) true = box27686_19_gram1481_right := by decide +kernel

private def box27686_19_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1481_left.bind (run row27686Orientation.signs 5 0x753171a575a353717531))).map Grid.toRows)
private def box27686_19_gram1482_run0 : Option (Grid 12) := box27686_19_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1482_run0_eq : (box27686_19_gram1481_left.bind (run row27686Orientation.signs 5 0x753171a575a353717531)) = box27686_19_gram1482_run0 := by decide +kernel

private theorem box27686_19_gram1482_run : box27686_19_gram1481_left.bind (run row27686Orientation.signs 5 0x753171a575a353717531) = box27686_19_gram1482_run0 :=
  box27686_19_gram1482_run0_eq

def box27686_19_gram1482 : Tree 12 := .close 5 0x753171a575a353717531
private theorem box27686_19_gram1482_checked : box27686_19_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1481_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1482_run (by decide +kernel)

private def box27686_19_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1481_right.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a67575a3a273a653635287a15371a3517051327032a775a35273914363725371a351705154314031327043a732a775a381a376a2a471a37153714371705170315031))).map Grid.toRows)
private def box27686_19_gram1483_run0 : Option (Grid 12) := box27686_19_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1483_run0_eq : (box27686_19_gram1481_right.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a67575a3a273a653635287a15371a3517051327032a775a35273914363725371a351705154314031327043a732a775a381a376a2a471a37153714371705170315031)) = box27686_19_gram1483_run0 := by decide +kernel

private def box27686_19_gram1483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1483_run0.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a675))).map Grid.toRows)
private def box27686_19_gram1483_run32 : Option (Grid 12) := box27686_19_gram1483_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1483_run32_eq : (box27686_19_gram1483_run0.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a675)) = box27686_19_gram1483_run32 := by decide +kernel

private def box27686_19_gram1483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1483_run32.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a3))).map Grid.toRows)
private def box27686_19_gram1483_run64 : Option (Grid 12) := box27686_19_gram1483_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1483_run64_eq : (box27686_19_gram1483_run32.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a3)) = box27686_19_gram1483_run64 := by decide +kernel

private def box27686_19_gram1483_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1483_run64.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a05170515031862176213270984097402130))).map Grid.toRows)
private def box27686_19_gram1483_run96 : Option (Grid 12) := box27686_19_gram1483_run96Rows.map Grid.ofRows
private theorem box27686_19_gram1483_run96_eq : (box27686_19_gram1483_run64.bind (run row27686Orientation.signs 32 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a05170515031862176213270984097402130)) = box27686_19_gram1483_run96 := by decide +kernel

private def box27686_19_gram1483_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1483_run96.bind (run row27686Orientation.signs 30 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a351))).map Grid.toRows)
private def box27686_19_gram1483_run128 : Option (Grid 12) := box27686_19_gram1483_run128Rows.map Grid.ofRows
private theorem box27686_19_gram1483_run128_eq : (box27686_19_gram1483_run96.bind (run row27686Orientation.signs 30 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a351)) = box27686_19_gram1483_run128 := by decide +kernel

private theorem box27686_19_gram1483_run : box27686_19_gram1481_right.bind (run row27686Orientation.signs 158 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a67575a3a273a653635287a15371a3517051327032a775a35273914363725371a351705154314031327043a732a775a381a376a2a471a37153714371705170315031) = box27686_19_gram1483_run128 :=
  run_from_eq row27686Orientation.signs 32 126 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a67575a3a273a653635287a15371a3517051327032a775a35273914363725371a351705154314031327043a732a775a381a376a2a471a37153714371705170315031 box27686_19_gram1483_run0_eq (run_from_eq row27686Orientation.signs 32 94 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a675 box27686_19_gram1483_run32_eq (run_from_eq row27686Orientation.signs 32 62 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a3 box27686_19_gram1483_run64_eq (run_from_eq row27686Orientation.signs 32 30 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a05170515031862176213270984097402130 box27686_19_gram1483_run96_eq (box27686_19_gram1483_run128_eq))))

def box27686_19_gram1483 : Tree 12 := .close 158 0x816363826182816286919671986197618261963186217621213086b963b996b8b39832a721a798b66375617575a381a3a2738273967153718261a35186217621327098409740213086b996b832a721a798b6617587a375a381a380a3a27382738073967184715371a351a0517051503186217621327098409740213086b932a721a79675617587a375a381a380a3a27382738073954387a19671847154715371a351a0517051503176213270984097409540213032a761a5a67587a375a381a380a3807376a287a184715371a351a05170515031a6213270213084a732a761a5a67587a375a381a3a2735371a3517051a6213270213032a761a5a67575a3a273a653635287a15371a3517051327032a775a35273914363725371a351705154314031327043a732a775a381a376a2a471a37153714371705170315031
private theorem box27686_19_gram1483_checked : box27686_19_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1481_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1483_run (by decide +kernel)

def box27686_19_gram1481 : Tree 12 := .split 42 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a397535371 1 7 (-81242858479229) box27686_19_gram1482 box27686_19_gram1483
private theorem box27686_19_gram1481_checked : box27686_19_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1480_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1481_run box27686_19_gram1481_left_eq box27686_19_gram1481_right_eq box27686_19_gram1482_checked box27686_19_gram1483_checked

private def box27686_19_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1480_right.bind (run row27686Orientation.signs 16 0xa5735371a3517351753171a5a375a17575a35371a351753171a575a353717531))).map Grid.toRows)
private def box27686_19_gram1484_run0 : Option (Grid 12) := box27686_19_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1484_run0_eq : (box27686_19_gram1480_right.bind (run row27686Orientation.signs 16 0xa5735371a3517351753171a5a375a17575a35371a351753171a575a353717531)) = box27686_19_gram1484_run0 := by decide +kernel

private theorem box27686_19_gram1484_run : box27686_19_gram1480_right.bind (run row27686Orientation.signs 16 0xa5735371a3517351753171a5a375a17575a35371a351753171a575a353717531) = box27686_19_gram1484_run0 :=
  box27686_19_gram1484_run0_eq

def box27686_19_gram1484 : Tree 12 := .close 16 0xa5735371a3517351753171a5a375a17575a35371a351753171a575a353717531
private theorem box27686_19_gram1484_checked : box27686_19_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1484_run (by decide +kernel)

def box27686_19_gram1480 : Tree 12 := .split 12 0x75a3a351537175a3a351537175a3a3515371507375a17031 3 7 (76643224788993) box27686_19_gram1481 box27686_19_gram1484
private theorem box27686_19_gram1480_checked : box27686_19_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1478_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1480_run box27686_19_gram1480_left_eq box27686_19_gram1480_right_eq box27686_19_gram1481_checked box27686_19_gram1484_checked

def box27686_19_gram1478 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram1479 box27686_19_gram1480
private theorem box27686_19_gram1478_checked : box27686_19_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1477_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1478_run box27686_19_gram1478_left_eq box27686_19_gram1478_right_eq box27686_19_gram1479_checked box27686_19_gram1480_checked

private def box27686_19_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1477_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1485_run0 : Option (Grid 12) := box27686_19_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1485_run0_eq : (box27686_19_gram1477_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1485_run0 := by decide +kernel

private theorem box27686_19_gram1485_run : box27686_19_gram1477_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1485_run0 :=
  box27686_19_gram1485_run0_eq

def box27686_19_gram1485 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1485_checked : box27686_19_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1477_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1485_run (by decide +kernel)

def box27686_19_gram1477 : Tree 12 := .split 0 0x0 1 10 (184529626984456) box27686_19_gram1478 box27686_19_gram1485
private theorem box27686_19_gram1477_checked : box27686_19_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1476_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1477_run box27686_19_gram1477_left_eq box27686_19_gram1477_right_eq box27686_19_gram1478_checked box27686_19_gram1485_checked

private def box27686_19_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1476_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531))).map Grid.toRows)
private def box27686_19_gram1486_run0 : Option (Grid 12) := box27686_19_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1486_run0_eq : (box27686_19_gram1476_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531)) = box27686_19_gram1486_run0 := by decide +kernel

private theorem box27686_19_gram1486_run : box27686_19_gram1476_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531) = box27686_19_gram1486_run0 :=
  box27686_19_gram1486_run0_eq

def box27686_19_gram1486 : Tree 12 := .close 4 0x71a5a17575a37531
private theorem box27686_19_gram1486_checked : box27686_19_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1476_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1486_run (by decide +kernel)

def box27686_19_gram1476 : Tree 12 := .split 7 0x9541543143a775a154a1a471a351 3 7 (88537680917979) box27686_19_gram1477 box27686_19_gram1486
theorem box27686_19_gram1476_checked : box27686_19_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1424_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1476_run box27686_19_gram1476_left_eq box27686_19_gram1476_right_eq box27686_19_gram1477_checked box27686_19_gram1486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
