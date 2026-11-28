module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram33_left.bind (run row27141Orientation.signs 24 0x8694846386948463869484633250a36484935261506150418631216074a663a490a460a46394a9649364546163416041))).map Grid.toRows)
private def box27141_13_gram34_run0 : Option (Grid 12) := box27141_13_gram34_run0Rows.map Grid.ofRows
private theorem box27141_13_gram34_run0_eq : (box27141_13_gram33_left.bind (run row27141Orientation.signs 24 0x8694846386948463869484633250a36484935261506150418631216074a663a490a460a46394a9649364546163416041)) = box27141_13_gram34_run0 := by decide +kernel

private theorem box27141_13_gram34_run : box27141_13_gram33_left.bind (run row27141Orientation.signs 24 0x8694846386948463869484633250a36484935261506150418631216074a663a490a460a46394a9649364546163416041) = box27141_13_gram34_run0 :=
  box27141_13_gram34_run0_eq

private def box27141_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram34_run0 0 0 1 6 (131401637969664) false).map Grid.toRows)
private def box27141_13_gram34_left : Option (Grid 12) := box27141_13_gram34_leftRows.map Grid.ofRows
private theorem box27141_13_gram34_left_eq : splitChild? row27141Orientation.signs box27141_13_gram34_run0 0 0 1 6 (131401637969664) false = box27141_13_gram34_left := by decide +kernel

private def box27141_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram34_run0 0 0 1 6 (131401637969664) true).map Grid.toRows)
private def box27141_13_gram34_right : Option (Grid 12) := box27141_13_gram34_rightRows.map Grid.ofRows
private theorem box27141_13_gram34_right_eq : splitChild? row27141Orientation.signs box27141_13_gram34_run0 0 0 1 6 (131401637969664) true = box27141_13_gram34_right := by decide +kernel

private def box27141_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram34_left.bind (run row27141Orientation.signs 5 0x86948463869484638631))).map Grid.toRows)
private def box27141_13_gram35_run0 : Option (Grid 12) := box27141_13_gram35_run0Rows.map Grid.ofRows
private theorem box27141_13_gram35_run0_eq : (box27141_13_gram34_left.bind (run row27141Orientation.signs 5 0x86948463869484638631)) = box27141_13_gram35_run0 := by decide +kernel

private theorem box27141_13_gram35_run : box27141_13_gram34_left.bind (run row27141Orientation.signs 5 0x86948463869484638631) = box27141_13_gram35_run0 :=
  box27141_13_gram35_run0_eq

private def box27141_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram35_run0 0 0 4 6 (-74796796630470) false).map Grid.toRows)
private def box27141_13_gram35_left : Option (Grid 12) := box27141_13_gram35_leftRows.map Grid.ofRows
private theorem box27141_13_gram35_left_eq : splitChild? row27141Orientation.signs box27141_13_gram35_run0 0 0 4 6 (-74796796630470) false = box27141_13_gram35_left := by decide +kernel

private def box27141_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram35_run0 0 0 4 6 (-74796796630470) true).map Grid.toRows)
private def box27141_13_gram35_right : Option (Grid 12) := box27141_13_gram35_rightRows.map Grid.ofRows
private theorem box27141_13_gram35_right_eq : splitChild? row27141Orientation.signs box27141_13_gram35_run0 0 0 4 6 (-74796796630470) true = box27141_13_gram35_right := by decide +kernel

private def box27141_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram35_left.bind (run row27141Orientation.signs 32 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253914376328261534132a0a28773a68694a9649364906454a3a8638463a26182615261a6515341a0418631216063a460a48694a364a16454a38463546163416041))).map Grid.toRows)
private def box27141_13_gram36_run0 : Option (Grid 12) := box27141_13_gram36_run0Rows.map Grid.ofRows
private theorem box27141_13_gram36_run0_eq : (box27141_13_gram35_left.bind (run row27141Orientation.signs 32 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253914376328261534132a0a28773a68694a9649364906454a3a8638463a26182615261a6515341a0418631216063a460a48694a364a16454a38463546163416041)) = box27141_13_gram36_run0 := by decide +kernel

private def box27141_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram36_run0.bind (run row27141Orientation.signs 32 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253))).map Grid.toRows)
private def box27141_13_gram36_run32 : Option (Grid 12) := box27141_13_gram36_run32Rows.map Grid.ofRows
private theorem box27141_13_gram36_run32_eq : (box27141_13_gram36_run0.bind (run row27141Orientation.signs 32 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253)) = box27141_13_gram36_run32 := by decide +kernel

private def box27141_13_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram36_run32.bind (run row27141Orientation.signs 14 0x716575a37563763232a0713070a9a28797a673a673868694a8638463))).map Grid.toRows)
private def box27141_13_gram36_run64 : Option (Grid 12) := box27141_13_gram36_run64Rows.map Grid.ofRows
private theorem box27141_13_gram36_run64_eq : (box27141_13_gram36_run32.bind (run row27141Orientation.signs 14 0x716575a37563763232a0713070a9a28797a673a673868694a8638463)) = box27141_13_gram36_run64 := by decide +kernel

private theorem box27141_13_gram36_run : box27141_13_gram35_left.bind (run row27141Orientation.signs 78 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253914376328261534132a0a28773a68694a9649364906454a3a8638463a26182615261a6515341a0418631216063a460a48694a364a16454a38463546163416041) = box27141_13_gram36_run64 :=
  run_from_eq row27141Orientation.signs 32 46 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253914376328261534132a0a28773a68694a9649364906454a3a8638463a26182615261a6515341a0418631216063a460a48694a364a16454a38463546163416041 box27141_13_gram36_run0_eq (run_from_eq row27141Orientation.signs 32 14 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253 box27141_13_gram36_run32_eq (box27141_13_gram36_run64_eq))

def box27141_13_gram36 : Tree 12 := .close 78 0x716575a37563763232a0713070a9a28797a673a673868694a8638463a263763298b197818261862132a0713071a970a982a7a28797a67386b1658694a8638463a26370627632b6918261862132a082a7a2877386869484637163a253914376328261534132a0a28773a68694a9649364906454a3a8638463a26182615261a6515341a0418631216063a460a48694a364a16454a38463546163416041
private theorem box27141_13_gram36_checked : box27141_13_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram36_run (by decide +kernel)

private def box27141_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram35_right.bind (run row27141Orientation.signs 5 0x76a286948463a2636394))).map Grid.toRows)
private def box27141_13_gram37_run0 : Option (Grid 12) := box27141_13_gram37_run0Rows.map Grid.ofRows
private theorem box27141_13_gram37_run0_eq : (box27141_13_gram35_right.bind (run row27141Orientation.signs 5 0x76a286948463a2636394)) = box27141_13_gram37_run0 := by decide +kernel

private theorem box27141_13_gram37_run : box27141_13_gram35_right.bind (run row27141Orientation.signs 5 0x76a286948463a2636394) = box27141_13_gram37_run0 :=
  box27141_13_gram37_run0_eq

private def box27141_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram37_run0 0 0 1 6 (125861755979242) false).map Grid.toRows)
private def box27141_13_gram37_left : Option (Grid 12) := box27141_13_gram37_leftRows.map Grid.ofRows
private theorem box27141_13_gram37_left_eq : splitChild? row27141Orientation.signs box27141_13_gram37_run0 0 0 1 6 (125861755979242) false = box27141_13_gram37_left := by decide +kernel

private def box27141_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram37_run0 0 0 1 6 (125861755979242) true).map Grid.toRows)
private def box27141_13_gram37_right : Option (Grid 12) := box27141_13_gram37_rightRows.map Grid.ofRows
private theorem box27141_13_gram37_right_eq : splitChild? row27141Orientation.signs box27141_13_gram37_run0 0 0 1 6 (125861755979242) true = box27141_13_gram37_right := by decide +kernel

private def box27141_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram37_left.bind (run row27141Orientation.signs 4 0x5043546152612160))).map Grid.toRows)
private def box27141_13_gram38_run0 : Option (Grid 12) := box27141_13_gram38_run0Rows.map Grid.ofRows
private theorem box27141_13_gram38_run0_eq : (box27141_13_gram37_left.bind (run row27141Orientation.signs 4 0x5043546152612160)) = box27141_13_gram38_run0 := by decide +kernel

private theorem box27141_13_gram38_run : box27141_13_gram37_left.bind (run row27141Orientation.signs 4 0x5043546152612160) = box27141_13_gram38_run0 :=
  box27141_13_gram38_run0_eq

private def box27141_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram38_run0 0 0 4 6 (-71431474878460) false).map Grid.toRows)
private def box27141_13_gram38_left : Option (Grid 12) := box27141_13_gram38_leftRows.map Grid.ofRows
private theorem box27141_13_gram38_left_eq : splitChild? row27141Orientation.signs box27141_13_gram38_run0 0 0 4 6 (-71431474878460) false = box27141_13_gram38_left := by decide +kernel

private def box27141_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram38_run0 0 0 4 6 (-71431474878460) true).map Grid.toRows)
private def box27141_13_gram38_right : Option (Grid 12) := box27141_13_gram38_rightRows.map Grid.ofRows
private theorem box27141_13_gram38_right_eq : splitChild? row27141Orientation.signs box27141_13_gram38_run0 0 0 4 6 (-71431474878460) true = box27141_13_gram38_right := by decide +kernel

private def box27141_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram38_left.bind (run row27141Orientation.signs 32 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143763282618631603132a0a28773a6869493648463a253a861536182615261a651634121603250864063a460a486948094a364a164a06490648463506163416041))).map Grid.toRows)
private def box27141_13_gram39_run0 : Option (Grid 12) := box27141_13_gram39_run0Rows.map Grid.ofRows
private theorem box27141_13_gram39_run0_eq : (box27141_13_gram38_left.bind (run row27141Orientation.signs 32 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143763282618631603132a0a28773a6869493648463a253a861536182615261a651634121603250864063a460a486948094a364a164a06490648463506163416041)) = box27141_13_gram39_run0 := by decide +kernel

private def box27141_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram39_run0.bind (run row27141Orientation.signs 32 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143))).map Grid.toRows)
private def box27141_13_gram39_run32 : Option (Grid 12) := box27141_13_gram39_run32Rows.map Grid.ofRows
private theorem box27141_13_gram39_run32_eq : (box27141_13_gram39_run0.bind (run row27141Orientation.signs 32 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143)) = box27141_13_gram39_run32 := by decide +kernel

private def box27141_13_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram39_run32.bind (run row27141Orientation.signs 27 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a6))).map Grid.toRows)
private def box27141_13_gram39_run64 : Option (Grid 12) := box27141_13_gram39_run64Rows.map Grid.ofRows
private theorem box27141_13_gram39_run64_eq : (box27141_13_gram39_run32.bind (run row27141Orientation.signs 27 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a6)) = box27141_13_gram39_run64 := by decide +kernel

private theorem box27141_13_gram39_run : box27141_13_gram38_left.bind (run row27141Orientation.signs 91 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143763282618631603132a0a28773a6869493648463a253a861536182615261a651634121603250864063a460a486948094a364a164a06490648463506163416041) = box27141_13_gram39_run64 :=
  run_from_eq row27141Orientation.signs 32 59 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143763282618631603132a0a28773a6869493648463a253a861536182615261a651634121603250864063a460a486948094a364a164a06490648463506163416041 box27141_13_gram39_run0_eq (run_from_eq row27141Orientation.signs 32 27 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143 box27141_13_gram39_run32_eq (box27141_13_gram39_run64_eq))

def box27141_13_gram39 : Tree 12 := .close 91 0x7632765163a832a886a782a732a7a387a28773a673867186a8767165869475a3a86375638463a26376328261862132a082a7a28773a673868694a8638463a263763298b18261862132a071a982a7a28797a673867186b16586948463a2637632b691826132a02160a28773868694a8638463a2539143763282618631603132a0a28773a6869493648463a253a861536182615261a651634121603250864063a460a486948094a364a164a06490648463506163416041
private theorem box27141_13_gram39_checked : box27141_13_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram39_run (by decide +kernel)

private def box27141_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram38_right.bind (run row27141Orientation.signs 32 0x312021b8b2a882a732a7a287b2967386a876b1658694b6849264a8638463a26382634263a653763298b15341ba90b4903250864073a6b165b065869463948094a3649064b654846354635263a65342535361506163416041))).map Grid.toRows)
private def box27141_13_gram40_run0 : Option (Grid 12) := box27141_13_gram40_run0Rows.map Grid.ofRows
private theorem box27141_13_gram40_run0_eq : (box27141_13_gram38_right.bind (run row27141Orientation.signs 32 0x312021b8b2a882a732a7a287b2967386a876b1658694b6849264a8638463a26382634263a653763298b15341ba90b4903250864073a6b165b065869463948094a3649064b654846354635263a65342535361506163416041)) = box27141_13_gram40_run0 := by decide +kernel

private def box27141_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram40_run0.bind (run row27141Orientation.signs 12 0x312021b8b2a882a732a7a287b2967386a876b1658694b684))).map Grid.toRows)
private def box27141_13_gram40_run32 : Option (Grid 12) := box27141_13_gram40_run32Rows.map Grid.ofRows
private theorem box27141_13_gram40_run32_eq : (box27141_13_gram40_run0.bind (run row27141Orientation.signs 12 0x312021b8b2a882a732a7a287b2967386a876b1658694b684)) = box27141_13_gram40_run32 := by decide +kernel

private theorem box27141_13_gram40_run : box27141_13_gram38_right.bind (run row27141Orientation.signs 44 0x312021b8b2a882a732a7a287b2967386a876b1658694b6849264a8638463a26382634263a653763298b15341ba90b4903250864073a6b165b065869463948094a3649064b654846354635263a65342535361506163416041) = box27141_13_gram40_run32 :=
  run_from_eq row27141Orientation.signs 32 12 0x312021b8b2a882a732a7a287b2967386a876b1658694b6849264a8638463a26382634263a653763298b15341ba90b4903250864073a6b165b065869463948094a3649064b654846354635263a65342535361506163416041 box27141_13_gram40_run0_eq (box27141_13_gram40_run32_eq)

def box27141_13_gram40 : Tree 12 := .close 44 0x312021b8b2a882a732a7a287b2967386a876b1658694b6849264a8638463a26382634263a653763298b15341ba90b4903250864073a6b165b065869463948094a3649064b654846354635263a65342535361506163416041
private theorem box27141_13_gram40_checked : box27141_13_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram40_run (by decide +kernel)

def box27141_13_gram38 : Tree 12 := .split 4 0x5043546152612160 4 6 (-71431474878460) box27141_13_gram39 box27141_13_gram40
private theorem box27141_13_gram38_checked : box27141_13_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram38_run box27141_13_gram38_left_eq box27141_13_gram38_right_eq box27141_13_gram39_checked box27141_13_gram40_checked

private def box27141_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram37_right.bind (run row27141Orientation.signs 32 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a86182613250734070a997a68694a96454a38463763298b1a6515041216032507340b16570a48694a364a1649164a064906484637062b69154615061634160418631))).map Grid.toRows)
private def box27141_13_gram41_run0 : Option (Grid 12) := box27141_13_gram41_run0Rows.map Grid.ofRows
private theorem box27141_13_gram41_run0_eq : (box27141_13_gram37_right.bind (run row27141Orientation.signs 32 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a86182613250734070a997a68694a96454a38463763298b1a6515041216032507340b16570a48694a364a1649164a064906484637062b69154615061634160418631)) = box27141_13_gram41_run0 := by decide +kernel

private def box27141_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram41_run0.bind (run row27141Orientation.signs 32 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a861))).map Grid.toRows)
private def box27141_13_gram41_run32 : Option (Grid 12) := box27141_13_gram41_run32Rows.map Grid.ofRows
private theorem box27141_13_gram41_run32_eq : (box27141_13_gram41_run0.bind (run row27141Orientation.signs 32 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a861)) = box27141_13_gram41_run32 := by decide +kernel

private theorem box27141_13_gram41_run : box27141_13_gram37_right.bind (run row27141Orientation.signs 64 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a86182613250734070a997a68694a96454a38463763298b1a6515041216032507340b16570a48694a364a1649164a064906484637062b69154615061634160418631) = box27141_13_gram41_run32 :=
  run_from_eq row27141Orientation.signs 32 32 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a86182613250734070a997a68694a96454a38463763298b1a6515041216032507340b16570a48694a364a1649164a064906484637062b69154615061634160418631 box27141_13_gram41_run0_eq (box27141_13_gram41_run32_eq)

def box27141_13_gram41 : Tree 12 := .close 64 0xa8768694a863846363a27632862132a082a7a28773a673862165869452a3a8638463a263a062763282615341862132a082a7a287738686948463a2637632a86182613250734070a997a68694a96454a38463763298b1a6515041216032507340b16570a48694a364a1649164a064906484637062b69154615061634160418631
private theorem box27141_13_gram41_checked : box27141_13_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram41_run (by decide +kernel)

def box27141_13_gram37 : Tree 12 := .split 5 0x76a286948463a2636394 1 6 (125861755979242) box27141_13_gram38 box27141_13_gram41
private theorem box27141_13_gram37_checked : box27141_13_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram37_run box27141_13_gram37_left_eq box27141_13_gram37_right_eq box27141_13_gram38_checked box27141_13_gram41_checked

def box27141_13_gram35 : Tree 12 := .split 5 0x86948463869484638631 4 6 (-74796796630470) box27141_13_gram36 box27141_13_gram37
private theorem box27141_13_gram35_checked : box27141_13_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram35_run box27141_13_gram35_left_eq box27141_13_gram35_right_eq box27141_13_gram36_checked box27141_13_gram37_checked

private def box27141_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram34_right.bind (run row27141Orientation.signs 32 0x81636143638281628261862182a786949864a8638463a263a65398b1a34186212160325082a7b1658694a1649164a8638463a263a6535043b691546153615061634160418631))).map Grid.toRows)
private def box27141_13_gram42_run0 : Option (Grid 12) := box27141_13_gram42_run0Rows.map Grid.ofRows
private theorem box27141_13_gram42_run0_eq : (box27141_13_gram34_right.bind (run row27141Orientation.signs 32 0x81636143638281628261862182a786949864a8638463a263a65398b1a34186212160325082a7b1658694a1649164a8638463a263a6535043b691546153615061634160418631)) = box27141_13_gram42_run0 := by decide +kernel

private def box27141_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram42_run0.bind (run row27141Orientation.signs 3 0x816361436382))).map Grid.toRows)
private def box27141_13_gram42_run32 : Option (Grid 12) := box27141_13_gram42_run32Rows.map Grid.ofRows
private theorem box27141_13_gram42_run32_eq : (box27141_13_gram42_run0.bind (run row27141Orientation.signs 3 0x816361436382)) = box27141_13_gram42_run32 := by decide +kernel

private theorem box27141_13_gram42_run : box27141_13_gram34_right.bind (run row27141Orientation.signs 35 0x81636143638281628261862182a786949864a8638463a263a65398b1a34186212160325082a7b1658694a1649164a8638463a263a6535043b691546153615061634160418631) = box27141_13_gram42_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0x81636143638281628261862182a786949864a8638463a263a65398b1a34186212160325082a7b1658694a1649164a8638463a263a6535043b691546153615061634160418631 box27141_13_gram42_run0_eq (box27141_13_gram42_run32_eq)

def box27141_13_gram42 : Tree 12 := .close 35 0x81636143638281628261862182a786949864a8638463a263a65398b1a34186212160325082a7b1658694a1649164a8638463a263a6535043b691546153615061634160418631
private theorem box27141_13_gram42_checked : box27141_13_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram42_run (by decide +kernel)

def box27141_13_gram34 : Tree 12 := .split 24 0x8694846386948463869484633250a36484935261506150418631216074a663a490a460a46394a9649364546163416041 1 6 (131401637969664) box27141_13_gram35 box27141_13_gram42
theorem box27141_13_gram34_checked : box27141_13_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram34_run box27141_13_gram34_left_eq box27141_13_gram34_right_eq box27141_13_gram35_checked box27141_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
