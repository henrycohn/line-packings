module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram120_run : box30328_15_gram119_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram119_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram119_left

private def box30328_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram119_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram120_left : Option (Grid 12) := box30328_15_gram120_leftRows.map Grid.ofRows
private theorem box30328_15_gram120_left_eq : splitChild? row30328Orientation.signs box30328_15_gram119_left 0 0 5 7 (-185025801520688) false = box30328_15_gram120_left := by decide +kernel

private def box30328_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram119_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram120_right : Option (Grid 12) := box30328_15_gram120_rightRows.map Grid.ofRows
private theorem box30328_15_gram120_right_eq : splitChild? row30328Orientation.signs box30328_15_gram119_left 0 0 5 7 (-185025801520688) true = box30328_15_gram120_right := by decide +kernel

private def box30328_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram120_left.bind (run row30328Orientation.signs 32 0x43b853b7b370317031b7a8b565a2b071a6b071b0b3a0a372a0726072b071a05132a0ba7072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a37071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram121_run0 : Option (Grid 12) := box30328_15_gram121_run0Rows.map Grid.ofRows
private theorem box30328_15_gram121_run0_eq : (box30328_15_gram120_left.bind (run row30328Orientation.signs 32 0x43b853b7b370317031b7a8b565a2b071a6b071b0b3a0a372a0726072b071a05132a0ba7072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a37071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_15_gram121_run0 := by decide +kernel

private def box30328_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram121_run0.bind (run row30328Orientation.signs 8 0x43b853b7b370317031b7a8b565a2b071))).map Grid.toRows)
private def box30328_15_gram121_run32 : Option (Grid 12) := box30328_15_gram121_run32Rows.map Grid.ofRows
private theorem box30328_15_gram121_run32_eq : (box30328_15_gram121_run0.bind (run row30328Orientation.signs 8 0x43b853b7b370317031b7a8b565a2b071)) = box30328_15_gram121_run32 := by decide +kernel

private theorem box30328_15_gram121_run : box30328_15_gram120_left.bind (run row30328Orientation.signs 40 0x43b853b7b370317031b7a8b565a2b071a6b071b0b3a0a372a0726072b071a05132a0ba7072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a37071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_15_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x43b853b7b370317031b7a8b565a2b071a6b071b0b3a0a372a0726072b071a05132a0ba7072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a37071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_15_gram121_run0_eq (box30328_15_gram121_run32_eq)

private def box30328_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram121_run32 0 0 0 5 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram121_left : Option (Grid 12) := box30328_15_gram121_leftRows.map Grid.ofRows
private theorem box30328_15_gram121_left_eq : splitChild? row30328Orientation.signs box30328_15_gram121_run32 0 0 0 5 (125781897624851) false = box30328_15_gram121_left := by decide +kernel

private def box30328_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram121_run32 0 0 0 5 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram121_right : Option (Grid 12) := box30328_15_gram121_rightRows.map Grid.ofRows
private theorem box30328_15_gram121_right_eq : splitChild? row30328Orientation.signs box30328_15_gram121_run32 0 0 0 5 (125781897624851) true = box30328_15_gram121_right := by decide +kernel

private def box30328_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram121_left.bind (run row30328Orientation.signs 32 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b843b842964231a6b065b071b0b2a072a0b410421086ba92a6a853a253a672a372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a051a1502150))).map Grid.toRows)
private def box30328_15_gram122_run0 : Option (Grid 12) := box30328_15_gram122_run0Rows.map Grid.ofRows
private theorem box30328_15_gram122_run0_eq : (box30328_15_gram121_left.bind (run row30328Orientation.signs 32 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b843b842964231a6b065b071b0b2a072a0b410421086ba92a6a853a253a672a372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a051a1502150)) = box30328_15_gram122_run0 := by decide +kernel

private def box30328_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram122_run0.bind (run row30328Orientation.signs 32 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b8))).map Grid.toRows)
private def box30328_15_gram122_run32 : Option (Grid 12) := box30328_15_gram122_run32Rows.map Grid.ofRows
private theorem box30328_15_gram122_run32_eq : (box30328_15_gram122_run0.bind (run row30328Orientation.signs 32 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b8)) = box30328_15_gram122_run32 := by decide +kernel

private def box30328_15_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram122_run32.bind (run row30328Orientation.signs 16 0x6341316064a961a963b89184a463865353824382987263729172817261728152))).map Grid.toRows)
private def box30328_15_gram122_run64 : Option (Grid 12) := box30328_15_gram122_run64Rows.map Grid.ofRows
private theorem box30328_15_gram122_run64_eq : (box30328_15_gram122_run32.bind (run row30328Orientation.signs 16 0x6341316064a961a963b89184a463865353824382987263729172817261728152)) = box30328_15_gram122_run64 := by decide +kernel

private theorem box30328_15_gram122_run : box30328_15_gram121_left.bind (run row30328Orientation.signs 80 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b843b842964231a6b065b071b0b2a072a0b410421086ba92a6a853a253a672a372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a051a1502150) = box30328_15_gram122_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b843b842964231a6b065b071b0b2a072a0b410421086ba92a6a853a253a672a372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a051a1502150 box30328_15_gram122_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b8 box30328_15_gram122_run32_eq (box30328_15_gram122_run64_eq))

def box30328_15_gram122 : Tree 12 := .close 80 0x6341316064a961a963b89184a46386535382438298726372917281726172815260528732a6327632853265324271643164a963b8658782768765658374838653825397a2a3728732653263b882b692a68653a253a672a37263726172a43263b843b842964231a6b065b071b0b2a072a0b410421086ba92a6a853a253a672a372a0726072b0714031a6b071b072a0ba70ba50532031203210b052a051a1502150
private theorem box30328_15_gram122_checked : box30328_15_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram122_run (by decide +kernel)

private def box30328_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram121_right.bind (run row30328Orientation.signs 20 0x63b886ba92a6a853a6b065b053b7a672a3726072b07171b072a0ba70b370ba503210b052a0512150))).map Grid.toRows)
private def box30328_15_gram123_run0 : Option (Grid 12) := box30328_15_gram123_run0Rows.map Grid.ofRows
private theorem box30328_15_gram123_run0_eq : (box30328_15_gram121_right.bind (run row30328Orientation.signs 20 0x63b886ba92a6a853a6b065b053b7a672a3726072b07171b072a0ba70b370ba503210b052a0512150)) = box30328_15_gram123_run0 := by decide +kernel

private theorem box30328_15_gram123_run : box30328_15_gram121_right.bind (run row30328Orientation.signs 20 0x63b886ba92a6a853a6b065b053b7a672a3726072b07171b072a0ba70b370ba503210b052a0512150) = box30328_15_gram123_run0 :=
  box30328_15_gram123_run0_eq

private def box30328_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram123_run0 0 0 0 7 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram123_left : Option (Grid 12) := box30328_15_gram123_leftRows.map Grid.ofRows
private theorem box30328_15_gram123_left_eq : splitChild? row30328Orientation.signs box30328_15_gram123_run0 0 0 0 7 (79518198899637) false = box30328_15_gram123_left := by decide +kernel

private def box30328_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram123_run0 0 0 0 7 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram123_right : Option (Grid 12) := box30328_15_gram123_rightRows.map Grid.ofRows
private theorem box30328_15_gram123_right_eq : splitChild? row30328Orientation.signs box30328_15_gram123_run0 0 0 0 7 (79518198899637) true = box30328_15_gram123_right := by decide +kernel

private def box30328_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram123_left.bind (run row30328Orientation.signs 30 0x9184987291728732823187b097a072a031708130321090a782b680b692a6865365b290a26372a0726072b271b071a6b071b072a0ba70a270b1703170))).map Grid.toRows)
private def box30328_15_gram124_run0 : Option (Grid 12) := box30328_15_gram124_run0Rows.map Grid.ofRows
private theorem box30328_15_gram124_run0_eq : (box30328_15_gram123_left.bind (run row30328Orientation.signs 30 0x9184987291728732823187b097a072a031708130321090a782b680b692a6865365b290a26372a0726072b271b071a6b071b072a0ba70a270b1703170)) = box30328_15_gram124_run0 := by decide +kernel

private theorem box30328_15_gram124_run : box30328_15_gram123_left.bind (run row30328Orientation.signs 30 0x9184987291728732823187b097a072a031708130321090a782b680b692a6865365b290a26372a0726072b271b071a6b071b072a0ba70a270b1703170) = box30328_15_gram124_run0 :=
  box30328_15_gram124_run0_eq

def box30328_15_gram124 : Tree 12 := .close 30 0x9184987291728732823187b097a072a031708130321090a782b680b692a6865365b290a26372a0726072b271b071a6b071b072a0ba70a270b1703170
private theorem box30328_15_gram124_checked : box30328_15_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram124_run (by decide +kernel)

private def box30328_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram123_right.bind (run row30328Orientation.signs 27 0x61a991849872917281726172873282768653825397a2873263b882b68653b27186baa853a253a37263725310321053b787b3b3703170))).map Grid.toRows)
private def box30328_15_gram125_run0 : Option (Grid 12) := box30328_15_gram125_run0Rows.map Grid.ofRows
private theorem box30328_15_gram125_run0_eq : (box30328_15_gram123_right.bind (run row30328Orientation.signs 27 0x61a991849872917281726172873282768653825397a2873263b882b68653b27186baa853a253a37263725310321053b787b3b3703170)) = box30328_15_gram125_run0 := by decide +kernel

private theorem box30328_15_gram125_run : box30328_15_gram123_right.bind (run row30328Orientation.signs 27 0x61a991849872917281726172873282768653825397a2873263b882b68653b27186baa853a253a37263725310321053b787b3b3703170) = box30328_15_gram125_run0 :=
  box30328_15_gram125_run0_eq

def box30328_15_gram125 : Tree 12 := .close 27 0x61a991849872917281726172873282768653825397a2873263b882b68653b27186baa853a253a37263725310321053b787b3b3703170
private theorem box30328_15_gram125_checked : box30328_15_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram125_run (by decide +kernel)

def box30328_15_gram123 : Tree 12 := .split 20 0x63b886ba92a6a853a6b065b053b7a672a3726072b07171b072a0ba70b370ba503210b052a0512150 0 7 (79518198899637) box30328_15_gram124 box30328_15_gram125
private theorem box30328_15_gram123_checked : box30328_15_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram123_run box30328_15_gram123_left_eq box30328_15_gram123_right_eq box30328_15_gram124_checked box30328_15_gram125_checked

def box30328_15_gram121 : Tree 12 := .split 40 0x43b853b7b370317031b7a8b565a2b071a6b071b0b3a0a372a0726072b071a05132a0ba7072b571a5b073a172a072b052b271a051a1b071b0b3a072a0a37071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (125781897624851) box30328_15_gram122 box30328_15_gram123
private theorem box30328_15_gram121_checked : box30328_15_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram121_run box30328_15_gram121_left_eq box30328_15_gram121_right_eq box30328_15_gram122_checked box30328_15_gram123_checked

private def box30328_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram120_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b31031b772b571a5a372a072b052b271b071a051b3a0a3703270a12071207210b0a772b571a5a172a072b052b271a05172a07120a0b772b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram126_run0 : Option (Grid 12) := box30328_15_gram126_run0Rows.map Grid.ofRows
private theorem box30328_15_gram126_run0_eq : (box30328_15_gram120_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b31031b772b571a5a372a072b052b271b071a051b3a0a3703270a12071207210b0a772b571a5a172a072b052b271a05172a07120a0b772b5a1b5a0b5b2a571a5ba75)) = box30328_15_gram126_run0 := by decide +kernel

private def box30328_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram126_run0.bind (run row30328Orientation.signs 24 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b310))).map Grid.toRows)
private def box30328_15_gram126_run32 : Option (Grid 12) := box30328_15_gram126_run32Rows.map Grid.ofRows
private theorem box30328_15_gram126_run32_eq : (box30328_15_gram126_run0.bind (run row30328Orientation.signs 24 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b310)) = box30328_15_gram126_run32 := by decide +kernel

private theorem box30328_15_gram126_run : box30328_15_gram120_right.bind (run row30328Orientation.signs 56 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b31031b772b571a5a372a072b052b271b071a051b3a0a3703270a12071207210b0a772b571a5a172a072b052b271a05172a07120a0b772b5a1b5a0b5b2a571a5ba75) = box30328_15_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b31031b772b571a5a372a072b052b271b071a051b3a0a3703270a12071207210b0a772b571a5a172a072b052b271a05172a07120a0b772b5a1b5a0b5b2a571a5ba75 box30328_15_gram126_run0_eq (box30328_15_gram126_run32_eq)

def box30328_15_gram126 : Tree 12 := .close 56 0x327676b572b56385b26565838653637276b065b053a032a053b7a372a0726072b07171b072a032a0b370a270b170b31031b772b571a5a372a072b052b271b071a051b3a0a3703270a12071207210b0a772b571a5a172a072b052b271a05172a07120a0b772b5a1b5a0b5b2a571a5ba75
private theorem box30328_15_gram126_checked : box30328_15_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram126_run (by decide +kernel)

def box30328_15_gram120 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram121 box30328_15_gram126
theorem box30328_15_gram120_checked : box30328_15_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram120_run box30328_15_gram120_left_eq box30328_15_gram120_right_eq box30328_15_gram121_checked box30328_15_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
