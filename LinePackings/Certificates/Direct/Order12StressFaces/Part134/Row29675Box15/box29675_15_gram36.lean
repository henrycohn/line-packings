module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

/-! # Gram checks for row 29675 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_15_gram36_run0 : Option (Grid 12) := box29675_15_gram36_run0Rows.map Grid.ofRows
private theorem box29675_15_gram36_run0_eq : (box29675_15_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_15_gram36_run0 := by decide +kernel

private theorem box29675_15_gram36_run : box29675_15_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_15_gram36_run0 :=
  box29675_15_gram36_run0_eq

private def box29675_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram36_run0 0 0 1 8 (-71345667117230) false).map Grid.toRows)
private def box29675_15_gram36_left : Option (Grid 12) := box29675_15_gram36_leftRows.map Grid.ofRows
private theorem box29675_15_gram36_left_eq : splitChild? row29675Orientation.signs box29675_15_gram36_run0 0 0 1 8 (-71345667117230) false = box29675_15_gram36_left := by decide +kernel

private def box29675_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram36_run0 0 0 1 8 (-71345667117230) true).map Grid.toRows)
private def box29675_15_gram36_right : Option (Grid 12) := box29675_15_gram36_rightRows.map Grid.ofRows
private theorem box29675_15_gram36_right_eq : splitChild? row29675Orientation.signs box29675_15_gram36_run0 0 0 1 8 (-71345667117230) true = box29675_15_gram36_right := by decide +kernel

private def box29675_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram36_left.bind (run row29675Orientation.signs 5 0x7082b891908180318310))).map Grid.toRows)
private def box29675_15_gram37_run0 : Option (Grid 12) := box29675_15_gram37_run0Rows.map Grid.ofRows
private theorem box29675_15_gram37_run0_eq : (box29675_15_gram36_left.bind (run row29675Orientation.signs 5 0x7082b891908180318310)) = box29675_15_gram37_run0 := by decide +kernel

private theorem box29675_15_gram37_run : box29675_15_gram36_left.bind (run row29675Orientation.signs 5 0x7082b891908180318310) = box29675_15_gram37_run0 :=
  box29675_15_gram37_run0_eq

private def box29675_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram37_run0 0 0 0 8 (152641133772562) false).map Grid.toRows)
private def box29675_15_gram37_left : Option (Grid 12) := box29675_15_gram37_leftRows.map Grid.ofRows
private theorem box29675_15_gram37_left_eq : splitChild? row29675Orientation.signs box29675_15_gram37_run0 0 0 0 8 (152641133772562) false = box29675_15_gram37_left := by decide +kernel

private def box29675_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram37_run0 0 0 0 8 (152641133772562) true).map Grid.toRows)
private def box29675_15_gram37_right : Option (Grid 12) := box29675_15_gram37_rightRows.map Grid.ofRows
private theorem box29675_15_gram37_right_eq : splitChild? row29675Orientation.signs box29675_15_gram37_run0 0 0 0 8 (152641133772562) true = box29675_15_gram37_right := by decide +kernel

private theorem box29675_15_gram38_run : box29675_15_gram37_left.bind (run row29675Orientation.signs 0 0x0) = box29675_15_gram37_left :=
  run_from_zero row29675Orientation.signs 0 box29675_15_gram37_left

private def box29675_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram37_left 0 0 0 8 (134273688144431) false).map Grid.toRows)
private def box29675_15_gram38_left : Option (Grid 12) := box29675_15_gram38_leftRows.map Grid.ofRows
private theorem box29675_15_gram38_left_eq : splitChild? row29675Orientation.signs box29675_15_gram37_left 0 0 0 8 (134273688144431) false = box29675_15_gram38_left := by decide +kernel

private def box29675_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram37_left 0 0 0 8 (134273688144431) true).map Grid.toRows)
private def box29675_15_gram38_right : Option (Grid 12) := box29675_15_gram38_rightRows.map Grid.ofRows
private theorem box29675_15_gram38_right_eq : splitChild? row29675Orientation.signs box29675_15_gram37_left 0 0 0 8 (134273688144431) true = box29675_15_gram38_right := by decide +kernel

private theorem box29675_15_gram39_run : box29675_15_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_15_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_15_gram38_left

private def box29675_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram38_left 0 0 1 8 (-85771518842844) false).map Grid.toRows)
private def box29675_15_gram39_left : Option (Grid 12) := box29675_15_gram39_leftRows.map Grid.ofRows
private theorem box29675_15_gram39_left_eq : splitChild? row29675Orientation.signs box29675_15_gram38_left 0 0 1 8 (-85771518842844) false = box29675_15_gram39_left := by decide +kernel

private def box29675_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram38_left 0 0 1 8 (-85771518842844) true).map Grid.toRows)
private def box29675_15_gram39_right : Option (Grid 12) := box29675_15_gram39_rightRows.map Grid.ofRows
private theorem box29675_15_gram39_right_eq : splitChild? row29675Orientation.signs box29675_15_gram38_left 0 0 1 8 (-85771518842844) true = box29675_15_gram39_right := by decide +kernel

private def box29675_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram39_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_15_gram40_run0 : Option (Grid 12) := box29675_15_gram40_run0Rows.map Grid.ofRows
private theorem box29675_15_gram40_run0_eq : (box29675_15_gram39_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_15_gram40_run0 := by decide +kernel

private theorem box29675_15_gram40_run : box29675_15_gram39_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_15_gram40_run0 :=
  box29675_15_gram40_run0_eq

def box29675_15_gram40 : Tree 12 := .close 1 0x8210
private theorem box29675_15_gram40_checked : box29675_15_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram40_run (by decide +kernel)

private def box29675_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram39_right.bind (run row29675Orientation.signs 8 0x53414031a4704350b485548143815081))).map Grid.toRows)
private def box29675_15_gram41_run0 : Option (Grid 12) := box29675_15_gram41_run0Rows.map Grid.ofRows
private theorem box29675_15_gram41_run0_eq : (box29675_15_gram39_right.bind (run row29675Orientation.signs 8 0x53414031a4704350b485548143815081)) = box29675_15_gram41_run0 := by decide +kernel

private theorem box29675_15_gram41_run : box29675_15_gram39_right.bind (run row29675Orientation.signs 8 0x53414031a4704350b485548143815081) = box29675_15_gram41_run0 :=
  box29675_15_gram41_run0_eq

private def box29675_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram41_run0 0 0 0 8 (125089965330366) false).map Grid.toRows)
private def box29675_15_gram41_left : Option (Grid 12) := box29675_15_gram41_leftRows.map Grid.ofRows
private theorem box29675_15_gram41_left_eq : splitChild? row29675Orientation.signs box29675_15_gram41_run0 0 0 0 8 (125089965330366) false = box29675_15_gram41_left := by decide +kernel

private def box29675_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram41_run0 0 0 0 8 (125089965330366) true).map Grid.toRows)
private def box29675_15_gram41_right : Option (Grid 12) := box29675_15_gram41_rightRows.map Grid.ofRows
private theorem box29675_15_gram41_right_eq : splitChild? row29675Orientation.signs box29675_15_gram41_run0 0 0 0 8 (125089965330366) true = box29675_15_gram41_right := by decide +kernel

private def box29675_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram41_left.bind (run row29675Orientation.signs 4 0x6082603232808310))).map Grid.toRows)
private def box29675_15_gram42_run0 : Option (Grid 12) := box29675_15_gram42_run0Rows.map Grid.ofRows
private theorem box29675_15_gram42_run0_eq : (box29675_15_gram41_left.bind (run row29675Orientation.signs 4 0x6082603232808310)) = box29675_15_gram42_run0 := by decide +kernel

private theorem box29675_15_gram42_run : box29675_15_gram41_left.bind (run row29675Orientation.signs 4 0x6082603232808310) = box29675_15_gram42_run0 :=
  box29675_15_gram42_run0_eq

private def box29675_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram42_run0 0 0 1 8 (-78558592980037) false).map Grid.toRows)
private def box29675_15_gram42_left : Option (Grid 12) := box29675_15_gram42_leftRows.map Grid.ofRows
private theorem box29675_15_gram42_left_eq : splitChild? row29675Orientation.signs box29675_15_gram42_run0 0 0 1 8 (-78558592980037) false = box29675_15_gram42_left := by decide +kernel

private def box29675_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram42_run0 0 0 1 8 (-78558592980037) true).map Grid.toRows)
private def box29675_15_gram42_right : Option (Grid 12) := box29675_15_gram42_rightRows.map Grid.ofRows
private theorem box29675_15_gram42_right_eq : splitChild? row29675Orientation.signs box29675_15_gram42_run0 0 0 1 8 (-78558592980037) true = box29675_15_gram42_right := by decide +kernel

private def box29675_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584718465726472b052643276814280a470ba4087407540b4855283b851534142314031b185b09475847184658361832183b8915481438190815081328061808310))).map Grid.toRows)
private def box29675_15_gram43_run0 : Option (Grid 12) := box29675_15_gram43_run0Rows.map Grid.ofRows
private theorem box29675_15_gram43_run0_eq : (box29675_15_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584718465726472b052643276814280a470ba4087407540b4855283b851534142314031b185b09475847184658361832183b8915481438190815081328061808310)) = box29675_15_gram43_run0 := by decide +kernel

private def box29675_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram43_run0.bind (run row29675Orientation.signs 24 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584))).map Grid.toRows)
private def box29675_15_gram43_run32 : Option (Grid 12) := box29675_15_gram43_run32Rows.map Grid.ofRows
private theorem box29675_15_gram43_run32_eq : (box29675_15_gram43_run0.bind (run row29675Orientation.signs 24 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584)) = box29675_15_gram43_run32 := by decide +kernel

private theorem box29675_15_gram43_run : box29675_15_gram42_left.bind (run row29675Orientation.signs 56 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584718465726472b052643276814280a470ba4087407540b4855283b851534142314031b185b09475847184658361832183b8915481438190815081328061808310) = box29675_15_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 24 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584718465726472b052643276814280a470ba4087407540b4855283b851534142314031b185b09475847184658361832183b8915481438190815081328061808310 box29675_15_gram43_run0_eq (box29675_15_gram43_run32_eq)

def box29675_15_gram43 : Tree 12 := .close 56 0x21b6b275b17561848672648175b0b74064a7b7a6b07576a26451a450a2756184a253b740a5406187a5b6b7a6b0947584718465726472b052643276814280a470ba4087407540b4855283b851534142314031b185b09475847184658361832183b8915481438190815081328061808310
private theorem box29675_15_gram43_checked : box29675_15_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram43_run (by decide +kernel)

private def box29675_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram42_right.bind (run row29675Orientation.signs 23 0x7584a2534031a540a5b64350ba406572534140317680a47043508740b094b75453414031b4857584548143815081))).map Grid.toRows)
private def box29675_15_gram44_run0 : Option (Grid 12) := box29675_15_gram44_run0Rows.map Grid.ofRows
private theorem box29675_15_gram44_run0_eq : (box29675_15_gram42_right.bind (run row29675Orientation.signs 23 0x7584a2534031a540a5b64350ba406572534140317680a47043508740b094b75453414031b4857584548143815081)) = box29675_15_gram44_run0 := by decide +kernel

private theorem box29675_15_gram44_run : box29675_15_gram42_right.bind (run row29675Orientation.signs 23 0x7584a2534031a540a5b64350ba406572534140317680a47043508740b094b75453414031b4857584548143815081) = box29675_15_gram44_run0 :=
  box29675_15_gram44_run0_eq

private def box29675_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram44_run0 0 0 0 8 (120498103923333) false).map Grid.toRows)
private def box29675_15_gram44_left : Option (Grid 12) := box29675_15_gram44_leftRows.map Grid.ofRows
private theorem box29675_15_gram44_left_eq : splitChild? row29675Orientation.signs box29675_15_gram44_run0 0 0 0 8 (120498103923333) false = box29675_15_gram44_left := by decide +kernel

private def box29675_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram44_run0 0 0 0 8 (120498103923333) true).map Grid.toRows)
private def box29675_15_gram44_right : Option (Grid 12) := box29675_15_gram44_rightRows.map Grid.ofRows
private theorem box29675_15_gram44_right_eq : splitChild? row29675Orientation.signs box29675_15_gram44_run0 0 0 0 8 (120498103923333) true = box29675_15_gram44_right := by decide +kernel

private def box29675_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram44_left.bind (run row29675Orientation.signs 32 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a28740a540b7a6a275758476a2b8724031a470a45043508740a5b6b7a6a2756572534140317680a570b750a5b67584608265726532603243817680328087408310))).map Grid.toRows)
private def box29675_15_gram45_run0 : Option (Grid 12) := box29675_15_gram45_run0Rows.map Grid.ofRows
private theorem box29675_15_gram45_run0_eq : (box29675_15_gram44_left.bind (run row29675Orientation.signs 32 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a28740a540b7a6a275758476a2b8724031a470a45043508740a5b6b7a6a2756572534140317680a570b750a5b67584608265726532603243817680328087408310)) = box29675_15_gram45_run0 := by decide +kernel

private def box29675_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram45_run0.bind (run row29675Orientation.signs 19 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a2))).map Grid.toRows)
private def box29675_15_gram45_run32 : Option (Grid 12) := box29675_15_gram45_run32Rows.map Grid.ofRows
private theorem box29675_15_gram45_run32_eq : (box29675_15_gram45_run0.bind (run row29675Orientation.signs 19 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a2)) = box29675_15_gram45_run32 := by decide +kernel

private theorem box29675_15_gram45_run : box29675_15_gram44_left.bind (run row29675Orientation.signs 51 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a28740a540b7a6a275758476a2b8724031a470a45043508740a5b6b7a6a2756572534140317680a570b750a5b67584608265726532603243817680328087408310) = box29675_15_gram45_run32 :=
  run_from_eq row29675Orientation.signs 32 19 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a28740a540b7a6a275758476a2b8724031a470a45043508740a5b6b7a6a2756572534140317680a570b750a5b67584608265726532603243817680328087408310 box29675_15_gram45_run0_eq (box29675_15_gram45_run32_eq)

def box29675_15_gram45 : Tree 12 := .close 51 0x52b6b2756572b74052b6b7a6b485b27576a26572b870b740b820b7a6b485a275b075758476a28740a540b7a6a275758476a2b8724031a470a45043508740a5b6b7a6a2756572534140317680a570b750a5b67584608265726532603243817680328087408310
private theorem box29675_15_gram45_checked : box29675_15_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram45_run (by decide +kernel)

private def box29675_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram44_right.bind (run row29675Orientation.signs 32 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b276a2b485a275b075b09475847184b8728672a470b750a4508740a540a5b6b7a6b185657261524031768087407584618370826532603243815081328087408310))).map Grid.toRows)
private def box29675_15_gram46_run0 : Option (Grid 12) := box29675_15_gram46_run0Rows.map Grid.ofRows
private theorem box29675_15_gram46_run0_eq : (box29675_15_gram44_right.bind (run row29675Orientation.signs 32 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b276a2b485a275b075b09475847184b8728672a470b750a4508740a540a5b6b7a6b185657261524031768087407584618370826532603243815081328087408310)) = box29675_15_gram46_run0 := by decide +kernel

private def box29675_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram46_run0.bind (run row29675Orientation.signs 13 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b2))).map Grid.toRows)
private def box29675_15_gram46_run32 : Option (Grid 12) := box29675_15_gram46_run32Rows.map Grid.ofRows
private theorem box29675_15_gram46_run32_eq : (box29675_15_gram46_run0.bind (run row29675Orientation.signs 13 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b2)) = box29675_15_gram46_run32 := by decide +kernel

private theorem box29675_15_gram46_run : box29675_15_gram44_right.bind (run row29675Orientation.signs 45 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b276a2b485a275b075b09475847184b8728672a470b750a4508740a540a5b6b7a6b185657261524031768087407584618370826532603243815081328087408310) = box29675_15_gram46_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b276a2b485a275b075b09475847184b8728672a470b750a4508740a540a5b6b7a6b185657261524031768087407584618370826532603243815081328087408310 box29675_15_gram46_run0_eq (box29675_15_gram46_run32_eq)

def box29675_15_gram46 : Tree 12 := .close 45 0x21b621b5b275b1756184867275b064806450b74064a7b7a660b276a2b485a275b075b09475847184b8728672a470b750a4508740a540a5b6b7a6b185657261524031768087407584618370826532603243815081328087408310
private theorem box29675_15_gram46_checked : box29675_15_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram46_run (by decide +kernel)

def box29675_15_gram44 : Tree 12 := .split 23 0x7584a2534031a540a5b64350ba406572534140317680a47043508740b094b75453414031b4857584548143815081 0 8 (120498103923333) box29675_15_gram45 box29675_15_gram46
private theorem box29675_15_gram44_checked : box29675_15_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram44_run box29675_15_gram44_left_eq box29675_15_gram44_right_eq box29675_15_gram45_checked box29675_15_gram46_checked

def box29675_15_gram42 : Tree 12 := .split 4 0x6082603232808310 1 8 (-78558592980037) box29675_15_gram43 box29675_15_gram44
private theorem box29675_15_gram42_checked : box29675_15_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram42_run box29675_15_gram42_left_eq box29675_15_gram42_right_eq box29675_15_gram43_checked box29675_15_gram44_checked

private def box29675_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram41_right.bind (run row29675Orientation.signs 32 0x52b6b275657275b0b7a676a27540a275a2537082a5b075b0a540b075b0948753a470b7507350ba407540a5b6b7a652836572b732763253414031a4707350ba407540b094758465837082438190815081328087408310))).map Grid.toRows)
private def box29675_15_gram47_run0 : Option (Grid 12) := box29675_15_gram47_run0Rows.map Grid.ofRows
private theorem box29675_15_gram47_run0_eq : (box29675_15_gram41_right.bind (run row29675Orientation.signs 32 0x52b6b275657275b0b7a676a27540a275a2537082a5b075b0a540b075b0948753a470b7507350ba407540a5b6b7a652836572b732763253414031a4707350ba407540b094758465837082438190815081328087408310)) = box29675_15_gram47_run0 := by decide +kernel

private def box29675_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram47_run0.bind (run row29675Orientation.signs 11 0x52b6b275657275b0b7a676a27540a275a2537082a5b0))).map Grid.toRows)
private def box29675_15_gram47_run32 : Option (Grid 12) := box29675_15_gram47_run32Rows.map Grid.ofRows
private theorem box29675_15_gram47_run32_eq : (box29675_15_gram47_run0.bind (run row29675Orientation.signs 11 0x52b6b275657275b0b7a676a27540a275a2537082a5b0)) = box29675_15_gram47_run32 := by decide +kernel

private theorem box29675_15_gram47_run : box29675_15_gram41_right.bind (run row29675Orientation.signs 43 0x52b6b275657275b0b7a676a27540a275a2537082a5b075b0a540b075b0948753a470b7507350ba407540a5b6b7a652836572b732763253414031a4707350ba407540b094758465837082438190815081328087408310) = box29675_15_gram47_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x52b6b275657275b0b7a676a27540a275a2537082a5b075b0a540b075b0948753a470b7507350ba407540a5b6b7a652836572b732763253414031a4707350ba407540b094758465837082438190815081328087408310 box29675_15_gram47_run0_eq (box29675_15_gram47_run32_eq)

def box29675_15_gram47 : Tree 12 := .close 43 0x52b6b275657275b0b7a676a27540a275a2537082a5b075b0a540b075b0948753a470b7507350ba407540a5b6b7a652836572b732763253414031a4707350ba407540b094758465837082438190815081328087408310
private theorem box29675_15_gram47_checked : box29675_15_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram47_run (by decide +kernel)

def box29675_15_gram41 : Tree 12 := .split 8 0x53414031a4704350b485548143815081 0 8 (125089965330366) box29675_15_gram42 box29675_15_gram47
private theorem box29675_15_gram41_checked : box29675_15_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram41_run box29675_15_gram41_left_eq box29675_15_gram41_right_eq box29675_15_gram42_checked box29675_15_gram47_checked

def box29675_15_gram39 : Tree 12 := .split 0 0x0 1 8 (-85771518842844) box29675_15_gram40 box29675_15_gram41
private theorem box29675_15_gram39_checked : box29675_15_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram39_run box29675_15_gram39_left_eq box29675_15_gram39_right_eq box29675_15_gram40_checked box29675_15_gram41_checked

private def box29675_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_15_gram48_run0 : Option (Grid 12) := box29675_15_gram48_run0Rows.map Grid.ofRows
private theorem box29675_15_gram48_run0_eq : (box29675_15_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_15_gram48_run0 := by decide +kernel

private theorem box29675_15_gram48_run : box29675_15_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_15_gram48_run0 :=
  box29675_15_gram48_run0_eq

def box29675_15_gram48 : Tree 12 := .close 1 0x8210
private theorem box29675_15_gram48_checked : box29675_15_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram48_run (by decide +kernel)

def box29675_15_gram38 : Tree 12 := .split 0 0x0 0 8 (134273688144431) box29675_15_gram39 box29675_15_gram48
private theorem box29675_15_gram38_checked : box29675_15_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram38_run box29675_15_gram38_left_eq box29675_15_gram38_right_eq box29675_15_gram39_checked box29675_15_gram48_checked

private def box29675_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram37_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_15_gram49_run0 : Option (Grid 12) := box29675_15_gram49_run0Rows.map Grid.ofRows
private theorem box29675_15_gram49_run0_eq : (box29675_15_gram37_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_15_gram49_run0 := by decide +kernel

private theorem box29675_15_gram49_run : box29675_15_gram37_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_15_gram49_run0 :=
  box29675_15_gram49_run0_eq

def box29675_15_gram49 : Tree 12 := .close 1 0x8210
private theorem box29675_15_gram49_checked : box29675_15_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram49_run (by decide +kernel)

def box29675_15_gram37 : Tree 12 := .split 5 0x7082b891908180318310 0 8 (152641133772562) box29675_15_gram38 box29675_15_gram49
private theorem box29675_15_gram37_checked : box29675_15_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram37_run box29675_15_gram37_left_eq box29675_15_gram37_right_eq box29675_15_gram38_checked box29675_15_gram49_checked

private def box29675_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram36_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_15_gram50_run0 : Option (Grid 12) := box29675_15_gram50_run0Rows.map Grid.ofRows
private theorem box29675_15_gram50_run0_eq : (box29675_15_gram36_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_15_gram50_run0 := by decide +kernel

private theorem box29675_15_gram50_run : box29675_15_gram36_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_15_gram50_run0 :=
  box29675_15_gram50_run0_eq

def box29675_15_gram50 : Tree 12 := .close 2 0x51845481
private theorem box29675_15_gram50_checked : box29675_15_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram50_run (by decide +kernel)

def box29675_15_gram36 : Tree 12 := .split 1 0x8740 1 8 (-71345667117230) box29675_15_gram37 box29675_15_gram50
theorem box29675_15_gram36_checked : box29675_15_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram36_run box29675_15_gram36_left_eq box29675_15_gram36_right_eq box29675_15_gram37_checked box29675_15_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
