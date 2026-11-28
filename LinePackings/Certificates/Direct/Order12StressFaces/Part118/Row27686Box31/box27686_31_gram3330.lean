module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3274_right.bind (run row27686Orientation.signs 2 0xa273a351))).map Grid.toRows)
private def box27686_31_gram3330_run0 : Option (Grid 12) := box27686_31_gram3330_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3330_run0_eq : (box27686_31_gram3274_right.bind (run row27686Orientation.signs 2 0xa273a351)) = box27686_31_gram3330_run0 := by decide +kernel

private theorem box27686_31_gram3330_run : box27686_31_gram3274_right.bind (run row27686Orientation.signs 2 0xa273a351) = box27686_31_gram3330_run0 :=
  box27686_31_gram3330_run0_eq

private def box27686_31_gram3330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3330_run0 0 0 1 7 (-52174701016383) false).map Grid.toRows)
private def box27686_31_gram3330_left : Option (Grid 12) := box27686_31_gram3330_leftRows.map Grid.ofRows
private theorem box27686_31_gram3330_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3330_run0 0 0 1 7 (-52174701016383) false = box27686_31_gram3330_left := by decide +kernel

private def box27686_31_gram3330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3330_run0 0 0 1 7 (-52174701016383) true).map Grid.toRows)
private def box27686_31_gram3330_right : Option (Grid 12) := box27686_31_gram3330_rightRows.map Grid.ofRows
private theorem box27686_31_gram3330_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3330_run0 0 0 1 7 (-52174701016383) true = box27686_31_gram3330_right := by decide +kernel

private def box27686_31_gram3331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3330_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram3331_run0 : Option (Grid 12) := box27686_31_gram3331_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3331_run0_eq : (box27686_31_gram3330_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram3331_run0 := by decide +kernel

private theorem box27686_31_gram3331_run : box27686_31_gram3330_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram3331_run0 :=
  box27686_31_gram3331_run0_eq

private def box27686_31_gram3331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3331_run0 0 0 3 7 (104251351509759) false).map Grid.toRows)
private def box27686_31_gram3331_left : Option (Grid 12) := box27686_31_gram3331_leftRows.map Grid.ofRows
private theorem box27686_31_gram3331_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3331_run0 0 0 3 7 (104251351509759) false = box27686_31_gram3331_left := by decide +kernel

private def box27686_31_gram3331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3331_run0 0 0 3 7 (104251351509759) true).map Grid.toRows)
private def box27686_31_gram3331_right : Option (Grid 12) := box27686_31_gram3331_rightRows.map Grid.ofRows
private theorem box27686_31_gram3331_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3331_run0 0 0 3 7 (104251351509759) true = box27686_31_gram3331_right := by decide +kernel

private theorem box27686_31_gram3332_run : box27686_31_gram3331_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3331_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3331_left

private def box27686_31_gram3332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3331_left 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3332_left : Option (Grid 12) := box27686_31_gram3332_leftRows.map Grid.ofRows
private theorem box27686_31_gram3332_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3331_left 0 0 1 10 (153676122173985) false = box27686_31_gram3332_left := by decide +kernel

private def box27686_31_gram3332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3331_left 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3332_right : Option (Grid 12) := box27686_31_gram3332_rightRows.map Grid.ofRows
private theorem box27686_31_gram3332_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3331_left 0 0 1 10 (153676122173985) true = box27686_31_gram3332_right := by decide +kernel

private def box27686_31_gram3333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3332_left.bind (run row27686Orientation.signs 6 0x213032a7a351507353717051))).map Grid.toRows)
private def box27686_31_gram3333_run0 : Option (Grid 12) := box27686_31_gram3333_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3333_run0_eq : (box27686_31_gram3332_left.bind (run row27686Orientation.signs 6 0x213032a7a351507353717051)) = box27686_31_gram3333_run0 := by decide +kernel

private theorem box27686_31_gram3333_run : box27686_31_gram3332_left.bind (run row27686Orientation.signs 6 0x213032a7a351507353717051) = box27686_31_gram3333_run0 :=
  box27686_31_gram3333_run0_eq

private def box27686_31_gram3333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3333_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3333_left : Option (Grid 12) := box27686_31_gram3333_leftRows.map Grid.ofRows
private theorem box27686_31_gram3333_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3333_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3333_left := by decide +kernel

private def box27686_31_gram3333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3333_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3333_right : Option (Grid 12) := box27686_31_gram3333_rightRows.map Grid.ofRows
private theorem box27686_31_gram3333_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3333_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3333_right := by decide +kernel

private def box27686_31_gram3334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3333_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_31_gram3334_run0 : Option (Grid 12) := box27686_31_gram3334_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3334_run0_eq : (box27686_31_gram3333_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_31_gram3334_run0 := by decide +kernel

private theorem box27686_31_gram3334_run : box27686_31_gram3333_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_31_gram3334_run0 :=
  box27686_31_gram3334_run0_eq

def box27686_31_gram3334 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_31_gram3334_checked : box27686_31_gram3334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3333_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3334_run (by decide +kernel)

private def box27686_31_gram3335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3333_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621213061a5a621327070a264726152a27142715231213032a7a351a0515031327054715371527170519541423132702130632032a775a15471a371437170313210))).map Grid.toRows)
private def box27686_31_gram3335_run0 : Option (Grid 12) := box27686_31_gram3335_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3335_run0_eq : (box27686_31_gram3333_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621213061a5a621327070a264726152a27142715231213032a7a351a0515031327054715371527170519541423132702130632032a775a15471a371437170313210)) = box27686_31_gram3335_run0 := by decide +kernel

private def box27686_31_gram3335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3335_run0.bind (run row27686Orientation.signs 11 0x61a5a671762161a5a671762161a5a671762161a5a621))).map Grid.toRows)
private def box27686_31_gram3335_run32 : Option (Grid 12) := box27686_31_gram3335_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3335_run32_eq : (box27686_31_gram3335_run0.bind (run row27686Orientation.signs 11 0x61a5a671762161a5a671762161a5a671762161a5a621)) = box27686_31_gram3335_run32 := by decide +kernel

private theorem box27686_31_gram3335_run : box27686_31_gram3333_right.bind (run row27686Orientation.signs 43 0x61a5a671762161a5a671762161a5a671762161a5a621213061a5a621327070a264726152a27142715231213032a7a351a0515031327054715371527170519541423132702130632032a775a15471a371437170313210) = box27686_31_gram3335_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a671762161a5a671762161a5a671762161a5a621213061a5a621327070a264726152a27142715231213032a7a351a0515031327054715371527170519541423132702130632032a775a15471a371437170313210 box27686_31_gram3335_run0_eq (box27686_31_gram3335_run32_eq)

private def box27686_31_gram3335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3335_run32 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3335_left : Option (Grid 12) := box27686_31_gram3335_leftRows.map Grid.ofRows
private theorem box27686_31_gram3335_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3335_run32 0 0 3 7 (98393156724221) false = box27686_31_gram3335_left := by decide +kernel

private def box27686_31_gram3335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3335_run32 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3335_right : Option (Grid 12) := box27686_31_gram3335_rightRows.map Grid.ofRows
private theorem box27686_31_gram3335_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3335_run32 0 0 3 7 (98393156724221) true = box27686_31_gram3335_right := by decide +kernel

private def box27686_31_gram3336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3335_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273a372a6713271a62176216321213021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270))).map Grid.toRows)
private def box27686_31_gram3336_run0 : Option (Grid 12) := box27686_31_gram3336_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3336_run0_eq : (box27686_31_gram3335_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273a372a6713271a62176216321213021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270)) = box27686_31_gram3336_run0 := by decide +kernel

private def box27686_31_gram3336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3336_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273))).map Grid.toRows)
private def box27686_31_gram3336_run32 : Option (Grid 12) := box27686_31_gram3336_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3336_run32_eq : (box27686_31_gram3336_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273)) = box27686_31_gram3336_run32 := by decide +kernel

private def box27686_31_gram3336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3336_run32.bind (run row27686Orientation.signs 17 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673))).map Grid.toRows)
private def box27686_31_gram3336_run64 : Option (Grid 12) := box27686_31_gram3336_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3336_run64_eq : (box27686_31_gram3336_run32.bind (run row27686Orientation.signs 17 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673)) = box27686_31_gram3336_run64 := by decide +kernel

private theorem box27686_31_gram3336_run : box27686_31_gram3335_left.bind (run row27686Orientation.signs 81 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273a372a6713271a62176216321213021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270) = box27686_31_gram3336_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273a372a6713271a62176216321213021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270 box27686_31_gram3336_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273 box27686_31_gram3336_run32_eq (box27686_31_gram3336_run64_eq))

def box27686_31_gram3336 : Tree 12 := .close 81 0xa283a2738273a382a37282b1b2612130321021a781b6b17661a587a3b193b7838673a273827381a2a372a67176212130321021a7b27661a5b764b36487a3b493a2738273a372a6716471327176216321213021a7b3a661a56375ba6587a3b593a273a372a6713271a62176216321213021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270
private theorem box27686_31_gram3336_checked : box27686_31_gram3336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3335_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3336_run (by decide +kernel)

private def box27686_31_gram3337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3335_right.bind (run row27686Orientation.signs 32 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83b783a6738573a3727621a321632195402130321021a7b3a6637587a3a273a372a6719571a27132714031a62176216321213032a7975391436471a37153714371))).map Grid.toRows)
private def box27686_31_gram3337_run0 : Option (Grid 12) := box27686_31_gram3337_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3337_run0_eq : (box27686_31_gram3335_right.bind (run row27686Orientation.signs 32 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83b783a6738573a3727621a321632195402130321021a7b3a6637587a3a273a372a6719571a27132714031a62176216321213032a7975391436471a37153714371)) = box27686_31_gram3337_run0 := by decide +kernel

private def box27686_31_gram3337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3337_run0.bind (run row27686Orientation.signs 16 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83))).map Grid.toRows)
private def box27686_31_gram3337_run32 : Option (Grid 12) := box27686_31_gram3337_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3337_run32_eq : (box27686_31_gram3337_run0.bind (run row27686Orientation.signs 16 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83)) = box27686_31_gram3337_run32 := by decide +kernel

private theorem box27686_31_gram3337_run : box27686_31_gram3335_right.bind (run row27686Orientation.signs 48 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83b783a6738573a3727621a321632195402130321021a7b3a6637587a3a273a372a6719571a27132714031a62176216321213032a7975391436471a37153714371) = box27686_31_gram3337_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83b783a6738573a3727621a321632195402130321021a7b3a6637587a3a273a372a6719571a27132714031a62176216321213032a7975391436471a37153714371 box27686_31_gram3337_run0_eq (box27686_31_gram3337_run32_eq)

def box27686_31_gram3337 : Tree 12 := .close 48 0x71b8b7a8b18781b6b17686a561a5ba65b765b76487a385a3b593b493b193ba83b783a6738573a3727621a321632195402130321021a7b3a6637587a3a273a372a6719571a27132714031a62176216321213032a7975391436471a37153714371
private theorem box27686_31_gram3337_checked : box27686_31_gram3337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3335_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3337_run (by decide +kernel)

def box27686_31_gram3335 : Tree 12 := .split 43 0x61a5a671762161a5a671762161a5a671762161a5a621213061a5a621327070a264726152a27142715231213032a7a351a0515031327054715371527170519541423132702130632032a775a15471a371437170313210 3 7 (98393156724221) box27686_31_gram3336 box27686_31_gram3337
private theorem box27686_31_gram3335_checked : box27686_31_gram3335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3333_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3335_run box27686_31_gram3335_left_eq box27686_31_gram3335_right_eq box27686_31_gram3336_checked box27686_31_gram3337_checked

def box27686_31_gram3333 : Tree 12 := .split 6 0x213032a7a351507353717051 1 7 (-63048999460579) box27686_31_gram3334 box27686_31_gram3335
private theorem box27686_31_gram3333_checked : box27686_31_gram3333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3332_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3333_run box27686_31_gram3333_left_eq box27686_31_gram3333_right_eq box27686_31_gram3334_checked box27686_31_gram3335_checked

private def box27686_31_gram3338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3332_right.bind (run row27686Orientation.signs 25 0x32a732a0a273a073703232a032a7a27332a0a27332a032a7a27332a0a351a05150735371a2717051213032a7a27375a1a351))).map Grid.toRows)
private def box27686_31_gram3338_run0 : Option (Grid 12) := box27686_31_gram3338_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3338_run0_eq : (box27686_31_gram3332_right.bind (run row27686Orientation.signs 25 0x32a732a0a273a073703232a032a7a27332a0a27332a032a7a27332a0a351a05150735371a2717051213032a7a27375a1a351)) = box27686_31_gram3338_run0 := by decide +kernel

private theorem box27686_31_gram3338_run : box27686_31_gram3332_right.bind (run row27686Orientation.signs 25 0x32a732a0a273a073703232a032a7a27332a0a27332a032a7a27332a0a351a05150735371a2717051213032a7a27375a1a351) = box27686_31_gram3338_run0 :=
  box27686_31_gram3338_run0_eq

private def box27686_31_gram3338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3338_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3338_left : Option (Grid 12) := box27686_31_gram3338_leftRows.map Grid.ofRows
private theorem box27686_31_gram3338_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3338_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3338_left := by decide +kernel

private def box27686_31_gram3338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3338_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3338_right : Option (Grid 12) := box27686_31_gram3338_rightRows.map Grid.ofRows
private theorem box27686_31_gram3338_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3338_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3338_right := by decide +kernel

private def box27686_31_gram3339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3338_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_31_gram3339_run0 : Option (Grid 12) := box27686_31_gram3339_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3339_run0_eq : (box27686_31_gram3338_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_31_gram3339_run0 := by decide +kernel

private theorem box27686_31_gram3339_run : box27686_31_gram3338_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_31_gram3339_run0 :=
  box27686_31_gram3339_run0_eq

def box27686_31_gram3339 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_31_gram3339_checked : box27686_31_gram3339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3338_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3339_run (by decide +kernel)

private def box27686_31_gram3340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3338_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_31_gram3340_run0 : Option (Grid 12) := box27686_31_gram3340_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3340_run0_eq : (box27686_31_gram3338_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_31_gram3340_run0 := by decide +kernel

private theorem box27686_31_gram3340_run : box27686_31_gram3338_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_31_gram3340_run0 :=
  box27686_31_gram3340_run0_eq

def box27686_31_gram3340 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_31_gram3340_checked : box27686_31_gram3340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3338_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3340_run (by decide +kernel)

def box27686_31_gram3338 : Tree 12 := .split 25 0x32a732a0a273a073703232a032a7a27332a0a27332a032a7a27332a0a351a05150735371a2717051213032a7a27375a1a351 1 7 (-63048999460579) box27686_31_gram3339 box27686_31_gram3340
private theorem box27686_31_gram3338_checked : box27686_31_gram3338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3332_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3338_run box27686_31_gram3338_left_eq box27686_31_gram3338_right_eq box27686_31_gram3339_checked box27686_31_gram3340_checked

def box27686_31_gram3332 : Tree 12 := .split 0 0x0 1 10 (153676122173985) box27686_31_gram3333 box27686_31_gram3338
private theorem box27686_31_gram3332_checked : box27686_31_gram3332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3331_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3332_run box27686_31_gram3332_left_eq box27686_31_gram3332_right_eq box27686_31_gram3333_checked box27686_31_gram3338_checked

private def box27686_31_gram3341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3331_right.bind (run row27686Orientation.signs 2 0x50737531))).map Grid.toRows)
private def box27686_31_gram3341_run0 : Option (Grid 12) := box27686_31_gram3341_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3341_run0_eq : (box27686_31_gram3331_right.bind (run row27686Orientation.signs 2 0x50737531)) = box27686_31_gram3341_run0 := by decide +kernel

private theorem box27686_31_gram3341_run : box27686_31_gram3331_right.bind (run row27686Orientation.signs 2 0x50737531) = box27686_31_gram3341_run0 :=
  box27686_31_gram3341_run0_eq

private def box27686_31_gram3341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3341_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3341_left : Option (Grid 12) := box27686_31_gram3341_leftRows.map Grid.ofRows
private theorem box27686_31_gram3341_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3341_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3341_left := by decide +kernel

private def box27686_31_gram3341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3341_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3341_right : Option (Grid 12) := box27686_31_gram3341_rightRows.map Grid.ofRows
private theorem box27686_31_gram3341_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3341_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3341_right := by decide +kernel

private def box27686_31_gram3342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3341_left.bind (run row27686Orientation.signs 16 0x32a032a7a2712130321032a7a271a351a0515031213032105371213032a775a1))).map Grid.toRows)
private def box27686_31_gram3342_run0 : Option (Grid 12) := box27686_31_gram3342_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3342_run0_eq : (box27686_31_gram3341_left.bind (run row27686Orientation.signs 16 0x32a032a7a2712130321032a7a271a351a0515031213032105371213032a775a1)) = box27686_31_gram3342_run0 := by decide +kernel

private theorem box27686_31_gram3342_run : box27686_31_gram3341_left.bind (run row27686Orientation.signs 16 0x32a032a7a2712130321032a7a271a351a0515031213032105371213032a775a1) = box27686_31_gram3342_run0 :=
  box27686_31_gram3342_run0_eq

private def box27686_31_gram3342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3342_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3342_left : Option (Grid 12) := box27686_31_gram3342_leftRows.map Grid.ofRows
private theorem box27686_31_gram3342_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3342_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3342_left := by decide +kernel

private def box27686_31_gram3342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3342_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3342_right : Option (Grid 12) := box27686_31_gram3342_rightRows.map Grid.ofRows
private theorem box27686_31_gram3342_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3342_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3342_right := by decide +kernel

private def box27686_31_gram3343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3342_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_31_gram3343_run0 : Option (Grid 12) := box27686_31_gram3343_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3343_run0_eq : (box27686_31_gram3342_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_31_gram3343_run0 := by decide +kernel

private theorem box27686_31_gram3343_run : box27686_31_gram3342_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_31_gram3343_run0 :=
  box27686_31_gram3343_run0_eq

def box27686_31_gram3343 : Tree 12 := .close 2 0xa7517531
private theorem box27686_31_gram3343_checked : box27686_31_gram3343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3342_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3343_run (by decide +kernel)

private def box27686_31_gram3344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3342_right.bind (run row27686Orientation.signs 13 0xa072a032a25170515231a3212130321032a721a775a1a2712130))).map Grid.toRows)
private def box27686_31_gram3344_run0 : Option (Grid 12) := box27686_31_gram3344_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3344_run0_eq : (box27686_31_gram3342_right.bind (run row27686Orientation.signs 13 0xa072a032a25170515231a3212130321032a721a775a1a2712130)) = box27686_31_gram3344_run0 := by decide +kernel

private theorem box27686_31_gram3344_run : box27686_31_gram3342_right.bind (run row27686Orientation.signs 13 0xa072a032a25170515231a3212130321032a721a775a1a2712130) = box27686_31_gram3344_run0 :=
  box27686_31_gram3344_run0_eq

def box27686_31_gram3344 : Tree 12 := .close 13 0xa072a032a25170515231a3212130321032a721a775a1a2712130
private theorem box27686_31_gram3344_checked : box27686_31_gram3344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3342_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3344_run (by decide +kernel)

def box27686_31_gram3342 : Tree 12 := .split 16 0x32a032a7a2712130321032a7a271a351a0515031213032105371213032a775a1 1 7 (-63048999460579) box27686_31_gram3343 box27686_31_gram3344
private theorem box27686_31_gram3342_checked : box27686_31_gram3342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3341_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3342_run box27686_31_gram3342_left_eq box27686_31_gram3342_right_eq box27686_31_gram3343_checked box27686_31_gram3344_checked

private def box27686_31_gram3345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3341_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_31_gram3345_run0 : Option (Grid 12) := box27686_31_gram3345_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3345_run0_eq : (box27686_31_gram3341_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_31_gram3345_run0 := by decide +kernel

private theorem box27686_31_gram3345_run : box27686_31_gram3341_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_31_gram3345_run0 :=
  box27686_31_gram3345_run0_eq

def box27686_31_gram3345 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_31_gram3345_checked : box27686_31_gram3345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3341_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3345_run (by decide +kernel)

def box27686_31_gram3341 : Tree 12 := .split 2 0x50737531 1 10 (153676122173985) box27686_31_gram3342 box27686_31_gram3345
private theorem box27686_31_gram3341_checked : box27686_31_gram3341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3331_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3341_run box27686_31_gram3341_left_eq box27686_31_gram3341_right_eq box27686_31_gram3342_checked box27686_31_gram3345_checked

def box27686_31_gram3331 : Tree 12 := .split 1 0x75a1 3 7 (104251351509759) box27686_31_gram3332 box27686_31_gram3341
private theorem box27686_31_gram3331_checked : box27686_31_gram3331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3330_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3331_run box27686_31_gram3331_left_eq box27686_31_gram3331_right_eq box27686_31_gram3332_checked box27686_31_gram3341_checked

private def box27686_31_gram3346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3330_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371))).map Grid.toRows)
private def box27686_31_gram3346_run0 : Option (Grid 12) := box27686_31_gram3346_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3346_run0_eq : (box27686_31_gram3330_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371)) = box27686_31_gram3346_run0 := by decide +kernel

private theorem box27686_31_gram3346_run : box27686_31_gram3330_right.bind (run row27686Orientation.signs 7 0x2130321021303210213032a7a371) = box27686_31_gram3346_run0 :=
  box27686_31_gram3346_run0_eq

private def box27686_31_gram3346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3346_run0 0 0 3 7 (104251351509759) false).map Grid.toRows)
private def box27686_31_gram3346_left : Option (Grid 12) := box27686_31_gram3346_leftRows.map Grid.ofRows
private theorem box27686_31_gram3346_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3346_run0 0 0 3 7 (104251351509759) false = box27686_31_gram3346_left := by decide +kernel

private def box27686_31_gram3346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3346_run0 0 0 3 7 (104251351509759) true).map Grid.toRows)
private def box27686_31_gram3346_right : Option (Grid 12) := box27686_31_gram3346_rightRows.map Grid.ofRows
private theorem box27686_31_gram3346_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3346_run0 0 0 3 7 (104251351509759) true = box27686_31_gram3346_right := by decide +kernel

private def box27686_31_gram3347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3346_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a372321021a7a273327121303271213032a7a3713271))).map Grid.toRows)
private def box27686_31_gram3347_run0 : Option (Grid 12) := box27686_31_gram3347_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3347_run0_eq : (box27686_31_gram3346_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a372321021a7a273327121303271213032a7a3713271)) = box27686_31_gram3347_run0 := by decide +kernel

private theorem box27686_31_gram3347_run : box27686_31_gram3346_left.bind (run row27686Orientation.signs 21 0x321032a721a7a273a372a3212130321021a7a273a372321021a7a273327121303271213032a7a3713271) = box27686_31_gram3347_run0 :=
  box27686_31_gram3347_run0_eq

def box27686_31_gram3347 : Tree 12 := .close 21 0x321032a721a7a273a372a3212130321021a7a273a372321021a7a273327121303271213032a7a3713271
private theorem box27686_31_gram3347_checked : box27686_31_gram3347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3346_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3347_run (by decide +kernel)

private def box27686_31_gram3348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3346_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a273a37232712130a2733271213032a7a371))).map Grid.toRows)
private def box27686_31_gram3348_run0 : Option (Grid 12) := box27686_31_gram3348_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3348_run0_eq : (box27686_31_gram3346_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a273a37232712130a2733271213032a7a371)) = box27686_31_gram3348_run0 := by decide +kernel

private theorem box27686_31_gram3348_run : box27686_31_gram3346_right.bind (run row27686Orientation.signs 13 0x10a3a372321021a7a273a37232712130a2733271213032a7a371) = box27686_31_gram3348_run0 :=
  box27686_31_gram3348_run0_eq

def box27686_31_gram3348 : Tree 12 := .close 13 0x10a3a372321021a7a273a37232712130a2733271213032a7a371
private theorem box27686_31_gram3348_checked : box27686_31_gram3348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3346_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3348_run (by decide +kernel)

def box27686_31_gram3346 : Tree 12 := .split 7 0x2130321021303210213032a7a371 3 7 (104251351509759) box27686_31_gram3347 box27686_31_gram3348
private theorem box27686_31_gram3346_checked : box27686_31_gram3346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3330_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3346_run box27686_31_gram3346_left_eq box27686_31_gram3346_right_eq box27686_31_gram3347_checked box27686_31_gram3348_checked

def box27686_31_gram3330 : Tree 12 := .split 2 0xa273a351 1 7 (-52174701016383) box27686_31_gram3331 box27686_31_gram3346
theorem box27686_31_gram3330_checked : box27686_31_gram3330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3274_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3330_run box27686_31_gram3330_left_eq box27686_31_gram3330_right_eq box27686_31_gram3331_checked box27686_31_gram3346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
