module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_9_gram90_run : box18909_9_gram50_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram50_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram50_right

private def box18909_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram50_right 0 0 5 9 (29479273548005) false).map Grid.toRows)
private def box18909_9_gram90_left : Option (Grid 12) := box18909_9_gram90_leftRows.map Grid.ofRows
private theorem box18909_9_gram90_left_eq : splitChild? row18909Orientation.signs box18909_9_gram50_right 0 0 5 9 (29479273548005) false = box18909_9_gram90_left := by decide +kernel

private def box18909_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram50_right 0 0 5 9 (29479273548005) true).map Grid.toRows)
private def box18909_9_gram90_right : Option (Grid 12) := box18909_9_gram90_rightRows.map Grid.ofRows
private theorem box18909_9_gram90_right_eq : splitChild? row18909Orientation.signs box18909_9_gram50_right 0 0 5 9 (29479273548005) true = box18909_9_gram90_right := by decide +kernel

private theorem box18909_9_gram91_run : box18909_9_gram90_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram90_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram90_left

private def box18909_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram90_left 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram91_left : Option (Grid 12) := box18909_9_gram91_leftRows.map Grid.ofRows
private theorem box18909_9_gram91_left_eq : splitChild? row18909Orientation.signs box18909_9_gram90_left 0 0 1 9 (53376985817371) false = box18909_9_gram91_left := by decide +kernel

private def box18909_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram90_left 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram91_right : Option (Grid 12) := box18909_9_gram91_rightRows.map Grid.ofRows
private theorem box18909_9_gram91_right_eq : splitChild? row18909Orientation.signs box18909_9_gram90_left 0 0 1 9 (53376985817371) true = box18909_9_gram91_right := by decide +kernel

private def box18909_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram91_left.bind (run row18909Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210619421535391))).map Grid.toRows)
private def box18909_9_gram92_run0 : Option (Grid 12) := box18909_9_gram92_run0Rows.map Grid.ofRows
private theorem box18909_9_gram92_run0_eq : (box18909_9_gram91_left.bind (run row18909Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210619421535391)) = box18909_9_gram92_run0 := by decide +kernel

private theorem box18909_9_gram92_run : box18909_9_gram91_left.bind (run row18909Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210619421535391) = box18909_9_gram92_run0 :=
  box18909_9_gram92_run0_eq

private def box18909_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram92_run0 0 0 3 9 (-42504254673524) false).map Grid.toRows)
private def box18909_9_gram92_left : Option (Grid 12) := box18909_9_gram92_leftRows.map Grid.ofRows
private theorem box18909_9_gram92_left_eq : splitChild? row18909Orientation.signs box18909_9_gram92_run0 0 0 3 9 (-42504254673524) false = box18909_9_gram92_left := by decide +kernel

private def box18909_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram92_run0 0 0 3 9 (-42504254673524) true).map Grid.toRows)
private def box18909_9_gram92_right : Option (Grid 12) := box18909_9_gram92_rightRows.map Grid.ofRows
private theorem box18909_9_gram92_right_eq : splitChild? row18909Orientation.signs box18909_9_gram92_run0 0 0 3 9 (-42504254673524) true = box18909_9_gram92_right := by decide +kernel

private def box18909_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram92_left.bind (run row18909Orientation.signs 9 0x769361936392639060926397925390313210))).map Grid.toRows)
private def box18909_9_gram93_run0 : Option (Grid 12) := box18909_9_gram93_run0Rows.map Grid.ofRows
private theorem box18909_9_gram93_run0_eq : (box18909_9_gram92_left.bind (run row18909Orientation.signs 9 0x769361936392639060926397925390313210)) = box18909_9_gram93_run0 := by decide +kernel

private theorem box18909_9_gram93_run : box18909_9_gram92_left.bind (run row18909Orientation.signs 9 0x769361936392639060926397925390313210) = box18909_9_gram93_run0 :=
  box18909_9_gram93_run0_eq

private def box18909_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram93_run0 0 0 5 9 (12691167059760) false).map Grid.toRows)
private def box18909_9_gram93_left : Option (Grid 12) := box18909_9_gram93_leftRows.map Grid.ofRows
private theorem box18909_9_gram93_left_eq : splitChild? row18909Orientation.signs box18909_9_gram93_run0 0 0 5 9 (12691167059760) false = box18909_9_gram93_left := by decide +kernel

private def box18909_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram93_run0 0 0 5 9 (12691167059760) true).map Grid.toRows)
private def box18909_9_gram93_right : Option (Grid 12) := box18909_9_gram93_rightRows.map Grid.ofRows
private theorem box18909_9_gram93_right_eq : splitChild? row18909Orientation.signs box18909_9_gram93_run0 0 0 5 9 (12691167059760) true = box18909_9_gram93_right := by decide +kernel

private def box18909_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram93_left.bind (run row18909Orientation.signs 19 0x7296617276912130321092537253215361722130321072964395925372532153769154915391))).map Grid.toRows)
private def box18909_9_gram94_run0 : Option (Grid 12) := box18909_9_gram94_run0Rows.map Grid.ofRows
private theorem box18909_9_gram94_run0_eq : (box18909_9_gram93_left.bind (run row18909Orientation.signs 19 0x7296617276912130321092537253215361722130321072964395925372532153769154915391)) = box18909_9_gram94_run0 := by decide +kernel

private theorem box18909_9_gram94_run : box18909_9_gram93_left.bind (run row18909Orientation.signs 19 0x7296617276912130321092537253215361722130321072964395925372532153769154915391) = box18909_9_gram94_run0 :=
  box18909_9_gram94_run0_eq

private def box18909_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram94_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram94_left : Option (Grid 12) := box18909_9_gram94_leftRows.map Grid.ofRows
private theorem box18909_9_gram94_left_eq : splitChild? row18909Orientation.signs box18909_9_gram94_run0 0 0 1 9 (38347196339642) false = box18909_9_gram94_left := by decide +kernel

private def box18909_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram94_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram94_right : Option (Grid 12) := box18909_9_gram94_rightRows.map Grid.ofRows
private theorem box18909_9_gram94_right_eq : splitChild? row18909Orientation.signs box18909_9_gram94_run0 0 0 1 9 (38347196339642) true = box18909_9_gram94_right := by decide +kernel

private def box18909_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram94_left.bind (run row18909Orientation.signs 32 0x312032b8b396b29682962196b986928663959864618398326532813282316480864032108296869564956395869481949853925321536052653240515021854021303210649521536532659164914051854150315021213032106194215361727691549153917291))).map Grid.toRows)
private def box18909_9_gram95_run0 : Option (Grid 12) := box18909_9_gram95_run0Rows.map Grid.ofRows
private theorem box18909_9_gram95_run0_eq : (box18909_9_gram94_left.bind (run row18909Orientation.signs 32 0x312032b8b396b29682962196b986928663959864618398326532813282316480864032108296869564956395869481949853925321536052653240515021854021303210649521536532659164914051854150315021213032106194215361727691549153917291)) = box18909_9_gram95_run0 := by decide +kernel

private def box18909_9_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram95_run0.bind (run row18909Orientation.signs 20 0x312032b8b396b29682962196b9869286639598646183983265328132823164808640321082968695))).map Grid.toRows)
private def box18909_9_gram95_run32 : Option (Grid 12) := box18909_9_gram95_run32Rows.map Grid.ofRows
private theorem box18909_9_gram95_run32_eq : (box18909_9_gram95_run0.bind (run row18909Orientation.signs 20 0x312032b8b396b29682962196b9869286639598646183983265328132823164808640321082968695)) = box18909_9_gram95_run32 := by decide +kernel

private theorem box18909_9_gram95_run : box18909_9_gram94_left.bind (run row18909Orientation.signs 52 0x312032b8b396b29682962196b986928663959864618398326532813282316480864032108296869564956395869481949853925321536052653240515021854021303210649521536532659164914051854150315021213032106194215361727691549153917291) = box18909_9_gram95_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x312032b8b396b29682962196b986928663959864618398326532813282316480864032108296869564956395869481949853925321536052653240515021854021303210649521536532659164914051854150315021213032106194215361727691549153917291 box18909_9_gram95_run0_eq (box18909_9_gram95_run32_eq)

def box18909_9_gram95 : Tree 12 := .close 52 0x312032b8b396b29682962196b986928663959864618398326532813282316480864032108296869564956395869481949853925321536052653240515021854021303210649521536532659164914051854150315021213032106194215361727691549153917291
private theorem box18909_9_gram95_checked : box18909_9_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram95_run (by decide +kernel)

private def box18909_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram94_right.bind (run row18909Orientation.signs 9 0x653265916391321021966194649363915391))).map Grid.toRows)
private def box18909_9_gram96_run0 : Option (Grid 12) := box18909_9_gram96_run0Rows.map Grid.ofRows
private theorem box18909_9_gram96_run0_eq : (box18909_9_gram94_right.bind (run row18909Orientation.signs 9 0x653265916391321021966194649363915391)) = box18909_9_gram96_run0 := by decide +kernel

private theorem box18909_9_gram96_run : box18909_9_gram94_right.bind (run row18909Orientation.signs 9 0x653265916391321021966194649363915391) = box18909_9_gram96_run0 :=
  box18909_9_gram96_run0_eq

def box18909_9_gram96 : Tree 12 := .close 9 0x653265916391321021966194649363915391
private theorem box18909_9_gram96_checked : box18909_9_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram96_run (by decide +kernel)

def box18909_9_gram94 : Tree 12 := .split 19 0x7296617276912130321092537253215361722130321072964395925372532153769154915391 1 9 (38347196339642) box18909_9_gram95 box18909_9_gram96
private theorem box18909_9_gram94_checked : box18909_9_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram94_run box18909_9_gram94_left_eq box18909_9_gram94_right_eq box18909_9_gram95_checked box18909_9_gram96_checked

private def box18909_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram93_right.bind (run row18909Orientation.signs 32 0x2153617276912130321042967293925321536172769161727691213032106493729392532153639261727291405185415031502121303210729392532153769154915391))).map Grid.toRows)
private def box18909_9_gram97_run0 : Option (Grid 12) := box18909_9_gram97_run0Rows.map Grid.ofRows
private theorem box18909_9_gram97_run0_eq : (box18909_9_gram93_right.bind (run row18909Orientation.signs 32 0x2153617276912130321042967293925321536172769161727691213032106493729392532153639261727291405185415031502121303210729392532153769154915391)) = box18909_9_gram97_run0 := by decide +kernel

private def box18909_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram97_run0.bind (run row18909Orientation.signs 2 0x21536172))).map Grid.toRows)
private def box18909_9_gram97_run32 : Option (Grid 12) := box18909_9_gram97_run32Rows.map Grid.ofRows
private theorem box18909_9_gram97_run32_eq : (box18909_9_gram97_run0.bind (run row18909Orientation.signs 2 0x21536172)) = box18909_9_gram97_run32 := by decide +kernel

private theorem box18909_9_gram97_run : box18909_9_gram93_right.bind (run row18909Orientation.signs 34 0x2153617276912130321042967293925321536172769161727691213032106493729392532153639261727291405185415031502121303210729392532153769154915391) = box18909_9_gram97_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2153617276912130321042967293925321536172769161727691213032106493729392532153639261727291405185415031502121303210729392532153769154915391 box18909_9_gram97_run0_eq (box18909_9_gram97_run32_eq)

private def box18909_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram97_run32 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram97_left : Option (Grid 12) := box18909_9_gram97_leftRows.map Grid.ofRows
private theorem box18909_9_gram97_left_eq : splitChild? row18909Orientation.signs box18909_9_gram97_run32 0 0 1 9 (38347196339642) false = box18909_9_gram97_left := by decide +kernel

private def box18909_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram97_run32 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram97_right : Option (Grid 12) := box18909_9_gram97_rightRows.map Grid.ofRows
private theorem box18909_9_gram97_right_eq : splitChild? row18909Orientation.signs box18909_9_gram97_run32 0 0 1 9 (38347196339642) true = box18909_9_gram97_right := by decide +kernel

private def box18909_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram97_left.bind (run row18909Orientation.signs 32 0x9341432142808296429686958694985385436472653276917491639172914351925140518541543142315321432182302130321072964296649543958194619471939853925321536172769165916491549153919231854021303210))).map Grid.toRows)
private def box18909_9_gram98_run0 : Option (Grid 12) := box18909_9_gram98_run0Rows.map Grid.ofRows
private theorem box18909_9_gram98_run0_eq : (box18909_9_gram97_left.bind (run row18909Orientation.signs 32 0x9341432142808296429686958694985385436472653276917491639172914351925140518541543142315321432182302130321072964296649543958194619471939853925321536172769165916491549153919231854021303210)) = box18909_9_gram98_run0 := by decide +kernel

private def box18909_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram98_run0.bind (run row18909Orientation.signs 14 0x93414321428082964296869586949853854364726532769174916391))).map Grid.toRows)
private def box18909_9_gram98_run32 : Option (Grid 12) := box18909_9_gram98_run32Rows.map Grid.ofRows
private theorem box18909_9_gram98_run32_eq : (box18909_9_gram98_run0.bind (run row18909Orientation.signs 14 0x93414321428082964296869586949853854364726532769174916391)) = box18909_9_gram98_run32 := by decide +kernel

private theorem box18909_9_gram98_run : box18909_9_gram97_left.bind (run row18909Orientation.signs 46 0x9341432142808296429686958694985385436472653276917491639172914351925140518541543142315321432182302130321072964296649543958194619471939853925321536172769165916491549153919231854021303210) = box18909_9_gram98_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x9341432142808296429686958694985385436472653276917491639172914351925140518541543142315321432182302130321072964296649543958194619471939853925321536172769165916491549153919231854021303210 box18909_9_gram98_run0_eq (box18909_9_gram98_run32_eq)

def box18909_9_gram98 : Tree 12 := .close 46 0x9341432142808296429686958694985385436472653276917491639172914351925140518541543142315321432182302130321072964296649543958194619471939853925321536172769165916491549153919231854021303210
private theorem box18909_9_gram98_checked : box18909_9_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram98_run (by decide +kernel)

private def box18909_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram97_right.bind (run row18909Orientation.signs 5 0x21966194647274914231))).map Grid.toRows)
private def box18909_9_gram99_run0 : Option (Grid 12) := box18909_9_gram99_run0Rows.map Grid.ofRows
private theorem box18909_9_gram99_run0_eq : (box18909_9_gram97_right.bind (run row18909Orientation.signs 5 0x21966194647274914231)) = box18909_9_gram99_run0 := by decide +kernel

private theorem box18909_9_gram99_run : box18909_9_gram97_right.bind (run row18909Orientation.signs 5 0x21966194647274914231) = box18909_9_gram99_run0 :=
  box18909_9_gram99_run0_eq

def box18909_9_gram99 : Tree 12 := .close 5 0x21966194647274914231
private theorem box18909_9_gram99_checked : box18909_9_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram99_run (by decide +kernel)

def box18909_9_gram97 : Tree 12 := .split 34 0x2153617276912130321042967293925321536172769161727691213032106493729392532153639261727291405185415031502121303210729392532153769154915391 1 9 (38347196339642) box18909_9_gram98 box18909_9_gram99
private theorem box18909_9_gram97_checked : box18909_9_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram93_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram97_run box18909_9_gram97_left_eq box18909_9_gram97_right_eq box18909_9_gram98_checked box18909_9_gram99_checked

def box18909_9_gram93 : Tree 12 := .split 9 0x769361936392639060926397925390313210 5 9 (12691167059760) box18909_9_gram94 box18909_9_gram97
private theorem box18909_9_gram93_checked : box18909_9_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram92_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram93_run box18909_9_gram93_left_eq box18909_9_gram93_right_eq box18909_9_gram94_checked box18909_9_gram97_checked

private def box18909_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram92_right.bind (run row18909Orientation.signs 32 0x716271327261723176212130321021966194729392537253617276916471926121303210219661947253617276916491213032102196619464937293925372536392617276912130612032104395769260927491549172519231903163902130321072937193917390732153609253919231))).map Grid.toRows)
private def box18909_9_gram100_run0 : Option (Grid 12) := box18909_9_gram100_run0Rows.map Grid.ofRows
private theorem box18909_9_gram100_run0_eq : (box18909_9_gram92_right.bind (run row18909Orientation.signs 32 0x716271327261723176212130321021966194729392537253617276916471926121303210219661947253617276916491213032102196619464937293925372536392617276912130612032104395769260927491549172519231903163902130321072937193917390732153609253919231)) = box18909_9_gram100_run0 := by decide +kernel

private def box18909_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram100_run0.bind (run row18909Orientation.signs 25 0x7162713272617231762121303210219661947293925372536172769164719261213032102196619472536172769164912130))).map Grid.toRows)
private def box18909_9_gram100_run32 : Option (Grid 12) := box18909_9_gram100_run32Rows.map Grid.ofRows
private theorem box18909_9_gram100_run32_eq : (box18909_9_gram100_run0.bind (run row18909Orientation.signs 25 0x7162713272617231762121303210219661947293925372536172769164719261213032102196619472536172769164912130)) = box18909_9_gram100_run32 := by decide +kernel

private theorem box18909_9_gram100_run : box18909_9_gram92_right.bind (run row18909Orientation.signs 57 0x716271327261723176212130321021966194729392537253617276916471926121303210219661947253617276916491213032102196619464937293925372536392617276912130612032104395769260927491549172519231903163902130321072937193917390732153609253919231) = box18909_9_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x716271327261723176212130321021966194729392537253617276916471926121303210219661947253617276916491213032102196619464937293925372536392617276912130612032104395769260927491549172519231903163902130321072937193917390732153609253919231 box18909_9_gram100_run0_eq (box18909_9_gram100_run32_eq)

def box18909_9_gram100 : Tree 12 := .close 57 0x716271327261723176212130321021966194729392537253617276916471926121303210219661947253617276916491213032102196619464937293925372536392617276912130612032104395769260927491549172519231903163902130321072937193917390732153609253919231
private theorem box18909_9_gram100_checked : box18909_9_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram100_run (by decide +kernel)

def box18909_9_gram92 : Tree 12 := .split 21 0x215321303210215321303210215321303210215321303210215321303210215321303210619421535391 3 9 (-42504254673524) box18909_9_gram93 box18909_9_gram100
private theorem box18909_9_gram92_checked : box18909_9_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram91_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram92_run box18909_9_gram92_left_eq box18909_9_gram92_right_eq box18909_9_gram93_checked box18909_9_gram100_checked

private def box18909_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram91_right.bind (run row18909Orientation.signs 8 0x21532130321043959253215354915391))).map Grid.toRows)
private def box18909_9_gram101_run0 : Option (Grid 12) := box18909_9_gram101_run0Rows.map Grid.ofRows
private theorem box18909_9_gram101_run0_eq : (box18909_9_gram91_right.bind (run row18909Orientation.signs 8 0x21532130321043959253215354915391)) = box18909_9_gram101_run0 := by decide +kernel

private theorem box18909_9_gram101_run : box18909_9_gram91_right.bind (run row18909Orientation.signs 8 0x21532130321043959253215354915391) = box18909_9_gram101_run0 :=
  box18909_9_gram101_run0_eq

private def box18909_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram101_run0 0 0 3 9 (-42504254673524) false).map Grid.toRows)
private def box18909_9_gram101_left : Option (Grid 12) := box18909_9_gram101_leftRows.map Grid.ofRows
private theorem box18909_9_gram101_left_eq : splitChild? row18909Orientation.signs box18909_9_gram101_run0 0 0 3 9 (-42504254673524) false = box18909_9_gram101_left := by decide +kernel

private def box18909_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram101_run0 0 0 3 9 (-42504254673524) true).map Grid.toRows)
private def box18909_9_gram101_right : Option (Grid 12) := box18909_9_gram101_rightRows.map Grid.ofRows
private theorem box18909_9_gram101_right_eq : splitChild? row18909Orientation.signs box18909_9_gram101_run0 0 0 3 9 (-42504254673524) true = box18909_9_gram101_right := by decide +kernel

private def box18909_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram101_left.bind (run row18909Orientation.signs 32 0x219661956194926364536532639132102196619465936493619363526591213032106594619465936493619321536392639021303210925321536092539143919031))).map Grid.toRows)
private def box18909_9_gram102_run0 : Option (Grid 12) := box18909_9_gram102_run0Rows.map Grid.ofRows
private theorem box18909_9_gram102_run0_eq : (box18909_9_gram101_left.bind (run row18909Orientation.signs 32 0x219661956194926364536532639132102196619465936493619363526591213032106594619465936493619321536392639021303210925321536092539143919031)) = box18909_9_gram102_run0 := by decide +kernel

private def box18909_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram102_run0.bind (run row18909Orientation.signs 1 0x2196))).map Grid.toRows)
private def box18909_9_gram102_run32 : Option (Grid 12) := box18909_9_gram102_run32Rows.map Grid.ofRows
private theorem box18909_9_gram102_run32_eq : (box18909_9_gram102_run0.bind (run row18909Orientation.signs 1 0x2196)) = box18909_9_gram102_run32 := by decide +kernel

private theorem box18909_9_gram102_run : box18909_9_gram101_left.bind (run row18909Orientation.signs 33 0x219661956194926364536532639132102196619465936493619363526591213032106594619465936493619321536392639021303210925321536092539143919031) = box18909_9_gram102_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x219661956194926364536532639132102196619465936493619363526591213032106594619465936493619321536392639021303210925321536092539143919031 box18909_9_gram102_run0_eq (box18909_9_gram102_run32_eq)

def box18909_9_gram102 : Tree 12 := .close 33 0x219661956194926364536532639132102196619465936493619363526591213032106594619465936493619321536392639021303210925321536092539143919031
private theorem box18909_9_gram102_checked : box18909_9_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram102_run (by decide +kernel)

private def box18909_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram101_right.bind (run row18909Orientation.signs 32 0x21966195926365326391213032102196619465936493619363526591619465936493617263527691659161946493617263527691659165946194769364936193639263907293925372536092439190313210))).map Grid.toRows)
private def box18909_9_gram103_run0 : Option (Grid 12) := box18909_9_gram103_run0Rows.map Grid.ofRows
private theorem box18909_9_gram103_run0_eq : (box18909_9_gram101_right.bind (run row18909Orientation.signs 32 0x21966195926365326391213032102196619465936493619363526591619465936493617263527691659161946493617263527691659165946194769364936193639263907293925372536092439190313210)) = box18909_9_gram103_run0 := by decide +kernel

private def box18909_9_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram103_run0.bind (run row18909Orientation.signs 9 0x219661959263653263912130321021966194))).map Grid.toRows)
private def box18909_9_gram103_run32 : Option (Grid 12) := box18909_9_gram103_run32Rows.map Grid.ofRows
private theorem box18909_9_gram103_run32_eq : (box18909_9_gram103_run0.bind (run row18909Orientation.signs 9 0x219661959263653263912130321021966194)) = box18909_9_gram103_run32 := by decide +kernel

private theorem box18909_9_gram103_run : box18909_9_gram101_right.bind (run row18909Orientation.signs 41 0x21966195926365326391213032102196619465936493619363526591619465936493617263527691659161946493617263527691659165946194769364936193639263907293925372536092439190313210) = box18909_9_gram103_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x21966195926365326391213032102196619465936493619363526591619465936493617263527691659161946493617263527691659165946194769364936193639263907293925372536092439190313210 box18909_9_gram103_run0_eq (box18909_9_gram103_run32_eq)

def box18909_9_gram103 : Tree 12 := .close 41 0x21966195926365326391213032102196619465936493619363526591619465936493617263527691659161946493617263527691659165946194769364936193639263907293925372536092439190313210
private theorem box18909_9_gram103_checked : box18909_9_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram101_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram103_run (by decide +kernel)

def box18909_9_gram101 : Tree 12 := .split 8 0x21532130321043959253215354915391 3 9 (-42504254673524) box18909_9_gram102 box18909_9_gram103
private theorem box18909_9_gram101_checked : box18909_9_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram101_run box18909_9_gram101_left_eq box18909_9_gram101_right_eq box18909_9_gram102_checked box18909_9_gram103_checked

def box18909_9_gram91 : Tree 12 := .split 0 0x0 1 9 (53376985817371) box18909_9_gram92 box18909_9_gram101
private theorem box18909_9_gram91_checked : box18909_9_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram91_run box18909_9_gram91_left_eq box18909_9_gram91_right_eq box18909_9_gram92_checked box18909_9_gram101_checked

private theorem box18909_9_gram104_run : box18909_9_gram90_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram90_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram90_right

private def box18909_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram90_right 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram104_left : Option (Grid 12) := box18909_9_gram104_leftRows.map Grid.ofRows
private theorem box18909_9_gram104_left_eq : splitChild? row18909Orientation.signs box18909_9_gram90_right 0 0 1 9 (53376985817371) false = box18909_9_gram104_left := by decide +kernel

private def box18909_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram90_right 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram104_right : Option (Grid 12) := box18909_9_gram104_rightRows.map Grid.ofRows
private theorem box18909_9_gram104_right_eq : splitChild? row18909Orientation.signs box18909_9_gram90_right 0 0 1 9 (53376985817371) true = box18909_9_gram104_right := by decide +kernel

private def box18909_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram104_left.bind (run row18909Orientation.signs 25 0x6192617276916193765392532153639292315031639021303210619472939253215374915491539172919251905192319031))).map Grid.toRows)
private def box18909_9_gram105_run0 : Option (Grid 12) := box18909_9_gram105_run0Rows.map Grid.ofRows
private theorem box18909_9_gram105_run0_eq : (box18909_9_gram104_left.bind (run row18909Orientation.signs 25 0x6192617276916193765392532153639292315031639021303210619472939253215374915491539172919251905192319031)) = box18909_9_gram105_run0 := by decide +kernel

private theorem box18909_9_gram105_run : box18909_9_gram104_left.bind (run row18909Orientation.signs 25 0x6192617276916193765392532153639292315031639021303210619472939253215374915491539172919251905192319031) = box18909_9_gram105_run0 :=
  box18909_9_gram105_run0_eq

private def box18909_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram105_run0 0 0 3 9 (-42504254673524) false).map Grid.toRows)
private def box18909_9_gram105_left : Option (Grid 12) := box18909_9_gram105_leftRows.map Grid.ofRows
private theorem box18909_9_gram105_left_eq : splitChild? row18909Orientation.signs box18909_9_gram105_run0 0 0 3 9 (-42504254673524) false = box18909_9_gram105_left := by decide +kernel

private def box18909_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram105_run0 0 0 3 9 (-42504254673524) true).map Grid.toRows)
private def box18909_9_gram105_right : Option (Grid 12) := box18909_9_gram105_rightRows.map Grid.ofRows
private theorem box18909_9_gram105_right_eq : splitChild? row18909Orientation.signs box18909_9_gram105_run0 0 0 3 9 (-42504254673524) true = box18909_9_gram105_right := by decide +kernel

private def box18909_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram105_left.bind (run row18909Orientation.signs 32 0x4296925364727691729142312130321042962193925364726172423143802130321042967293219392536472729140519231423150212130321042967293219392537691649121303210))).map Grid.toRows)
private def box18909_9_gram106_run0 : Option (Grid 12) := box18909_9_gram106_run0Rows.map Grid.ofRows
private theorem box18909_9_gram106_run0_eq : (box18909_9_gram105_left.bind (run row18909Orientation.signs 32 0x4296925364727691729142312130321042962193925364726172423143802130321042967293219392536472729140519231423150212130321042967293219392537691649121303210)) = box18909_9_gram106_run0 := by decide +kernel

private def box18909_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram106_run0.bind (run row18909Orientation.signs 5 0x42969253647276917291))).map Grid.toRows)
private def box18909_9_gram106_run32 : Option (Grid 12) := box18909_9_gram106_run32Rows.map Grid.ofRows
private theorem box18909_9_gram106_run32_eq : (box18909_9_gram106_run0.bind (run row18909Orientation.signs 5 0x42969253647276917291)) = box18909_9_gram106_run32 := by decide +kernel

private theorem box18909_9_gram106_run : box18909_9_gram105_left.bind (run row18909Orientation.signs 37 0x4296925364727691729142312130321042962193925364726172423143802130321042967293219392536472729140519231423150212130321042967293219392537691649121303210) = box18909_9_gram106_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x4296925364727691729142312130321042962193925364726172423143802130321042967293219392536472729140519231423150212130321042967293219392537691649121303210 box18909_9_gram106_run0_eq (box18909_9_gram106_run32_eq)

private def box18909_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram106_run32 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram106_left : Option (Grid 12) := box18909_9_gram106_leftRows.map Grid.ofRows
private theorem box18909_9_gram106_left_eq : splitChild? row18909Orientation.signs box18909_9_gram106_run32 0 0 5 9 (46267380036250) false = box18909_9_gram106_left := by decide +kernel

private def box18909_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram106_run32 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram106_right : Option (Grid 12) := box18909_9_gram106_rightRows.map Grid.ofRows
private theorem box18909_9_gram106_right_eq : splitChild? row18909Orientation.signs box18909_9_gram106_run32 0 0 5 9 (46267380036250) true = box18909_9_gram106_right := by decide +kernel

private def box18909_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram106_left.bind (run row18909Orientation.signs 32 0x92868694985385328296869498538543543243214296649564727432543276916591729185418231423143212130321042964395729392532153814364726172543254915391729192314231432121303210))).map Grid.toRows)
private def box18909_9_gram107_run0 : Option (Grid 12) := box18909_9_gram107_run0Rows.map Grid.ofRows
private theorem box18909_9_gram107_run0_eq : (box18909_9_gram106_left.bind (run row18909Orientation.signs 32 0x92868694985385328296869498538543543243214296649564727432543276916591729185418231423143212130321042964395729392532153814364726172543254915391729192314231432121303210)) = box18909_9_gram107_run0 := by decide +kernel

private def box18909_9_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram107_run0.bind (run row18909Orientation.signs 9 0x928686949853853282968694985385435432))).map Grid.toRows)
private def box18909_9_gram107_run32 : Option (Grid 12) := box18909_9_gram107_run32Rows.map Grid.ofRows
private theorem box18909_9_gram107_run32_eq : (box18909_9_gram107_run0.bind (run row18909Orientation.signs 9 0x928686949853853282968694985385435432)) = box18909_9_gram107_run32 := by decide +kernel

private theorem box18909_9_gram107_run : box18909_9_gram106_left.bind (run row18909Orientation.signs 41 0x92868694985385328296869498538543543243214296649564727432543276916591729185418231423143212130321042964395729392532153814364726172543254915391729192314231432121303210) = box18909_9_gram107_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x92868694985385328296869498538543543243214296649564727432543276916591729185418231423143212130321042964395729392532153814364726172543254915391729192314231432121303210 box18909_9_gram107_run0_eq (box18909_9_gram107_run32_eq)

def box18909_9_gram107 : Tree 12 := .close 41 0x92868694985385328296869498538543543243214296649564727432543276916591729185418231423143212130321042964395729392532153814364726172543254915391729192314231432121303210
private theorem box18909_9_gram107_checked : box18909_9_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram107_run (by decide +kernel)

private def box18909_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram106_right.bind (run row18909Orientation.signs 4 0x2196619491329251))).map Grid.toRows)
private def box18909_9_gram108_run0 : Option (Grid 12) := box18909_9_gram108_run0Rows.map Grid.ofRows
private theorem box18909_9_gram108_run0_eq : (box18909_9_gram106_right.bind (run row18909Orientation.signs 4 0x2196619491329251)) = box18909_9_gram108_run0 := by decide +kernel

private theorem box18909_9_gram108_run : box18909_9_gram106_right.bind (run row18909Orientation.signs 4 0x2196619491329251) = box18909_9_gram108_run0 :=
  box18909_9_gram108_run0_eq

def box18909_9_gram108 : Tree 12 := .close 4 0x2196619491329251
private theorem box18909_9_gram108_checked : box18909_9_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram108_run (by decide +kernel)

def box18909_9_gram106 : Tree 12 := .split 37 0x4296925364727691729142312130321042962193925364726172423143802130321042967293219392536472729140519231423150212130321042967293219392537691649121303210 5 9 (46267380036250) box18909_9_gram107 box18909_9_gram108
private theorem box18909_9_gram106_checked : box18909_9_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram106_run box18909_9_gram106_left_eq box18909_9_gram106_right_eq box18909_9_gram107_checked box18909_9_gram108_checked

private def box18909_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram105_right.bind (run row18909Orientation.signs 9 0x219661949253619291326491923121303210))).map Grid.toRows)
private def box18909_9_gram109_run0 : Option (Grid 12) := box18909_9_gram109_run0Rows.map Grid.ofRows
private theorem box18909_9_gram109_run0_eq : (box18909_9_gram105_right.bind (run row18909Orientation.signs 9 0x219661949253619291326491923121303210)) = box18909_9_gram109_run0 := by decide +kernel

private theorem box18909_9_gram109_run : box18909_9_gram105_right.bind (run row18909Orientation.signs 9 0x219661949253619291326491923121303210) = box18909_9_gram109_run0 :=
  box18909_9_gram109_run0_eq

def box18909_9_gram109 : Tree 12 := .close 9 0x219661949253619291326491923121303210
private theorem box18909_9_gram109_checked : box18909_9_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram109_run (by decide +kernel)

def box18909_9_gram105 : Tree 12 := .split 25 0x6192617276916193765392532153639292315031639021303210619472939253215374915491539172919251905192319031 3 9 (-42504254673524) box18909_9_gram106 box18909_9_gram109
private theorem box18909_9_gram105_checked : box18909_9_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram105_run box18909_9_gram105_left_eq box18909_9_gram105_right_eq box18909_9_gram106_checked box18909_9_gram109_checked

private def box18909_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram104_right.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_9_gram110_run0 : Option (Grid 12) := box18909_9_gram110_run0Rows.map Grid.ofRows
private theorem box18909_9_gram110_run0_eq : (box18909_9_gram104_right.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_9_gram110_run0 := by decide +kernel

private theorem box18909_9_gram110_run : box18909_9_gram104_right.bind (run row18909Orientation.signs 2 0x43955491) = box18909_9_gram110_run0 :=
  box18909_9_gram110_run0_eq

private def box18909_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram110_run0 0 0 3 9 (-42504254673524) false).map Grid.toRows)
private def box18909_9_gram110_left : Option (Grid 12) := box18909_9_gram110_leftRows.map Grid.ofRows
private theorem box18909_9_gram110_left_eq : splitChild? row18909Orientation.signs box18909_9_gram110_run0 0 0 3 9 (-42504254673524) false = box18909_9_gram110_left := by decide +kernel

private def box18909_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram110_run0 0 0 3 9 (-42504254673524) true).map Grid.toRows)
private def box18909_9_gram110_right : Option (Grid 12) := box18909_9_gram110_rightRows.map Grid.ofRows
private theorem box18909_9_gram110_right_eq : splitChild? row18909Orientation.signs box18909_9_gram110_run0 0 0 3 9 (-42504254673524) true = box18909_9_gram110_right := by decide +kernel

private def box18909_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram110_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_9_gram111_run0 : Option (Grid 12) := box18909_9_gram111_run0Rows.map Grid.ofRows
private theorem box18909_9_gram111_run0_eq : (box18909_9_gram110_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_9_gram111_run0 := by decide +kernel

private theorem box18909_9_gram111_run : box18909_9_gram110_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_9_gram111_run0 :=
  box18909_9_gram111_run0_eq

private def box18909_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram111_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram111_left : Option (Grid 12) := box18909_9_gram111_leftRows.map Grid.ofRows
private theorem box18909_9_gram111_left_eq : splitChild? row18909Orientation.signs box18909_9_gram111_run0 0 0 5 9 (46267380036250) false = box18909_9_gram111_left := by decide +kernel

private def box18909_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram111_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram111_right : Option (Grid 12) := box18909_9_gram111_rightRows.map Grid.ofRows
private theorem box18909_9_gram111_right_eq : splitChild? row18909Orientation.signs box18909_9_gram111_run0 0 0 5 9 (46267380036250) true = box18909_9_gram111_right := by decide +kernel

private def box18909_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram111_left.bind (run row18909Orientation.signs 22 0x9532926153212130321021966195615265326591639132106194659364936193639263906092925321535391))).map Grid.toRows)
private def box18909_9_gram112_run0 : Option (Grid 12) := box18909_9_gram112_run0Rows.map Grid.ofRows
private theorem box18909_9_gram112_run0_eq : (box18909_9_gram111_left.bind (run row18909Orientation.signs 22 0x9532926153212130321021966195615265326591639132106194659364936193639263906092925321535391)) = box18909_9_gram112_run0 := by decide +kernel

private theorem box18909_9_gram112_run : box18909_9_gram111_left.bind (run row18909Orientation.signs 22 0x9532926153212130321021966195615265326591639132106194659364936193639263906092925321535391) = box18909_9_gram112_run0 :=
  box18909_9_gram112_run0_eq

def box18909_9_gram112 : Tree 12 := .close 22 0x9532926153212130321021966195615265326591639132106194659364936193639263906092925321535391
private theorem box18909_9_gram112_checked : box18909_9_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram112_run (by decide +kernel)

private def box18909_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram111_right.bind (run row18909Orientation.signs 31 0x3120219661956194649392536392615265326391321021966194649392536392615265322130321021966152653263916194659364936392639092539051))).map Grid.toRows)
private def box18909_9_gram113_run0 : Option (Grid 12) := box18909_9_gram113_run0Rows.map Grid.ofRows
private theorem box18909_9_gram113_run0_eq : (box18909_9_gram111_right.bind (run row18909Orientation.signs 31 0x3120219661956194649392536392615265326391321021966194649392536392615265322130321021966152653263916194659364936392639092539051)) = box18909_9_gram113_run0 := by decide +kernel

private theorem box18909_9_gram113_run : box18909_9_gram111_right.bind (run row18909Orientation.signs 31 0x3120219661956194649392536392615265326391321021966194649392536392615265322130321021966152653263916194659364936392639092539051) = box18909_9_gram113_run0 :=
  box18909_9_gram113_run0_eq

def box18909_9_gram113 : Tree 12 := .close 31 0x3120219661956194649392536392615265326391321021966194649392536392615265322130321021966152653263916194659364936392639092539051
private theorem box18909_9_gram113_checked : box18909_9_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram111_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram113_run (by decide +kernel)

def box18909_9_gram111 : Tree 12 := .split 2 0x43919031 5 9 (46267380036250) box18909_9_gram112 box18909_9_gram113
private theorem box18909_9_gram111_checked : box18909_9_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram110_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram111_run box18909_9_gram111_left_eq box18909_9_gram111_right_eq box18909_9_gram112_checked box18909_9_gram113_checked

private def box18909_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram110_right.bind (run row18909Orientation.signs 12 0x639092532153605290515021213032102153539143919031))).map Grid.toRows)
private def box18909_9_gram114_run0 : Option (Grid 12) := box18909_9_gram114_run0Rows.map Grid.ofRows
private theorem box18909_9_gram114_run0_eq : (box18909_9_gram110_right.bind (run row18909Orientation.signs 12 0x639092532153605290515021213032102153539143919031)) = box18909_9_gram114_run0 := by decide +kernel

private theorem box18909_9_gram114_run : box18909_9_gram110_right.bind (run row18909Orientation.signs 12 0x639092532153605290515021213032102153539143919031) = box18909_9_gram114_run0 :=
  box18909_9_gram114_run0_eq

private def box18909_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram114_run0 0 0 5 9 (46267380036250) false).map Grid.toRows)
private def box18909_9_gram114_left : Option (Grid 12) := box18909_9_gram114_leftRows.map Grid.ofRows
private theorem box18909_9_gram114_left_eq : splitChild? row18909Orientation.signs box18909_9_gram114_run0 0 0 5 9 (46267380036250) false = box18909_9_gram114_left := by decide +kernel

private def box18909_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram114_run0 0 0 5 9 (46267380036250) true).map Grid.toRows)
private def box18909_9_gram114_right : Option (Grid 12) := box18909_9_gram114_rightRows.map Grid.ofRows
private theorem box18909_9_gram114_right_eq : splitChild? row18909Orientation.signs box18909_9_gram114_run0 0 0 5 9 (46267380036250) true = box18909_9_gram114_right := by decide +kernel

private def box18909_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram114_left.bind (run row18909Orientation.signs 23 0x21966195619464939162635261526532659163912130321021966194659364936193925363923210925321303210))).map Grid.toRows)
private def box18909_9_gram115_run0 : Option (Grid 12) := box18909_9_gram115_run0Rows.map Grid.ofRows
private theorem box18909_9_gram115_run0_eq : (box18909_9_gram114_left.bind (run row18909Orientation.signs 23 0x21966195619464939162635261526532659163912130321021966194659364936193925363923210925321303210)) = box18909_9_gram115_run0 := by decide +kernel

private theorem box18909_9_gram115_run : box18909_9_gram114_left.bind (run row18909Orientation.signs 23 0x21966195619464939162635261526532659163912130321021966194659364936193925363923210925321303210) = box18909_9_gram115_run0 :=
  box18909_9_gram115_run0_eq

def box18909_9_gram115 : Tree 12 := .close 23 0x21966195619464939162635261526532659163912130321021966194659364936193925363923210925321303210
private theorem box18909_9_gram115_checked : box18909_9_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram114_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram115_run (by decide +kernel)

private def box18909_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram114_right.bind (run row18909Orientation.signs 21 0x312021966195659464936392615265326391213032106194659364939253215363925491539121303210))).map Grid.toRows)
private def box18909_9_gram116_run0 : Option (Grid 12) := box18909_9_gram116_run0Rows.map Grid.ofRows
private theorem box18909_9_gram116_run0_eq : (box18909_9_gram114_right.bind (run row18909Orientation.signs 21 0x312021966195659464936392615265326391213032106194659364939253215363925491539121303210)) = box18909_9_gram116_run0 := by decide +kernel

private theorem box18909_9_gram116_run : box18909_9_gram114_right.bind (run row18909Orientation.signs 21 0x312021966195659464936392615265326391213032106194659364939253215363925491539121303210) = box18909_9_gram116_run0 :=
  box18909_9_gram116_run0_eq

def box18909_9_gram116 : Tree 12 := .close 21 0x312021966195659464936392615265326391213032106194659364939253215363925491539121303210
private theorem box18909_9_gram116_checked : box18909_9_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram114_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram116_run (by decide +kernel)

def box18909_9_gram114 : Tree 12 := .split 12 0x639092532153605290515021213032102153539143919031 5 9 (46267380036250) box18909_9_gram115 box18909_9_gram116
private theorem box18909_9_gram114_checked : box18909_9_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram110_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram114_run box18909_9_gram114_left_eq box18909_9_gram114_right_eq box18909_9_gram115_checked box18909_9_gram116_checked

def box18909_9_gram110 : Tree 12 := .split 2 0x43955491 3 9 (-42504254673524) box18909_9_gram111 box18909_9_gram114
private theorem box18909_9_gram110_checked : box18909_9_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram110_run box18909_9_gram110_left_eq box18909_9_gram110_right_eq box18909_9_gram111_checked box18909_9_gram114_checked

def box18909_9_gram104 : Tree 12 := .split 0 0x0 1 9 (53376985817371) box18909_9_gram105 box18909_9_gram110
private theorem box18909_9_gram104_checked : box18909_9_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram104_run box18909_9_gram104_left_eq box18909_9_gram104_right_eq box18909_9_gram105_checked box18909_9_gram110_checked

def box18909_9_gram90 : Tree 12 := .split 0 0x0 5 9 (29479273548005) box18909_9_gram91 box18909_9_gram104
theorem box18909_9_gram90_checked : box18909_9_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram90_run box18909_9_gram90_left_eq box18909_9_gram90_right_eq box18909_9_gram91_checked box18909_9_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
