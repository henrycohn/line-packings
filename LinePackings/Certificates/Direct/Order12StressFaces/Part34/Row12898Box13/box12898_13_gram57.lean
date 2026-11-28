module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_13_gram57_run : box12898_13_gram39_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram39_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram39_right

private def box12898_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram39_right 0 0 7 8 (138592707811007) false).map Grid.toRows)
private def box12898_13_gram57_left : Option (Grid 12) := box12898_13_gram57_leftRows.map Grid.ofRows
private theorem box12898_13_gram57_left_eq : splitChild? row12898Orientation.signs box12898_13_gram39_right 0 0 7 8 (138592707811007) false = box12898_13_gram57_left := by decide +kernel

private def box12898_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram39_right 0 0 7 8 (138592707811007) true).map Grid.toRows)
private def box12898_13_gram57_right : Option (Grid 12) := box12898_13_gram57_rightRows.map Grid.ofRows
private theorem box12898_13_gram57_right_eq : splitChild? row12898Orientation.signs box12898_13_gram39_right 0 0 7 8 (138592707811007) true = box12898_13_gram57_right := by decide +kernel

private def box12898_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram57_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_13_gram58_run0 : Option (Grid 12) := box12898_13_gram58_run0Rows.map Grid.ofRows
private theorem box12898_13_gram58_run0_eq : (box12898_13_gram57_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_13_gram58_run0 := by decide +kernel

private theorem box12898_13_gram58_run : box12898_13_gram57_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_13_gram58_run0 :=
  box12898_13_gram58_run0_eq

private def box12898_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram58_run0 0 0 6 7 (61671859677311) false).map Grid.toRows)
private def box12898_13_gram58_left : Option (Grid 12) := box12898_13_gram58_leftRows.map Grid.ofRows
private theorem box12898_13_gram58_left_eq : splitChild? row12898Orientation.signs box12898_13_gram58_run0 0 0 6 7 (61671859677311) false = box12898_13_gram58_left := by decide +kernel

private def box12898_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram58_run0 0 0 6 7 (61671859677311) true).map Grid.toRows)
private def box12898_13_gram58_right : Option (Grid 12) := box12898_13_gram58_rightRows.map Grid.ofRows
private theorem box12898_13_gram58_right_eq : splitChild? row12898Orientation.signs box12898_13_gram58_run0 0 0 6 7 (61671859677311) true = box12898_13_gram58_right := by decide +kernel

private def box12898_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram58_left.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_13_gram59_run0 : Option (Grid 12) := box12898_13_gram59_run0Rows.map Grid.ofRows
private theorem box12898_13_gram59_run0_eq : (box12898_13_gram58_left.bind (run row12898Orientation.signs 1 0x9786)) = box12898_13_gram59_run0 := by decide +kernel

private theorem box12898_13_gram59_run : box12898_13_gram58_left.bind (run row12898Orientation.signs 1 0x9786) = box12898_13_gram59_run0 :=
  box12898_13_gram59_run0_eq

private def box12898_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram59_run0 0 0 7 8 (127901813244113) false).map Grid.toRows)
private def box12898_13_gram59_left : Option (Grid 12) := box12898_13_gram59_leftRows.map Grid.ofRows
private theorem box12898_13_gram59_left_eq : splitChild? row12898Orientation.signs box12898_13_gram59_run0 0 0 7 8 (127901813244113) false = box12898_13_gram59_left := by decide +kernel

private def box12898_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram59_run0 0 0 7 8 (127901813244113) true).map Grid.toRows)
private def box12898_13_gram59_right : Option (Grid 12) := box12898_13_gram59_rightRows.map Grid.ofRows
private theorem box12898_13_gram59_right_eq : splitChild? row12898Orientation.signs box12898_13_gram59_run0 0 0 7 8 (127901813244113) true = box12898_13_gram59_right := by decide +kernel

private def box12898_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram59_left.bind (run row12898Orientation.signs 32 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295a98372632130321075b96198219797a6937691767295a9b3618375b993b7b9869786ba76a376937681a397837263613063b8b6879386a376b67393b7b3876387))).map Grid.toRows)
private def box12898_13_gram60_run0 : Option (Grid 12) := box12898_13_gram60_run0Rows.map Grid.ofRows
private theorem box12898_13_gram60_run0_eq : (box12898_13_gram59_left.bind (run row12898Orientation.signs 32 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295a98372632130321075b96198219797a6937691767295a9b3618375b993b7b9869786ba76a376937681a397837263613063b8b6879386a376b67393b7b3876387)) = box12898_13_gram60_run0 := by decide +kernel

private def box12898_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram60_run0.bind (run row12898Orientation.signs 23 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295))).map Grid.toRows)
private def box12898_13_gram60_run32 : Option (Grid 12) := box12898_13_gram60_run32Rows.map Grid.ofRows
private theorem box12898_13_gram60_run32_eq : (box12898_13_gram60_run0.bind (run row12898Orientation.signs 23 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295)) = box12898_13_gram60_run32 := by decide +kernel

private theorem box12898_13_gram60_run : box12898_13_gram59_left.bind (run row12898Orientation.signs 55 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295a98372632130321075b96198219797a6937691767295a9b3618375b993b7b9869786ba76a376937681a397837263613063b8b6879386a376b67393b7b3876387) = box12898_13_gram60_run32 :=
  run_from_eq row12898Orientation.signs 32 23 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295a98372632130321075b96198219797a6937691767295a9b3618375b993b7b9869786ba76a376937681a397837263613063b8b6879386a376b67393b7b3876387 box12898_13_gram60_run0_eq (box12898_13_gram60_run32_eq)

def box12898_13_gram60 : Tree 12 := .close 55 0x321032b721979276b29572957563726371635362653261322130321075b953b953b765976197219797a692767295a98372632130321075b96198219797a6937691767295a9b3618375b993b7b9869786ba76a376937681a397837263613063b8b6879386a376b67393b7b3876387
private theorem box12898_13_gram60_checked : box12898_13_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram60_run (by decide +kernel)

private def box12898_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram59_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786))).map Grid.toRows)
private def box12898_13_gram61_run0 : Option (Grid 12) := box12898_13_gram61_run0Rows.map Grid.ofRows
private theorem box12898_13_gram61_run0_eq : (box12898_13_gram59_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786)) = box12898_13_gram61_run0 := by decide +kernel

private theorem box12898_13_gram61_run : box12898_13_gram59_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786) = box12898_13_gram61_run0 :=
  box12898_13_gram61_run0_eq

private def box12898_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram61_run0 0 0 6 7 (56006931748147) false).map Grid.toRows)
private def box12898_13_gram61_left : Option (Grid 12) := box12898_13_gram61_leftRows.map Grid.ofRows
private theorem box12898_13_gram61_left_eq : splitChild? row12898Orientation.signs box12898_13_gram61_run0 0 0 6 7 (56006931748147) false = box12898_13_gram61_left := by decide +kernel

private def box12898_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram61_run0 0 0 6 7 (56006931748147) true).map Grid.toRows)
private def box12898_13_gram61_right : Option (Grid 12) := box12898_13_gram61_rightRows.map Grid.ofRows
private theorem box12898_13_gram61_right_eq : splitChild? row12898Orientation.signs box12898_13_gram61_run0 0 0 6 7 (56006931748147) true = box12898_13_gram61_right := by decide +kernel

private def box12898_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram61_left.bind (run row12898Orientation.signs 29 0x976565b353626532972121305320321075b92197b986927672632130321053b9639853b765972197b6879376729575b972b993b7b69763879786))).map Grid.toRows)
private def box12898_13_gram62_run0 : Option (Grid 12) := box12898_13_gram62_run0Rows.map Grid.ofRows
private theorem box12898_13_gram62_run0_eq : (box12898_13_gram61_left.bind (run row12898Orientation.signs 29 0x976565b353626532972121305320321075b92197b986927672632130321053b9639853b765972197b6879376729575b972b993b7b69763879786)) = box12898_13_gram62_run0 := by decide +kernel

private theorem box12898_13_gram62_run : box12898_13_gram61_left.bind (run row12898Orientation.signs 29 0x976565b353626532972121305320321075b92197b986927672632130321053b9639853b765972197b6879376729575b972b993b7b69763879786) = box12898_13_gram62_run0 :=
  box12898_13_gram62_run0_eq

def box12898_13_gram62 : Tree 12 := .close 29 0x976565b353626532972121305320321075b92197b986927672632130321053b9639853b765972197b6879376729575b972b993b7b69763879786
private theorem box12898_13_gram62_checked : box12898_13_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram62_run (by decide +kernel)

private def box12898_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram61_right.bind (run row12898Orientation.signs 16 0x619891766032619881a3918372b9a37693767295978363b8b687978693766173))).map Grid.toRows)
private def box12898_13_gram63_run0 : Option (Grid 12) := box12898_13_gram63_run0Rows.map Grid.ofRows
private theorem box12898_13_gram63_run0_eq : (box12898_13_gram61_right.bind (run row12898Orientation.signs 16 0x619891766032619881a3918372b9a37693767295978363b8b687978693766173)) = box12898_13_gram63_run0 := by decide +kernel

private theorem box12898_13_gram63_run : box12898_13_gram61_right.bind (run row12898Orientation.signs 16 0x619891766032619881a3918372b9a37693767295978363b8b687978693766173) = box12898_13_gram63_run0 :=
  box12898_13_gram63_run0_eq

private def box12898_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram63_run0 0 0 7 8 (133247260527560) false).map Grid.toRows)
private def box12898_13_gram63_left : Option (Grid 12) := box12898_13_gram63_leftRows.map Grid.ofRows
private theorem box12898_13_gram63_left_eq : splitChild? row12898Orientation.signs box12898_13_gram63_run0 0 0 7 8 (133247260527560) false = box12898_13_gram63_left := by decide +kernel

private def box12898_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram63_run0 0 0 7 8 (133247260527560) true).map Grid.toRows)
private def box12898_13_gram63_right : Option (Grid 12) := box12898_13_gram63_rightRows.map Grid.ofRows
private theorem box12898_13_gram63_right_eq : splitChild? row12898Orientation.signs box12898_13_gram63_run0 0 0 7 8 (133247260527560) true = box12898_13_gram63_right := by decide +kernel

private def box12898_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram63_left.bind (run row12898Orientation.signs 24 0x9321213032109276917621767295726361302130321075b963b8639893b761972197b987b687b3879387978691769783))).map Grid.toRows)
private def box12898_13_gram64_run0 : Option (Grid 12) := box12898_13_gram64_run0Rows.map Grid.ofRows
private theorem box12898_13_gram64_run0_eq : (box12898_13_gram63_left.bind (run row12898Orientation.signs 24 0x9321213032109276917621767295726361302130321075b963b8639893b761972197b987b687b3879387978691769783)) = box12898_13_gram64_run0 := by decide +kernel

private theorem box12898_13_gram64_run : box12898_13_gram63_left.bind (run row12898Orientation.signs 24 0x9321213032109276917621767295726361302130321075b963b8639893b761972197b987b687b3879387978691769783) = box12898_13_gram64_run0 :=
  box12898_13_gram64_run0_eq

def box12898_13_gram64 : Tree 12 := .close 24 0x9321213032109276917621767295726361302130321075b963b8639893b761972197b987b687b3879387978691769783
private theorem box12898_13_gram64_checked : box12898_13_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram64_run (by decide +kernel)

private def box12898_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram63_right.bind (run row12898Orientation.signs 24 0x632121303210217672b3726361722130321021767263213032102176729572b963b86197b687b3879187978691769783))).map Grid.toRows)
private def box12898_13_gram65_run0 : Option (Grid 12) := box12898_13_gram65_run0Rows.map Grid.ofRows
private theorem box12898_13_gram65_run0_eq : (box12898_13_gram63_right.bind (run row12898Orientation.signs 24 0x632121303210217672b3726361722130321021767263213032102176729572b963b86197b687b3879187978691769783)) = box12898_13_gram65_run0 := by decide +kernel

private theorem box12898_13_gram65_run : box12898_13_gram63_right.bind (run row12898Orientation.signs 24 0x632121303210217672b3726361722130321021767263213032102176729572b963b86197b687b3879187978691769783) = box12898_13_gram65_run0 :=
  box12898_13_gram65_run0_eq

def box12898_13_gram65 : Tree 12 := .close 24 0x632121303210217672b3726361722130321021767263213032102176729572b963b86197b687b3879187978691769783
private theorem box12898_13_gram65_checked : box12898_13_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram65_run (by decide +kernel)

def box12898_13_gram63 : Tree 12 := .split 16 0x619891766032619881a3918372b9a37693767295978363b8b687978693766173 7 8 (133247260527560) box12898_13_gram64 box12898_13_gram65
private theorem box12898_13_gram63_checked : box12898_13_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram63_run box12898_13_gram63_left_eq box12898_13_gram63_right_eq box12898_13_gram64_checked box12898_13_gram65_checked

def box12898_13_gram61 : Tree 12 := .split 4 0x978393b7b3879786 6 7 (56006931748147) box12898_13_gram62 box12898_13_gram63
private theorem box12898_13_gram61_checked : box12898_13_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram61_run box12898_13_gram61_left_eq box12898_13_gram61_right_eq box12898_13_gram62_checked box12898_13_gram63_checked

def box12898_13_gram59 : Tree 12 := .split 1 0x9786 7 8 (127901813244113) box12898_13_gram60 box12898_13_gram61
private theorem box12898_13_gram59_checked : box12898_13_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram59_run box12898_13_gram59_left_eq box12898_13_gram59_right_eq box12898_13_gram60_checked box12898_13_gram61_checked

private def box12898_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram58_right.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_13_gram66_run0 : Option (Grid 12) := box12898_13_gram66_run0Rows.map Grid.ofRows
private theorem box12898_13_gram66_run0_eq : (box12898_13_gram58_right.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_13_gram66_run0 := by decide +kernel

private theorem box12898_13_gram66_run : box12898_13_gram58_right.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_13_gram66_run0 :=
  box12898_13_gram66_run0_eq

private def box12898_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram66_run0 0 0 7 8 (127901813244113) false).map Grid.toRows)
private def box12898_13_gram66_left : Option (Grid 12) := box12898_13_gram66_leftRows.map Grid.ofRows
private theorem box12898_13_gram66_left_eq : splitChild? row12898Orientation.signs box12898_13_gram66_run0 0 0 7 8 (127901813244113) false = box12898_13_gram66_left := by decide +kernel

private def box12898_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram66_run0 0 0 7 8 (127901813244113) true).map Grid.toRows)
private def box12898_13_gram66_right : Option (Grid 12) := box12898_13_gram66_rightRows.map Grid.ofRows
private theorem box12898_13_gram66_right_eq : splitChild? row12898Orientation.signs box12898_13_gram66_run0 0 0 7 8 (127901813244113) true = box12898_13_gram66_right := by decide +kernel

private def box12898_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram66_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173))).map Grid.toRows)
private def box12898_13_gram67_run0 : Option (Grid 12) := box12898_13_gram67_run0Rows.map Grid.ofRows
private theorem box12898_13_gram67_run0_eq : (box12898_13_gram66_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173)) = box12898_13_gram67_run0 := by decide +kernel

private theorem box12898_13_gram67_run : box12898_13_gram66_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173) = box12898_13_gram67_run0 :=
  box12898_13_gram67_run0_eq

private def box12898_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram67_run0 0 0 6 7 (67336787606475) false).map Grid.toRows)
private def box12898_13_gram67_left : Option (Grid 12) := box12898_13_gram67_leftRows.map Grid.ofRows
private theorem box12898_13_gram67_left_eq : splitChild? row12898Orientation.signs box12898_13_gram67_run0 0 0 6 7 (67336787606475) false = box12898_13_gram67_left := by decide +kernel

private def box12898_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram67_run0 0 0 6 7 (67336787606475) true).map Grid.toRows)
private def box12898_13_gram67_right : Option (Grid 12) := box12898_13_gram67_rightRows.map Grid.ofRows
private theorem box12898_13_gram67_right_eq : splitChild? row12898Orientation.signs box12898_13_gram67_run0 0 0 6 7 (67336787606475) true = box12898_13_gram67_right := by decide +kernel

private def box12898_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram67_left.bind (run row12898Orientation.signs 32 0x923193212130321093b721979376927691767295726361302130321075b963b82197b987b68797a67295a98375b96198b69797a6a376937681a3a98393b763879786a376))).map Grid.toRows)
private def box12898_13_gram68_run0 : Option (Grid 12) := box12898_13_gram68_run0Rows.map Grid.ofRows
private theorem box12898_13_gram68_run0_eq : (box12898_13_gram67_left.bind (run row12898Orientation.signs 32 0x923193212130321093b721979376927691767295726361302130321075b963b82197b987b68797a67295a98375b96198b69797a6a376937681a3a98393b763879786a376)) = box12898_13_gram68_run0 := by decide +kernel

private def box12898_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram68_run0.bind (run row12898Orientation.signs 2 0x92319321))).map Grid.toRows)
private def box12898_13_gram68_run32 : Option (Grid 12) := box12898_13_gram68_run32Rows.map Grid.ofRows
private theorem box12898_13_gram68_run32_eq : (box12898_13_gram68_run0.bind (run row12898Orientation.signs 2 0x92319321)) = box12898_13_gram68_run32 := by decide +kernel

private theorem box12898_13_gram68_run : box12898_13_gram67_left.bind (run row12898Orientation.signs 34 0x923193212130321093b721979376927691767295726361302130321075b963b82197b987b68797a67295a98375b96198b69797a6a376937681a3a98393b763879786a376) = box12898_13_gram68_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x923193212130321093b721979376927691767295726361302130321075b963b82197b987b68797a67295a98375b96198b69797a6a376937681a3a98393b763879786a376 box12898_13_gram68_run0_eq (box12898_13_gram68_run32_eq)

def box12898_13_gram68 : Tree 12 := .close 34 0x923193212130321093b721979376927691767295726361302130321075b963b82197b987b68797a67295a98375b96198b69797a6a376937681a3a98393b763879786a376
private theorem box12898_13_gram68_checked : box12898_13_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram68_run (by decide +kernel)

private def box12898_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram67_right.bind (run row12898Orientation.signs 12 0x937697a66198a98397839183937681a3978393b79786a376))).map Grid.toRows)
private def box12898_13_gram69_run0 : Option (Grid 12) := box12898_13_gram69_run0Rows.map Grid.ofRows
private theorem box12898_13_gram69_run0_eq : (box12898_13_gram67_right.bind (run row12898Orientation.signs 12 0x937697a66198a98397839183937681a3978393b79786a376)) = box12898_13_gram69_run0 := by decide +kernel

private theorem box12898_13_gram69_run : box12898_13_gram67_right.bind (run row12898Orientation.signs 12 0x937697a66198a98397839183937681a3978393b79786a376) = box12898_13_gram69_run0 :=
  box12898_13_gram69_run0_eq

private def box12898_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram69_run0 0 0 7 8 (122556365960666) false).map Grid.toRows)
private def box12898_13_gram69_left : Option (Grid 12) := box12898_13_gram69_leftRows.map Grid.ofRows
private theorem box12898_13_gram69_left_eq : splitChild? row12898Orientation.signs box12898_13_gram69_run0 0 0 7 8 (122556365960666) false = box12898_13_gram69_left := by decide +kernel

private def box12898_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram69_run0 0 0 7 8 (122556365960666) true).map Grid.toRows)
private def box12898_13_gram69_right : Option (Grid 12) := box12898_13_gram69_rightRows.map Grid.ofRows
private theorem box12898_13_gram69_right_eq : splitChild? row12898Orientation.signs box12898_13_gram69_run0 0 0 7 8 (122556365960666) true = box12898_13_gram69_right := by decide +kernel

private def box12898_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram69_left.bind (run row12898Orientation.signs 32 0xb6535362b6326532321053b963b86597b987b687938753b697a62176b2957295a9837263539261302130321075b965b921b961a7b697b987b687b38793876387b187918797a69786a983b18371838173))).map Grid.toRows)
private def box12898_13_gram70_run0 : Option (Grid 12) := box12898_13_gram70_run0Rows.map Grid.ofRows
private theorem box12898_13_gram70_run0_eq : (box12898_13_gram69_left.bind (run row12898Orientation.signs 32 0xb6535362b6326532321053b963b86597b987b687938753b697a62176b2957295a9837263539261302130321075b965b921b961a7b697b987b687b38793876387b187918797a69786a983b18371838173)) = box12898_13_gram70_run0 := by decide +kernel

private def box12898_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram70_run0.bind (run row12898Orientation.signs 8 0xb6535362b6326532321053b963b86597))).map Grid.toRows)
private def box12898_13_gram70_run32 : Option (Grid 12) := box12898_13_gram70_run32Rows.map Grid.ofRows
private theorem box12898_13_gram70_run32_eq : (box12898_13_gram70_run0.bind (run row12898Orientation.signs 8 0xb6535362b6326532321053b963b86597)) = box12898_13_gram70_run32 := by decide +kernel

private theorem box12898_13_gram70_run : box12898_13_gram69_left.bind (run row12898Orientation.signs 40 0xb6535362b6326532321053b963b86597b987b687938753b697a62176b2957295a9837263539261302130321075b965b921b961a7b697b987b687b38793876387b187918797a69786a983b18371838173) = box12898_13_gram70_run32 :=
  run_from_eq row12898Orientation.signs 32 8 0xb6535362b6326532321053b963b86597b987b687938753b697a62176b2957295a9837263539261302130321075b965b921b961a7b697b987b687b38793876387b187918797a69786a983b18371838173 box12898_13_gram70_run0_eq (box12898_13_gram70_run32_eq)

def box12898_13_gram70 : Tree 12 := .close 40 0xb6535362b6326532321053b963b86597b987b687938753b697a62176b2957295a9837263539261302130321075b965b921b961a7b697b987b687b38793876387b187918797a69786a983b18371838173
private theorem box12898_13_gram70_checked : box12898_13_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram70_run (by decide +kernel)

private def box12898_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram69_right.bind (run row12898Orientation.signs 27 0x7162713272612130321072a621767263a231213032102176726321303210a3762176729572b963b861a7b687b3876187978697837183))).map Grid.toRows)
private def box12898_13_gram71_run0 : Option (Grid 12) := box12898_13_gram71_run0Rows.map Grid.ofRows
private theorem box12898_13_gram71_run0_eq : (box12898_13_gram69_right.bind (run row12898Orientation.signs 27 0x7162713272612130321072a621767263a231213032102176726321303210a3762176729572b963b861a7b687b3876187978697837183)) = box12898_13_gram71_run0 := by decide +kernel

private theorem box12898_13_gram71_run : box12898_13_gram69_right.bind (run row12898Orientation.signs 27 0x7162713272612130321072a621767263a231213032102176726321303210a3762176729572b963b861a7b687b3876187978697837183) = box12898_13_gram71_run0 :=
  box12898_13_gram71_run0_eq

def box12898_13_gram71 : Tree 12 := .close 27 0x7162713272612130321072a621767263a231213032102176726321303210a3762176729572b963b861a7b687b3876187978697837183
private theorem box12898_13_gram71_checked : box12898_13_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram71_run (by decide +kernel)

def box12898_13_gram69 : Tree 12 := .split 12 0x937697a66198a98397839183937681a3978393b79786a376 7 8 (122556365960666) box12898_13_gram70 box12898_13_gram71
private theorem box12898_13_gram69_checked : box12898_13_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram69_run box12898_13_gram69_left_eq box12898_13_gram69_right_eq box12898_13_gram70_checked box12898_13_gram71_checked

def box12898_13_gram67 : Tree 12 := .split 7 0x978391b293b6b183b687b3878173 6 7 (67336787606475) box12898_13_gram68 box12898_13_gram69
private theorem box12898_13_gram67_checked : box12898_13_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram67_run box12898_13_gram67_left_eq box12898_13_gram67_right_eq box12898_13_gram68_checked box12898_13_gram69_checked

private def box12898_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram66_right.bind (run row12898Orientation.signs 16 0x61989176619881a3978391839387a3769376978363b893b7b687b38761879786))).map Grid.toRows)
private def box12898_13_gram72_run0 : Option (Grid 12) := box12898_13_gram72_run0Rows.map Grid.ofRows
private theorem box12898_13_gram72_run0_eq : (box12898_13_gram66_right.bind (run row12898Orientation.signs 16 0x61989176619881a3978391839387a3769376978363b893b7b687b38761879786)) = box12898_13_gram72_run0 := by decide +kernel

private theorem box12898_13_gram72_run : box12898_13_gram66_right.bind (run row12898Orientation.signs 16 0x61989176619881a3978391839387a3769376978363b893b7b687b38761879786) = box12898_13_gram72_run0 :=
  box12898_13_gram72_run0_eq

private def box12898_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram72_run0 0 0 6 7 (67336787606475) false).map Grid.toRows)
private def box12898_13_gram72_left : Option (Grid 12) := box12898_13_gram72_leftRows.map Grid.ofRows
private theorem box12898_13_gram72_left_eq : splitChild? row12898Orientation.signs box12898_13_gram72_run0 0 0 6 7 (67336787606475) false = box12898_13_gram72_left := by decide +kernel

private def box12898_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram72_run0 0 0 6 7 (67336787606475) true).map Grid.toRows)
private def box12898_13_gram72_right : Option (Grid 12) := box12898_13_gram72_rightRows.map Grid.ofRows
private theorem box12898_13_gram72_right_eq : splitChild? row12898Orientation.signs box12898_13_gram72_run0 0 0 6 7 (67336787606475) true = box12898_13_gram72_right := by decide +kernel

private def box12898_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram72_left.bind (run row12898Orientation.signs 20 0x213032102130321021303210217661979176718381a3a3767295617375b972b963b8b6879786a876))).map Grid.toRows)
private def box12898_13_gram73_run0 : Option (Grid 12) := box12898_13_gram73_run0Rows.map Grid.ofRows
private theorem box12898_13_gram73_run0_eq : (box12898_13_gram72_left.bind (run row12898Orientation.signs 20 0x213032102130321021303210217661979176718381a3a3767295617375b972b963b8b6879786a876)) = box12898_13_gram73_run0 := by decide +kernel

private theorem box12898_13_gram73_run : box12898_13_gram72_left.bind (run row12898Orientation.signs 20 0x213032102130321021303210217661979176718381a3a3767295617375b972b963b8b6879786a876) = box12898_13_gram73_run0 :=
  box12898_13_gram73_run0_eq

private def box12898_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram73_run0 0 0 7 8 (133247260527560) false).map Grid.toRows)
private def box12898_13_gram73_left : Option (Grid 12) := box12898_13_gram73_leftRows.map Grid.ofRows
private theorem box12898_13_gram73_left_eq : splitChild? row12898Orientation.signs box12898_13_gram73_run0 0 0 7 8 (133247260527560) false = box12898_13_gram73_left := by decide +kernel

private def box12898_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram73_run0 0 0 7 8 (133247260527560) true).map Grid.toRows)
private def box12898_13_gram73_right : Option (Grid 12) := box12898_13_gram73_rightRows.map Grid.ofRows
private theorem box12898_13_gram73_right_eq : splitChild? row12898Orientation.signs box12898_13_gram73_run0 0 0 7 8 (133247260527560) true = box12898_13_gram73_right := by decide +kernel

private def box12898_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram73_left.bind (run row12898Orientation.signs 32 0x97527291726197212130321072a6928691762176827372636172a23121303210217672632130321061972176718372632130321081a321303210a376217672b963b86197b687b38797837183))).map Grid.toRows)
private def box12898_13_gram74_run0 : Option (Grid 12) := box12898_13_gram74_run0Rows.map Grid.ofRows
private theorem box12898_13_gram74_run0_eq : (box12898_13_gram73_left.bind (run row12898Orientation.signs 32 0x97527291726197212130321072a6928691762176827372636172a23121303210217672632130321061972176718372632130321081a321303210a376217672b963b86197b687b38797837183)) = box12898_13_gram74_run0 := by decide +kernel

private def box12898_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram74_run0.bind (run row12898Orientation.signs 6 0x975272917261972121303210))).map Grid.toRows)
private def box12898_13_gram74_run32 : Option (Grid 12) := box12898_13_gram74_run32Rows.map Grid.ofRows
private theorem box12898_13_gram74_run32_eq : (box12898_13_gram74_run0.bind (run row12898Orientation.signs 6 0x975272917261972121303210)) = box12898_13_gram74_run32 := by decide +kernel

private theorem box12898_13_gram74_run : box12898_13_gram73_left.bind (run row12898Orientation.signs 38 0x97527291726197212130321072a6928691762176827372636172a23121303210217672632130321061972176718372632130321081a321303210a376217672b963b86197b687b38797837183) = box12898_13_gram74_run32 :=
  run_from_eq row12898Orientation.signs 32 6 0x97527291726197212130321072a6928691762176827372636172a23121303210217672632130321061972176718372632130321081a321303210a376217672b963b86197b687b38797837183 box12898_13_gram74_run0_eq (box12898_13_gram74_run32_eq)

def box12898_13_gram74 : Tree 12 := .close 38 0x97527291726197212130321072a6928691762176827372636172a23121303210217672632130321061972176718372632130321081a321303210a376217672b963b86197b687b38797837183
private theorem box12898_13_gram74_checked : box12898_13_gram74.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram74_run (by decide +kernel)

private def box12898_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram73_right.bind (run row12898Orientation.signs 21 0x632121306120321021767263603260312130321072b96197217672957183819761976387918761879786))).map Grid.toRows)
private def box12898_13_gram75_run0 : Option (Grid 12) := box12898_13_gram75_run0Rows.map Grid.ofRows
private theorem box12898_13_gram75_run0_eq : (box12898_13_gram73_right.bind (run row12898Orientation.signs 21 0x632121306120321021767263603260312130321072b96197217672957183819761976387918761879786)) = box12898_13_gram75_run0 := by decide +kernel

private theorem box12898_13_gram75_run : box12898_13_gram73_right.bind (run row12898Orientation.signs 21 0x632121306120321021767263603260312130321072b96197217672957183819761976387918761879786) = box12898_13_gram75_run0 :=
  box12898_13_gram75_run0_eq

def box12898_13_gram75 : Tree 12 := .close 21 0x632121306120321021767263603260312130321072b96197217672957183819761976387918761879786
private theorem box12898_13_gram75_checked : box12898_13_gram75.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram75_run (by decide +kernel)

def box12898_13_gram73 : Tree 12 := .split 20 0x213032102130321021303210217661979176718381a3a3767295617375b972b963b8b6879786a876 7 8 (133247260527560) box12898_13_gram74 box12898_13_gram75
private theorem box12898_13_gram73_checked : box12898_13_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram73_run box12898_13_gram73_left_eq box12898_13_gram73_right_eq box12898_13_gram74_checked box12898_13_gram75_checked

private def box12898_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram72_right.bind (run row12898Orientation.signs 32 0x32a1a2613261632121306120321061a7a2762176a19471837263603221303210a976a3762176729581a3a983603175b963b861a76197b68791876187a9869786a876a376))).map Grid.toRows)
private def box12898_13_gram76_run0 : Option (Grid 12) := box12898_13_gram76_run0Rows.map Grid.ofRows
private theorem box12898_13_gram76_run0_eq : (box12898_13_gram72_right.bind (run row12898Orientation.signs 32 0x32a1a2613261632121306120321061a7a2762176a19471837263603221303210a976a3762176729581a3a983603175b963b861a76197b68791876187a9869786a876a376)) = box12898_13_gram76_run0 := by decide +kernel

private def box12898_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram76_run0.bind (run row12898Orientation.signs 2 0x32a1a261))).map Grid.toRows)
private def box12898_13_gram76_run32 : Option (Grid 12) := box12898_13_gram76_run32Rows.map Grid.ofRows
private theorem box12898_13_gram76_run32_eq : (box12898_13_gram76_run0.bind (run row12898Orientation.signs 2 0x32a1a261)) = box12898_13_gram76_run32 := by decide +kernel

private theorem box12898_13_gram76_run : box12898_13_gram72_right.bind (run row12898Orientation.signs 34 0x32a1a2613261632121306120321061a7a2762176a19471837263603221303210a976a3762176729581a3a983603175b963b861a76197b68791876187a9869786a876a376) = box12898_13_gram76_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x32a1a2613261632121306120321061a7a2762176a19471837263603221303210a976a3762176729581a3a983603175b963b861a76197b68791876187a9869786a876a376 box12898_13_gram76_run0_eq (box12898_13_gram76_run32_eq)

def box12898_13_gram76 : Tree 12 := .close 34 0x32a1a2613261632121306120321061a7a2762176a19471837263603221303210a976a3762176729581a3a983603175b963b861a76197b68791876187a9869786a876a376
private theorem box12898_13_gram76_checked : box12898_13_gram76.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram76_run (by decide +kernel)

def box12898_13_gram72 : Tree 12 := .split 16 0x61989176619881a3978391839387a3769376978363b893b7b687b38761879786 6 7 (67336787606475) box12898_13_gram73 box12898_13_gram76
private theorem box12898_13_gram72_checked : box12898_13_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram72_run box12898_13_gram72_left_eq box12898_13_gram72_right_eq box12898_13_gram73_checked box12898_13_gram76_checked

def box12898_13_gram66 : Tree 12 := .split 2 0x81a3a376 7 8 (127901813244113) box12898_13_gram67 box12898_13_gram72
private theorem box12898_13_gram66_checked : box12898_13_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram66_run box12898_13_gram66_left_eq box12898_13_gram66_right_eq box12898_13_gram67_checked box12898_13_gram72_checked

def box12898_13_gram58 : Tree 12 := .split 1 0x8173 6 7 (61671859677311) box12898_13_gram59 box12898_13_gram66
private theorem box12898_13_gram58_checked : box12898_13_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram58_run box12898_13_gram58_left_eq box12898_13_gram58_right_eq box12898_13_gram59_checked box12898_13_gram66_checked

private def box12898_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram57_right.bind (run row12898Orientation.signs 3 0x93b6b687b387))).map Grid.toRows)
private def box12898_13_gram77_run0 : Option (Grid 12) := box12898_13_gram77_run0Rows.map Grid.ofRows
private theorem box12898_13_gram77_run0_eq : (box12898_13_gram57_right.bind (run row12898Orientation.signs 3 0x93b6b687b387)) = box12898_13_gram77_run0 := by decide +kernel

private theorem box12898_13_gram77_run : box12898_13_gram57_right.bind (run row12898Orientation.signs 3 0x93b6b687b387) = box12898_13_gram77_run0 :=
  box12898_13_gram77_run0_eq

private def box12898_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram77_run0 0 0 6 7 (61671859677311) false).map Grid.toRows)
private def box12898_13_gram77_left : Option (Grid 12) := box12898_13_gram77_leftRows.map Grid.ofRows
private theorem box12898_13_gram77_left_eq : splitChild? row12898Orientation.signs box12898_13_gram77_run0 0 0 6 7 (61671859677311) false = box12898_13_gram77_left := by decide +kernel

private def box12898_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram77_run0 0 0 6 7 (61671859677311) true).map Grid.toRows)
private def box12898_13_gram77_right : Option (Grid 12) := box12898_13_gram77_rightRows.map Grid.ofRows
private theorem box12898_13_gram77_right_eq : splitChild? row12898Orientation.signs box12898_13_gram77_run0 0 0 6 7 (61671859677311) true = box12898_13_gram77_right := by decide +kernel

private def box12898_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram77_left.bind (run row12898Orientation.signs 3 0x937697839786))).map Grid.toRows)
private def box12898_13_gram78_run0 : Option (Grid 12) := box12898_13_gram78_run0Rows.map Grid.ofRows
private theorem box12898_13_gram78_run0_eq : (box12898_13_gram77_left.bind (run row12898Orientation.signs 3 0x937697839786)) = box12898_13_gram78_run0 := by decide +kernel

private theorem box12898_13_gram78_run : box12898_13_gram77_left.bind (run row12898Orientation.signs 3 0x937697839786) = box12898_13_gram78_run0 :=
  box12898_13_gram78_run0_eq

private def box12898_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram78_run0 0 0 7 8 (149283602377901) false).map Grid.toRows)
private def box12898_13_gram78_left : Option (Grid 12) := box12898_13_gram78_leftRows.map Grid.ofRows
private theorem box12898_13_gram78_left_eq : splitChild? row12898Orientation.signs box12898_13_gram78_run0 0 0 7 8 (149283602377901) false = box12898_13_gram78_left := by decide +kernel

private def box12898_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram78_run0 0 0 7 8 (149283602377901) true).map Grid.toRows)
private def box12898_13_gram78_right : Option (Grid 12) := box12898_13_gram78_rightRows.map Grid.ofRows
private theorem box12898_13_gram78_right_eq : splitChild? row12898Orientation.signs box12898_13_gram78_run0 0 0 7 8 (149283602377901) true = box12898_13_gram78_right := by decide +kernel

private def box12898_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram78_left.bind (run row12898Orientation.signs 7 0x9183937663b8b687b38797838173))).map Grid.toRows)
private def box12898_13_gram79_run0 : Option (Grid 12) := box12898_13_gram79_run0Rows.map Grid.ofRows
private theorem box12898_13_gram79_run0_eq : (box12898_13_gram78_left.bind (run row12898Orientation.signs 7 0x9183937663b8b687b38797838173)) = box12898_13_gram79_run0 := by decide +kernel

private theorem box12898_13_gram79_run : box12898_13_gram78_left.bind (run row12898Orientation.signs 7 0x9183937663b8b687b38797838173) = box12898_13_gram79_run0 :=
  box12898_13_gram79_run0_eq

private def box12898_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram79_run0 0 0 6 7 (56006931748147) false).map Grid.toRows)
private def box12898_13_gram79_left : Option (Grid 12) := box12898_13_gram79_leftRows.map Grid.ofRows
private theorem box12898_13_gram79_left_eq : splitChild? row12898Orientation.signs box12898_13_gram79_run0 0 0 6 7 (56006931748147) false = box12898_13_gram79_left := by decide +kernel

private def box12898_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram79_run0 0 0 6 7 (56006931748147) true).map Grid.toRows)
private def box12898_13_gram79_right : Option (Grid 12) := box12898_13_gram79_rightRows.map Grid.ofRows
private theorem box12898_13_gram79_right_eq : splitChild? row12898Orientation.signs box12898_13_gram79_run0 0 0 6 7 (56006931748147) true = box12898_13_gram79_right := by decide +kernel

private def box12898_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram79_left.bind (run row12898Orientation.signs 26 0x719691767163716261322130321072b99276217672632130321021762130619791766198729581a36173326072b99786a876a376))).map Grid.toRows)
private def box12898_13_gram80_run0 : Option (Grid 12) := box12898_13_gram80_run0Rows.map Grid.ofRows
private theorem box12898_13_gram80_run0_eq : (box12898_13_gram79_left.bind (run row12898Orientation.signs 26 0x719691767163716261322130321072b99276217672632130321021762130619791766198729581a36173326072b99786a876a376)) = box12898_13_gram80_run0 := by decide +kernel

private theorem box12898_13_gram80_run : box12898_13_gram79_left.bind (run row12898Orientation.signs 26 0x719691767163716261322130321072b99276217672632130321021762130619791766198729581a36173326072b99786a876a376) = box12898_13_gram80_run0 :=
  box12898_13_gram80_run0_eq

def box12898_13_gram80 : Tree 12 := .close 26 0x719691767163716261322130321072b99276217672632130321021762130619791766198729581a36173326072b99786a876a376
private theorem box12898_13_gram80_checked : box12898_13_gram80.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram80_run (by decide +kernel)

private def box12898_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram79_right.bind (run row12898Orientation.signs 17 0x31202176726332106197219761a37263321061982197729581a375b99786a876a376))).map Grid.toRows)
private def box12898_13_gram81_run0 : Option (Grid 12) := box12898_13_gram81_run0Rows.map Grid.ofRows
private theorem box12898_13_gram81_run0_eq : (box12898_13_gram79_right.bind (run row12898Orientation.signs 17 0x31202176726332106197219761a37263321061982197729581a375b99786a876a376)) = box12898_13_gram81_run0 := by decide +kernel

private theorem box12898_13_gram81_run : box12898_13_gram79_right.bind (run row12898Orientation.signs 17 0x31202176726332106197219761a37263321061982197729581a375b99786a876a376) = box12898_13_gram81_run0 :=
  box12898_13_gram81_run0_eq

def box12898_13_gram81 : Tree 12 := .close 17 0x31202176726332106197219761a37263321061982197729581a375b99786a876a376
private theorem box12898_13_gram81_checked : box12898_13_gram81.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram81_run (by decide +kernel)

def box12898_13_gram79 : Tree 12 := .split 7 0x9183937663b8b687b38797838173 6 7 (56006931748147) box12898_13_gram80 box12898_13_gram81
private theorem box12898_13_gram79_checked : box12898_13_gram79.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram79_run box12898_13_gram79_left_eq box12898_13_gram79_right_eq box12898_13_gram80_checked box12898_13_gram81_checked

private def box12898_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram78_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram82_run0 : Option (Grid 12) := box12898_13_gram82_run0Rows.map Grid.ofRows
private theorem box12898_13_gram82_run0_eq : (box12898_13_gram78_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram82_run0 := by decide +kernel

private theorem box12898_13_gram82_run : box12898_13_gram78_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram82_run0 :=
  box12898_13_gram82_run0_eq

def box12898_13_gram82 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram82_checked : box12898_13_gram82.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram82_run (by decide +kernel)

def box12898_13_gram78 : Tree 12 := .split 3 0x937697839786 7 8 (149283602377901) box12898_13_gram79 box12898_13_gram82
private theorem box12898_13_gram78_checked : box12898_13_gram78.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram78_run box12898_13_gram78_left_eq box12898_13_gram78_right_eq box12898_13_gram79_checked box12898_13_gram82_checked

private def box12898_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram77_right.bind (run row12898Orientation.signs 27 0x632121306120321021767263603260312130321061972197638761877295619497839183817375b964a8938793b687969786a876b673))).map Grid.toRows)
private def box12898_13_gram83_run0 : Option (Grid 12) := box12898_13_gram83_run0Rows.map Grid.ofRows
private theorem box12898_13_gram83_run0_eq : (box12898_13_gram77_right.bind (run row12898Orientation.signs 27 0x632121306120321021767263603260312130321061972197638761877295619497839183817375b964a8938793b687969786a876b673)) = box12898_13_gram83_run0 := by decide +kernel

private theorem box12898_13_gram83_run : box12898_13_gram77_right.bind (run row12898Orientation.signs 27 0x632121306120321021767263603260312130321061972197638761877295619497839183817375b964a8938793b687969786a876b673) = box12898_13_gram83_run0 :=
  box12898_13_gram83_run0_eq

def box12898_13_gram83 : Tree 12 := .close 27 0x632121306120321021767263603260312130321061972197638761877295619497839183817375b964a8938793b687969786a876b673
private theorem box12898_13_gram83_checked : box12898_13_gram83.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram83_run (by decide +kernel)

def box12898_13_gram77 : Tree 12 := .split 3 0x93b6b687b387 6 7 (61671859677311) box12898_13_gram78 box12898_13_gram83
private theorem box12898_13_gram77_checked : box12898_13_gram77.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram77_run box12898_13_gram77_left_eq box12898_13_gram77_right_eq box12898_13_gram78_checked box12898_13_gram83_checked

def box12898_13_gram57 : Tree 12 := .split 0 0x0 7 8 (138592707811007) box12898_13_gram58 box12898_13_gram77
theorem box12898_13_gram57_checked : box12898_13_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram57_run box12898_13_gram57_left_eq box12898_13_gram57_right_eq box12898_13_gram58_checked box12898_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
