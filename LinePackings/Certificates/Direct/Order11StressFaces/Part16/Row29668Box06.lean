module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29668 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29668_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29668Pattern row29668Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box29668_6_start : Option (Grid 11) := box29668_6_startRows.map Grid.ofRows
private theorem box29668_6_start_eq : (some (angleStart row29668Pattern row29668Cuts (198516384590305, 198946249656300))) = box29668_6_start := by decide +kernel

private def box29668_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_start.bind (run row29668Orientation.signs 8 0x215391402130321061949764715343909460))).map Grid.toRows)
private def box29668_6_gram0_run0 : Option (Grid 11) := box29668_6_gram0_run0Rows.map Grid.ofRows
private theorem box29668_6_gram0_run0_eq : (box29668_6_start.bind (run row29668Orientation.signs 8 0x215391402130321061949764715343909460)) = box29668_6_gram0_run0 := by decide +kernel

private def box29668_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram0_run0.bind (run row29668Orientation.signs 1 0x2153))).map Grid.toRows)
private def box29668_6_gram0_run8 : Option (Grid 11) := box29668_6_gram0_run8Rows.map Grid.ofRows
private theorem box29668_6_gram0_run8_eq : (box29668_6_gram0_run0.bind (run row29668Orientation.signs 1 0x2153)) = box29668_6_gram0_run8 := by decide +kernel

private theorem box29668_6_gram0_run : box29668_6_start.bind (run row29668Orientation.signs 9 0x215391402130321061949764715343909460) = box29668_6_gram0_run8 :=
  run_from_eq row29668Orientation.signs 8 1 0x215391402130321061949764715343909460 box29668_6_gram0_run0_eq (box29668_6_gram0_run8_eq)

private def box29668_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram0_run8 0 0 0 7 (116946848492790) false).map Grid.toRows)
private def box29668_6_gram0_left : Option (Grid 11) := box29668_6_gram0_leftRows.map Grid.ofRows
private theorem box29668_6_gram0_left_eq : splitChild? row29668Orientation.signs box29668_6_gram0_run8 0 0 0 7 (116946848492790) false = box29668_6_gram0_left := by decide +kernel

private def box29668_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram0_run8 0 0 0 7 (116946848492790) true).map Grid.toRows)
private def box29668_6_gram0_right : Option (Grid 11) := box29668_6_gram0_rightRows.map Grid.ofRows
private theorem box29668_6_gram0_right_eq : splitChild? row29668Orientation.signs box29668_6_gram0_run8 0 0 0 7 (116946848492790) true = box29668_6_gram0_right := by decide +kernel

private def box29668_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram0_left.bind (run row29668Orientation.signs 8 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130213073203210865321535462706250626352605265709740321042765076657421536072706297607640213076203210))).map Grid.toRows)
private def box29668_6_gram1_run0 : Option (Grid 11) := box29668_6_gram1_run0Rows.map Grid.ofRows
private theorem box29668_6_gram1_run0_eq : (box29668_6_gram0_left.bind (run row29668Orientation.signs 8 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130213073203210865321535462706250626352605265709740321042765076657421536072706297607640213076203210)) = box29668_6_gram1_run0 := by decide +kernel

private def box29668_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run0.bind (run row29668Orientation.signs 8 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072615273518670657094607640954071302130732032108653215354627062506263526052657097403210427650766574))).map Grid.toRows)
private def box29668_6_gram1_run8 : Option (Grid 11) := box29668_6_gram1_run8Rows.map Grid.ofRows
private theorem box29668_6_gram1_run8_eq : (box29668_6_gram1_run0.bind (run row29668Orientation.signs 8 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072615273518670657094607640954071302130732032108653215354627062506263526052657097403210427650766574)) = box29668_6_gram1_run8 := by decide +kernel

private def box29668_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run8.bind (run row29668Orientation.signs 8 0x618771868174716486936352615284918671986198316190713076206520917565748693715360726152735186706570946076409540713021307320321086532153546270625062))).map Grid.toRows)
private def box29668_6_gram1_run16 : Option (Grid 11) := box29668_6_gram1_run16Rows.map Grid.ofRows
private theorem box29668_6_gram1_run16_eq : (box29668_6_gram1_run8.bind (run row29668Orientation.signs 8 0x618771868174716486936352615284918671986198316190713076206520917565748693715360726152735186706570946076409540713021307320321086532153546270625062)) = box29668_6_gram1_run16 := by decide +kernel

private def box29668_6_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run16.bind (run row29668Orientation.signs 8 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130))).map Grid.toRows)
private def box29668_6_gram1_run24 : Option (Grid 11) := box29668_6_gram1_run24Rows.map Grid.ofRows
private theorem box29668_6_gram1_run24_eq : (box29668_6_gram1_run16.bind (run row29668Orientation.signs 8 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130)) = box29668_6_gram1_run24 := by decide +kernel

private def box29668_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run24.bind (run row29668Orientation.signs 8 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072))).map Grid.toRows)
private def box29668_6_gram1_run32 : Option (Grid 11) := box29668_6_gram1_run32Rows.map Grid.ofRows
private theorem box29668_6_gram1_run32_eq : (box29668_6_gram1_run24.bind (run row29668Orientation.signs 8 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072)) = box29668_6_gram1_run32 := by decide +kernel

private def box29668_6_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run32.bind (run row29668Orientation.signs 8 0x618771868174716486936352615284918671986198316190))).map Grid.toRows)
private def box29668_6_gram1_run40 : Option (Grid 11) := box29668_6_gram1_run40Rows.map Grid.ofRows
private theorem box29668_6_gram1_run40_eq : (box29668_6_gram1_run32.bind (run row29668Orientation.signs 8 0x618771868174716486936352615284918671986198316190)) = box29668_6_gram1_run40 := by decide +kernel

private def box29668_6_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram1_run40.bind (run row29668Orientation.signs 4 0x6187718681747164))).map Grid.toRows)
private def box29668_6_gram1_run48 : Option (Grid 11) := box29668_6_gram1_run48Rows.map Grid.ofRows
private theorem box29668_6_gram1_run48_eq : (box29668_6_gram1_run40.bind (run row29668Orientation.signs 4 0x6187718681747164)) = box29668_6_gram1_run48 := by decide +kernel

private theorem box29668_6_gram1_run : box29668_6_gram0_left.bind (run row29668Orientation.signs 52 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130213073203210865321535462706250626352605265709740321042765076657421536072706297607640213076203210) = box29668_6_gram1_run48 :=
  run_from_eq row29668Orientation.signs 8 44 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130213073203210865321535462706250626352605265709740321042765076657421536072706297607640213076203210 box29668_6_gram1_run0_eq (run_from_eq row29668Orientation.signs 8 36 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072615273518670657094607640954071302130732032108653215354627062506263526052657097403210427650766574 box29668_6_gram1_run8_eq (run_from_eq row29668Orientation.signs 8 28 0x618771868174716486936352615284918671986198316190713076206520917565748693715360726152735186706570946076409540713021307320321086532153546270625062 box29668_6_gram1_run16_eq (run_from_eq row29668Orientation.signs 8 20 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130 box29668_6_gram1_run24_eq (run_from_eq row29668Orientation.signs 8 12 0x61877186817471648693635261528491867198619831619071307620652091756574869371536072 box29668_6_gram1_run32_eq (run_from_eq row29668Orientation.signs 8 4 0x618771868174716486936352615284918671986198316190 box29668_6_gram1_run40_eq (box29668_6_gram1_run48_eq))))))

def box29668_6_gram1 : Tree 11 := .close 52 0x6187718681747164869363526152849186719861983161907130762065209175657486937153607261527351867065709460764095407130213073203210865321535462706250626352605265709740321042765076657421536072706297607640213076203210
private theorem box29668_6_gram1_checked : box29668_6_gram1.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box29668_6_gram1_run (by decide +kernel)

private def box29668_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram0_right.bind (run row29668Orientation.signs 8 0x502121303210215321303210215321303210))).map Grid.toRows)
private def box29668_6_gram2_run0 : Option (Grid 11) := box29668_6_gram2_run0Rows.map Grid.ofRows
private theorem box29668_6_gram2_run0_eq : (box29668_6_gram0_right.bind (run row29668Orientation.signs 8 0x502121303210215321303210215321303210)) = box29668_6_gram2_run0 := by decide +kernel

private def box29668_6_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram2_run0.bind (run row29668Orientation.signs 1 0x5021))).map Grid.toRows)
private def box29668_6_gram2_run8 : Option (Grid 11) := box29668_6_gram2_run8Rows.map Grid.ofRows
private theorem box29668_6_gram2_run8_eq : (box29668_6_gram2_run0.bind (run row29668Orientation.signs 1 0x5021)) = box29668_6_gram2_run8 := by decide +kernel

private theorem box29668_6_gram2_run : box29668_6_gram0_right.bind (run row29668Orientation.signs 9 0x502121303210215321303210215321303210) = box29668_6_gram2_run8 :=
  run_from_eq row29668Orientation.signs 8 1 0x502121303210215321303210215321303210 box29668_6_gram2_run0_eq (box29668_6_gram2_run8_eq)

private def box29668_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram2_run8 0 0 1 7 (-68200144479822) false).map Grid.toRows)
private def box29668_6_gram2_left : Option (Grid 11) := box29668_6_gram2_leftRows.map Grid.ofRows
private theorem box29668_6_gram2_left_eq : splitChild? row29668Orientation.signs box29668_6_gram2_run8 0 0 1 7 (-68200144479822) false = box29668_6_gram2_left := by decide +kernel

private def box29668_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram2_run8 0 0 1 7 (-68200144479822) true).map Grid.toRows)
private def box29668_6_gram2_right : Option (Grid 11) := box29668_6_gram2_rightRows.map Grid.ofRows
private theorem box29668_6_gram2_right_eq : splitChild? row29668Orientation.signs box29668_6_gram2_run8 0 0 1 7 (-68200144479822) true = box29668_6_gram2_right := by decide +kernel

private def box29668_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram2_left.bind (run row29668Orientation.signs 8 0x94818471946091609175719497549154547140319540437561749783715375325471735197417621))).map Grid.toRows)
private def box29668_6_gram3_run0 : Option (Grid 11) := box29668_6_gram3_run0Rows.map Grid.ofRows
private theorem box29668_6_gram3_run0_eq : (box29668_6_gram2_left.bind (run row29668Orientation.signs 8 0x94818471946091609175719497549154547140319540437561749783715375325471735197417621)) = box29668_6_gram3_run0 := by decide +kernel

private def box29668_6_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram3_run0.bind (run row29668Orientation.signs 8 0x948184719460916091757194975491545471403195404375))).map Grid.toRows)
private def box29668_6_gram3_run8 : Option (Grid 11) := box29668_6_gram3_run8Rows.map Grid.ofRows
private theorem box29668_6_gram3_run8_eq : (box29668_6_gram3_run0.bind (run row29668Orientation.signs 8 0x948184719460916091757194975491545471403195404375)) = box29668_6_gram3_run8 := by decide +kernel

private def box29668_6_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram3_run8.bind (run row29668Orientation.signs 4 0x9481847194609160))).map Grid.toRows)
private def box29668_6_gram3_run16 : Option (Grid 11) := box29668_6_gram3_run16Rows.map Grid.ofRows
private theorem box29668_6_gram3_run16_eq : (box29668_6_gram3_run8.bind (run row29668Orientation.signs 4 0x9481847194609160)) = box29668_6_gram3_run16 := by decide +kernel

private theorem box29668_6_gram3_run : box29668_6_gram2_left.bind (run row29668Orientation.signs 20 0x94818471946091609175719497549154547140319540437561749783715375325471735197417621) = box29668_6_gram3_run16 :=
  run_from_eq row29668Orientation.signs 8 12 0x94818471946091609175719497549154547140319540437561749783715375325471735197417621 box29668_6_gram3_run0_eq (run_from_eq row29668Orientation.signs 8 4 0x948184719460916091757194975491545471403195404375 box29668_6_gram3_run8_eq (box29668_6_gram3_run16_eq))

def box29668_6_gram3 : Tree 11 := .close 20 0x94818471946091609175719497549154547140319540437561749783715375325471735197417621
private theorem box29668_6_gram3_checked : box29668_6_gram3.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box29668_6_gram3_run (by decide +kernel)

private def box29668_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram2_right.bind (run row29668Orientation.signs 1 0xa185))).map Grid.toRows)
private def box29668_6_gram4_run0 : Option (Grid 11) := box29668_6_gram4_run0Rows.map Grid.ofRows
private theorem box29668_6_gram4_run0_eq : (box29668_6_gram2_right.bind (run row29668Orientation.signs 1 0xa185)) = box29668_6_gram4_run0 := by decide +kernel

private theorem box29668_6_gram4_run : box29668_6_gram2_right.bind (run row29668Orientation.signs 1 0xa185) = box29668_6_gram4_run0 :=
  box29668_6_gram4_run0_eq

private def box29668_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_run0 0 0 0 7 (157946549074545) false).map Grid.toRows)
private def box29668_6_gram4_left : Option (Grid 11) := box29668_6_gram4_leftRows.map Grid.ofRows
private theorem box29668_6_gram4_left_eq : splitChild? row29668Orientation.signs box29668_6_gram4_run0 0 0 0 7 (157946549074545) false = box29668_6_gram4_left := by decide +kernel

private def box29668_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_run0 0 0 0 7 (157946549074545) true).map Grid.toRows)
private def box29668_6_gram4_right : Option (Grid 11) := box29668_6_gram4_rightRows.map Grid.ofRows
private theorem box29668_6_gram4_right_eq : splitChild? row29668Orientation.signs box29668_6_gram4_run0 0 0 0 7 (157946549074545) true = box29668_6_gram4_right := by decide +kernel

private theorem box29668_6_gram5_run : box29668_6_gram4_left.bind (run row29668Orientation.signs 0 0x0) = box29668_6_gram4_left :=
  run_from_zero row29668Orientation.signs 0 box29668_6_gram4_left

private def box29668_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_left 0 0 1 7 (-33370606662808) false).map Grid.toRows)
private def box29668_6_gram5_left : Option (Grid 11) := box29668_6_gram5_leftRows.map Grid.ofRows
private theorem box29668_6_gram5_left_eq : splitChild? row29668Orientation.signs box29668_6_gram4_left 0 0 1 7 (-33370606662808) false = box29668_6_gram5_left := by decide +kernel

private def box29668_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_left 0 0 1 7 (-33370606662808) true).map Grid.toRows)
private def box29668_6_gram5_right : Option (Grid 11) := box29668_6_gram5_rightRows.map Grid.ofRows
private theorem box29668_6_gram5_right_eq : splitChild? row29668Orientation.signs box29668_6_gram4_left 0 0 1 7 (-33370606662808) true = box29668_6_gram5_right := by decide +kernel

private def box29668_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram5_left.bind (run row29668Orientation.signs 8 0x917497819871974197a591549540a7815471))).map Grid.toRows)
private def box29668_6_gram6_run0 : Option (Grid 11) := box29668_6_gram6_run0Rows.map Grid.ofRows
private theorem box29668_6_gram6_run0_eq : (box29668_6_gram5_left.bind (run row29668Orientation.signs 8 0x917497819871974197a591549540a7815471)) = box29668_6_gram6_run0 := by decide +kernel

private def box29668_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram6_run0.bind (run row29668Orientation.signs 1 0x9174))).map Grid.toRows)
private def box29668_6_gram6_run8 : Option (Grid 11) := box29668_6_gram6_run8Rows.map Grid.ofRows
private theorem box29668_6_gram6_run8_eq : (box29668_6_gram6_run0.bind (run row29668Orientation.signs 1 0x9174)) = box29668_6_gram6_run8 := by decide +kernel

private theorem box29668_6_gram6_run : box29668_6_gram5_left.bind (run row29668Orientation.signs 9 0x917497819871974197a591549540a7815471) = box29668_6_gram6_run8 :=
  run_from_eq row29668Orientation.signs 8 1 0x917497819871974197a591549540a7815471 box29668_6_gram6_run0_eq (box29668_6_gram6_run8_eq)

def box29668_6_gram6 : Tree 11 := .close 9 0x917497819871974197a591549540a7815471
private theorem box29668_6_gram6_checked : box29668_6_gram6.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box29668_6_gram6_run (by decide +kernel)

private def box29668_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram5_right.bind (run row29668Orientation.signs 5 0x72107051502121707051))).map Grid.toRows)
private def box29668_6_gram7_run0 : Option (Grid 11) := box29668_6_gram7_run0Rows.map Grid.ofRows
private theorem box29668_6_gram7_run0_eq : (box29668_6_gram5_right.bind (run row29668Orientation.signs 5 0x72107051502121707051)) = box29668_6_gram7_run0 := by decide +kernel

private theorem box29668_6_gram7_run : box29668_6_gram5_right.bind (run row29668Orientation.signs 5 0x72107051502121707051) = box29668_6_gram7_run0 :=
  box29668_6_gram7_run0_eq

def box29668_6_gram7 : Tree 11 := .close 5 0x72107051502121707051
private theorem box29668_6_gram7_checked : box29668_6_gram7.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box29668_6_gram7_run (by decide +kernel)

def box29668_6_gram5 : Tree 11 := .split 0 0x0 1 7 (-33370606662808) box29668_6_gram6 box29668_6_gram7
private theorem box29668_6_gram5_checked : box29668_6_gram5.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box29668_6_gram5_run box29668_6_gram5_left_eq box29668_6_gram5_right_eq box29668_6_gram6_checked box29668_6_gram7_checked

private theorem box29668_6_gram8_run : box29668_6_gram4_right.bind (run row29668Orientation.signs 0 0x0) = box29668_6_gram4_right :=
  run_from_zero row29668Orientation.signs 0 box29668_6_gram4_right

private def box29668_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_right 0 0 1 7 (-33370606662808) false).map Grid.toRows)
private def box29668_6_gram8_left : Option (Grid 11) := box29668_6_gram8_leftRows.map Grid.ofRows
private theorem box29668_6_gram8_left_eq : splitChild? row29668Orientation.signs box29668_6_gram4_right 0 0 1 7 (-33370606662808) false = box29668_6_gram8_left := by decide +kernel

private def box29668_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_6_gram4_right 0 0 1 7 (-33370606662808) true).map Grid.toRows)
private def box29668_6_gram8_right : Option (Grid 11) := box29668_6_gram8_rightRows.map Grid.ofRows
private theorem box29668_6_gram8_right_eq : splitChild? row29668Orientation.signs box29668_6_gram4_right 0 0 1 7 (-33370606662808) true = box29668_6_gram8_right := by decide +kernel

private def box29668_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram8_left.bind (run row29668Orientation.signs 8 0x917497819481984191759741954091759584978385718471547173519741))).map Grid.toRows)
private def box29668_6_gram9_run0 : Option (Grid 11) := box29668_6_gram9_run0Rows.map Grid.ofRows
private theorem box29668_6_gram9_run0_eq : (box29668_6_gram8_left.bind (run row29668Orientation.signs 8 0x917497819481984191759741954091759584978385718471547173519741)) = box29668_6_gram9_run0 := by decide +kernel

private def box29668_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram9_run0.bind (run row29668Orientation.signs 7 0x9174978194819841917597419540))).map Grid.toRows)
private def box29668_6_gram9_run8 : Option (Grid 11) := box29668_6_gram9_run8Rows.map Grid.ofRows
private theorem box29668_6_gram9_run8_eq : (box29668_6_gram9_run0.bind (run row29668Orientation.signs 7 0x9174978194819841917597419540)) = box29668_6_gram9_run8 := by decide +kernel

private theorem box29668_6_gram9_run : box29668_6_gram8_left.bind (run row29668Orientation.signs 15 0x917497819481984191759741954091759584978385718471547173519741) = box29668_6_gram9_run8 :=
  run_from_eq row29668Orientation.signs 8 7 0x917497819481984191759741954091759584978385718471547173519741 box29668_6_gram9_run0_eq (box29668_6_gram9_run8_eq)

def box29668_6_gram9 : Tree 11 := .close 15 0x917497819481984191759741954091759584978385718471547173519741
private theorem box29668_6_gram9_checked : box29668_6_gram9.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box29668_6_gram9_run (by decide +kernel)

private def box29668_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram8_right.bind (run row29668Orientation.signs 8 0xa175a174a781a490a175a493a352a052a781a2814351a175a78154718271))).map Grid.toRows)
private def box29668_6_gram10_run0 : Option (Grid 11) := box29668_6_gram10_run0Rows.map Grid.ofRows
private theorem box29668_6_gram10_run0_eq : (box29668_6_gram8_right.bind (run row29668Orientation.signs 8 0xa175a174a781a490a175a493a352a052a781a2814351a175a78154718271)) = box29668_6_gram10_run0 := by decide +kernel

private def box29668_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_6_gram10_run0.bind (run row29668Orientation.signs 7 0xa175a174a781a490a175a493a352))).map Grid.toRows)
private def box29668_6_gram10_run8 : Option (Grid 11) := box29668_6_gram10_run8Rows.map Grid.ofRows
private theorem box29668_6_gram10_run8_eq : (box29668_6_gram10_run0.bind (run row29668Orientation.signs 7 0xa175a174a781a490a175a493a352)) = box29668_6_gram10_run8 := by decide +kernel

private theorem box29668_6_gram10_run : box29668_6_gram8_right.bind (run row29668Orientation.signs 15 0xa175a174a781a490a175a493a352a052a781a2814351a175a78154718271) = box29668_6_gram10_run8 :=
  run_from_eq row29668Orientation.signs 8 7 0xa175a174a781a490a175a493a352a052a781a2814351a175a78154718271 box29668_6_gram10_run0_eq (box29668_6_gram10_run8_eq)

def box29668_6_gram10 : Tree 11 := .close 15 0xa175a174a781a490a175a493a352a052a781a2814351a175a78154718271
private theorem box29668_6_gram10_checked : box29668_6_gram10.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box29668_6_gram10_run (by decide +kernel)

def box29668_6_gram8 : Tree 11 := .split 0 0x0 1 7 (-33370606662808) box29668_6_gram9 box29668_6_gram10
private theorem box29668_6_gram8_checked : box29668_6_gram8.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box29668_6_gram8_run box29668_6_gram8_left_eq box29668_6_gram8_right_eq box29668_6_gram9_checked box29668_6_gram10_checked

def box29668_6_gram4 : Tree 11 := .split 1 0xa185 0 7 (157946549074545) box29668_6_gram5 box29668_6_gram8
private theorem box29668_6_gram4_checked : box29668_6_gram4.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box29668_6_gram4_run box29668_6_gram4_left_eq box29668_6_gram4_right_eq box29668_6_gram5_checked box29668_6_gram8_checked

def box29668_6_gram2 : Tree 11 := .split 9 0x502121303210215321303210215321303210 1 7 (-68200144479822) box29668_6_gram3 box29668_6_gram4
private theorem box29668_6_gram2_checked : box29668_6_gram2.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29668_6_gram2_run box29668_6_gram2_left_eq box29668_6_gram2_right_eq box29668_6_gram3_checked box29668_6_gram4_checked

def box29668_6_gram0 : Tree 11 := .split 9 0x215391402130321061949764715343909460 0 7 (116946848492790) box29668_6_gram1 box29668_6_gram2
private theorem box29668_6_gram0_checked : box29668_6_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_6_start = true :=
  Tree.checkToFrom_split_eq box29668_6_gram0_run box29668_6_gram0_left_eq box29668_6_gram0_right_eq box29668_6_gram1_checked box29668_6_gram2_checked

def box29668_6 : CoherenceTree 11 := .box box29668_6_gram0

theorem box29668_6_checked : box29668_6.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29668Pattern) (s := row29668Orientation.signs) (cuts := row29668Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box29668_6_gram0)
    box29668_6_start_eq box29668_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
