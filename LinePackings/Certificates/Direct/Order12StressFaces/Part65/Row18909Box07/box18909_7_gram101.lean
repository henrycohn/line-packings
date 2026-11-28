module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram41_right.bind (run row18909Orientation.signs 2 0x91749351))).map Grid.toRows)
private def box18909_7_gram101_run0 : Option (Grid 12) := box18909_7_gram101_run0Rows.map Grid.ofRows
private theorem box18909_7_gram101_run0_eq : (box18909_7_gram41_right.bind (run row18909Orientation.signs 2 0x91749351)) = box18909_7_gram101_run0 := by decide +kernel

private theorem box18909_7_gram101_run : box18909_7_gram41_right.bind (run row18909Orientation.signs 2 0x91749351) = box18909_7_gram101_run0 :=
  box18909_7_gram101_run0_eq

private def box18909_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram101_run0 0 0 5 9 (27445641140480) false).map Grid.toRows)
private def box18909_7_gram101_left : Option (Grid 12) := box18909_7_gram101_leftRows.map Grid.ofRows
private theorem box18909_7_gram101_left_eq : splitChild? row18909Orientation.signs box18909_7_gram101_run0 0 0 5 9 (27445641140480) false = box18909_7_gram101_left := by decide +kernel

private def box18909_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram101_run0 0 0 5 9 (27445641140480) true).map Grid.toRows)
private def box18909_7_gram101_right : Option (Grid 12) := box18909_7_gram101_rightRows.map Grid.ofRows
private theorem box18909_7_gram101_right_eq : splitChild? row18909Orientation.signs box18909_7_gram101_run0 0 0 5 9 (27445641140480) true = box18909_7_gram101_right := by decide +kernel

private def box18909_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram101_left.bind (run row18909Orientation.signs 3 0x925393519051))).map Grid.toRows)
private def box18909_7_gram102_run0 : Option (Grid 12) := box18909_7_gram102_run0Rows.map Grid.ofRows
private theorem box18909_7_gram102_run0_eq : (box18909_7_gram101_left.bind (run row18909Orientation.signs 3 0x925393519051)) = box18909_7_gram102_run0 := by decide +kernel

private theorem box18909_7_gram102_run : box18909_7_gram101_left.bind (run row18909Orientation.signs 3 0x925393519051) = box18909_7_gram102_run0 :=
  box18909_7_gram102_run0_eq

private def box18909_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram102_run0 0 0 1 9 (105373901047893) false).map Grid.toRows)
private def box18909_7_gram102_left : Option (Grid 12) := box18909_7_gram102_leftRows.map Grid.ofRows
private theorem box18909_7_gram102_left_eq : splitChild? row18909Orientation.signs box18909_7_gram102_run0 0 0 1 9 (105373901047893) false = box18909_7_gram102_left := by decide +kernel

private def box18909_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram102_run0 0 0 1 9 (105373901047893) true).map Grid.toRows)
private def box18909_7_gram102_right : Option (Grid 12) := box18909_7_gram102_rightRows.map Grid.ofRows
private theorem box18909_7_gram102_right_eq : splitChild? row18909Orientation.signs box18909_7_gram102_run0 0 0 1 9 (105373901047893) true = box18909_7_gram102_right := by decide +kernel

private def box18909_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram102_left.bind (run row18909Orientation.signs 20 0x21966194649361939263635263916594619464936392435163903210925321536092549153919031))).map Grid.toRows)
private def box18909_7_gram103_run0 : Option (Grid 12) := box18909_7_gram103_run0Rows.map Grid.ofRows
private theorem box18909_7_gram103_run0_eq : (box18909_7_gram102_left.bind (run row18909Orientation.signs 20 0x21966194649361939263635263916594619464936392435163903210925321536092549153919031)) = box18909_7_gram103_run0 := by decide +kernel

private theorem box18909_7_gram103_run : box18909_7_gram102_left.bind (run row18909Orientation.signs 20 0x21966194649361939263635263916594619464936392435163903210925321536092549153919031) = box18909_7_gram103_run0 :=
  box18909_7_gram103_run0_eq

def box18909_7_gram103 : Tree 12 := .close 20 0x21966194649361939263635263916594619464936392435163903210925321536092549153919031
private theorem box18909_7_gram103_checked : box18909_7_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram103_run (by decide +kernel)

private def box18909_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram102_right.bind (run row18909Orientation.signs 3 0x957353919351))).map Grid.toRows)
private def box18909_7_gram104_run0 : Option (Grid 12) := box18909_7_gram104_run0Rows.map Grid.ofRows
private theorem box18909_7_gram104_run0_eq : (box18909_7_gram102_right.bind (run row18909Orientation.signs 3 0x957353919351)) = box18909_7_gram104_run0 := by decide +kernel

private theorem box18909_7_gram104_run : box18909_7_gram102_right.bind (run row18909Orientation.signs 3 0x957353919351) = box18909_7_gram104_run0 :=
  box18909_7_gram104_run0_eq

def box18909_7_gram104 : Tree 12 := .close 3 0x957353919351
private theorem box18909_7_gram104_checked : box18909_7_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram104_run (by decide +kernel)

def box18909_7_gram102 : Tree 12 := .split 3 0x925393519051 1 9 (105373901047893) box18909_7_gram103 box18909_7_gram104
private theorem box18909_7_gram102_checked : box18909_7_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram101_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram102_run box18909_7_gram102_left_eq box18909_7_gram102_right_eq box18909_7_gram103_checked box18909_7_gram104_checked

private def box18909_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram101_right.bind (run row18909Orientation.signs 4 0x9174749575915491))).map Grid.toRows)
private def box18909_7_gram105_run0 : Option (Grid 12) := box18909_7_gram105_run0Rows.map Grid.ofRows
private theorem box18909_7_gram105_run0_eq : (box18909_7_gram101_right.bind (run row18909Orientation.signs 4 0x9174749575915491)) = box18909_7_gram105_run0 := by decide +kernel

private theorem box18909_7_gram105_run : box18909_7_gram101_right.bind (run row18909Orientation.signs 4 0x9174749575915491) = box18909_7_gram105_run0 :=
  box18909_7_gram105_run0_eq

private def box18909_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram105_run0 0 0 3 9 (-51068460183342) false).map Grid.toRows)
private def box18909_7_gram105_left : Option (Grid 12) := box18909_7_gram105_leftRows.map Grid.ofRows
private theorem box18909_7_gram105_left_eq : splitChild? row18909Orientation.signs box18909_7_gram105_run0 0 0 3 9 (-51068460183342) false = box18909_7_gram105_left := by decide +kernel

private def box18909_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram105_run0 0 0 3 9 (-51068460183342) true).map Grid.toRows)
private def box18909_7_gram105_right : Option (Grid 12) := box18909_7_gram105_rightRows.map Grid.ofRows
private theorem box18909_7_gram105_right_eq : splitChild? row18909Orientation.signs box18909_7_gram105_run0 0 0 3 9 (-51068460183342) true = box18909_7_gram105_right := by decide +kernel

private def box18909_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram105_left.bind (run row18909Orientation.signs 7 0x9253321021535031539191535391))).map Grid.toRows)
private def box18909_7_gram106_run0 : Option (Grid 12) := box18909_7_gram106_run0Rows.map Grid.ofRows
private theorem box18909_7_gram106_run0_eq : (box18909_7_gram105_left.bind (run row18909Orientation.signs 7 0x9253321021535031539191535391)) = box18909_7_gram106_run0 := by decide +kernel

private theorem box18909_7_gram106_run : box18909_7_gram105_left.bind (run row18909Orientation.signs 7 0x9253321021535031539191535391) = box18909_7_gram106_run0 :=
  box18909_7_gram106_run0_eq

private def box18909_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram106_run0 0 0 1 9 (105942655241206) false).map Grid.toRows)
private def box18909_7_gram106_left : Option (Grid 12) := box18909_7_gram106_leftRows.map Grid.ofRows
private theorem box18909_7_gram106_left_eq : splitChild? row18909Orientation.signs box18909_7_gram106_run0 0 0 1 9 (105942655241206) false = box18909_7_gram106_left := by decide +kernel

private def box18909_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram106_run0 0 0 1 9 (105942655241206) true).map Grid.toRows)
private def box18909_7_gram106_right : Option (Grid 12) := box18909_7_gram106_rightRows.map Grid.ofRows
private theorem box18909_7_gram106_right_eq : splitChild? row18909Orientation.signs box18909_7_gram106_run0 0 0 1 9 (105942655241206) true = box18909_7_gram106_right := by decide +kernel

private def box18909_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram106_left.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946493619363924351503163909253609254915391439190519031))).map Grid.toRows)
private def box18909_7_gram107_run0 : Option (Grid 12) := box18909_7_gram107_run0Rows.map Grid.ofRows
private theorem box18909_7_gram107_run0_eq : (box18909_7_gram106_left.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946493619363924351503163909253609254915391439190519031)) = box18909_7_gram107_run0 := by decide +kernel

private theorem box18909_7_gram107_run : box18909_7_gram106_left.bind (run row18909Orientation.signs 21 0x106363526152605265326591639161946493619363924351503163909253609254915391439190519031) = box18909_7_gram107_run0 :=
  box18909_7_gram107_run0_eq

def box18909_7_gram107 : Tree 12 := .close 21 0x106363526152605265326591639161946493619363924351503163909253609254915391439190519031
private theorem box18909_7_gram107_checked : box18909_7_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram107_run (by decide +kernel)

private def box18909_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram106_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_7_gram108_run0 : Option (Grid 12) := box18909_7_gram108_run0Rows.map Grid.ofRows
private theorem box18909_7_gram108_run0_eq : (box18909_7_gram106_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_7_gram108_run0 := by decide +kernel

private theorem box18909_7_gram108_run : box18909_7_gram106_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_7_gram108_run0 :=
  box18909_7_gram108_run0_eq

def box18909_7_gram108 : Tree 12 := .close 1 0x9531
private theorem box18909_7_gram108_checked : box18909_7_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram108_run (by decide +kernel)

def box18909_7_gram106 : Tree 12 := .split 7 0x9253321021535031539191535391 1 9 (105942655241206) box18909_7_gram107 box18909_7_gram108
private theorem box18909_7_gram106_checked : box18909_7_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram105_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram106_run box18909_7_gram106_left_eq box18909_7_gram106_right_eq box18909_7_gram107_checked box18909_7_gram108_checked

private def box18909_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram105_right.bind (run row18909Orientation.signs 2 0x43959253))).map Grid.toRows)
private def box18909_7_gram109_run0 : Option (Grid 12) := box18909_7_gram109_run0Rows.map Grid.ofRows
private theorem box18909_7_gram109_run0_eq : (box18909_7_gram105_right.bind (run row18909Orientation.signs 2 0x43959253)) = box18909_7_gram109_run0 := by decide +kernel

private theorem box18909_7_gram109_run : box18909_7_gram105_right.bind (run row18909Orientation.signs 2 0x43959253) = box18909_7_gram109_run0 :=
  box18909_7_gram109_run0_eq

private def box18909_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram109_run0 0 0 1 9 (108506929947605) false).map Grid.toRows)
private def box18909_7_gram109_left : Option (Grid 12) := box18909_7_gram109_leftRows.map Grid.ofRows
private theorem box18909_7_gram109_left_eq : splitChild? row18909Orientation.signs box18909_7_gram109_run0 0 0 1 9 (108506929947605) false = box18909_7_gram109_left := by decide +kernel

private def box18909_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram109_run0 0 0 1 9 (108506929947605) true).map Grid.toRows)
private def box18909_7_gram109_right : Option (Grid 12) := box18909_7_gram109_rightRows.map Grid.ofRows
private theorem box18909_7_gram109_right_eq : splitChild? row18909Orientation.signs box18909_7_gram109_run0 0 0 1 9 (108506929947605) true = box18909_7_gram109_right := by decide +kernel

private def box18909_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram109_left.bind (run row18909Orientation.signs 19 0x6593619321536392213032106194649363929253639021303210215360929051925353914391))).map Grid.toRows)
private def box18909_7_gram110_run0 : Option (Grid 12) := box18909_7_gram110_run0Rows.map Grid.ofRows
private theorem box18909_7_gram110_run0_eq : (box18909_7_gram109_left.bind (run row18909Orientation.signs 19 0x6593619321536392213032106194649363929253639021303210215360929051925353914391)) = box18909_7_gram110_run0 := by decide +kernel

private theorem box18909_7_gram110_run : box18909_7_gram109_left.bind (run row18909Orientation.signs 19 0x6593619321536392213032106194649363929253639021303210215360929051925353914391) = box18909_7_gram110_run0 :=
  box18909_7_gram110_run0_eq

private def box18909_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram110_run0 0 0 5 9 (43344030988856) false).map Grid.toRows)
private def box18909_7_gram110_left : Option (Grid 12) := box18909_7_gram110_leftRows.map Grid.ofRows
private theorem box18909_7_gram110_left_eq : splitChild? row18909Orientation.signs box18909_7_gram110_run0 0 0 5 9 (43344030988856) false = box18909_7_gram110_left := by decide +kernel

private def box18909_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram110_run0 0 0 5 9 (43344030988856) true).map Grid.toRows)
private def box18909_7_gram110_right : Option (Grid 12) := box18909_7_gram110_rightRows.map Grid.ofRows
private theorem box18909_7_gram110_right_eq : splitChild? row18909Orientation.signs box18909_7_gram110_run0 0 0 5 9 (43344030988856) true = box18909_7_gram110_right := by decide +kernel

private def box18909_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram110_left.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193925363526591539121303210))).map Grid.toRows)
private def box18909_7_gram111_run0 : Option (Grid 12) := box18909_7_gram111_run0Rows.map Grid.ofRows
private theorem box18909_7_gram111_run0_eq : (box18909_7_gram110_left.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193925363526591539121303210)) = box18909_7_gram111_run0 := by decide +kernel

private theorem box18909_7_gram111_run : box18909_7_gram110_left.bind (run row18909Orientation.signs 14 0x65326591639132102196619464936193925363526591539121303210) = box18909_7_gram111_run0 :=
  box18909_7_gram111_run0_eq

def box18909_7_gram111 : Tree 12 := .close 14 0x65326591639132102196619464936193925363526591539121303210
private theorem box18909_7_gram111_checked : box18909_7_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram111_run (by decide +kernel)

private def box18909_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram110_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464536152653265916391659392535491))).map Grid.toRows)
private def box18909_7_gram112_run0 : Option (Grid 12) := box18909_7_gram112_run0Rows.map Grid.ofRows
private theorem box18909_7_gram112_run0_eq : (box18909_7_gram110_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464536152653265916391659392535491)) = box18909_7_gram112_run0 := by decide +kernel

private theorem box18909_7_gram112_run : box18909_7_gram110_right.bind (run row18909Orientation.signs 13 0x3120219661956594619464536152653265916391659392535491) = box18909_7_gram112_run0 :=
  box18909_7_gram112_run0_eq

def box18909_7_gram112 : Tree 12 := .close 13 0x3120219661956594619464536152653265916391659392535491
private theorem box18909_7_gram112_checked : box18909_7_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram112_run (by decide +kernel)

def box18909_7_gram110 : Tree 12 := .split 19 0x6593619321536392213032106194649363929253639021303210215360929051925353914391 5 9 (43344030988856) box18909_7_gram111 box18909_7_gram112
private theorem box18909_7_gram110_checked : box18909_7_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram109_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram110_run box18909_7_gram110_left_eq box18909_7_gram110_right_eq box18909_7_gram111_checked box18909_7_gram112_checked

private def box18909_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram109_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219661949174649372936193639263907495439571949253725360927591549153919351905195319031))).map Grid.toRows)
private def box18909_7_gram113_run0 : Option (Grid 12) := box18909_7_gram113_run0Rows.map Grid.ofRows
private theorem box18909_7_gram113_run0_eq : (box18909_7_gram109_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219661949174649372936193639263907495439571949253725360927591549153919351905195319031)) = box18909_7_gram113_run0 := by decide +kernel

private theorem box18909_7_gram113_run : box18909_7_gram109_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219661949174649372936193639263907495439571949253725360927591549153919351905195319031) = box18909_7_gram113_run0 :=
  box18909_7_gram113_run0_eq

def box18909_7_gram113 : Tree 12 := .close 26 0x76317621632121303210219661949174649372936193639263907495439571949253725360927591549153919351905195319031
private theorem box18909_7_gram113_checked : box18909_7_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram113_run (by decide +kernel)

def box18909_7_gram109 : Tree 12 := .split 2 0x43959253 1 9 (108506929947605) box18909_7_gram110 box18909_7_gram113
private theorem box18909_7_gram109_checked : box18909_7_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram105_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram109_run box18909_7_gram109_left_eq box18909_7_gram109_right_eq box18909_7_gram110_checked box18909_7_gram113_checked

def box18909_7_gram105 : Tree 12 := .split 4 0x9174749575915491 3 9 (-51068460183342) box18909_7_gram106 box18909_7_gram109
private theorem box18909_7_gram105_checked : box18909_7_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram101_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram105_run box18909_7_gram105_left_eq box18909_7_gram105_right_eq box18909_7_gram106_checked box18909_7_gram109_checked

def box18909_7_gram101 : Tree 12 := .split 2 0x91749351 5 9 (27445641140480) box18909_7_gram102 box18909_7_gram105
theorem box18909_7_gram101_checked : box18909_7_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram101_run box18909_7_gram101_left_eq box18909_7_gram101_right_eq box18909_7_gram102_checked box18909_7_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
