module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram163_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_29_gram164_run0 : Option (Grid 12) := box30328_29_gram164_run0Rows.map Grid.ofRows
private theorem box30328_29_gram164_run0_eq : (box30328_29_gram163_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_29_gram164_run0 := by decide +kernel

private theorem box30328_29_gram164_run : box30328_29_gram163_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_29_gram164_run0 :=
  box30328_29_gram164_run0_eq

private def box30328_29_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram164_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram164_left : Option (Grid 12) := box30328_29_gram164_leftRows.map Grid.ofRows
private theorem box30328_29_gram164_left_eq : splitChild? row30328Orientation.signs box30328_29_gram164_run0 0 0 0 5 (96827986068339) false = box30328_29_gram164_left := by decide +kernel

private def box30328_29_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram164_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram164_right : Option (Grid 12) := box30328_29_gram164_rightRows.map Grid.ofRows
private theorem box30328_29_gram164_right_eq : splitChild? row30328Orientation.signs box30328_29_gram164_run0 0 0 0 5 (96827986068339) true = box30328_29_gram164_right := by decide +kernel

private def box30328_29_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram164_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram165_run0 : Option (Grid 12) := box30328_29_gram165_run0Rows.map Grid.ofRows
private theorem box30328_29_gram165_run0_eq : (box30328_29_gram164_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram165_run0 := by decide +kernel

private theorem box30328_29_gram165_run : box30328_29_gram164_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram165_run0 :=
  box30328_29_gram165_run0_eq

private def box30328_29_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram165_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram165_left : Option (Grid 12) := box30328_29_gram165_leftRows.map Grid.ofRows
private theorem box30328_29_gram165_left_eq : splitChild? row30328Orientation.signs box30328_29_gram165_run0 0 0 0 7 (141828560338006) false = box30328_29_gram165_left := by decide +kernel

private def box30328_29_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram165_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram165_right : Option (Grid 12) := box30328_29_gram165_rightRows.map Grid.ofRows
private theorem box30328_29_gram165_right_eq : splitChild? row30328Orientation.signs box30328_29_gram165_run0 0 0 0 7 (141828560338006) true = box30328_29_gram165_right := by decide +kernel

private def box30328_29_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram165_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram166_run0 : Option (Grid 12) := box30328_29_gram166_run0Rows.map Grid.ofRows
private theorem box30328_29_gram166_run0_eq : (box30328_29_gram165_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram166_run0 := by decide +kernel

private theorem box30328_29_gram166_run : box30328_29_gram165_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_29_gram166_run0 :=
  box30328_29_gram166_run0_eq

private def box30328_29_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram166_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram166_left : Option (Grid 12) := box30328_29_gram166_leftRows.map Grid.ofRows
private theorem box30328_29_gram166_left_eq : splitChild? row30328Orientation.signs box30328_29_gram166_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram166_left := by decide +kernel

private def box30328_29_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram166_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram166_right : Option (Grid 12) := box30328_29_gram166_rightRows.map Grid.ofRows
private theorem box30328_29_gram166_right_eq : splitChild? row30328Orientation.signs box30328_29_gram166_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram166_right := by decide +kernel

private def box30328_29_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram166_left.bind (run row30328Orientation.signs 32 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b21080b672b5b07386538053b052605265b0b3a032a05320b21063b853b7b073a372b3a032a08650b073b3a26572a3726372a0726072b052327072b5b2a5ba75b275))).map Grid.toRows)
private def box30328_29_gram167_run0 : Option (Grid 12) := box30328_29_gram167_run0Rows.map Grid.ofRows
private theorem box30328_29_gram167_run0_eq : (box30328_29_gram166_left.bind (run row30328Orientation.signs 32 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b21080b672b5b07386538053b052605265b0b3a032a05320b21063b853b7b073a372b3a032a08650b073b3a26572a3726372a0726072b052327072b5b2a5ba75b275)) = box30328_29_gram167_run0 := by decide +kernel

private def box30328_29_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram167_run0.bind (run row30328Orientation.signs 32 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b210))).map Grid.toRows)
private def box30328_29_gram167_run32 : Option (Grid 12) := box30328_29_gram167_run32Rows.map Grid.ofRows
private theorem box30328_29_gram167_run32_eq : (box30328_29_gram167_run0.bind (run row30328Orientation.signs 32 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b210)) = box30328_29_gram167_run32 := by decide +kernel

private def box30328_29_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram167_run32.bind (run row30328Orientation.signs 5 0x63203276607363727260))).map Grid.toRows)
private def box30328_29_gram167_run64 : Option (Grid 12) := box30328_29_gram167_run64Rows.map Grid.ofRows
private theorem box30328_29_gram167_run64_eq : (box30328_29_gram167_run32.bind (run row30328Orientation.signs 5 0x63203276607363727260)) = box30328_29_gram167_run64 := by decide +kernel

private theorem box30328_29_gram167_run : box30328_29_gram166_left.bind (run row30328Orientation.signs 69 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b21080b672b5b07386538053b052605265b0b3a032a05320b21063b853b7b073a372b3a032a08650b073b3a26572a3726372a0726072b052327072b5b2a5ba75b275) = box30328_29_gram167_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b21080b672b5b07386538053b052605265b0b3a032a05320b21063b853b7b073a372b3a032a08650b073b3a26572a3726372a0726072b052327072b5b2a5ba75b275 box30328_29_gram167_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b210 box30328_29_gram167_run32_eq (box30328_29_gram167_run64_eq))

def box30328_29_gram167 : Tree 12 := .close 69 0x63203276607363727260762063203210317671a560737163a172617260727620632061206073716363726072615232a063b872b571a5a372a07286b065b0a1b0b3a0327086503120b21080b672b5b07386538053b052605265b0b3a032a05320b21063b853b7b073a372b3a032a08650b073b3a26572a3726372a0726072b052327072b5b2a5ba75b275
private theorem box30328_29_gram167_checked : box30328_29_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram167_run (by decide +kernel)

private def box30328_29_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram166_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75))).map Grid.toRows)
private def box30328_29_gram168_run0 : Option (Grid 12) := box30328_29_gram168_run0Rows.map Grid.ofRows
private theorem box30328_29_gram168_run0_eq : (box30328_29_gram166_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75)) = box30328_29_gram168_run0 := by decide +kernel

private theorem box30328_29_gram168_run : box30328_29_gram166_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75) = box30328_29_gram168_run0 :=
  box30328_29_gram168_run0_eq

private def box30328_29_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram168_run0 0 0 0 5 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram168_left : Option (Grid 12) := box30328_29_gram168_leftRows.map Grid.ofRows
private theorem box30328_29_gram168_left_eq : splitChild? row30328Orientation.signs box30328_29_gram168_run0 0 0 0 5 (85577842500922) false = box30328_29_gram168_left := by decide +kernel

private def box30328_29_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram168_run0 0 0 0 5 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram168_right : Option (Grid 12) := box30328_29_gram168_rightRows.map Grid.ofRows
private theorem box30328_29_gram168_right_eq : splitChild? row30328Orientation.signs box30328_29_gram168_run0 0 0 0 5 (85577842500922) true = box30328_29_gram168_right := by decide +kernel

private def box30328_29_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram168_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram169_run0 : Option (Grid 12) := box30328_29_gram169_run0Rows.map Grid.ofRows
private theorem box30328_29_gram169_run0_eq : (box30328_29_gram168_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram169_run0 := by decide +kernel

private theorem box30328_29_gram169_run : box30328_29_gram168_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram169_run0 :=
  box30328_29_gram169_run0_eq

private def box30328_29_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram169_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram169_left : Option (Grid 12) := box30328_29_gram169_leftRows.map Grid.ofRows
private theorem box30328_29_gram169_left_eq : splitChild? row30328Orientation.signs box30328_29_gram169_run0 0 0 0 7 (130578416770589) false = box30328_29_gram169_left := by decide +kernel

private def box30328_29_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram169_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram169_right : Option (Grid 12) := box30328_29_gram169_rightRows.map Grid.ofRows
private theorem box30328_29_gram169_right_eq : splitChild? row30328Orientation.signs box30328_29_gram169_run0 0 0 0 7 (130578416770589) true = box30328_29_gram169_right := by decide +kernel

private def box30328_29_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram169_left.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073a072b3a072a0b0a5b073a372a07232707250))).map Grid.toRows)
private def box30328_29_gram170_run0 : Option (Grid 12) := box30328_29_gram170_run0Rows.map Grid.ofRows
private theorem box30328_29_gram170_run0_eq : (box30328_29_gram169_left.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073a072b3a072a0b0a5b073a372a07232707250)) = box30328_29_gram170_run0 := by decide +kernel

private theorem box30328_29_gram170_run : box30328_29_gram169_left.bind (run row30328Orientation.signs 13 0xb0a5b075a075b073a072b3a072a0b0a5b073a372a07232707250) = box30328_29_gram170_run0 :=
  box30328_29_gram170_run0_eq

def box30328_29_gram170 : Tree 12 := .close 13 0xb0a5b075a075b073a072b3a072a0b0a5b073a372a07232707250
private theorem box30328_29_gram170_checked : box30328_29_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram170_run (by decide +kernel)

private def box30328_29_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram169_right.bind (run row30328Orientation.signs 20 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a072327072507230))).map Grid.toRows)
private def box30328_29_gram171_run0 : Option (Grid 12) := box30328_29_gram171_run0Rows.map Grid.ofRows
private theorem box30328_29_gram171_run0_eq : (box30328_29_gram169_right.bind (run row30328Orientation.signs 20 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a072327072507230)) = box30328_29_gram171_run0 := by decide +kernel

private theorem box30328_29_gram171_run : box30328_29_gram169_right.bind (run row30328Orientation.signs 20 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a072327072507230) = box30328_29_gram171_run0 :=
  box30328_29_gram171_run0_eq

def box30328_29_gram171 : Tree 12 := .close 20 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a072327072507230
private theorem box30328_29_gram171_checked : box30328_29_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram171_run (by decide +kernel)

def box30328_29_gram169 : Tree 12 := .split 1 0x2150 0 7 (130578416770589) box30328_29_gram170 box30328_29_gram171
private theorem box30328_29_gram169_checked : box30328_29_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram169_run box30328_29_gram169_left_eq box30328_29_gram169_right_eq box30328_29_gram170_checked box30328_29_gram171_checked

private def box30328_29_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram168_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_29_gram172_run0 : Option (Grid 12) := box30328_29_gram172_run0Rows.map Grid.ofRows
private theorem box30328_29_gram172_run0_eq : (box30328_29_gram168_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_29_gram172_run0 := by decide +kernel

private theorem box30328_29_gram172_run : box30328_29_gram168_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_29_gram172_run0 :=
  box30328_29_gram172_run0_eq

private def box30328_29_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram172_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram172_left : Option (Grid 12) := box30328_29_gram172_leftRows.map Grid.ofRows
private theorem box30328_29_gram172_left_eq : splitChild? row30328Orientation.signs box30328_29_gram172_run0 0 0 0 7 (130578416770589) false = box30328_29_gram172_left := by decide +kernel

private def box30328_29_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram172_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram172_right : Option (Grid 12) := box30328_29_gram172_rightRows.map Grid.ofRows
private theorem box30328_29_gram172_right_eq : splitChild? row30328Orientation.signs box30328_29_gram172_run0 0 0 0 7 (130578416770589) true = box30328_29_gram172_right := by decide +kernel

private def box30328_29_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram172_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b782b680b6b07386538053b05265b0b3a06370532071203120b21063b853b771a5b073a372a0726072b3a072a086508230a120b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_29_gram173_run0 : Option (Grid 12) := box30328_29_gram173_run0Rows.map Grid.ofRows
private theorem box30328_29_gram173_run0_eq : (box30328_29_gram172_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b782b680b6b07386538053b05265b0b3a06370532071203120b21063b853b771a5b073a372a0726072b3a072a086508230a120b0736572a372a072607232707250)) = box30328_29_gram173_run0 := by decide +kernel

private def box30328_29_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram173_run0.bind (run row30328Orientation.signs 21 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b7))).map Grid.toRows)
private def box30328_29_gram173_run32 : Option (Grid 12) := box30328_29_gram173_run32Rows.map Grid.ofRows
private theorem box30328_29_gram173_run32_eq : (box30328_29_gram173_run0.bind (run row30328Orientation.signs 21 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b7)) = box30328_29_gram173_run32 := by decide +kernel

private theorem box30328_29_gram173_run : box30328_29_gram172_left.bind (run row30328Orientation.signs 53 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b782b680b6b07386538053b05265b0b3a06370532071203120b21063b853b771a5b073a372a0726072b3a072a086508230a120b0736572a372a072607232707250) = box30328_29_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b782b680b6b07386538053b05265b0b3a06370532071203120b21063b853b771a5b073a372a0726072b3a072a086508230a120b0736572a372a072607232707250 box30328_29_gram173_run0_eq (box30328_29_gram173_run32_eq)

def box30328_29_gram173 : Tree 12 := .close 53 0x865363727632853265325320321063b853b7827672b5873286b0b3a0b250315087305310321053b731b782b680b6b07386538053b05265b0b3a06370532071203120b21063b853b771a5b073a372a0726072b3a072a086508230a120b0736572a372a072607232707250
private theorem box30328_29_gram173_checked : box30328_29_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram173_run (by decide +kernel)

private def box30328_29_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram172_right.bind (run row30328Orientation.signs 32 0x763063b860b880b68653805363726072b052605265b072a0b2505320b210321063b853b731b771a5b073b3a08650a12071203120b2a7b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_29_gram174_run0 : Option (Grid 12) := box30328_29_gram174_run0Rows.map Grid.ofRows
private theorem box30328_29_gram174_run0_eq : (box30328_29_gram172_right.bind (run row30328Orientation.signs 32 0x763063b860b880b68653805363726072b052605265b072a0b2505320b210321063b853b731b771a5b073b3a08650a12071203120b2a7b073a0738073b3a26572a372a0726072327072507230)) = box30328_29_gram174_run0 := by decide +kernel

private def box30328_29_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram174_run0.bind (run row30328Orientation.signs 6 0x763063b860b880b686538053))).map Grid.toRows)
private def box30328_29_gram174_run32 : Option (Grid 12) := box30328_29_gram174_run32Rows.map Grid.ofRows
private theorem box30328_29_gram174_run32_eq : (box30328_29_gram174_run0.bind (run row30328Orientation.signs 6 0x763063b860b880b686538053)) = box30328_29_gram174_run32 := by decide +kernel

private theorem box30328_29_gram174_run : box30328_29_gram172_right.bind (run row30328Orientation.signs 38 0x763063b860b880b68653805363726072b052605265b072a0b2505320b210321063b853b731b771a5b073b3a08650a12071203120b2a7b073a0738073b3a26572a372a0726072327072507230) = box30328_29_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x763063b860b880b68653805363726072b052605265b072a0b2505320b210321063b853b731b771a5b073b3a08650a12071203120b2a7b073a0738073b3a26572a372a0726072327072507230 box30328_29_gram174_run0_eq (box30328_29_gram174_run32_eq)

def box30328_29_gram174 : Tree 12 := .close 38 0x763063b860b880b68653805363726072b052605265b072a0b2505320b210321063b853b731b771a5b073b3a08650a12071203120b2a7b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_29_gram174_checked : box30328_29_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram174_run (by decide +kernel)

def box30328_29_gram172 : Tree 12 := .split 2 0xb0522150 0 7 (130578416770589) box30328_29_gram173 box30328_29_gram174
private theorem box30328_29_gram172_checked : box30328_29_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram172_run box30328_29_gram172_left_eq box30328_29_gram172_right_eq box30328_29_gram173_checked box30328_29_gram174_checked

def box30328_29_gram168 : Tree 12 := .split 5 0xb3a7a372b2a7b2a5ba75 0 5 (85577842500922) box30328_29_gram169 box30328_29_gram172
private theorem box30328_29_gram168_checked : box30328_29_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram168_run box30328_29_gram168_left_eq box30328_29_gram168_right_eq box30328_29_gram169_checked box30328_29_gram172_checked

def box30328_29_gram166 : Tree 12 := .split 2 0x63723270 5 7 (-189358586733260) box30328_29_gram167 box30328_29_gram168
private theorem box30328_29_gram166_checked : box30328_29_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram166_run box30328_29_gram166_left_eq box30328_29_gram166_right_eq box30328_29_gram167_checked box30328_29_gram168_checked

private def box30328_29_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram165_right.bind (run row30328Orientation.signs 32 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732b3a032707260873076206520632053b782b680b66073b052b21063b8b073b3a08650b073b3a2b05260528230b2a7a0738073ba726572a3726372a07232707230))).map Grid.toRows)
private def box30328_29_gram175_run0 : Option (Grid 12) := box30328_29_gram175_run0Rows.map Grid.ofRows
private theorem box30328_29_gram175_run0_eq : (box30328_29_gram165_right.bind (run row30328Orientation.signs 32 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732b3a032707260873076206520632053b782b680b66073b052b21063b8b073b3a08650b073b3a2b05260528230b2a7a0738073ba726572a3726372a07232707230)) = box30328_29_gram175_run0 := by decide +kernel

private def box30328_29_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram175_run0.bind (run row30328Orientation.signs 20 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732))).map Grid.toRows)
private def box30328_29_gram175_run32 : Option (Grid 12) := box30328_29_gram175_run32Rows.map Grid.ofRows
private theorem box30328_29_gram175_run32_eq : (box30328_29_gram175_run0.bind (run row30328Orientation.signs 20 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732)) = box30328_29_gram175_run32 := by decide +kernel

private theorem box30328_29_gram175_run : box30328_29_gram165_right.bind (run row30328Orientation.signs 52 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732b3a032707260873076206520632053b782b680b66073b052b21063b8b073b3a08650b073b3a2b05260528230b2a7a0738073ba726572a3726372a07232707230) = box30328_29_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732b3a032707260873076206520632053b782b680b66073b052b21063b8b073b3a08650b073b3a2b05260528230b2a7a0738073ba726572a3726372a07232707230 box30328_29_gram175_run0_eq (box30328_29_gram175_run32_eq)

def box30328_29_gram175 : Tree 12 := .close 52 0x3120321032763176615265b0726071607630312063b8b387b0736073865363725372615260528732b3a032707260873076206520632053b782b680b66073b052b21063b8b073b3a08650b073b3a2b05260528230b2a7a0738073ba726572a3726372a07232707230
private theorem box30328_29_gram175_checked : box30328_29_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram175_run (by decide +kernel)

def box30328_29_gram165 : Tree 12 := .split 1 0x2150 0 7 (141828560338006) box30328_29_gram166 box30328_29_gram175
private theorem box30328_29_gram165_checked : box30328_29_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram164_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram165_run box30328_29_gram165_left_eq box30328_29_gram165_right_eq box30328_29_gram166_checked box30328_29_gram175_checked

private theorem box30328_29_gram176_run : box30328_29_gram164_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram164_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram164_right

private def box30328_29_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram164_right 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram176_left : Option (Grid 12) := box30328_29_gram176_leftRows.map Grid.ofRows
private theorem box30328_29_gram176_left_eq : splitChild? row30328Orientation.signs box30328_29_gram164_right 0 0 0 7 (141828560338006) false = box30328_29_gram176_left := by decide +kernel

private def box30328_29_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram164_right 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram176_right : Option (Grid 12) := box30328_29_gram176_rightRows.map Grid.ofRows
private theorem box30328_29_gram176_right_eq : splitChild? row30328Orientation.signs box30328_29_gram164_right 0 0 0 7 (141828560338006) true = box30328_29_gram176_right := by decide +kernel

private theorem box30328_29_gram177_run : box30328_29_gram176_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram176_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram176_left

private def box30328_29_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram176_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram177_left : Option (Grid 12) := box30328_29_gram177_leftRows.map Grid.ofRows
private theorem box30328_29_gram177_left_eq : splitChild? row30328Orientation.signs box30328_29_gram176_left 0 0 5 7 (-189358586733260) false = box30328_29_gram177_left := by decide +kernel

private def box30328_29_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram176_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram177_right : Option (Grid 12) := box30328_29_gram177_rightRows.map Grid.ofRows
private theorem box30328_29_gram177_right_eq : splitChild? row30328Orientation.signs box30328_29_gram176_left 0 0 5 7 (-189358586733260) true = box30328_29_gram177_right := by decide +kernel

private def box30328_29_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram177_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b8607386535372637063b88653605265b032a063b853b7b073a3725372b3a032a063708650b073a3726372a072b05260523270b3a772b5b2a5ba75b2756572a37232707250))).map Grid.toRows)
private def box30328_29_gram178_run0 : Option (Grid 12) := box30328_29_gram178_run0Rows.map Grid.ofRows
private theorem box30328_29_gram178_run0_eq : (box30328_29_gram177_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b8607386535372637063b88653605265b032a063b853b7b073a3725372b3a032a063708650b073a3726372a072b05260523270b3a772b5b2a5ba75b2756572a37232707250)) = box30328_29_gram178_run0 := by decide +kernel

private def box30328_29_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram178_run0.bind (run row30328Orientation.signs 16 0x207672b5b265607370637630652063b86073865363707630652063b860738653))).map Grid.toRows)
private def box30328_29_gram178_run32 : Option (Grid 12) := box30328_29_gram178_run32Rows.map Grid.ofRows
private theorem box30328_29_gram178_run32_eq : (box30328_29_gram178_run0.bind (run row30328Orientation.signs 16 0x207672b5b265607370637630652063b86073865363707630652063b860738653)) = box30328_29_gram178_run32 := by decide +kernel

private theorem box30328_29_gram178_run : box30328_29_gram177_left.bind (run row30328Orientation.signs 48 0x207672b5b265607370637630652063b86073865363707630652063b8607386535372637063b88653605265b032a063b853b7b073a3725372b3a032a063708650b073a3726372a072b05260523270b3a772b5b2a5ba75b2756572a37232707250) = box30328_29_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x207672b5b265607370637630652063b86073865363707630652063b8607386535372637063b88653605265b032a063b853b7b073a3725372b3a032a063708650b073a3726372a072b05260523270b3a772b5b2a5ba75b2756572a37232707250 box30328_29_gram178_run0_eq (box30328_29_gram178_run32_eq)

def box30328_29_gram178 : Tree 12 := .close 48 0x207672b5b265607370637630652063b86073865363707630652063b8607386535372637063b88653605265b032a063b853b7b073a3725372b3a032a063708650b073a3726372a072b05260523270b3a772b5b2a5ba75b2756572a37232707250
private theorem box30328_29_gram178_checked : box30328_29_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram178_run (by decide +kernel)

private def box30328_29_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram177_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram179_run0 : Option (Grid 12) := box30328_29_gram179_run0Rows.map Grid.ofRows
private theorem box30328_29_gram179_run0_eq : (box30328_29_gram177_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75)) = box30328_29_gram179_run0 := by decide +kernel

private theorem box30328_29_gram179_run : box30328_29_gram177_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75) = box30328_29_gram179_run0 :=
  box30328_29_gram179_run0_eq

private def box30328_29_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram179_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram179_left : Option (Grid 12) := box30328_29_gram179_leftRows.map Grid.ofRows
private theorem box30328_29_gram179_left_eq : splitChild? row30328Orientation.signs box30328_29_gram179_run0 0 0 0 5 (108078129635756) false = box30328_29_gram179_left := by decide +kernel

private def box30328_29_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram179_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram179_right : Option (Grid 12) := box30328_29_gram179_rightRows.map Grid.ofRows
private theorem box30328_29_gram179_right_eq : splitChild? row30328Orientation.signs box30328_29_gram179_run0 0 0 0 5 (108078129635756) true = box30328_29_gram179_right := by decide +kernel

private def box30328_29_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram179_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150))).map Grid.toRows)
private def box30328_29_gram180_run0 : Option (Grid 12) := box30328_29_gram180_run0Rows.map Grid.ofRows
private theorem box30328_29_gram180_run0_eq : (box30328_29_gram179_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150)) = box30328_29_gram180_run0 := by decide +kernel

private theorem box30328_29_gram180_run : box30328_29_gram179_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150) = box30328_29_gram180_run0 :=
  box30328_29_gram180_run0_eq

private def box30328_29_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram180_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram180_left : Option (Grid 12) := box30328_29_gram180_leftRows.map Grid.ofRows
private theorem box30328_29_gram180_left_eq : splitChild? row30328Orientation.signs box30328_29_gram180_run0 0 0 0 7 (130578416770589) false = box30328_29_gram180_left := by decide +kernel

private def box30328_29_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram180_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram180_right : Option (Grid 12) := box30328_29_gram180_rightRows.map Grid.ofRows
private theorem box30328_29_gram180_right_eq : splitChild? row30328Orientation.signs box30328_29_gram180_run0 0 0 0 7 (130578416770589) true = box30328_29_gram180_right := by decide +kernel

private def box30328_29_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram180_left.bind (run row30328Orientation.signs 32 0x658385636372763265325320321063b853b772b586536572637265b0b3708650b25031505320321053b731b772b5b073b05265b0b3a03120b21071a5b073a372a0726072b052b3a072a0a1207120b210b073a372a07232707250))).map Grid.toRows)
private def box30328_29_gram181_run0 : Option (Grid 12) := box30328_29_gram181_run0Rows.map Grid.ofRows
private theorem box30328_29_gram181_run0_eq : (box30328_29_gram180_left.bind (run row30328Orientation.signs 32 0x658385636372763265325320321063b853b772b586536572637265b0b3708650b25031505320321053b731b772b5b073b05265b0b3a03120b21071a5b073a372a0726072b052b3a072a0a1207120b210b073a372a07232707250)) = box30328_29_gram181_run0 := by decide +kernel

private def box30328_29_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram181_run0.bind (run row30328Orientation.signs 13 0x658385636372763265325320321063b853b772b5865365726372))).map Grid.toRows)
private def box30328_29_gram181_run32 : Option (Grid 12) := box30328_29_gram181_run32Rows.map Grid.ofRows
private theorem box30328_29_gram181_run32_eq : (box30328_29_gram181_run0.bind (run row30328Orientation.signs 13 0x658385636372763265325320321063b853b772b5865365726372)) = box30328_29_gram181_run32 := by decide +kernel

private theorem box30328_29_gram181_run : box30328_29_gram180_left.bind (run row30328Orientation.signs 45 0x658385636372763265325320321063b853b772b586536572637265b0b3708650b25031505320321053b731b772b5b073b05265b0b3a03120b21071a5b073a372a0726072b052b3a072a0a1207120b210b073a372a07232707250) = box30328_29_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x658385636372763265325320321063b853b772b586536572637265b0b3708650b25031505320321053b731b772b5b073b05265b0b3a03120b21071a5b073a372a0726072b052b3a072a0a1207120b210b073a372a07232707250 box30328_29_gram181_run0_eq (box30328_29_gram181_run32_eq)

def box30328_29_gram181 : Tree 12 := .close 45 0x658385636372763265325320321063b853b772b586536572637265b0b3708650b25031505320321053b731b772b5b073b05265b0b3a03120b21071a5b073a372a0726072b052b3a072a0a1207120b210b073a372a07232707250
private theorem box30328_29_gram181_checked : box30328_29_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram181_run (by decide +kernel)

private def box30328_29_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram180_right.bind (run row30328Orientation.signs 32 0x7632321063b886b0865031505320321053b731b780b671a5b0738053b052605265a0b3a086505320a12071203120b21053b7b3a7b2a7b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_29_gram182_run0 : Option (Grid 12) := box30328_29_gram182_run0Rows.map Grid.ofRows
private theorem box30328_29_gram182_run0_eq : (box30328_29_gram180_right.bind (run row30328Orientation.signs 32 0x7632321063b886b0865031505320321053b731b780b671a5b0738053b052605265a0b3a086505320a12071203120b21053b7b3a7b2a7b073a0738073b3a26572a372a0726072327072507230)) = box30328_29_gram182_run0 := by decide +kernel

private def box30328_29_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram182_run0.bind (run row30328Orientation.signs 6 0x7632321063b886b086503150))).map Grid.toRows)
private def box30328_29_gram182_run32 : Option (Grid 12) := box30328_29_gram182_run32Rows.map Grid.ofRows
private theorem box30328_29_gram182_run32_eq : (box30328_29_gram182_run0.bind (run row30328Orientation.signs 6 0x7632321063b886b086503150)) = box30328_29_gram182_run32 := by decide +kernel

private theorem box30328_29_gram182_run : box30328_29_gram180_right.bind (run row30328Orientation.signs 38 0x7632321063b886b0865031505320321053b731b780b671a5b0738053b052605265a0b3a086505320a12071203120b21053b7b3a7b2a7b073a0738073b3a26572a372a0726072327072507230) = box30328_29_gram182_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7632321063b886b0865031505320321053b731b780b671a5b0738053b052605265a0b3a086505320a12071203120b21053b7b3a7b2a7b073a0738073b3a26572a372a0726072327072507230 box30328_29_gram182_run0_eq (box30328_29_gram182_run32_eq)

def box30328_29_gram182 : Tree 12 := .close 38 0x7632321063b886b0865031505320321053b731b780b671a5b0738053b052605265a0b3a086505320a12071203120b21053b7b3a7b2a7b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_29_gram182_checked : box30328_29_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram182_run (by decide +kernel)

def box30328_29_gram180 : Tree 12 := .split 5 0xb3a0b073b3a0b0522150 0 7 (130578416770589) box30328_29_gram181 box30328_29_gram182
private theorem box30328_29_gram180_checked : box30328_29_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram180_run box30328_29_gram180_left_eq box30328_29_gram180_right_eq box30328_29_gram181_checked box30328_29_gram182_checked

private def box30328_29_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram179_right.bind (run row30328Orientation.signs 22 0xb073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a03120b0a5a372a072b052327072502150))).map Grid.toRows)
private def box30328_29_gram183_run0 : Option (Grid 12) := box30328_29_gram183_run0Rows.map Grid.ofRows
private theorem box30328_29_gram183_run0_eq : (box30328_29_gram179_right.bind (run row30328Orientation.signs 22 0xb073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a03120b0a5a372a072b052327072502150)) = box30328_29_gram183_run0 := by decide +kernel

private theorem box30328_29_gram183_run : box30328_29_gram179_right.bind (run row30328Orientation.signs 22 0xb073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a03120b0a5a372a072b052327072502150) = box30328_29_gram183_run0 :=
  box30328_29_gram183_run0_eq

private def box30328_29_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram183_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram183_left : Option (Grid 12) := box30328_29_gram183_leftRows.map Grid.ofRows
private theorem box30328_29_gram183_left_eq : splitChild? row30328Orientation.signs box30328_29_gram183_run0 0 0 0 7 (130578416770589) false = box30328_29_gram183_left := by decide +kernel

private def box30328_29_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram183_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram183_right : Option (Grid 12) := box30328_29_gram183_rightRows.map Grid.ofRows
private theorem box30328_29_gram183_right_eq : splitChild? row30328Orientation.signs box30328_29_gram183_run0 0 0 0 7 (130578416770589) true = box30328_29_gram183_right := by decide +kernel

private def box30328_29_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram183_left.bind (run row30328Orientation.signs 32 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320321053b731b772b5b073b052605265b0b3a0b210b0736572a372b0526052b3a072a032a0b21071a5b0736572a372a172a072b052a132b3a0327072507120b210))).map Grid.toRows)
private def box30328_29_gram184_run0 : Option (Grid 12) := box30328_29_gram184_run0Rows.map Grid.ofRows
private theorem box30328_29_gram184_run0_eq : (box30328_29_gram183_left.bind (run row30328Orientation.signs 32 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320321053b731b772b5b073b052605265b0b3a0b210b0736572a372b0526052b3a072a032a0b21071a5b0736572a372a172a072b052a132b3a0327072507120b210)) = box30328_29_gram184_run0 := by decide +kernel

private def box30328_29_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram184_run0.bind (run row30328Orientation.signs 32 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320))).map Grid.toRows)
private def box30328_29_gram184_run32 : Option (Grid 12) := box30328_29_gram184_run32Rows.map Grid.ofRows
private theorem box30328_29_gram184_run32_eq : (box30328_29_gram184_run0.bind (run row30328Orientation.signs 32 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320)) = box30328_29_gram184_run32 := by decide +kernel

private def box30328_29_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram184_run32.bind (run row30328Orientation.signs 8 0x65838563538263728532327072607620))).map Grid.toRows)
private def box30328_29_gram184_run64 : Option (Grid 12) := box30328_29_gram184_run64Rows.map Grid.ofRows
private theorem box30328_29_gram184_run64_eq : (box30328_29_gram184_run32.bind (run row30328Orientation.signs 8 0x65838563538263728532327072607620)) = box30328_29_gram184_run64 := by decide +kernel

private theorem box30328_29_gram184_run : box30328_29_gram183_left.bind (run row30328Orientation.signs 72 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320321053b731b772b5b073b052605265b0b3a0b210b0736572a372b0526052b3a072a032a0b21071a5b0736572a372a172a072b052a132b3a0327072507120b210) = box30328_29_gram184_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320321053b731b772b5b073b052605265b0b3a0b210b0736572a372b0526052b3a072a032a0b21071a5b0736572a372a172a072b052a132b3a0327072507120b210 box30328_29_gram184_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320 box30328_29_gram184_run32_eq (box30328_29_gram184_run64_eq))

def box30328_29_gram184 : Tree 12 := .close 72 0x6583856353826372853232707260762065208276607372638653873276325320321063b882b631a586538253a3726372607265b082305320321063b872b531a580738753a372a17260728650b2505320321053b731b772b5b073b052605265b0b3a0b210b0736572a372b0526052b3a072a032a0b21071a5b0736572a372a172a072b052a132b3a0327072507120b210
private theorem box30328_29_gram184_checked : box30328_29_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram184_run (by decide +kernel)

private def box30328_29_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram183_right.bind (run row30328Orientation.signs 20 0x763063b8865365b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230))).map Grid.toRows)
private def box30328_29_gram185_run0 : Option (Grid 12) := box30328_29_gram185_run0Rows.map Grid.ofRows
private theorem box30328_29_gram185_run0_eq : (box30328_29_gram183_right.bind (run row30328Orientation.signs 20 0x763063b8865365b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230)) = box30328_29_gram185_run0 := by decide +kernel

private theorem box30328_29_gram185_run : box30328_29_gram183_right.bind (run row30328Orientation.signs 20 0x763063b8865365b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230) = box30328_29_gram185_run0 :=
  box30328_29_gram185_run0_eq

def box30328_29_gram185 : Tree 12 := .close 20 0x763063b8865365b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230
private theorem box30328_29_gram185_checked : box30328_29_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram183_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram185_run (by decide +kernel)

def box30328_29_gram183 : Tree 12 := .split 22 0xb073b052b3a0b210b073b3a0b052b210b073b3a0b073b3a0b073b3a03120b0a5a372a072b052327072502150 0 7 (130578416770589) box30328_29_gram184 box30328_29_gram185
private theorem box30328_29_gram183_checked : box30328_29_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram183_run box30328_29_gram183_left_eq box30328_29_gram183_right_eq box30328_29_gram184_checked box30328_29_gram185_checked

def box30328_29_gram179 : Tree 12 := .split 8 0xa372a0723270b2a772b5b2a5b0a5ba75 0 5 (108078129635756) box30328_29_gram180 box30328_29_gram183
private theorem box30328_29_gram179_checked : box30328_29_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram177_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram179_run box30328_29_gram179_left_eq box30328_29_gram179_right_eq box30328_29_gram180_checked box30328_29_gram183_checked

def box30328_29_gram177 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram178 box30328_29_gram179
private theorem box30328_29_gram177_checked : box30328_29_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram176_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram177_run box30328_29_gram177_left_eq box30328_29_gram177_right_eq box30328_29_gram178_checked box30328_29_gram179_checked

private def box30328_29_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram176_right.bind (run row30328Orientation.signs 27 0x706363b8605265a0b3a063a0865063b880b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_29_gram186_run0 : Option (Grid 12) := box30328_29_gram186_run0Rows.map Grid.ofRows
private theorem box30328_29_gram186_run0_eq : (box30328_29_gram176_right.bind (run row30328Orientation.signs 27 0x706363b8605265a0b3a063a0865063b880b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a372a0726072327072507230)) = box30328_29_gram186_run0 := by decide +kernel

private theorem box30328_29_gram186_run : box30328_29_gram176_right.bind (run row30328Orientation.signs 27 0x706363b8605265a0b3a063a0865063b880b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a372a0726072327072507230) = box30328_29_gram186_run0 :=
  box30328_29_gram186_run0_eq

def box30328_29_gram186 : Tree 12 := .close 27 0x706363b8605265a0b3a063a0865063b880b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_29_gram186_checked : box30328_29_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram186_run (by decide +kernel)

def box30328_29_gram176 : Tree 12 := .split 0 0x0 0 7 (141828560338006) box30328_29_gram177 box30328_29_gram186
private theorem box30328_29_gram176_checked : box30328_29_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram176_run box30328_29_gram176_left_eq box30328_29_gram176_right_eq box30328_29_gram177_checked box30328_29_gram186_checked

def box30328_29_gram164 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (96827986068339) box30328_29_gram165 box30328_29_gram176
theorem box30328_29_gram164_checked : box30328_29_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram164_run box30328_29_gram164_left_eq box30328_29_gram164_right_eq box30328_29_gram165_checked box30328_29_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
