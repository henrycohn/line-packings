module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_14_gram138_run : box18909_14_gram112_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram112_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram112_right

private def box18909_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram112_right 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram138_left : Option (Grid 12) := box18909_14_gram138_leftRows.map Grid.ofRows
private theorem box18909_14_gram138_left_eq : splitChild? row18909Orientation.signs box18909_14_gram112_right 0 0 1 9 (57458644422568) false = box18909_14_gram138_left := by decide +kernel

private def box18909_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram112_right 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram138_right : Option (Grid 12) := box18909_14_gram138_rightRows.map Grid.ofRows
private theorem box18909_14_gram138_right_eq : splitChild? row18909Orientation.signs box18909_14_gram112_right 0 0 1 9 (57458644422568) true = box18909_14_gram138_right := by decide +kernel

private def box18909_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram138_left.bind (run row18909Orientation.signs 19 0x6193765321536392923163904380213032102153609292519051923121303210619421535391))).map Grid.toRows)
private def box18909_14_gram139_run0 : Option (Grid 12) := box18909_14_gram139_run0Rows.map Grid.ofRows
private theorem box18909_14_gram139_run0_eq : (box18909_14_gram138_left.bind (run row18909Orientation.signs 19 0x6193765321536392923163904380213032102153609292519051923121303210619421535391)) = box18909_14_gram139_run0 := by decide +kernel

private theorem box18909_14_gram139_run : box18909_14_gram138_left.bind (run row18909Orientation.signs 19 0x6193765321536392923163904380213032102153609292519051923121303210619421535391) = box18909_14_gram139_run0 :=
  box18909_14_gram139_run0_eq

private def box18909_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram139_run0 0 0 3 9 (-47098620125983) false).map Grid.toRows)
private def box18909_14_gram139_left : Option (Grid 12) := box18909_14_gram139_leftRows.map Grid.ofRows
private theorem box18909_14_gram139_left_eq : splitChild? row18909Orientation.signs box18909_14_gram139_run0 0 0 3 9 (-47098620125983) false = box18909_14_gram139_left := by decide +kernel

private def box18909_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram139_run0 0 0 3 9 (-47098620125983) true).map Grid.toRows)
private def box18909_14_gram139_right : Option (Grid 12) := box18909_14_gram139_rightRows.map Grid.ofRows
private theorem box18909_14_gram139_right_eq : splitChild? row18909Orientation.signs box18909_14_gram139_run0 0 0 3 9 (-47098620125983) true = box18909_14_gram139_right := by decide +kernel

private def box18909_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram139_left.bind (run row18909Orientation.signs 2 0x72937291))).map Grid.toRows)
private def box18909_14_gram140_run0 : Option (Grid 12) := box18909_14_gram140_run0Rows.map Grid.ofRows
private theorem box18909_14_gram140_run0_eq : (box18909_14_gram139_left.bind (run row18909Orientation.signs 2 0x72937291)) = box18909_14_gram140_run0 := by decide +kernel

private theorem box18909_14_gram140_run : box18909_14_gram139_left.bind (run row18909Orientation.signs 2 0x72937291) = box18909_14_gram140_run0 :=
  box18909_14_gram140_run0_eq

private def box18909_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram140_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram140_left : Option (Grid 12) := box18909_14_gram140_leftRows.map Grid.ofRows
private theorem box18909_14_gram140_left_eq : splitChild? row18909Orientation.signs box18909_14_gram140_run0 0 0 5 9 (54390830865356) false = box18909_14_gram140_left := by decide +kernel

private def box18909_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram140_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram140_right : Option (Grid 12) := box18909_14_gram140_rightRows.map Grid.ofRows
private theorem box18909_14_gram140_right_eq : splitChild? row18909Orientation.signs box18909_14_gram140_run0 0 0 5 9 (54390830865356) true = box18909_14_gram140_right := by decide +kernel

private def box18909_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram140_left.bind (run row18909Orientation.signs 13 0x9231213061727691425132104296649321536172769154915391))).map Grid.toRows)
private def box18909_14_gram141_run0 : Option (Grid 12) := box18909_14_gram141_run0Rows.map Grid.ofRows
private theorem box18909_14_gram141_run0_eq : (box18909_14_gram140_left.bind (run row18909Orientation.signs 13 0x9231213061727691425132104296649321536172769154915391)) = box18909_14_gram141_run0 := by decide +kernel

private theorem box18909_14_gram141_run : box18909_14_gram140_left.bind (run row18909Orientation.signs 13 0x9231213061727691425132104296649321536172769154915391) = box18909_14_gram141_run0 :=
  box18909_14_gram141_run0_eq

private def box18909_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram141_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram141_left : Option (Grid 12) := box18909_14_gram141_leftRows.map Grid.ofRows
private theorem box18909_14_gram141_left_eq : splitChild? row18909Orientation.signs box18909_14_gram141_run0 0 0 1 9 (43118503340639) false = box18909_14_gram141_left := by decide +kernel

private def box18909_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram141_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram141_right : Option (Grid 12) := box18909_14_gram141_rightRows.map Grid.ofRows
private theorem box18909_14_gram141_right_eq : splitChild? row18909Orientation.signs box18909_14_gram141_run0 0 0 1 9 (43118503340639) true = box18909_14_gram141_right := by decide +kernel

private def box18909_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram141_left.bind (run row18909Orientation.signs 13 0x9532329192519231932153212130321021959532329192519231))).map Grid.toRows)
private def box18909_14_gram142_run0 : Option (Grid 12) := box18909_14_gram142_run0Rows.map Grid.ofRows
private theorem box18909_14_gram142_run0_eq : (box18909_14_gram141_left.bind (run row18909Orientation.signs 13 0x9532329192519231932153212130321021959532329192519231)) = box18909_14_gram142_run0 := by decide +kernel

private theorem box18909_14_gram142_run : box18909_14_gram141_left.bind (run row18909Orientation.signs 13 0x9532329192519231932153212130321021959532329192519231) = box18909_14_gram142_run0 :=
  box18909_14_gram142_run0_eq

def box18909_14_gram142 : Tree 12 := .close 13 0x9532329192519231932153212130321021959532329192519231
private theorem box18909_14_gram142_checked : box18909_14_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram142_run (by decide +kernel)

private def box18909_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram141_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251))).map Grid.toRows)
private def box18909_14_gram143_run0 : Option (Grid 12) := box18909_14_gram143_run0Rows.map Grid.ofRows
private theorem box18909_14_gram143_run0_eq : (box18909_14_gram141_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251)) = box18909_14_gram143_run0 := by decide +kernel

private theorem box18909_14_gram143_run : box18909_14_gram141_right.bind (run row18909Orientation.signs 7 0x2196619464726172769174919251) = box18909_14_gram143_run0 :=
  box18909_14_gram143_run0_eq

def box18909_14_gram143 : Tree 12 := .close 7 0x2196619464726172769174919251
private theorem box18909_14_gram143_checked : box18909_14_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram141_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram143_run (by decide +kernel)

def box18909_14_gram141 : Tree 12 := .split 13 0x9231213061727691425132104296649321536172769154915391 1 9 (43118503340639) box18909_14_gram142 box18909_14_gram143
private theorem box18909_14_gram141_checked : box18909_14_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram141_run box18909_14_gram141_left_eq box18909_14_gram141_right_eq box18909_14_gram142_checked box18909_14_gram143_checked

private def box18909_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram140_right.bind (run row18909Orientation.signs 21 0x219661946192647291327691749172919251425192312130321021936192617276915491925121303210))).map Grid.toRows)
private def box18909_14_gram144_run0 : Option (Grid 12) := box18909_14_gram144_run0Rows.map Grid.ofRows
private theorem box18909_14_gram144_run0_eq : (box18909_14_gram140_right.bind (run row18909Orientation.signs 21 0x219661946192647291327691749172919251425192312130321021936192617276915491925121303210)) = box18909_14_gram144_run0 := by decide +kernel

private theorem box18909_14_gram144_run : box18909_14_gram140_right.bind (run row18909Orientation.signs 21 0x219661946192647291327691749172919251425192312130321021936192617276915491925121303210) = box18909_14_gram144_run0 :=
  box18909_14_gram144_run0_eq

def box18909_14_gram144 : Tree 12 := .close 21 0x219661946192647291327691749172919251425192312130321021936192617276915491925121303210
private theorem box18909_14_gram144_checked : box18909_14_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram144_run (by decide +kernel)

def box18909_14_gram140 : Tree 12 := .split 2 0x72937291 5 9 (54390830865356) box18909_14_gram141 box18909_14_gram144
private theorem box18909_14_gram140_checked : box18909_14_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram140_run box18909_14_gram140_left_eq box18909_14_gram140_right_eq box18909_14_gram141_checked box18909_14_gram144_checked

private def box18909_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram139_right.bind (run row18909Orientation.signs 27 0x619461926472915276917491729192314231213032104296649372937193219392536392619261727691539172919251923121303210))).map Grid.toRows)
private def box18909_14_gram145_run0 : Option (Grid 12) := box18909_14_gram145_run0Rows.map Grid.ofRows
private theorem box18909_14_gram145_run0_eq : (box18909_14_gram139_right.bind (run row18909Orientation.signs 27 0x619461926472915276917491729192314231213032104296649372937193219392536392619261727691539172919251923121303210)) = box18909_14_gram145_run0 := by decide +kernel

private theorem box18909_14_gram145_run : box18909_14_gram139_right.bind (run row18909Orientation.signs 27 0x619461926472915276917491729192314231213032104296649372937193219392536392619261727691539172919251923121303210) = box18909_14_gram145_run0 :=
  box18909_14_gram145_run0_eq

def box18909_14_gram145 : Tree 12 := .close 27 0x619461926472915276917491729192314231213032104296649372937193219392536392619261727691539172919251923121303210
private theorem box18909_14_gram145_checked : box18909_14_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram145_run (by decide +kernel)

def box18909_14_gram139 : Tree 12 := .split 19 0x6193765321536392923163904380213032102153609292519051923121303210619421535391 3 9 (-47098620125983) box18909_14_gram140 box18909_14_gram145
private theorem box18909_14_gram139_checked : box18909_14_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram139_run box18909_14_gram139_left_eq box18909_14_gram139_right_eq box18909_14_gram140_checked box18909_14_gram145_checked

private def box18909_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram138_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_14_gram146_run0 : Option (Grid 12) := box18909_14_gram146_run0Rows.map Grid.ofRows
private theorem box18909_14_gram146_run0_eq : (box18909_14_gram138_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_14_gram146_run0 := by decide +kernel

private theorem box18909_14_gram146_run : box18909_14_gram138_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_14_gram146_run0 :=
  box18909_14_gram146_run0_eq

private def box18909_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram146_run0 0 0 3 9 (-47098620125983) false).map Grid.toRows)
private def box18909_14_gram146_left : Option (Grid 12) := box18909_14_gram146_leftRows.map Grid.ofRows
private theorem box18909_14_gram146_left_eq : splitChild? row18909Orientation.signs box18909_14_gram146_run0 0 0 3 9 (-47098620125983) false = box18909_14_gram146_left := by decide +kernel

private def box18909_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram146_run0 0 0 3 9 (-47098620125983) true).map Grid.toRows)
private def box18909_14_gram146_right : Option (Grid 12) := box18909_14_gram146_rightRows.map Grid.ofRows
private theorem box18909_14_gram146_right_eq : splitChild? row18909Orientation.signs box18909_14_gram146_run0 0 0 3 9 (-47098620125983) true = box18909_14_gram146_right := by decide +kernel

private def box18909_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram146_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_14_gram147_run0 : Option (Grid 12) := box18909_14_gram147_run0Rows.map Grid.ofRows
private theorem box18909_14_gram147_run0_eq : (box18909_14_gram146_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_14_gram147_run0 := by decide +kernel

private theorem box18909_14_gram147_run : box18909_14_gram146_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_14_gram147_run0 :=
  box18909_14_gram147_run0_eq

private def box18909_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram147_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram147_left : Option (Grid 12) := box18909_14_gram147_leftRows.map Grid.ofRows
private theorem box18909_14_gram147_left_eq : splitChild? row18909Orientation.signs box18909_14_gram147_run0 0 0 5 9 (54390830865356) false = box18909_14_gram147_left := by decide +kernel

private def box18909_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram147_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram147_right : Option (Grid 12) := box18909_14_gram147_rightRows.map Grid.ofRows
private theorem box18909_14_gram147_right_eq : splitChild? row18909Orientation.signs box18909_14_gram147_run0 0 0 5 9 (54390830865356) true = box18909_14_gram147_right := by decide +kernel

private def box18909_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram147_left.bind (run row18909Orientation.signs 7 0x6194659364936392639060929253))).map Grid.toRows)
private def box18909_14_gram148_run0 : Option (Grid 12) := box18909_14_gram148_run0Rows.map Grid.ofRows
private theorem box18909_14_gram148_run0_eq : (box18909_14_gram147_left.bind (run row18909Orientation.signs 7 0x6194659364936392639060929253)) = box18909_14_gram148_run0 := by decide +kernel

private theorem box18909_14_gram148_run : box18909_14_gram147_left.bind (run row18909Orientation.signs 7 0x6194659364936392639060929253) = box18909_14_gram148_run0 :=
  box18909_14_gram148_run0_eq

private def box18909_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram148_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram148_left : Option (Grid 12) := box18909_14_gram148_leftRows.map Grid.ofRows
private theorem box18909_14_gram148_left_eq : splitChild? row18909Orientation.signs box18909_14_gram148_run0 0 0 1 9 (71798785504497) false = box18909_14_gram148_left := by decide +kernel

private def box18909_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram148_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram148_right : Option (Grid 12) := box18909_14_gram148_rightRows.map Grid.ofRows
private theorem box18909_14_gram148_right_eq : splitChild? row18909Orientation.signs box18909_14_gram148_run0 0 0 1 9 (71798785504497) true = box18909_14_gram148_right := by decide +kernel

private def box18909_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram148_left.bind (run row18909Orientation.signs 16 0x2196619561946453925361526532639121303210619464932153549153914391))).map Grid.toRows)
private def box18909_14_gram149_run0 : Option (Grid 12) := box18909_14_gram149_run0Rows.map Grid.ofRows
private theorem box18909_14_gram149_run0_eq : (box18909_14_gram148_left.bind (run row18909Orientation.signs 16 0x2196619561946453925361526532639121303210619464932153549153914391)) = box18909_14_gram149_run0 := by decide +kernel

private theorem box18909_14_gram149_run : box18909_14_gram148_left.bind (run row18909Orientation.signs 16 0x2196619561946453925361526532639121303210619464932153549153914391) = box18909_14_gram149_run0 :=
  box18909_14_gram149_run0_eq

def box18909_14_gram149 : Tree 12 := .close 16 0x2196619561946453925361526532639121303210619464932153549153914391
private theorem box18909_14_gram149_checked : box18909_14_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram148_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram149_run (by decide +kernel)

private def box18909_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram148_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391))).map Grid.toRows)
private def box18909_14_gram150_run0 : Option (Grid 12) := box18909_14_gram150_run0Rows.map Grid.ofRows
private theorem box18909_14_gram150_run0_eq : (box18909_14_gram148_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391)) = box18909_14_gram150_run0 := by decide +kernel

private theorem box18909_14_gram150_run : box18909_14_gram148_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391) = box18909_14_gram150_run0 :=
  box18909_14_gram150_run0_eq

def box18909_14_gram150 : Tree 12 := .close 11 0x31202196619565946194645361526532549163915391
private theorem box18909_14_gram150_checked : box18909_14_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram150_run (by decide +kernel)

def box18909_14_gram148 : Tree 12 := .split 7 0x6194659364936392639060929253 1 9 (71798785504497) box18909_14_gram149 box18909_14_gram150
private theorem box18909_14_gram148_checked : box18909_14_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram148_run box18909_14_gram148_left_eq box18909_14_gram148_right_eq box18909_14_gram149_checked box18909_14_gram150_checked

private def box18909_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram147_right.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_14_gram151_run0 : Option (Grid 12) := box18909_14_gram151_run0Rows.map Grid.ofRows
private theorem box18909_14_gram151_run0_eq : (box18909_14_gram147_right.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_14_gram151_run0 := by decide +kernel

private theorem box18909_14_gram151_run : box18909_14_gram147_right.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_14_gram151_run0 :=
  box18909_14_gram151_run0_eq

private def box18909_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram151_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram151_left : Option (Grid 12) := box18909_14_gram151_leftRows.map Grid.ofRows
private theorem box18909_14_gram151_left_eq : splitChild? row18909Orientation.signs box18909_14_gram151_run0 0 0 1 9 (71798785504497) false = box18909_14_gram151_left := by decide +kernel

private def box18909_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram151_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram151_right : Option (Grid 12) := box18909_14_gram151_rightRows.map Grid.ofRows
private theorem box18909_14_gram151_right_eq : splitChild? row18909Orientation.signs box18909_14_gram151_run0 0 0 1 9 (71798785504497) true = box18909_14_gram151_right := by decide +kernel

private def box18909_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram151_left.bind (run row18909Orientation.signs 19 0x3120219661956194649363926152653263919251213032106194659364939253215353914391))).map Grid.toRows)
private def box18909_14_gram152_run0 : Option (Grid 12) := box18909_14_gram152_run0Rows.map Grid.ofRows
private theorem box18909_14_gram152_run0_eq : (box18909_14_gram151_left.bind (run row18909Orientation.signs 19 0x3120219661956194649363926152653263919251213032106194659364939253215353914391)) = box18909_14_gram152_run0 := by decide +kernel

private theorem box18909_14_gram152_run : box18909_14_gram151_left.bind (run row18909Orientation.signs 19 0x3120219661956194649363926152653263919251213032106194659364939253215353914391) = box18909_14_gram152_run0 :=
  box18909_14_gram152_run0_eq

def box18909_14_gram152 : Tree 12 := .close 19 0x3120219661956194649363926152653263919251213032106194659364939253215353914391
private theorem box18909_14_gram152_checked : box18909_14_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram151_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram152_run (by decide +kernel)

private def box18909_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram151_right.bind (run row18909Orientation.signs 29 0x91626152653265916391213032102196619464539253639261526532639163903290213032106194659364939253215354915391439190519031))).map Grid.toRows)
private def box18909_14_gram153_run0 : Option (Grid 12) := box18909_14_gram153_run0Rows.map Grid.ofRows
private theorem box18909_14_gram153_run0_eq : (box18909_14_gram151_right.bind (run row18909Orientation.signs 29 0x91626152653265916391213032102196619464539253639261526532639163903290213032106194659364939253215354915391439190519031)) = box18909_14_gram153_run0 := by decide +kernel

private theorem box18909_14_gram153_run : box18909_14_gram151_right.bind (run row18909Orientation.signs 29 0x91626152653265916391213032102196619464539253639261526532639163903290213032106194659364939253215354915391439190519031) = box18909_14_gram153_run0 :=
  box18909_14_gram153_run0_eq

def box18909_14_gram153 : Tree 12 := .close 29 0x91626152653265916391213032102196619464539253639261526532639163903290213032106194659364939253215354915391439190519031
private theorem box18909_14_gram153_checked : box18909_14_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram151_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram153_run (by decide +kernel)

def box18909_14_gram151 : Tree 12 := .split 4 0x6390609292539051 1 9 (71798785504497) box18909_14_gram152 box18909_14_gram153
private theorem box18909_14_gram151_checked : box18909_14_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram147_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram151_run box18909_14_gram151_left_eq box18909_14_gram151_right_eq box18909_14_gram152_checked box18909_14_gram153_checked

def box18909_14_gram147 : Tree 12 := .split 2 0x43919031 5 9 (54390830865356) box18909_14_gram148 box18909_14_gram151
private theorem box18909_14_gram147_checked : box18909_14_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram147_run box18909_14_gram147_left_eq box18909_14_gram147_right_eq box18909_14_gram148_checked box18909_14_gram151_checked

private def box18909_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram146_right.bind (run row18909Orientation.signs 9 0x215332104391213032104395215353919031))).map Grid.toRows)
private def box18909_14_gram154_run0 : Option (Grid 12) := box18909_14_gram154_run0Rows.map Grid.ofRows
private theorem box18909_14_gram154_run0_eq : (box18909_14_gram146_right.bind (run row18909Orientation.signs 9 0x215332104391213032104395215353919031)) = box18909_14_gram154_run0 := by decide +kernel

private theorem box18909_14_gram154_run : box18909_14_gram146_right.bind (run row18909Orientation.signs 9 0x215332104391213032104395215353919031) = box18909_14_gram154_run0 :=
  box18909_14_gram154_run0_eq

private def box18909_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram154_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram154_left : Option (Grid 12) := box18909_14_gram154_leftRows.map Grid.ofRows
private theorem box18909_14_gram154_left_eq : splitChild? row18909Orientation.signs box18909_14_gram154_run0 0 0 5 9 (54390830865356) false = box18909_14_gram154_left := by decide +kernel

private def box18909_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram154_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram154_right : Option (Grid 12) := box18909_14_gram154_rightRows.map Grid.ofRows
private theorem box18909_14_gram154_right_eq : splitChild? row18909Orientation.signs box18909_14_gram154_run0 0 0 5 9 (54390830865356) true = box18909_14_gram154_right := by decide +kernel

private def box18909_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram154_left.bind (run row18909Orientation.signs 22 0x6194659364936392321092532153213032102153213032102153639021303210215360525391502121303210))).map Grid.toRows)
private def box18909_14_gram155_run0 : Option (Grid 12) := box18909_14_gram155_run0Rows.map Grid.ofRows
private theorem box18909_14_gram155_run0_eq : (box18909_14_gram154_left.bind (run row18909Orientation.signs 22 0x6194659364936392321092532153213032102153213032102153639021303210215360525391502121303210)) = box18909_14_gram155_run0 := by decide +kernel

private theorem box18909_14_gram155_run : box18909_14_gram154_left.bind (run row18909Orientation.signs 22 0x6194659364936392321092532153213032102153213032102153639021303210215360525391502121303210) = box18909_14_gram155_run0 :=
  box18909_14_gram155_run0_eq

private def box18909_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram155_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram155_left : Option (Grid 12) := box18909_14_gram155_leftRows.map Grid.ofRows
private theorem box18909_14_gram155_left_eq : splitChild? row18909Orientation.signs box18909_14_gram155_run0 0 0 1 9 (71798785504497) false = box18909_14_gram155_left := by decide +kernel

private def box18909_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram155_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram155_right : Option (Grid 12) := box18909_14_gram155_rightRows.map Grid.ofRows
private theorem box18909_14_gram155_right_eq : splitChild? row18909Orientation.signs box18909_14_gram155_run0 0 0 1 9 (71798785504497) true = box18909_14_gram155_right := by decide +kernel

private def box18909_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram155_left.bind (run row18909Orientation.signs 13 0x9162615265326391213032106594619464932153549153914391))).map Grid.toRows)
private def box18909_14_gram156_run0 : Option (Grid 12) := box18909_14_gram156_run0Rows.map Grid.ofRows
private theorem box18909_14_gram156_run0_eq : (box18909_14_gram155_left.bind (run row18909Orientation.signs 13 0x9162615265326391213032106594619464932153549153914391)) = box18909_14_gram156_run0 := by decide +kernel

private theorem box18909_14_gram156_run : box18909_14_gram155_left.bind (run row18909Orientation.signs 13 0x9162615265326391213032106594619464932153549153914391) = box18909_14_gram156_run0 :=
  box18909_14_gram156_run0_eq

def box18909_14_gram156 : Tree 12 := .close 13 0x9162615265326391213032106594619464932153549153914391
private theorem box18909_14_gram156_checked : box18909_14_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram156_run (by decide +kernel)

private def box18909_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram155_right.bind (run row18909Orientation.signs 12 0x312021966195659461946453615265325491639153914391))).map Grid.toRows)
private def box18909_14_gram157_run0 : Option (Grid 12) := box18909_14_gram157_run0Rows.map Grid.ofRows
private theorem box18909_14_gram157_run0_eq : (box18909_14_gram155_right.bind (run row18909Orientation.signs 12 0x312021966195659461946453615265325491639153914391)) = box18909_14_gram157_run0 := by decide +kernel

private theorem box18909_14_gram157_run : box18909_14_gram155_right.bind (run row18909Orientation.signs 12 0x312021966195659461946453615265325491639153914391) = box18909_14_gram157_run0 :=
  box18909_14_gram157_run0_eq

def box18909_14_gram157 : Tree 12 := .close 12 0x312021966195659461946453615265325491639153914391
private theorem box18909_14_gram157_checked : box18909_14_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram157_run (by decide +kernel)

def box18909_14_gram155 : Tree 12 := .split 22 0x6194659364936392321092532153213032102153213032102153639021303210215360525391502121303210 1 9 (71798785504497) box18909_14_gram156 box18909_14_gram157
private theorem box18909_14_gram155_checked : box18909_14_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram155_run box18909_14_gram155_left_eq box18909_14_gram155_right_eq box18909_14_gram156_checked box18909_14_gram157_checked

private def box18909_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram154_right.bind (run row18909Orientation.signs 32 0x436263426432639193413241423143212130321042962196619464939253639261526532639121303210219661946593649361939253639221303210925321535391639021303210))).map Grid.toRows)
private def box18909_14_gram158_run0 : Option (Grid 12) := box18909_14_gram158_run0Rows.map Grid.ofRows
private theorem box18909_14_gram158_run0_eq : (box18909_14_gram154_right.bind (run row18909Orientation.signs 32 0x436263426432639193413241423143212130321042962196619464939253639261526532639121303210219661946593649361939253639221303210925321535391639021303210)) = box18909_14_gram158_run0 := by decide +kernel

private def box18909_14_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram158_run0.bind (run row18909Orientation.signs 4 0x4362634264326391))).map Grid.toRows)
private def box18909_14_gram158_run32 : Option (Grid 12) := box18909_14_gram158_run32Rows.map Grid.ofRows
private theorem box18909_14_gram158_run32_eq : (box18909_14_gram158_run0.bind (run row18909Orientation.signs 4 0x4362634264326391)) = box18909_14_gram158_run32 := by decide +kernel

private theorem box18909_14_gram158_run : box18909_14_gram154_right.bind (run row18909Orientation.signs 36 0x436263426432639193413241423143212130321042962196619464939253639261526532639121303210219661946593649361939253639221303210925321535391639021303210) = box18909_14_gram158_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x436263426432639193413241423143212130321042962196619464939253639261526532639121303210219661946593649361939253639221303210925321535391639021303210 box18909_14_gram158_run0_eq (box18909_14_gram158_run32_eq)

def box18909_14_gram158 : Tree 12 := .close 36 0x436263426432639193413241423143212130321042962196619464939253639261526532639121303210219661946593649361939253639221303210925321535391639021303210
private theorem box18909_14_gram158_checked : box18909_14_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram154_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram158_run (by decide +kernel)

def box18909_14_gram154 : Tree 12 := .split 9 0x215332104391213032104395215353919031 5 9 (54390830865356) box18909_14_gram155 box18909_14_gram158
private theorem box18909_14_gram154_checked : box18909_14_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram154_run box18909_14_gram154_left_eq box18909_14_gram154_right_eq box18909_14_gram155_checked box18909_14_gram158_checked

def box18909_14_gram146 : Tree 12 := .split 3 0x439554919051 3 9 (-47098620125983) box18909_14_gram147 box18909_14_gram154
private theorem box18909_14_gram146_checked : box18909_14_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram146_run box18909_14_gram146_left_eq box18909_14_gram146_right_eq box18909_14_gram147_checked box18909_14_gram154_checked

def box18909_14_gram138 : Tree 12 := .split 0 0x0 1 9 (57458644422568) box18909_14_gram139 box18909_14_gram146
theorem box18909_14_gram138_checked : box18909_14_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram138_run box18909_14_gram138_left_eq box18909_14_gram138_right_eq box18909_14_gram139_checked box18909_14_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
