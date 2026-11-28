module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram326_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_13_gram327_run0 : Option (Grid 12) := box18909_13_gram327_run0Rows.map Grid.ofRows
private theorem box18909_13_gram327_run0_eq : (box18909_13_gram326_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_13_gram327_run0 := by decide +kernel

private theorem box18909_13_gram327_run : box18909_13_gram326_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_13_gram327_run0 :=
  box18909_13_gram327_run0_eq

private def box18909_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram327_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
private def box18909_13_gram327_left : Option (Grid 12) := box18909_13_gram327_leftRows.map Grid.ofRows
private theorem box18909_13_gram327_left_eq : splitChild? row18909Orientation.signs box18909_13_gram327_run0 0 0 3 9 (-73001715535640) false = box18909_13_gram327_left := by decide +kernel

private def box18909_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram327_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
private def box18909_13_gram327_right : Option (Grid 12) := box18909_13_gram327_rightRows.map Grid.ofRows
private theorem box18909_13_gram327_right_eq : splitChild? row18909Orientation.signs box18909_13_gram327_run0 0 0 3 9 (-73001715535640) true = box18909_13_gram327_right := by decide +kernel

private def box18909_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram327_left.bind (run row18909Orientation.signs 1 0x9083))).map Grid.toRows)
private def box18909_13_gram328_run0 : Option (Grid 12) := box18909_13_gram328_run0Rows.map Grid.ofRows
private theorem box18909_13_gram328_run0_eq : (box18909_13_gram327_left.bind (run row18909Orientation.signs 1 0x9083)) = box18909_13_gram328_run0 := by decide +kernel

private theorem box18909_13_gram328_run : box18909_13_gram327_left.bind (run row18909Orientation.signs 1 0x9083) = box18909_13_gram328_run0 :=
  box18909_13_gram328_run0_eq

private def box18909_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram328_run0 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram328_left : Option (Grid 12) := box18909_13_gram328_leftRows.map Grid.ofRows
private theorem box18909_13_gram328_left_eq : splitChild? row18909Orientation.signs box18909_13_gram328_run0 0 0 1 9 (56644980149177) false = box18909_13_gram328_left := by decide +kernel

private def box18909_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram328_run0 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram328_right : Option (Grid 12) := box18909_13_gram328_rightRows.map Grid.ofRows
private theorem box18909_13_gram328_right_eq : splitChild? row18909Orientation.signs box18909_13_gram328_run0 0 0 1 9 (56644980149177) true = box18909_13_gram328_right := by decide +kernel

private def box18909_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram328_left.bind (run row18909Orientation.signs 19 0x6152659121306120321061952195609260529532659192519031502121306120321021959532))).map Grid.toRows)
private def box18909_13_gram329_run0 : Option (Grid 12) := box18909_13_gram329_run0Rows.map Grid.ofRows
private theorem box18909_13_gram329_run0_eq : (box18909_13_gram328_left.bind (run row18909Orientation.signs 19 0x6152659121306120321061952195609260529532659192519031502121306120321021959532)) = box18909_13_gram329_run0 := by decide +kernel

private theorem box18909_13_gram329_run : box18909_13_gram328_left.bind (run row18909Orientation.signs 19 0x6152659121306120321061952195609260529532659192519031502121306120321021959532) = box18909_13_gram329_run0 :=
  box18909_13_gram329_run0_eq

def box18909_13_gram329 : Tree 12 := .close 19 0x6152659121306120321061952195609260529532659192519031502121306120321021959532
private theorem box18909_13_gram329_checked : box18909_13_gram329.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram328_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram329_run (by decide +kernel)

private theorem box18909_13_gram330_run : box18909_13_gram328_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram328_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram328_right

private def box18909_13_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram328_right 0 0 5 9 (161022705913259) false).map Grid.toRows)
private def box18909_13_gram330_left : Option (Grid 12) := box18909_13_gram330_leftRows.map Grid.ofRows
private theorem box18909_13_gram330_left_eq : splitChild? row18909Orientation.signs box18909_13_gram328_right 0 0 5 9 (161022705913259) false = box18909_13_gram330_left := by decide +kernel

private def box18909_13_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram328_right 0 0 5 9 (161022705913259) true).map Grid.toRows)
private def box18909_13_gram330_right : Option (Grid 12) := box18909_13_gram330_rightRows.map Grid.ofRows
private theorem box18909_13_gram330_right_eq : splitChild? row18909Orientation.signs box18909_13_gram328_right 0 0 5 9 (161022705913259) true = box18909_13_gram330_right := by decide +kernel

private def box18909_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram330_left.bind (run row18909Orientation.signs 24 0xa19560526591a95121303210a1956152a971a9519051502121303210a195a971a951213032106395a195619521955491))).map Grid.toRows)
private def box18909_13_gram331_run0 : Option (Grid 12) := box18909_13_gram331_run0Rows.map Grid.ofRows
private theorem box18909_13_gram331_run0_eq : (box18909_13_gram330_left.bind (run row18909Orientation.signs 24 0xa19560526591a95121303210a1956152a971a9519051502121303210a195a971a951213032106395a195619521955491)) = box18909_13_gram331_run0 := by decide +kernel

private theorem box18909_13_gram331_run : box18909_13_gram330_left.bind (run row18909Orientation.signs 24 0xa19560526591a95121303210a1956152a971a9519051502121303210a195a971a951213032106395a195619521955491) = box18909_13_gram331_run0 :=
  box18909_13_gram331_run0_eq

private def box18909_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram331_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18909_13_gram331_left : Option (Grid 12) := box18909_13_gram331_leftRows.map Grid.ofRows
private theorem box18909_13_gram331_left_eq : splitChild? row18909Orientation.signs box18909_13_gram331_run0 0 0 3 9 (-95661427252296) false = box18909_13_gram331_left := by decide +kernel

private def box18909_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram331_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18909_13_gram331_right : Option (Grid 12) := box18909_13_gram331_rightRows.map Grid.ofRows
private theorem box18909_13_gram331_right_eq : splitChild? row18909Orientation.signs box18909_13_gram331_run0 0 0 3 9 (-95661427252296) true = box18909_13_gram331_right := by decide +kernel

private def box18909_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram331_left.bind (run row18909Orientation.signs 8 0x52a3a253a352a231a397a195a971a951))).map Grid.toRows)
private def box18909_13_gram332_run0 : Option (Grid 12) := box18909_13_gram332_run0Rows.map Grid.ofRows
private theorem box18909_13_gram332_run0_eq : (box18909_13_gram331_left.bind (run row18909Orientation.signs 8 0x52a3a253a352a231a397a195a971a951)) = box18909_13_gram332_run0 := by decide +kernel

private theorem box18909_13_gram332_run : box18909_13_gram331_left.bind (run row18909Orientation.signs 8 0x52a3a253a352a231a397a195a971a951) = box18909_13_gram332_run0 :=
  box18909_13_gram332_run0_eq

def box18909_13_gram332 : Tree 12 := .close 8 0x52a3a253a352a231a397a195a971a951
private theorem box18909_13_gram332_checked : box18909_13_gram332.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram331_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram332_run (by decide +kernel)

private def box18909_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram331_right.bind (run row18909Orientation.signs 25 0xa397a495a19561526532a971a9516390a195a971a95160516321a1956194a971a9516451a19561526532a971639071939031))).map Grid.toRows)
private def box18909_13_gram333_run0 : Option (Grid 12) := box18909_13_gram333_run0Rows.map Grid.ofRows
private theorem box18909_13_gram333_run0_eq : (box18909_13_gram331_right.bind (run row18909Orientation.signs 25 0xa397a495a19561526532a971a9516390a195a971a95160516321a1956194a971a9516451a19561526532a971639071939031)) = box18909_13_gram333_run0 := by decide +kernel

private theorem box18909_13_gram333_run : box18909_13_gram331_right.bind (run row18909Orientation.signs 25 0xa397a495a19561526532a971a9516390a195a971a95160516321a1956194a971a9516451a19561526532a971639071939031) = box18909_13_gram333_run0 :=
  box18909_13_gram333_run0_eq

private def box18909_13_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram333_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram333_left : Option (Grid 12) := box18909_13_gram333_leftRows.map Grid.ofRows
private theorem box18909_13_gram333_left_eq : splitChild? row18909Orientation.signs box18909_13_gram333_run0 0 0 1 9 (71126324172602) false = box18909_13_gram333_left := by decide +kernel

private def box18909_13_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram333_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram333_right : Option (Grid 12) := box18909_13_gram333_rightRows.map Grid.ofRows
private theorem box18909_13_gram333_right_eq : splitChild? row18909Orientation.signs box18909_13_gram333_run0 0 0 1 9 (71126324172602) true = box18909_13_gram333_right := by decide +kernel

private def box18909_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram333_left.bind (run row18909Orientation.signs 8 0x52a3a253a3525391a2913291a9719251))).map Grid.toRows)
private def box18909_13_gram334_run0 : Option (Grid 12) := box18909_13_gram334_run0Rows.map Grid.ofRows
private theorem box18909_13_gram334_run0_eq : (box18909_13_gram333_left.bind (run row18909Orientation.signs 8 0x52a3a253a3525391a2913291a9719251)) = box18909_13_gram334_run0 := by decide +kernel

private theorem box18909_13_gram334_run : box18909_13_gram333_left.bind (run row18909Orientation.signs 8 0x52a3a253a3525391a2913291a9719251) = box18909_13_gram334_run0 :=
  box18909_13_gram334_run0_eq

def box18909_13_gram334 : Tree 12 := .close 8 0x52a3a253a3525391a2913291a9719251
private theorem box18909_13_gram334_checked : box18909_13_gram334.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram333_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram334_run (by decide +kernel)

private def box18909_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram333_right.bind (run row18909Orientation.signs 32 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165a653a2535062a3526152a0526532a49164916391a291a971a951405198416031a6216321a397a1956194a2938193719361526532a69154916391a95192519051))).map Grid.toRows)
private def box18909_13_gram335_run0 : Option (Grid 12) := box18909_13_gram335_run0Rows.map Grid.ofRows
private theorem box18909_13_gram335_run0_eq : (box18909_13_gram333_right.bind (run row18909Orientation.signs 32 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165a653a2535062a3526152a0526532a49164916391a291a971a951405198416031a6216321a397a1956194a2938193719361526532a69154916391a95192519051)) = box18909_13_gram335_run0 := by decide +kernel

private def box18909_13_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram335_run0.bind (run row18909Orientation.signs 19 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165))).map Grid.toRows)
private def box18909_13_gram335_run32 : Option (Grid 12) := box18909_13_gram335_run32Rows.map Grid.ofRows
private theorem box18909_13_gram335_run32_eq : (box18909_13_gram335_run0.bind (run row18909Orientation.signs 19 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165)) = box18909_13_gram335_run32 := by decide +kernel

private theorem box18909_13_gram335_run : box18909_13_gram333_right.bind (run row18909Orientation.signs 51 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165a653a2535062a3526152a0526532a49164916391a291a971a951405198416031a6216321a397a1956194a2938193719361526532a69154916391a95192519051) = box18909_13_gram335_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165a653a2535062a3526152a0526532a49164916391a291a971a951405198416031a6216321a397a1956194a2938193719361526532a69154916391a95192519051 box18909_13_gram335_run0_eq (box18909_13_gram335_run32_eq)

def box18909_13_gram335 : Tree 12 := .close 51 0x80baa0b8b098b084b9a3b362b062a352a05260a14051a031a621a8409840a397b2a6b496a165a653a2535062a3526152a0526532a49164916391a291a971a951405198416031a6216321a397a1956194a2938193719361526532a69154916391a95192519051
private theorem box18909_13_gram335_checked : box18909_13_gram335.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram333_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram335_run (by decide +kernel)

def box18909_13_gram333 : Tree 12 := .split 25 0xa397a495a19561526532a971a9516390a195a971a95160516321a1956194a971a9516451a19561526532a971639071939031 1 9 (71126324172602) box18909_13_gram334 box18909_13_gram335
private theorem box18909_13_gram333_checked : box18909_13_gram333.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram331_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram333_run box18909_13_gram333_left_eq box18909_13_gram333_right_eq box18909_13_gram334_checked box18909_13_gram335_checked

def box18909_13_gram331 : Tree 12 := .split 24 0xa19560526591a95121303210a1956152a971a9519051502121303210a195a971a951213032106395a195619521955491 3 9 (-95661427252296) box18909_13_gram332 box18909_13_gram333
private theorem box18909_13_gram331_checked : box18909_13_gram331.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram330_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram331_run box18909_13_gram331_left_eq box18909_13_gram331_right_eq box18909_13_gram332_checked box18909_13_gram333_checked

private def box18909_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram330_right.bind (run row18909Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box18909_13_gram336_run0 : Option (Grid 12) := box18909_13_gram336_run0Rows.map Grid.ofRows
private theorem box18909_13_gram336_run0_eq : (box18909_13_gram330_right.bind (run row18909Orientation.signs 2 0x91529251)) = box18909_13_gram336_run0 := by decide +kernel

private theorem box18909_13_gram336_run : box18909_13_gram330_right.bind (run row18909Orientation.signs 2 0x91529251) = box18909_13_gram336_run0 :=
  box18909_13_gram336_run0_eq

def box18909_13_gram336 : Tree 12 := .close 2 0x91529251
private theorem box18909_13_gram336_checked : box18909_13_gram336.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram330_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram336_run (by decide +kernel)

def box18909_13_gram330 : Tree 12 := .split 0 0x0 5 9 (161022705913259) box18909_13_gram331 box18909_13_gram336
private theorem box18909_13_gram330_checked : box18909_13_gram330.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram328_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram330_run box18909_13_gram330_left_eq box18909_13_gram330_right_eq box18909_13_gram331_checked box18909_13_gram336_checked

def box18909_13_gram328 : Tree 12 := .split 1 0x9083 1 9 (56644980149177) box18909_13_gram329 box18909_13_gram330
private theorem box18909_13_gram328_checked : box18909_13_gram328.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram327_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram328_run box18909_13_gram328_left_eq box18909_13_gram328_right_eq box18909_13_gram329_checked box18909_13_gram330_checked

private def box18909_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram327_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021933291))).map Grid.toRows)
private def box18909_13_gram337_run0 : Option (Grid 12) := box18909_13_gram337_run0Rows.map Grid.ofRows
private theorem box18909_13_gram337_run0_eq : (box18909_13_gram327_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021933291)) = box18909_13_gram337_run0 := by decide +kernel

private theorem box18909_13_gram337_run : box18909_13_gram327_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021933291) = box18909_13_gram337_run0 :=
  box18909_13_gram337_run0_eq

def box18909_13_gram337 : Tree 12 := .close 7 0x9152925192312130321021933291
private theorem box18909_13_gram337_checked : box18909_13_gram337.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram327_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram337_run (by decide +kernel)

def box18909_13_gram327 : Tree 12 := .split 1 0x9251 3 9 (-73001715535640) box18909_13_gram328 box18909_13_gram337
theorem box18909_13_gram327_checked : box18909_13_gram327.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram326_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram327_run box18909_13_gram327_left_eq box18909_13_gram327_right_eq box18909_13_gram328_checked box18909_13_gram337_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
