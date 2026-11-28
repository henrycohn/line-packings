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
private theorem box18909_9_gram296_run : box18909_9_gram295_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram295_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram295_left

private def box18909_9_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram295_left 0 0 3 9 (-46338011280155) false).map Grid.toRows)
private def box18909_9_gram296_left : Option (Grid 12) := box18909_9_gram296_leftRows.map Grid.ofRows
private theorem box18909_9_gram296_left_eq : splitChild? row18909Orientation.signs box18909_9_gram295_left 0 0 3 9 (-46338011280155) false = box18909_9_gram296_left := by decide +kernel

private def box18909_9_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram295_left 0 0 3 9 (-46338011280155) true).map Grid.toRows)
private def box18909_9_gram296_right : Option (Grid 12) := box18909_9_gram296_rightRows.map Grid.ofRows
private theorem box18909_9_gram296_right_eq : splitChild? row18909Orientation.signs box18909_9_gram295_left 0 0 3 9 (-46338011280155) true = box18909_9_gram296_right := by decide +kernel

private def box18909_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram296_left.bind (run row18909Orientation.signs 3 0x925398319031))).map Grid.toRows)
private def box18909_9_gram297_run0 : Option (Grid 12) := box18909_9_gram297_run0Rows.map Grid.ofRows
private theorem box18909_9_gram297_run0_eq : (box18909_9_gram296_left.bind (run row18909Orientation.signs 3 0x925398319031)) = box18909_9_gram297_run0 := by decide +kernel

private theorem box18909_9_gram297_run : box18909_9_gram296_left.bind (run row18909Orientation.signs 3 0x925398319031) = box18909_9_gram297_run0 :=
  box18909_9_gram297_run0_eq

private def box18909_9_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram297_run0 0 0 5 9 (146503303626060) false).map Grid.toRows)
private def box18909_9_gram297_left : Option (Grid 12) := box18909_9_gram297_leftRows.map Grid.ofRows
private theorem box18909_9_gram297_left_eq : splitChild? row18909Orientation.signs box18909_9_gram297_run0 0 0 5 9 (146503303626060) false = box18909_9_gram297_left := by decide +kernel

private def box18909_9_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram297_run0 0 0 5 9 (146503303626060) true).map Grid.toRows)
private def box18909_9_gram297_right : Option (Grid 12) := box18909_9_gram297_rightRows.map Grid.ofRows
private theorem box18909_9_gram297_right_eq : splitChild? row18909Orientation.signs box18909_9_gram297_run0 0 0 5 9 (146503303626060) true = box18909_9_gram297_right := by decide +kernel

private def box18909_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram297_left.bind (run row18909Orientation.signs 5 0x639063954395a1955491))).map Grid.toRows)
private def box18909_9_gram298_run0 : Option (Grid 12) := box18909_9_gram298_run0Rows.map Grid.ofRows
private theorem box18909_9_gram298_run0_eq : (box18909_9_gram297_left.bind (run row18909Orientation.signs 5 0x639063954395a1955491)) = box18909_9_gram298_run0 := by decide +kernel

private theorem box18909_9_gram298_run : box18909_9_gram297_left.bind (run row18909Orientation.signs 5 0x639063954395a1955491) = box18909_9_gram298_run0 :=
  box18909_9_gram298_run0_eq

private def box18909_9_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram298_run0 0 0 1 9 (97293721387601) false).map Grid.toRows)
private def box18909_9_gram298_left : Option (Grid 12) := box18909_9_gram298_leftRows.map Grid.ofRows
private theorem box18909_9_gram298_left_eq : splitChild? row18909Orientation.signs box18909_9_gram298_run0 0 0 1 9 (97293721387601) false = box18909_9_gram298_left := by decide +kernel

private def box18909_9_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram298_run0 0 0 1 9 (97293721387601) true).map Grid.toRows)
private def box18909_9_gram298_right : Option (Grid 12) := box18909_9_gram298_rightRows.map Grid.ofRows
private theorem box18909_9_gram298_right_eq : splitChild? row18909Orientation.signs box18909_9_gram298_run0 0 0 1 9 (97293721387601) true = box18909_9_gram298_right := by decide +kernel

private def box18909_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram298_left.bind (run row18909Orientation.signs 32 0x615265326391632121303210219692a561946152653264a1a691a491a291a971a951a451923021303210a1956195719321936152653254915391a971a9519031))).map Grid.toRows)
private def box18909_9_gram299_run0 : Option (Grid 12) := box18909_9_gram299_run0Rows.map Grid.ofRows
private theorem box18909_9_gram299_run0_eq : (box18909_9_gram298_left.bind (run row18909Orientation.signs 32 0x615265326391632121303210219692a561946152653264a1a691a491a291a971a951a451923021303210a1956195719321936152653254915391a971a9519031)) = box18909_9_gram299_run0 := by decide +kernel

private theorem box18909_9_gram299_run : box18909_9_gram298_left.bind (run row18909Orientation.signs 32 0x615265326391632121303210219692a561946152653264a1a691a491a291a971a951a451923021303210a1956195719321936152653254915391a971a9519031) = box18909_9_gram299_run0 :=
  box18909_9_gram299_run0_eq

def box18909_9_gram299 : Tree 12 := .close 32 0x615265326391632121303210219692a561946152653264a1a691a491a291a971a951a451923021303210a1956195719321936152653254915391a971a9519031
private theorem box18909_9_gram299_checked : box18909_9_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram298_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram299_run (by decide +kernel)

private def box18909_9_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram298_right.bind (run row18909Orientation.signs 32 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152a0526532a6916391a291a971a471a9516451905150212130a397a19561947193645392532153615265327491a971403163903290a195719454914391a9719031))).map Grid.toRows)
private def box18909_9_gram300_run0 : Option (Grid 12) := box18909_9_gram300_run0Rows.map Grid.ofRows
private theorem box18909_9_gram300_run0_eq : (box18909_9_gram298_right.bind (run row18909Orientation.signs 32 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152a0526532a6916391a291a971a471a9516451905150212130a397a19561947193645392532153615265327491a971403163903290a195719454914391a9719031)) = box18909_9_gram300_run0 := by decide +kernel

private def box18909_9_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram300_run0.bind (run row18909Orientation.signs 32 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152))).map Grid.toRows)
private def box18909_9_gram300_run32 : Option (Grid 12) := box18909_9_gram300_run32Rows.map Grid.ofRows
private theorem box18909_9_gram300_run32_eq : (box18909_9_gram300_run0.bind (run row18909Orientation.signs 32 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152)) = box18909_9_gram300_run32 := by decide +kernel

private def box18909_9_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram300_run32.bind (run row18909Orientation.signs 17 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6))).map Grid.toRows)
private def box18909_9_gram300_run64 : Option (Grid 12) := box18909_9_gram300_run64Rows.map Grid.ofRows
private theorem box18909_9_gram300_run64_eq : (box18909_9_gram300_run32.bind (run row18909Orientation.signs 17 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6)) = box18909_9_gram300_run64 := by decide +kernel

private theorem box18909_9_gram300_run : box18909_9_gram298_right.bind (run row18909Orientation.signs 81 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152a0526532a6916391a291a971a471a9516451905150212130a397a19561947193645392532153615265327491a971403163903290a195719454914391a9719031) = box18909_9_gram300_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152a0526532a6916391a291a971a471a9516451905150212130a397a19561947193645392532153615265327491a971403163903290a195719454914391a9719031 box18909_9_gram300_run0_eq (run_from_eq row18909Orientation.signs 32 17 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152 box18909_9_gram300_run32_eq (box18909_9_gram300_run64_eq))

def box18909_9_gram300 : Tree 12 := .close 81 0xb0a4b084b483b362b062a05260526391a2616051a621502121303210b3a8a397b2a6b496a36521939263506261526532a69164916391a2616031a6216321a840213021536152a0526532a4916391a971a071a261a9513290a1956194a09370936152a0526532a6916391a291a971a471a9516451905150212130a397a19561947193645392532153615265327491a971403163903290a195719454914391a9719031
private theorem box18909_9_gram300_checked : box18909_9_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram298_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram300_run (by decide +kernel)

def box18909_9_gram298 : Tree 12 := .split 5 0x639063954395a1955491 1 9 (97293721387601) box18909_9_gram299 box18909_9_gram300
private theorem box18909_9_gram298_checked : box18909_9_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram297_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram298_run box18909_9_gram298_left_eq box18909_9_gram298_right_eq box18909_9_gram299_checked box18909_9_gram300_checked

private def box18909_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram297_right.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a95160316321639021303210a19521956194615260526532a691a291a971a951645190515021639021303210925360926152605265325021639021303210a4956395a195619521955491))).map Grid.toRows)
private def box18909_9_gram301_run0 : Option (Grid 12) := box18909_9_gram301_run0Rows.map Grid.ofRows
private theorem box18909_9_gram301_run0_eq : (box18909_9_gram297_right.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a95160316321639021303210a19521956194615260526532a691a291a971a951645190515021639021303210925360926152605265325021639021303210a4956395a195619521955491)) = box18909_9_gram301_run0 := by decide +kernel

private def box18909_9_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram301_run0.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a9516031632163902130))).map Grid.toRows)
private def box18909_9_gram301_run32 : Option (Grid 12) := box18909_9_gram301_run32Rows.map Grid.ofRows
private theorem box18909_9_gram301_run32_eq : (box18909_9_gram301_run0.bind (run row18909Orientation.signs 32 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a9516031632163902130)) = box18909_9_gram301_run32 := by decide +kernel

private def box18909_9_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram301_run32.bind (run row18909Orientation.signs 10 0xa941a9b0a4b0b980b4809840a165b065b562b062))).map Grid.toRows)
private def box18909_9_gram301_run64 : Option (Grid 12) := box18909_9_gram301_run64Rows.map Grid.ofRows
private theorem box18909_9_gram301_run64_eq : (box18909_9_gram301_run32.bind (run row18909Orientation.signs 10 0xa941a9b0a4b0b980b4809840a165b065b562b062)) = box18909_9_gram301_run64 := by decide +kernel

private theorem box18909_9_gram301_run : box18909_9_gram297_right.bind (run row18909Orientation.signs 74 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a95160316321639021303210a19521956194615260526532a691a291a971a951645190515021639021303210925360926152605265325021639021303210a4956395a195619521955491) = box18909_9_gram301_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a95160316321639021303210a19521956194615260526532a691a291a971a951645190515021639021303210925360926152605265325021639021303210a4956395a195619521955491 box18909_9_gram301_run0_eq (run_from_eq row18909Orientation.signs 32 10 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a9516031632163902130 box18909_9_gram301_run32_eq (box18909_9_gram301_run64_eq))

def box18909_9_gram301 : Tree 12 := .close 74 0xa941a9b0a4b0b980b4809840a165b065b562b0625062a05260526532a4916391a971a261905160514051a621502121303210a195b26521939263b562506261526532a6916391a971a261a95160316321639021303210a19521956194615260526532a691a291a971a951645190515021639021303210925360926152605265325021639021303210a4956395a195619521955491
private theorem box18909_9_gram301_checked : box18909_9_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram297_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram301_run (by decide +kernel)

def box18909_9_gram297 : Tree 12 := .split 3 0x925398319031 5 9 (146503303626060) box18909_9_gram298 box18909_9_gram301
private theorem box18909_9_gram297_checked : box18909_9_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram296_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram297_run box18909_9_gram297_left_eq box18909_9_gram297_right_eq box18909_9_gram298_checked box18909_9_gram301_checked

private def box18909_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram296_right.bind (run row18909Orientation.signs 31 0x6194645363924392619261526532913254914391925192314231932153216390213032106395219392534392923142312130321042966593219392539031))).map Grid.toRows)
private def box18909_9_gram302_run0 : Option (Grid 12) := box18909_9_gram302_run0Rows.map Grid.ofRows
private theorem box18909_9_gram302_run0_eq : (box18909_9_gram296_right.bind (run row18909Orientation.signs 31 0x6194645363924392619261526532913254914391925192314231932153216390213032106395219392534392923142312130321042966593219392539031)) = box18909_9_gram302_run0 := by decide +kernel

private theorem box18909_9_gram302_run : box18909_9_gram296_right.bind (run row18909Orientation.signs 31 0x6194645363924392619261526532913254914391925192314231932153216390213032106395219392534392923142312130321042966593219392539031) = box18909_9_gram302_run0 :=
  box18909_9_gram302_run0_eq

def box18909_9_gram302 : Tree 12 := .close 31 0x6194645363924392619261526532913254914391925192314231932153216390213032106395219392534392923142312130321042966593219392539031
private theorem box18909_9_gram302_checked : box18909_9_gram302.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram296_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram302_run (by decide +kernel)

def box18909_9_gram296 : Tree 12 := .split 0 0x0 3 9 (-46338011280155) box18909_9_gram297 box18909_9_gram302
theorem box18909_9_gram296_checked : box18909_9_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram295_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram296_run box18909_9_gram296_left_eq box18909_9_gram296_right_eq box18909_9_gram297_checked box18909_9_gram302_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
