module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05.Bounds

/-! # Gram checks for row 26365 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_5_gram26_run : box26365_5_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_5_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_5_gram2_right

private def box26365_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram2_right 0 0 2 4 (-146416071061255) false).map Grid.toRows)
private def box26365_5_gram26_left : Option (Grid 12) := box26365_5_gram26_leftRows.map Grid.ofRows
private theorem box26365_5_gram26_left_eq : splitChild? row26365Orientation.signs box26365_5_gram2_right 0 0 2 4 (-146416071061255) false = box26365_5_gram26_left := by decide +kernel

private def box26365_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram2_right 0 0 2 4 (-146416071061255) true).map Grid.toRows)
private def box26365_5_gram26_right : Option (Grid 12) := box26365_5_gram26_rightRows.map Grid.ofRows
private theorem box26365_5_gram26_right_eq : splitChild? row26365Orientation.signs box26365_5_gram2_right 0 0 2 4 (-146416071061255) true = box26365_5_gram26_right := by decide +kernel

private def box26365_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram26_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_5_gram27_run0 : Option (Grid 12) := box26365_5_gram27_run0Rows.map Grid.ofRows
private theorem box26365_5_gram27_run0_eq : (box26365_5_gram26_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_5_gram27_run0 := by decide +kernel

private theorem box26365_5_gram27_run : box26365_5_gram26_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_5_gram27_run0 :=
  box26365_5_gram27_run0_eq

def box26365_5_gram27 : Tree 12 := .close 1 0x4120
private theorem box26365_5_gram27_checked : box26365_5_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram27_run (by decide +kernel)

private def box26365_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram26_right.bind (run row26365Orientation.signs 1 0xa261))).map Grid.toRows)
private def box26365_5_gram28_run0 : Option (Grid 12) := box26365_5_gram28_run0Rows.map Grid.ofRows
private theorem box26365_5_gram28_run0_eq : (box26365_5_gram26_right.bind (run row26365Orientation.signs 1 0xa261)) = box26365_5_gram28_run0 := by decide +kernel

private theorem box26365_5_gram28_run : box26365_5_gram26_right.bind (run row26365Orientation.signs 1 0xa261) = box26365_5_gram28_run0 :=
  box26365_5_gram28_run0_eq

private def box26365_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram28_run0 0 0 2 9 (-135871644451701) false).map Grid.toRows)
private def box26365_5_gram28_left : Option (Grid 12) := box26365_5_gram28_leftRows.map Grid.ofRows
private theorem box26365_5_gram28_left_eq : splitChild? row26365Orientation.signs box26365_5_gram28_run0 0 0 2 9 (-135871644451701) false = box26365_5_gram28_left := by decide +kernel

private def box26365_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram28_run0 0 0 2 9 (-135871644451701) true).map Grid.toRows)
private def box26365_5_gram28_right : Option (Grid 12) := box26365_5_gram28_rightRows.map Grid.ofRows
private theorem box26365_5_gram28_right_eq : splitChild? row26365Orientation.signs box26365_5_gram28_run0 0 0 2 9 (-135871644451701) true = box26365_5_gram28_right := by decide +kernel

private def box26365_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram28_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a297a16552937492))).map Grid.toRows)
private def box26365_5_gram29_run0 : Option (Grid 12) := box26365_5_gram29_run0Rows.map Grid.ofRows
private theorem box26365_5_gram29_run0_eq : (box26365_5_gram28_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a297a16552937492)) = box26365_5_gram29_run0 := by decide +kernel

private theorem box26365_5_gram29_run : box26365_5_gram28_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a297a16552937492) = box26365_5_gram29_run0 :=
  box26365_5_gram29_run0_eq

private def box26365_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram29_run0 0 0 2 4 (-128178946977923) false).map Grid.toRows)
private def box26365_5_gram29_left : Option (Grid 12) := box26365_5_gram29_leftRows.map Grid.ofRows
private theorem box26365_5_gram29_left_eq : splitChild? row26365Orientation.signs box26365_5_gram29_run0 0 0 2 4 (-128178946977923) false = box26365_5_gram29_left := by decide +kernel

private def box26365_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram29_run0 0 0 2 4 (-128178946977923) true).map Grid.toRows)
private def box26365_5_gram29_right : Option (Grid 12) := box26365_5_gram29_rightRows.map Grid.ofRows
private theorem box26365_5_gram29_right_eq : splitChild? row26365Orientation.signs box26365_5_gram29_run0 0 0 2 4 (-128178946977923) true = box26365_5_gram29_right := by decide +kernel

private def box26365_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram29_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196a186a165529390727642704265a18761a951a2519041a8215321914071207196a186a1655293769274929072964271427042913265a1a251a821532132402140))).map Grid.toRows)
private def box26365_5_gram30_run0 : Option (Grid 12) := box26365_5_gram30_run0Rows.map Grid.ofRows
private theorem box26365_5_gram30_run0_eq : (box26365_5_gram29_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196a186a165529390727642704265a18761a951a2519041a8215321914071207196a186a1655293769274929072964271427042913265a1a251a821532132402140)) = box26365_5_gram30_run0 := by decide +kernel

private def box26365_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram30_run0.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196))).map Grid.toRows)
private def box26365_5_gram30_run32 : Option (Grid 12) := box26365_5_gram30_run32Rows.map Grid.ofRows
private theorem box26365_5_gram30_run32_eq : (box26365_5_gram30_run0.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196)) = box26365_5_gram30_run32 := by decide +kernel

private def box26365_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram30_run32.bind (run row26365Orientation.signs 14 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932))).map Grid.toRows)
private def box26365_5_gram30_run64 : Option (Grid 12) := box26365_5_gram30_run64Rows.map Grid.ofRows
private theorem box26365_5_gram30_run64_eq : (box26365_5_gram30_run32.bind (run row26365Orientation.signs 14 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932)) = box26365_5_gram30_run64 := by decide +kernel

private theorem box26365_5_gram30_run : box26365_5_gram29_left.bind (run row26365Orientation.signs 78 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196a186a165529390727642704265a18761a951a2519041a8215321914071207196a186a1655293769274929072964271427042913265a1a251a821532132402140) = box26365_5_gram30_run64 :=
  run_from_eq row26365Orientation.signs 32 46 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196a186a165529390727642704265a18761a951a2519041a8215321914071207196a186a1655293769274929072964271427042913265a1a251a821532132402140 box26365_5_gram30_run0_eq (run_from_eq row26365Orientation.signs 32 14 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196 box26365_5_gram30_run32_eq (box26365_5_gram30_run64_eq))

def box26365_5_gram30 : Tree 12 := .close 78 0x21b8b297b1a5b582b932b53285bab297b382b932b532b297b382b932b28782a687b2b382a8218521a297b28782a687b28761a951a251a821a297b28782a67196a186a165529387b265a18761a951a251a82153219140a297b2877196a186a165529390727642704265a18761a951a2519041a8215321914071207196a186a1655293769274929072964271427042913265a1a251a821532132402140
private theorem box26365_5_gram30_checked : box26365_5_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram30_run (by decide +kernel)

private def box26365_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram29_right.bind (run row26365Orientation.signs 11 0xa297a186a165a951a82191309072704265a1a2617492))).map Grid.toRows)
private def box26365_5_gram31_run0 : Option (Grid 12) := box26365_5_gram31_run0Rows.map Grid.ofRows
private theorem box26365_5_gram31_run0_eq : (box26365_5_gram29_right.bind (run row26365Orientation.signs 11 0xa297a186a165a951a82191309072704265a1a2617492)) = box26365_5_gram31_run0 := by decide +kernel

private theorem box26365_5_gram31_run : box26365_5_gram29_right.bind (run row26365Orientation.signs 11 0xa297a186a165a951a82191309072704265a1a2617492) = box26365_5_gram31_run0 :=
  box26365_5_gram31_run0_eq

private def box26365_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram31_run0 0 0 2 9 (-147560453473103) false).map Grid.toRows)
private def box26365_5_gram31_left : Option (Grid 12) := box26365_5_gram31_leftRows.map Grid.ofRows
private theorem box26365_5_gram31_left_eq : splitChild? row26365Orientation.signs box26365_5_gram31_run0 0 0 2 9 (-147560453473103) false = box26365_5_gram31_left := by decide +kernel

private def box26365_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram31_run0 0 0 2 9 (-147560453473103) true).map Grid.toRows)
private def box26365_5_gram31_right : Option (Grid 12) := box26365_5_gram31_rightRows.map Grid.ofRows
private theorem box26365_5_gram31_right_eq : splitChild? row26365Orientation.signs box26365_5_gram31_run0 0 0 2 9 (-147560453473103) true = box26365_5_gram31_right := by decide +kernel

private def box26365_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram31_left.bind (run row26365Orientation.signs 7 0x9140a29790727042913074929072))).map Grid.toRows)
private def box26365_5_gram32_run0 : Option (Grid 12) := box26365_5_gram32_run0Rows.map Grid.ofRows
private theorem box26365_5_gram32_run0_eq : (box26365_5_gram31_left.bind (run row26365Orientation.signs 7 0x9140a29790727042913074929072)) = box26365_5_gram32_run0 := by decide +kernel

private theorem box26365_5_gram32_run : box26365_5_gram31_left.bind (run row26365Orientation.signs 7 0x9140a29790727042913074929072) = box26365_5_gram32_run0 :=
  box26365_5_gram32_run0_eq

private def box26365_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram32_run0 0 0 2 4 (-119060384936257) false).map Grid.toRows)
private def box26365_5_gram32_left : Option (Grid 12) := box26365_5_gram32_leftRows.map Grid.ofRows
private theorem box26365_5_gram32_left_eq : splitChild? row26365Orientation.signs box26365_5_gram32_run0 0 0 2 4 (-119060384936257) false = box26365_5_gram32_left := by decide +kernel

private def box26365_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram32_run0 0 0 2 4 (-119060384936257) true).map Grid.toRows)
private def box26365_5_gram32_right : Option (Grid 12) := box26365_5_gram32_rightRows.map Grid.ofRows
private theorem box26365_5_gram32_right_eq : splitChild? row26365Orientation.signs box26365_5_gram32_run0 0 0 2 4 (-119060384936257) true = box26365_5_gram32_right := by decide +kernel

private def box26365_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram32_left.bind (run row26365Orientation.signs 14 0x931091a5a9629042a251a18661945293907296427042a82132402140))).map Grid.toRows)
private def box26365_5_gram33_run0 : Option (Grid 12) := box26365_5_gram33_run0Rows.map Grid.ofRows
private theorem box26365_5_gram33_run0_eq : (box26365_5_gram32_left.bind (run row26365Orientation.signs 14 0x931091a5a9629042a251a18661945293907296427042a82132402140)) = box26365_5_gram33_run0 := by decide +kernel

private theorem box26365_5_gram33_run : box26365_5_gram32_left.bind (run row26365Orientation.signs 14 0x931091a5a9629042a251a18661945293907296427042a82132402140) = box26365_5_gram33_run0 :=
  box26365_5_gram33_run0_eq

def box26365_5_gram33 : Tree 12 := .close 14 0x931091a5a9629042a251a18661945293907296427042a82132402140
private theorem box26365_5_gram33_checked : box26365_5_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram33_run (by decide +kernel)

private def box26365_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram32_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_5_gram34_run0 : Option (Grid 12) := box26365_5_gram34_run0Rows.map Grid.ofRows
private theorem box26365_5_gram34_run0_eq : (box26365_5_gram32_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_5_gram34_run0 := by decide +kernel

private theorem box26365_5_gram34_run : box26365_5_gram32_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_5_gram34_run0 :=
  box26365_5_gram34_run0_eq

def box26365_5_gram34 : Tree 12 := .close 2 0x94209042
private theorem box26365_5_gram34_checked : box26365_5_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram34_run (by decide +kernel)

def box26365_5_gram32 : Tree 12 := .split 7 0x9140a29790727042913074929072 2 4 (-119060384936257) box26365_5_gram33 box26365_5_gram34
private theorem box26365_5_gram32_checked : box26365_5_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram32_run box26365_5_gram32_left_eq box26365_5_gram32_right_eq box26365_5_gram33_checked box26365_5_gram34_checked

private def box26365_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram31_right.bind (run row26365Orientation.signs 32 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a16561942194907265a1a951a251a8219140a297a186a16521947092907265a1a951a2519041a82191409130a2977096a186a16552937692749260929072964265a1a261a951a821))).map Grid.toRows)
private def box26365_5_gram35_run0 : Option (Grid 12) := box26365_5_gram35_run0Rows.map Grid.ofRows
private theorem box26365_5_gram35_run0_eq : (box26365_5_gram31_right.bind (run row26365Orientation.signs 32 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a16561942194907265a1a951a251a8219140a297a186a16521947092907265a1a951a2519041a82191409130a2977096a186a16552937692749260929072964265a1a261a951a821)) = box26365_5_gram35_run0 := by decide +kernel

private def box26365_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram35_run0.bind (run row26365Orientation.signs 29 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a165619421949072))).map Grid.toRows)
private def box26365_5_gram35_run32 : Option (Grid 12) := box26365_5_gram35_run32Rows.map Grid.ofRows
private theorem box26365_5_gram35_run32_eq : (box26365_5_gram35_run0.bind (run row26365Orientation.signs 29 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a165619421949072)) = box26365_5_gram35_run32 := by decide +kernel

private theorem box26365_5_gram35_run : box26365_5_gram31_right.bind (run row26365Orientation.signs 61 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a16561942194907265a1a951a251a8219140a297a186a16521947092907265a1a951a2519041a82191409130a2977096a186a16552937692749260929072964265a1a261a951a821) = box26365_5_gram35_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a16561942194907265a1a951a251a8219140a297a186a16521947092907265a1a951a2519041a82191409130a2977096a186a16552937692749260929072964265a1a261a951a821 box26365_5_gram35_run0_eq (box26365_5_gram35_run32_eq)

def box26365_5_gram35 : Tree 12 := .close 61 0x724070929042904191a5a962a251a297a186a951a821a297a186a16561942194529365a1a951a251a82193409140a297a186a16561942194907265a1a951a251a8219140a297a186a16521947092907265a1a951a2519041a82191409130a2977096a186a16552937692749260929072964265a1a261a951a821
private theorem box26365_5_gram35_checked : box26365_5_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram35_run (by decide +kernel)

def box26365_5_gram31 : Tree 12 := .split 11 0xa297a186a165a951a82191309072704265a1a2617492 2 9 (-147560453473103) box26365_5_gram32 box26365_5_gram35
private theorem box26365_5_gram31_checked : box26365_5_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram31_run box26365_5_gram31_left_eq box26365_5_gram31_right_eq box26365_5_gram32_checked box26365_5_gram35_checked

def box26365_5_gram29 : Tree 12 := .split 16 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a297a16552937492 2 4 (-128178946977923) box26365_5_gram30 box26365_5_gram31
private theorem box26365_5_gram29_checked : box26365_5_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box26365_5_gram29_run box26365_5_gram29_left_eq box26365_5_gram29_right_eq box26365_5_gram30_checked box26365_5_gram31_checked

private def box26365_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram28_right.bind (run row26365Orientation.signs 31 0xa186a251a821a186a16565a1a251a821a186a251a821a16565a1a186a8219130a1655293907265a17096a1869072a8217096a16576927492609296429042))).map Grid.toRows)
private def box26365_5_gram36_run0 : Option (Grid 12) := box26365_5_gram36_run0Rows.map Grid.ofRows
private theorem box26365_5_gram36_run0_eq : (box26365_5_gram28_right.bind (run row26365Orientation.signs 31 0xa186a251a821a186a16565a1a251a821a186a251a821a16565a1a186a8219130a1655293907265a17096a1869072a8217096a16576927492609296429042)) = box26365_5_gram36_run0 := by decide +kernel

private theorem box26365_5_gram36_run : box26365_5_gram28_right.bind (run row26365Orientation.signs 31 0xa186a251a821a186a16565a1a251a821a186a251a821a16565a1a186a8219130a1655293907265a17096a1869072a8217096a16576927492609296429042) = box26365_5_gram36_run0 :=
  box26365_5_gram36_run0_eq

private def box26365_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram36_run0 0 0 2 4 (-128178946977923) false).map Grid.toRows)
private def box26365_5_gram36_left : Option (Grid 12) := box26365_5_gram36_leftRows.map Grid.ofRows
private theorem box26365_5_gram36_left_eq : splitChild? row26365Orientation.signs box26365_5_gram36_run0 0 0 2 4 (-128178946977923) false = box26365_5_gram36_left := by decide +kernel

private def box26365_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_5_gram36_run0 0 0 2 4 (-128178946977923) true).map Grid.toRows)
private def box26365_5_gram36_right : Option (Grid 12) := box26365_5_gram36_rightRows.map Grid.ofRows
private theorem box26365_5_gram36_right_eq : splitChild? row26365Orientation.signs box26365_5_gram36_run0 0 0 2 4 (-128178946977923) true = box26365_5_gram36_right := by decide +kernel

private def box26365_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram36_left.bind (run row26365Orientation.signs 28 0xa195a962a261a2519140a18691a5a1959072a962a951a251a82191407096a186a16560945293769290729642704265a1a251a82132402140))).map Grid.toRows)
private def box26365_5_gram37_run0 : Option (Grid 12) := box26365_5_gram37_run0Rows.map Grid.ofRows
private theorem box26365_5_gram37_run0_eq : (box26365_5_gram36_left.bind (run row26365Orientation.signs 28 0xa195a962a261a2519140a18691a5a1959072a962a951a251a82191407096a186a16560945293769290729642704265a1a251a82132402140)) = box26365_5_gram37_run0 := by decide +kernel

private theorem box26365_5_gram37_run : box26365_5_gram36_left.bind (run row26365Orientation.signs 28 0xa195a962a261a2519140a18691a5a1959072a962a951a251a82191407096a186a16560945293769290729642704265a1a251a82132402140) = box26365_5_gram37_run0 :=
  box26365_5_gram37_run0_eq

def box26365_5_gram37 : Tree 12 := .close 28 0xa195a962a261a2519140a18691a5a1959072a962a951a251a82191407096a186a16560945293769290729642704265a1a251a82132402140
private theorem box26365_5_gram37_checked : box26365_5_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box26365_5_gram37_run (by decide +kernel)

private def box26365_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram36_right.bind (run row26365Orientation.signs 32 0x61a5a1946593a953a962a251a32153219640934063403240914021403210a386a186a376a16521947364529390727642604265a1a951a251a8213290634091407096a186a16563942194749260929642904265a1a251a821))).map Grid.toRows)
private def box26365_5_gram38_run0 : Option (Grid 12) := box26365_5_gram38_run0Rows.map Grid.ofRows
private theorem box26365_5_gram38_run0_eq : (box26365_5_gram36_right.bind (run row26365Orientation.signs 32 0x61a5a1946593a953a962a251a32153219640934063403240914021403210a386a186a376a16521947364529390727642604265a1a951a251a8213290634091407096a186a16563942194749260929642904265a1a251a821)) = box26365_5_gram38_run0 := by decide +kernel

private def box26365_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_5_gram38_run0.bind (run row26365Orientation.signs 12 0x61a5a1946593a953a962a251a32153219640934063403240))).map Grid.toRows)
private def box26365_5_gram38_run32 : Option (Grid 12) := box26365_5_gram38_run32Rows.map Grid.ofRows
private theorem box26365_5_gram38_run32_eq : (box26365_5_gram38_run0.bind (run row26365Orientation.signs 12 0x61a5a1946593a953a962a251a32153219640934063403240)) = box26365_5_gram38_run32 := by decide +kernel

private theorem box26365_5_gram38_run : box26365_5_gram36_right.bind (run row26365Orientation.signs 44 0x61a5a1946593a953a962a251a32153219640934063403240914021403210a386a186a376a16521947364529390727642604265a1a951a251a8213290634091407096a186a16563942194749260929642904265a1a251a821) = box26365_5_gram38_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0x61a5a1946593a953a962a251a32153219640934063403240914021403210a386a186a376a16521947364529390727642604265a1a951a251a8213290634091407096a186a16563942194749260929642904265a1a251a821 box26365_5_gram38_run0_eq (box26365_5_gram38_run32_eq)

def box26365_5_gram38 : Tree 12 := .close 44 0x61a5a1946593a953a962a251a32153219640934063403240914021403210a386a186a376a16521947364529390727642604265a1a951a251a8213290634091407096a186a16563942194749260929642904265a1a251a821
private theorem box26365_5_gram38_checked : box26365_5_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_5_gram38_run (by decide +kernel)

def box26365_5_gram36 : Tree 12 := .split 31 0xa186a251a821a186a16565a1a251a821a186a251a821a16565a1a186a8219130a1655293907265a17096a1869072a8217096a16576927492609296429042 2 4 (-128178946977923) box26365_5_gram37 box26365_5_gram38
private theorem box26365_5_gram36_checked : box26365_5_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram36_run box26365_5_gram36_left_eq box26365_5_gram36_right_eq box26365_5_gram37_checked box26365_5_gram38_checked

def box26365_5_gram28 : Tree 12 := .split 1 0xa261 2 9 (-135871644451701) box26365_5_gram29 box26365_5_gram36
private theorem box26365_5_gram28_checked : box26365_5_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram28_run box26365_5_gram28_left_eq box26365_5_gram28_right_eq box26365_5_gram29_checked box26365_5_gram36_checked

def box26365_5_gram26 : Tree 12 := .split 0 0x0 2 4 (-146416071061255) box26365_5_gram27 box26365_5_gram28
theorem box26365_5_gram26_checked : box26365_5_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_5_gram26_run box26365_5_gram26_left_eq box26365_5_gram26_right_eq box26365_5_gram27_checked box26365_5_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
