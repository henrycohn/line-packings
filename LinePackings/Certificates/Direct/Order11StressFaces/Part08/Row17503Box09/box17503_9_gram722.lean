module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram721_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_9_gram722_run0 : Option (Grid 11) := box17503_9_gram722_run0Rows.map Grid.ofRows
private theorem box17503_9_gram722_run0_eq : (box17503_9_gram721_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_9_gram722_run0 := by decide +kernel

private theorem box17503_9_gram722_run : box17503_9_gram721_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_9_gram722_run0 :=
  box17503_9_gram722_run0_eq

private def box17503_9_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram722_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram722_left : Option (Grid 11) := box17503_9_gram722_leftRows.map Grid.ofRows
private theorem box17503_9_gram722_left_eq : splitChild? row17503Orientation.signs box17503_9_gram722_run0 0 0 1 8 (125347651575098) false = box17503_9_gram722_left := by decide +kernel

private def box17503_9_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram722_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram722_right : Option (Grid 11) := box17503_9_gram722_rightRows.map Grid.ofRows
private theorem box17503_9_gram722_right_eq : splitChild? row17503Orientation.signs box17503_9_gram722_run0 0 0 1 8 (125347651575098) true = box17503_9_gram722_right := by decide +kernel

private def box17503_9_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram722_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_9_gram723_run0 : Option (Grid 11) := box17503_9_gram723_run0Rows.map Grid.ofRows
private theorem box17503_9_gram723_run0_eq : (box17503_9_gram722_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_9_gram723_run0 := by decide +kernel

private theorem box17503_9_gram723_run : box17503_9_gram722_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_9_gram723_run0 :=
  box17503_9_gram723_run0_eq

private def box17503_9_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram723_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram723_left : Option (Grid 11) := box17503_9_gram723_leftRows.map Grid.ofRows
private theorem box17503_9_gram723_left_eq : splitChild? row17503Orientation.signs box17503_9_gram723_run0 0 0 1 10 (135645544046627) false = box17503_9_gram723_left := by decide +kernel

private def box17503_9_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram723_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram723_right : Option (Grid 11) := box17503_9_gram723_rightRows.map Grid.ofRows
private theorem box17503_9_gram723_right_eq : splitChild? row17503Orientation.signs box17503_9_gram723_run0 0 0 1 10 (135645544046627) true = box17503_9_gram723_right := by decide +kernel

private def box17503_9_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram723_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1))).map Grid.toRows)
private def box17503_9_gram724_run0 : Option (Grid 11) := box17503_9_gram724_run0Rows.map Grid.ofRows
private theorem box17503_9_gram724_run0_eq : (box17503_9_gram723_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1)) = box17503_9_gram724_run0 := by decide +kernel

private theorem box17503_9_gram724_run : box17503_9_gram723_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1) = box17503_9_gram724_run0 :=
  box17503_9_gram724_run0_eq

private def box17503_9_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram724_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram724_left : Option (Grid 11) := box17503_9_gram724_leftRows.map Grid.ofRows
private theorem box17503_9_gram724_left_eq : splitChild? row17503Orientation.signs box17503_9_gram724_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram724_left := by decide +kernel

private def box17503_9_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram724_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram724_right : Option (Grid 11) := box17503_9_gram724_rightRows.map Grid.ofRows
private theorem box17503_9_gram724_right_eq : splitChild? row17503Orientation.signs box17503_9_gram724_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram724_right := by decide +kernel

private def box17503_9_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram724_left.bind (run row17503Orientation.signs 8 0x605250a882a5a285918490a1a981a081))).map Grid.toRows)
private def box17503_9_gram725_run0 : Option (Grid 11) := box17503_9_gram725_run0Rows.map Grid.ofRows
private theorem box17503_9_gram725_run0_eq : (box17503_9_gram724_left.bind (run row17503Orientation.signs 8 0x605250a882a5a285918490a1a981a081)) = box17503_9_gram725_run0 := by decide +kernel

private theorem box17503_9_gram725_run : box17503_9_gram724_left.bind (run row17503Orientation.signs 8 0x605250a882a5a285918490a1a981a081) = box17503_9_gram725_run0 :=
  box17503_9_gram725_run0_eq

private def box17503_9_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram725_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram725_left : Option (Grid 11) := box17503_9_gram725_leftRows.map Grid.ofRows
private theorem box17503_9_gram725_left_eq : splitChild? row17503Orientation.signs box17503_9_gram725_run0 0 0 1 8 (113152862739230) false = box17503_9_gram725_left := by decide +kernel

private def box17503_9_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram725_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram725_right : Option (Grid 11) := box17503_9_gram725_rightRows.map Grid.ofRows
private theorem box17503_9_gram725_right_eq : splitChild? row17503Orientation.signs box17503_9_gram725_run0 0 0 1 8 (113152862739230) true = box17503_9_gram725_right := by decide +kernel

private def box17503_9_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram725_left.bind (run row17503Orientation.signs 8 0x842042969281408164804280421084a192a1408180312180))).map Grid.toRows)
private def box17503_9_gram726_run0 : Option (Grid 11) := box17503_9_gram726_run0Rows.map Grid.ofRows
private theorem box17503_9_gram726_run0_eq : (box17503_9_gram725_left.bind (run row17503Orientation.signs 8 0x842042969281408164804280421084a192a1408180312180)) = box17503_9_gram726_run0 := by decide +kernel

private def box17503_9_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram726_run0.bind (run row17503Orientation.signs 4 0x8420429692814081))).map Grid.toRows)
private def box17503_9_gram726_run8 : Option (Grid 11) := box17503_9_gram726_run8Rows.map Grid.ofRows
private theorem box17503_9_gram726_run8_eq : (box17503_9_gram726_run0.bind (run row17503Orientation.signs 4 0x8420429692814081)) = box17503_9_gram726_run8 := by decide +kernel

private theorem box17503_9_gram726_run : box17503_9_gram725_left.bind (run row17503Orientation.signs 12 0x842042969281408164804280421084a192a1408180312180) = box17503_9_gram726_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x842042969281408164804280421084a192a1408180312180 box17503_9_gram726_run0_eq (box17503_9_gram726_run8_eq)

def box17503_9_gram726 : Tree 11 := .close 12 0x842042969281408164804280421084a192a1408180312180
private theorem box17503_9_gram726_checked : box17503_9_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram725_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram726_run (by decide +kernel)

private def box17503_9_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram725_right.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a850a8718387a184a140a1a08190818031))).map Grid.toRows)
private def box17503_9_gram727_run0 : Option (Grid 11) := box17503_9_gram727_run0Rows.map Grid.ofRows
private theorem box17503_9_gram727_run0_eq : (box17503_9_gram725_right.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a850a8718387a184a140a1a08190818031)) = box17503_9_gram727_run0 := by decide +kernel

private def box17503_9_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram727_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a8))).map Grid.toRows)
private def box17503_9_gram727_run8 : Option (Grid 11) := box17503_9_gram727_run8Rows.map Grid.ofRows
private theorem box17503_9_gram727_run8_eq : (box17503_9_gram727_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a8)) = box17503_9_gram727_run8 := by decide +kernel

private def box17503_9_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram727_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a14081))).map Grid.toRows)
private def box17503_9_gram727_run16 : Option (Grid 11) := box17503_9_gram727_run16Rows.map Grid.ofRows
private theorem box17503_9_gram727_run16_eq : (box17503_9_gram727_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a164802180824051984296a285605292a14081)) = box17503_9_gram727_run16 := by decide +kernel

private def box17503_9_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram727_run16.bind (run row17503Orientation.signs 6 0x2176619491a2615272a16480))).map Grid.toRows)
private def box17503_9_gram727_run24 : Option (Grid 11) := box17503_9_gram727_run24Rows.map Grid.ofRows
private theorem box17503_9_gram727_run24_eq : (box17503_9_gram727_run16.bind (run row17503Orientation.signs 6 0x2176619491a2615272a16480)) = box17503_9_gram727_run24 := by decide +kernel

private theorem box17503_9_gram727_run : box17503_9_gram725_right.bind (run row17503Orientation.signs 30 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a850a8718387a184a140a1a08190818031) = box17503_9_gram727_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a850a8718387a184a140a1a08190818031 box17503_9_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a8 box17503_9_gram727_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619491a2615272a164802180824051984296a285605292a14081 box17503_9_gram727_run16_eq (box17503_9_gram727_run24_eq)))

def box17503_9_gram727 : Tree 11 := .close 30 0x2176619491a2615272a164802180824051984296a285605292a1408182a042a021a0a9809580648091a851a850a8718387a184a140a1a08190818031
private theorem box17503_9_gram727_checked : box17503_9_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram725_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram727_run (by decide +kernel)

def box17503_9_gram725 : Tree 11 := .split 8 0x605250a882a5a285918490a1a981a081 1 8 (113152862739230) box17503_9_gram726 box17503_9_gram727
private theorem box17503_9_gram725_checked : box17503_9_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram724_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram725_run box17503_9_gram725_left_eq box17503_9_gram725_right_eq box17503_9_gram726_checked box17503_9_gram727_checked

private def box17503_9_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram724_right.bind (run row17503Orientation.signs 8 0x90414081a251215051a850a884a1a081))).map Grid.toRows)
private def box17503_9_gram728_run0 : Option (Grid 11) := box17503_9_gram728_run0Rows.map Grid.ofRows
private theorem box17503_9_gram728_run0_eq : (box17503_9_gram724_right.bind (run row17503Orientation.signs 8 0x90414081a251215051a850a884a1a081)) = box17503_9_gram728_run0 := by decide +kernel

private theorem box17503_9_gram728_run : box17503_9_gram724_right.bind (run row17503Orientation.signs 8 0x90414081a251215051a850a884a1a081) = box17503_9_gram728_run0 :=
  box17503_9_gram728_run0_eq

private def box17503_9_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram728_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram728_left : Option (Grid 11) := box17503_9_gram728_leftRows.map Grid.ofRows
private theorem box17503_9_gram728_left_eq : splitChild? row17503Orientation.signs box17503_9_gram728_run0 0 0 1 8 (113152862739230) false = box17503_9_gram728_left := by decide +kernel

private def box17503_9_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram728_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram728_right : Option (Grid 11) := box17503_9_gram728_rightRows.map Grid.ofRows
private theorem box17503_9_gram728_right_eq : splitChild? row17503Orientation.signs box17503_9_gram728_run0 0 0 1 8 (113152862739230) true = box17503_9_gram728_right := by decide +kernel

private def box17503_9_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram728_left.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a14081a25184a082a0a98095802180215051a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_9_gram729_run0 : Option (Grid 11) := box17503_9_gram729_run0Rows.map Grid.ofRows
private theorem box17503_9_gram729_run0_eq : (box17503_9_gram728_left.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a14081a25184a082a0a98095802180215051a89184908484a1a08140818031)) = box17503_9_gram729_run0 := by decide +kernel

private def box17503_9_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram729_run0.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a14081a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_9_gram729_run8 : Option (Grid 11) := box17503_9_gram729_run8Rows.map Grid.ofRows
private theorem box17503_9_gram729_run8_eq : (box17503_9_gram729_run0.bind (run row17503Orientation.signs 8 0xa920a2859084a082905292a14081a25184a082a0a98095802180)) = box17503_9_gram729_run8 := by decide +kernel

private def box17503_9_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram729_run8.bind (run row17503Orientation.signs 5 0xa920a2859084a0829052))).map Grid.toRows)
private def box17503_9_gram729_run16 : Option (Grid 11) := box17503_9_gram729_run16Rows.map Grid.ofRows
private theorem box17503_9_gram729_run16_eq : (box17503_9_gram729_run8.bind (run row17503Orientation.signs 5 0xa920a2859084a0829052)) = box17503_9_gram729_run16 := by decide +kernel

private theorem box17503_9_gram729_run : box17503_9_gram728_left.bind (run row17503Orientation.signs 21 0xa920a2859084a082905292a14081a25184a082a0a98095802180215051a89184908484a1a08140818031) = box17503_9_gram729_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa920a2859084a082905292a14081a25184a082a0a98095802180215051a89184908484a1a08140818031 box17503_9_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa920a2859084a082905292a14081a25184a082a0a98095802180 box17503_9_gram729_run8_eq (box17503_9_gram729_run16_eq))

def box17503_9_gram729 : Tree 11 := .close 21 0xa920a2859084a082905292a14081a25184a082a0a98095802180215051a89184908484a1a08140818031
private theorem box17503_9_gram729_checked : box17503_9_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram729_run (by decide +kernel)

private def box17503_9_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram728_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a14381408182a02180215053a891a850a884a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram730_run0 : Option (Grid 11) := box17503_9_gram730_run0Rows.map Grid.ofRows
private theorem box17503_9_gram730_run0_eq : (box17503_9_gram728_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a14381408182a02180215053a891a850a884a1a981a0818031)) = box17503_9_gram730_run0 := by decide +kernel

private def box17503_9_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram730_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a14381408182a02180))).map Grid.toRows)
private def box17503_9_gram730_run8 : Option (Grid 11) := box17503_9_gram730_run8Rows.map Grid.ofRows
private theorem box17503_9_gram730_run8_eq : (box17503_9_gram730_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285954354a14381408182a02180)) = box17503_9_gram730_run8 := by decide +kernel

private def box17503_9_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram730_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_9_gram730_run16 : Option (Grid 11) := box17503_9_gram730_run16Rows.map Grid.ofRows
private theorem box17503_9_gram730_run16_eq : (box17503_9_gram730_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_9_gram730_run16 := by decide +kernel

private theorem box17503_9_gram730_run : box17503_9_gram728_right.bind (run row17503Orientation.signs 19 0x809490a2905292a1a285954354a14381408182a02180215053a891a850a884a1a981a0818031) = box17503_9_gram730_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a285954354a14381408182a02180215053a891a850a884a1a981a0818031 box17503_9_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a285954354a14381408182a02180 box17503_9_gram730_run8_eq (box17503_9_gram730_run16_eq))

def box17503_9_gram730 : Tree 11 := .close 19 0x809490a2905292a1a285954354a14381408182a02180215053a891a850a884a1a981a0818031
private theorem box17503_9_gram730_checked : box17503_9_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram730_run (by decide +kernel)

def box17503_9_gram728 : Tree 11 := .split 8 0x90414081a251215051a850a884a1a081 1 8 (113152862739230) box17503_9_gram729 box17503_9_gram730
private theorem box17503_9_gram728_checked : box17503_9_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram724_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram728_run box17503_9_gram728_left_eq box17503_9_gram728_right_eq box17503_9_gram729_checked box17503_9_gram730_checked

def box17503_9_gram724 : Tree 11 := .split 4 0xa0419041408184a1 8 10 (-135645544046629) box17503_9_gram725 box17503_9_gram728
private theorem box17503_9_gram724_checked : box17503_9_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram724_run box17503_9_gram724_left_eq box17503_9_gram724_right_eq box17503_9_gram725_checked box17503_9_gram728_checked

private def box17503_9_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram723_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4))).map Grid.toRows)
private def box17503_9_gram731_run0 : Option (Grid 11) := box17503_9_gram731_run0Rows.map Grid.ofRows
private theorem box17503_9_gram731_run0_eq : (box17503_9_gram723_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4)) = box17503_9_gram731_run0 := by decide +kernel

private theorem box17503_9_gram731_run : box17503_9_gram723_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4) = box17503_9_gram731_run0 :=
  box17503_9_gram731_run0_eq

private def box17503_9_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram731_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram731_left : Option (Grid 11) := box17503_9_gram731_leftRows.map Grid.ofRows
private theorem box17503_9_gram731_left_eq : splitChild? row17503Orientation.signs box17503_9_gram731_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram731_left := by decide +kernel

private def box17503_9_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram731_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram731_right : Option (Grid 11) := box17503_9_gram731_rightRows.map Grid.ofRows
private theorem box17503_9_gram731_right_eq : splitChild? row17503Orientation.signs box17503_9_gram731_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram731_right := by decide +kernel

private def box17503_9_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram731_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381))).map Grid.toRows)
private def box17503_9_gram732_run0 : Option (Grid 11) := box17503_9_gram732_run0Rows.map Grid.ofRows
private theorem box17503_9_gram732_run0_eq : (box17503_9_gram731_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381)) = box17503_9_gram732_run0 := by decide +kernel

private theorem box17503_9_gram732_run : box17503_9_gram731_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a381) = box17503_9_gram732_run0 :=
  box17503_9_gram732_run0_eq

private def box17503_9_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram732_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram732_left : Option (Grid 11) := box17503_9_gram732_leftRows.map Grid.ofRows
private theorem box17503_9_gram732_left_eq : splitChild? row17503Orientation.signs box17503_9_gram732_run0 0 0 1 8 (113152862739230) false = box17503_9_gram732_left := by decide +kernel

private def box17503_9_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram732_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram732_right : Option (Grid 11) := box17503_9_gram732_rightRows.map Grid.ofRows
private theorem box17503_9_gram732_right_eq : splitChild? row17503Orientation.signs box17503_9_gram732_run0 0 0 1 8 (113152862739230) true = box17503_9_gram732_right := by decide +kernel

private def box17503_9_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram732_left.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a09895a3a981a3819381a081908180312180))).map Grid.toRows)
private def box17503_9_gram733_run0 : Option (Grid 11) := box17503_9_gram733_run0Rows.map Grid.ofRows
private theorem box17503_9_gram733_run0_eq : (box17503_9_gram732_left.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a09895a3a981a3819381a081908180312180)) = box17503_9_gram733_run0 := by decide +kernel

private def box17503_9_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram733_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a098))).map Grid.toRows)
private def box17503_9_gram733_run8 : Option (Grid 11) := box17503_9_gram733_run8Rows.map Grid.ofRows
private theorem box17503_9_gram733_run8_eq : (box17503_9_gram733_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a098)) = box17503_9_gram733_run8 := by decide +kernel

private def box17503_9_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram733_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081))).map Grid.toRows)
private def box17503_9_gram733_run16 : Option (Grid 11) := box17503_9_gram733_run16Rows.map Grid.ofRows
private theorem box17503_9_gram733_run16_eq : (box17503_9_gram733_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a1a94191802180a920a285905292a1a081)) = box17503_9_gram733_run16 := by decide +kernel

private def box17503_9_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram733_run16.bind (run row17503Orientation.signs 3 0x90a2a09292a1))).map Grid.toRows)
private def box17503_9_gram733_run24 : Option (Grid 11) := box17503_9_gram733_run24Rows.map Grid.ofRows
private theorem box17503_9_gram733_run24_eq : (box17503_9_gram733_run16.bind (run row17503Orientation.signs 3 0x90a2a09292a1)) = box17503_9_gram733_run24 := by decide +kernel

private theorem box17503_9_gram733_run : box17503_9_gram732_left.bind (run row17503Orientation.signs 27 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a09895a3a981a3819381a081908180312180) = box17503_9_gram733_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a09895a3a981a3819381a081908180312180 box17503_9_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a098 box17503_9_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a09292a1a94191802180a920a285905292a1a081 box17503_9_gram733_run16_eq (box17503_9_gram733_run24_eq)))

def box17503_9_gram733 : Tree 11 := .close 27 0x90a2a09292a1a94191802180a920a285905292a1a081a2518231a9802180321051a850a8a09895a3a981a3819381a081908180312180
private theorem box17503_9_gram733_checked : box17503_9_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram732_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram733_run (by decide +kernel)

private def box17503_9_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram732_right.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_9_gram734_run0 : Option (Grid 11) := box17503_9_gram734_run0Rows.map Grid.ofRows
private theorem box17503_9_gram734_run0_eq : (box17503_9_gram732_right.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031)) = box17503_9_gram734_run0 := by decide +kernel

private def box17503_9_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram734_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a37183))).map Grid.toRows)
private def box17503_9_gram734_run8 : Option (Grid 11) := box17503_9_gram734_run8Rows.map Grid.ofRows
private theorem box17503_9_gram734_run8_eq : (box17503_9_gram734_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a37183)) = box17503_9_gram734_run8 := by decide +kernel

private def box17503_9_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram734_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a251849021802150))).map Grid.toRows)
private def box17503_9_gram734_run16 : Option (Grid 11) := box17503_9_gram734_run16Rows.map Grid.ofRows
private theorem box17503_9_gram734_run16_eq : (box17503_9_gram734_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a251849021802150)) = box17503_9_gram734_run16 := by decide +kernel

private def box17503_9_gram734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram734_run16.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a1))).map Grid.toRows)
private def box17503_9_gram734_run24 : Option (Grid 11) := box17503_9_gram734_run24Rows.map Grid.ofRows
private theorem box17503_9_gram734_run24_eq : (box17503_9_gram734_run16.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a1)) = box17503_9_gram734_run24 := by decide +kernel

private def box17503_9_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram734_run24.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a27172518231752164803210))).map Grid.toRows)
private def box17503_9_gram734_run32 : Option (Grid 11) := box17503_9_gram734_run32Rows.map Grid.ofRows
private theorem box17503_9_gram734_run32_eq : (box17503_9_gram734_run24.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762615275a1a27172518231752164803210)) = box17503_9_gram734_run32 := by decide +kernel

private def box17503_9_gram734_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram734_run32.bind (run row17503Orientation.signs 6 0x217672a5a285619491729762))).map Grid.toRows)
private def box17503_9_gram734_run40 : Option (Grid 11) := box17503_9_gram734_run40Rows.map Grid.ofRows
private theorem box17503_9_gram734_run40_eq : (box17503_9_gram734_run32.bind (run row17503Orientation.signs 6 0x217672a5a285619491729762)) = box17503_9_gram734_run40 := by decide +kernel

private theorem box17503_9_gram734_run : box17503_9_gram732_right.bind (run row17503Orientation.signs 46 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031) = box17503_9_gram734_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031 box17503_9_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a37183 box17503_9_gram734_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a251849021802150 box17503_9_gram734_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a1 box17503_9_gram734_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217672a5a285619491729762615275a1a27172518231752164803210 box17503_9_gram734_run32_eq (box17503_9_gram734_run40_eq)))))

def box17503_9_gram734 : Tree 11 := .close 46 0x217672a5a285619491729762615275a1a271725182317521648032105198729695436592605297a175a154a192a1978143814081a25184902180215075a891a851a850a85198a09895a3718387a184a1a981a3819381a08190818031
private theorem box17503_9_gram734_checked : box17503_9_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram732_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram734_run (by decide +kernel)

def box17503_9_gram732 : Tree 11 := .split 4 0x53a891a882a5a381 1 8 (113152862739230) box17503_9_gram733 box17503_9_gram734
private theorem box17503_9_gram732_checked : box17503_9_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram731_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram732_run box17503_9_gram732_left_eq box17503_9_gram732_right_eq box17503_9_gram733_checked box17503_9_gram734_checked

private def box17503_9_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram731_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_9_gram735_run0 : Option (Grid 11) := box17503_9_gram735_run0Rows.map Grid.ofRows
private theorem box17503_9_gram735_run0_eq : (box17503_9_gram731_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_9_gram735_run0 := by decide +kernel

private theorem box17503_9_gram735_run : box17503_9_gram731_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_9_gram735_run0 :=
  box17503_9_gram735_run0_eq

private def box17503_9_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram735_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram735_left : Option (Grid 11) := box17503_9_gram735_leftRows.map Grid.ofRows
private theorem box17503_9_gram735_left_eq : splitChild? row17503Orientation.signs box17503_9_gram735_run0 0 0 1 8 (113152862739230) false = box17503_9_gram735_left := by decide +kernel

private def box17503_9_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram735_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram735_right : Option (Grid 11) := box17503_9_gram735_rightRows.map Grid.ofRows
private theorem box17503_9_gram735_right_eq : splitChild? row17503Orientation.signs box17503_9_gram735_run0 0 0 1 8 (113152862739230) true = box17503_9_gram735_right := by decide +kernel

private def box17503_9_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram735_left.bind (run row17503Orientation.signs 8 0xa092905292a191802180a920a285905292a1a25182a0a98095802180a250215051a850a8a08190818031))).map Grid.toRows)
private def box17503_9_gram736_run0 : Option (Grid 11) := box17503_9_gram736_run0Rows.map Grid.ofRows
private theorem box17503_9_gram736_run0_eq : (box17503_9_gram735_left.bind (run row17503Orientation.signs 8 0xa092905292a191802180a920a285905292a1a25182a0a98095802180a250215051a850a8a08190818031)) = box17503_9_gram736_run0 := by decide +kernel

private def box17503_9_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram736_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a920a285905292a1a25182a0a9809580))).map Grid.toRows)
private def box17503_9_gram736_run8 : Option (Grid 11) := box17503_9_gram736_run8Rows.map Grid.ofRows
private theorem box17503_9_gram736_run8_eq : (box17503_9_gram736_run0.bind (run row17503Orientation.signs 8 0xa092905292a191802180a920a285905292a1a25182a0a9809580)) = box17503_9_gram736_run8 := by decide +kernel

private def box17503_9_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram736_run8.bind (run row17503Orientation.signs 5 0xa092905292a191802180))).map Grid.toRows)
private def box17503_9_gram736_run16 : Option (Grid 11) := box17503_9_gram736_run16Rows.map Grid.ofRows
private theorem box17503_9_gram736_run16_eq : (box17503_9_gram736_run8.bind (run row17503Orientation.signs 5 0xa092905292a191802180)) = box17503_9_gram736_run16 := by decide +kernel

private theorem box17503_9_gram736_run : box17503_9_gram735_left.bind (run row17503Orientation.signs 21 0xa092905292a191802180a920a285905292a1a25182a0a98095802180a250215051a850a8a08190818031) = box17503_9_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa092905292a191802180a920a285905292a1a25182a0a98095802180a250215051a850a8a08190818031 box17503_9_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a191802180a920a285905292a1a25182a0a9809580 box17503_9_gram736_run8_eq (box17503_9_gram736_run16_eq))

def box17503_9_gram736 : Tree 11 := .close 21 0xa092905292a191802180a920a285905292a1a25182a0a98095802180a250215051a850a8a08190818031
private theorem box17503_9_gram736_checked : box17503_9_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram735_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram736_run (by decide +kernel)

private def box17503_9_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram735_right.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180215051a850a884a1a081908140818031))).map Grid.toRows)
private def box17503_9_gram737_run0 : Option (Grid 11) := box17503_9_gram737_run0Rows.map Grid.ofRows
private theorem box17503_9_gram737_run0_eq : (box17503_9_gram735_right.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180215051a850a884a1a081908140818031)) = box17503_9_gram737_run0 := by decide +kernel

private def box17503_9_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram737_run0.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180))).map Grid.toRows)
private def box17503_9_gram737_run8 : Option (Grid 11) := box17503_9_gram737_run8Rows.map Grid.ofRows
private theorem box17503_9_gram737_run8_eq : (box17503_9_gram737_run0.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180)) = box17503_9_gram737_run8 := by decide +kernel

private def box17503_9_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram737_run8.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a2856052))).map Grid.toRows)
private def box17503_9_gram737_run16 : Option (Grid 11) := box17503_9_gram737_run16Rows.map Grid.ofRows
private theorem box17503_9_gram737_run16_eq : (box17503_9_gram737_run8.bind (run row17503Orientation.signs 8 0x429092804280824084204098429690a2905292a1648042802180a2856052)) = box17503_9_gram737_run16 := by decide +kernel

private def box17503_9_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram737_run16.bind (run row17503Orientation.signs 7 0x4290928042808240842040984296))).map Grid.toRows)
private def box17503_9_gram737_run24 : Option (Grid 11) := box17503_9_gram737_run24Rows.map Grid.ofRows
private theorem box17503_9_gram737_run24_eq : (box17503_9_gram737_run16.bind (run row17503Orientation.signs 7 0x4290928042808240842040984296)) = box17503_9_gram737_run24 := by decide +kernel

private theorem box17503_9_gram737_run : box17503_9_gram735_right.bind (run row17503Orientation.signs 31 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180215051a850a884a1a081908140818031) = box17503_9_gram737_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180215051a850a884a1a081908140818031 box17503_9_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180 box17503_9_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429092804280824084204098429690a2905292a1648042802180a2856052 box17503_9_gram737_run16_eq (box17503_9_gram737_run24_eq)))

def box17503_9_gram737 : Tree 11 := .close 31 0x429092804280824084204098429690a2905292a1648042802180a285605242a14081a25182a042a0a98095802180215051a850a884a1a081908140818031
private theorem box17503_9_gram737_checked : box17503_9_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram735_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram737_run (by decide +kernel)

def box17503_9_gram735 : Tree 11 := .split 2 0xa031a381 1 8 (113152862739230) box17503_9_gram736 box17503_9_gram737
private theorem box17503_9_gram735_checked : box17503_9_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram731_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram735_run box17503_9_gram735_left_eq box17503_9_gram735_right_eq box17503_9_gram736_checked box17503_9_gram737_checked

def box17503_9_gram731 : Tree 11 := .split 4 0x903191a891a451a4 8 10 (-135645544046629) box17503_9_gram732 box17503_9_gram735
private theorem box17503_9_gram731_checked : box17503_9_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram723_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram731_run box17503_9_gram731_left_eq box17503_9_gram731_right_eq box17503_9_gram732_checked box17503_9_gram735_checked

def box17503_9_gram723 : Tree 11 := .split 2 0x93818031 1 10 (135645544046627) box17503_9_gram724 box17503_9_gram731
private theorem box17503_9_gram723_checked : box17503_9_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram723_run box17503_9_gram723_left_eq box17503_9_gram723_right_eq box17503_9_gram724_checked box17503_9_gram731_checked

private def box17503_9_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram722_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031))).map Grid.toRows)
private def box17503_9_gram738_run0 : Option (Grid 11) := box17503_9_gram738_run0Rows.map Grid.ofRows
private theorem box17503_9_gram738_run0_eq : (box17503_9_gram722_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031)) = box17503_9_gram738_run0 := by decide +kernel

private theorem box17503_9_gram738_run : box17503_9_gram722_right.bind (run row17503Orientation.signs 5 0x903191a89381a0818031) = box17503_9_gram738_run0 :=
  box17503_9_gram738_run0_eq

private def box17503_9_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram738_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram738_left : Option (Grid 11) := box17503_9_gram738_leftRows.map Grid.ofRows
private theorem box17503_9_gram738_left_eq : splitChild? row17503Orientation.signs box17503_9_gram738_run0 0 0 1 10 (135645544046627) false = box17503_9_gram738_left := by decide +kernel

private def box17503_9_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram738_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram738_right : Option (Grid 11) := box17503_9_gram738_rightRows.map Grid.ofRows
private theorem box17503_9_gram738_right_eq : splitChild? row17503Orientation.signs box17503_9_gram738_run0 0 0 1 10 (135645544046627) true = box17503_9_gram738_right := by decide +kernel

private def box17503_9_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram738_left.bind (run row17503Orientation.signs 4 0x438184a140a1a371))).map Grid.toRows)
private def box17503_9_gram739_run0 : Option (Grid 11) := box17503_9_gram739_run0Rows.map Grid.ofRows
private theorem box17503_9_gram739_run0_eq : (box17503_9_gram738_left.bind (run row17503Orientation.signs 4 0x438184a140a1a371)) = box17503_9_gram739_run0 := by decide +kernel

private theorem box17503_9_gram739_run : box17503_9_gram738_left.bind (run row17503Orientation.signs 4 0x438184a140a1a371) = box17503_9_gram739_run0 :=
  box17503_9_gram739_run0_eq

private def box17503_9_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram739_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram739_left : Option (Grid 11) := box17503_9_gram739_leftRows.map Grid.ofRows
private theorem box17503_9_gram739_left_eq : splitChild? row17503Orientation.signs box17503_9_gram739_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram739_left := by decide +kernel

private def box17503_9_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram739_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram739_right : Option (Grid 11) := box17503_9_gram739_rightRows.map Grid.ofRows
private theorem box17503_9_gram739_right_eq : splitChild? row17503Orientation.signs box17503_9_gram739_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram739_right := by decide +kernel

private def box17503_9_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram739_left.bind (run row17503Orientation.signs 8 0x619475a154a1519864a795a374a19381a371a94175a853a891a851a87483718387a184a1))).map Grid.toRows)
private def box17503_9_gram740_run0 : Option (Grid 11) := box17503_9_gram740_run0Rows.map Grid.ofRows
private theorem box17503_9_gram740_run0_eq : (box17503_9_gram739_left.bind (run row17503Orientation.signs 8 0x619475a154a1519864a795a374a19381a371a94175a853a891a851a87483718387a184a1)) = box17503_9_gram740_run0 := by decide +kernel

private def box17503_9_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram740_run0.bind (run row17503Orientation.signs 8 0x619475a154a1519864a795a374a19381a371a941))).map Grid.toRows)
private def box17503_9_gram740_run8 : Option (Grid 11) := box17503_9_gram740_run8Rows.map Grid.ofRows
private theorem box17503_9_gram740_run8_eq : (box17503_9_gram740_run0.bind (run row17503Orientation.signs 8 0x619475a154a1519864a795a374a19381a371a941)) = box17503_9_gram740_run8 := by decide +kernel

private def box17503_9_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram740_run8.bind (run row17503Orientation.signs 2 0x619475a1))).map Grid.toRows)
private def box17503_9_gram740_run16 : Option (Grid 11) := box17503_9_gram740_run16Rows.map Grid.ofRows
private theorem box17503_9_gram740_run16_eq : (box17503_9_gram740_run8.bind (run row17503Orientation.signs 2 0x619475a1)) = box17503_9_gram740_run16 := by decide +kernel

private theorem box17503_9_gram740_run : box17503_9_gram739_left.bind (run row17503Orientation.signs 18 0x619475a154a1519864a795a374a19381a371a94175a853a891a851a87483718387a184a1) = box17503_9_gram740_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x619475a154a1519864a795a374a19381a371a94175a853a891a851a87483718387a184a1 box17503_9_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x619475a154a1519864a795a374a19381a371a941 box17503_9_gram740_run8_eq (box17503_9_gram740_run16_eq))

private def box17503_9_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram740_run16 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram740_left : Option (Grid 11) := box17503_9_gram740_leftRows.map Grid.ofRows
private theorem box17503_9_gram740_left_eq : splitChild? row17503Orientation.signs box17503_9_gram740_run16 0 0 1 8 (137542440410966) false = box17503_9_gram740_left := by decide +kernel

private def box17503_9_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram740_run16 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram740_right : Option (Grid 11) := box17503_9_gram740_rightRows.map Grid.ofRows
private theorem box17503_9_gram740_right_eq : splitChild? row17503Orientation.signs box17503_9_gram740_run16 0 0 1 8 (137542440410966) true = box17503_9_gram740_right := by decide +kernel

private def box17503_9_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram740_left.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543504387a184a193814381a08190818031))).map Grid.toRows)
private def box17503_9_gram741_run0 : Option (Grid 11) := box17503_9_gram741_run0Rows.map Grid.ofRows
private theorem box17503_9_gram741_run0_eq : (box17503_9_gram740_left.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543504387a184a193814381a08190818031)) = box17503_9_gram741_run0 := by decide +kernel

private def box17503_9_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram741_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543))).map Grid.toRows)
private def box17503_9_gram741_run8 : Option (Grid 11) := box17503_9_gram741_run8Rows.map Grid.ofRows
private theorem box17503_9_gram741_run8_eq : (box17503_9_gram741_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543)) = box17503_9_gram741_run8 := by decide +kernel

private def box17503_9_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram741_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031))).map Grid.toRows)
private def box17503_9_gram741_run16 : Option (Grid 11) := box17503_9_gram741_run16Rows.map Grid.ofRows
private theorem box17503_9_gram741_run16_eq : (box17503_9_gram741_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031)) = box17503_9_gram741_run16 := by decide +kernel

private def box17503_9_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram741_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690612092769076619460526571725164806120519895436052))).map Grid.toRows)
private def box17503_9_gram741_run24 : Option (Grid 11) := box17503_9_gram741_run24Rows.map Grid.ofRows
private theorem box17503_9_gram741_run24_eq : (box17503_9_gram741_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690612092769076619460526571725164806120519895436052)) = box17503_9_gram741_run24 := by decide +kernel

private def box17503_9_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram741_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a25186906120927690766194))).map Grid.toRows)
private def box17503_9_gram741_run32 : Option (Grid 11) := box17503_9_gram741_run32Rows.map Grid.ofRows
private theorem box17503_9_gram741_run32_eq : (box17503_9_gram741_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a25186906120927690766194)) = box17503_9_gram741_run32 := by decide +kernel

private def box17503_9_gram741_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram741_run32.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_9_gram741_run40 : Option (Grid 11) := box17503_9_gram741_run40Rows.map Grid.ofRows
private theorem box17503_9_gram741_run40_eq : (box17503_9_gram741_run32.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_9_gram741_run40 := by decide +kernel

private theorem box17503_9_gram741_run : box17503_9_gram740_left.bind (run row17503Orientation.signs 43 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543504387a184a193814381a08190818031) = box17503_9_gram741_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543504387a184a193814381a08190818031 box17503_9_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543 box17503_9_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031 box17503_9_gram741_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a160816571a2518690612092769076619460526571725164806120519895436052 box17503_9_gram741_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a160816571a25186906120927690766194 box17503_9_gram741_run32_eq (box17503_9_gram741_run40_eq)))))

def box17503_9_gram741 : Tree 11 := .close 43 0x9062605292a160816571a251869061209276907661946052657172516480612051989543605297a175a154a197814381408186717031849051a850a85198a098718370839543504387a184a193814381a08190818031
private theorem box17503_9_gram741_checked : box17503_9_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram741_run (by decide +kernel)

private def box17503_9_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram740_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_9_gram742_run0 : Option (Grid 11) := box17503_9_gram742_run0Rows.map Grid.ofRows
private theorem box17503_9_gram742_run0_eq : (box17503_9_gram740_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3718387a1a981a3819381a08190818031)) = box17503_9_gram742_run0 := by decide +kernel

private def box17503_9_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram742_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3))).map Grid.toRows)
private def box17503_9_gram742_run8 : Option (Grid 11) := box17503_9_gram742_run8Rows.map Grid.ofRows
private theorem box17503_9_gram742_run8_eq : (box17503_9_gram742_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3)) = box17503_9_gram742_run8 := by decide +kernel

private def box17503_9_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram742_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941))).map Grid.toRows)
private def box17503_9_gram742_run16 : Option (Grid 11) := box17503_9_gram742_run16Rows.map Grid.ofRows
private theorem box17503_9_gram742_run16_eq : (box17503_9_gram742_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a941)) = box17503_9_gram742_run16 := by decide +kernel

private theorem box17503_9_gram742_run : box17503_9_gram740_right.bind (run row17503Orientation.signs 24 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3718387a1a981a3819381a08190818031) = box17503_9_gram742_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3718387a1a981a3819381a08190818031 box17503_9_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3 box17503_9_gram742_run8_eq (box17503_9_gram742_run16_eq))

def box17503_9_gram742 : Tree 11 := .close 24 0x321032a921a9927697a1a2517251a941215091a851a850a85198a098508495a3718387a1a981a3819381a08190818031
private theorem box17503_9_gram742_checked : box17503_9_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram742_run (by decide +kernel)

def box17503_9_gram740 : Tree 11 := .split 18 0x619475a154a1519864a795a374a19381a371a94175a853a891a851a87483718387a184a1 1 8 (137542440410966) box17503_9_gram741 box17503_9_gram742
private theorem box17503_9_gram740_checked : box17503_9_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram739_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram740_run box17503_9_gram740_left_eq box17503_9_gram740_right_eq box17503_9_gram741_checked box17503_9_gram742_checked

private def box17503_9_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram739_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8))).map Grid.toRows)
private def box17503_9_gram743_run0 : Option (Grid 11) := box17503_9_gram743_run0Rows.map Grid.ofRows
private theorem box17503_9_gram743_run0_eq : (box17503_9_gram739_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8)) = box17503_9_gram743_run0 := by decide +kernel

private theorem box17503_9_gram743_run : box17503_9_gram739_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8) = box17503_9_gram743_run0 :=
  box17503_9_gram743_run0_eq

private def box17503_9_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram743_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram743_left : Option (Grid 11) := box17503_9_gram743_leftRows.map Grid.ofRows
private theorem box17503_9_gram743_left_eq : splitChild? row17503Orientation.signs box17503_9_gram743_run0 0 0 1 8 (137542440410966) false = box17503_9_gram743_left := by decide +kernel

private def box17503_9_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram743_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram743_right : Option (Grid 11) := box17503_9_gram743_rightRows.map Grid.ofRows
private theorem box17503_9_gram743_right_eq : splitChild? row17503Orientation.signs box17503_9_gram743_run0 0 0 1 8 (137542440410966) true = box17503_9_gram743_right := by decide +kernel

private def box17503_9_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram743_left.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a03151a8718387a184a1a381938190818031))).map Grid.toRows)
private def box17503_9_gram744_run0 : Option (Grid 11) := box17503_9_gram744_run0Rows.map Grid.ofRows
private theorem box17503_9_gram744_run0_eq : (box17503_9_gram743_left.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a03151a8718387a184a1a381938190818031)) = box17503_9_gram744_run0 := by decide +kernel

private def box17503_9_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram744_run0.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a031))).map Grid.toRows)
private def box17503_9_gram744_run8 : Option (Grid 11) := box17503_9_gram744_run8Rows.map Grid.ofRows
private theorem box17503_9_gram744_run8_eq : (box17503_9_gram744_run0.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a031)) = box17503_9_gram744_run8 := by decide +kernel

private def box17503_9_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram744_run8.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285))).map Grid.toRows)
private def box17503_9_gram744_run16 : Option (Grid 11) := box17503_9_gram744_run16Rows.map Grid.ofRows
private theorem box17503_9_gram744_run16_eq : (box17503_9_gram744_run8.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285)) = box17503_9_gram744_run16 := by decide +kernel

private def box17503_9_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram744_run16.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a285))).map Grid.toRows)
private def box17503_9_gram744_run24 : Option (Grid 11) := box17503_9_gram744_run24Rows.map Grid.ofRows
private theorem box17503_9_gram744_run24_eq : (box17503_9_gram744_run16.bind (run row17503Orientation.signs 8 0x21766194615272a1648091802180a285)) = box17503_9_gram744_run24 := by decide +kernel

private theorem box17503_9_gram744_run : box17503_9_gram743_left.bind (run row17503Orientation.signs 32 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a03151a8718387a184a1a381938190818031) = box17503_9_gram744_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a03151a8718387a184a1a381938190818031 box17503_9_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a031 box17503_9_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285 box17503_9_gram744_run16_eq (box17503_9_gram744_run24_eq)))

def box17503_9_gram744 : Tree 11 := .close 32 0x21766194615272a1648091802180a28586926592905292a182a021a0a980a285605282a050a89543a0814081a251a03151a8718387a184a1a381938190818031
private theorem box17503_9_gram744_checked : box17503_9_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram744_run (by decide +kernel)

private def box17503_9_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram743_right.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a850a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_9_gram745_run0 : Option (Grid 11) := box17503_9_gram745_run0Rows.map Grid.ofRows
private theorem box17503_9_gram745_run0_eq : (box17503_9_gram743_right.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a850a8718387a184a1a381a08190818031)) = box17503_9_gram745_run0 := by decide +kernel

private def box17503_9_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram745_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a8))).map Grid.toRows)
private def box17503_9_gram745_run8 : Option (Grid 11) := box17503_9_gram745_run8Rows.map Grid.ofRows
private theorem box17503_9_gram745_run8_eq : (box17503_9_gram745_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a8)) = box17503_9_gram745_run8 := by decide +kernel

private def box17503_9_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram745_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a19381))).map Grid.toRows)
private def box17503_9_gram745_run16 : Option (Grid 11) := box17503_9_gram745_run16Rows.map Grid.ofRows
private theorem box17503_9_gram745_run16_eq : (box17503_9_gram745_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a19381)) = box17503_9_gram745_run16 := by decide +kernel

private def box17503_9_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram745_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8))).map Grid.toRows)
private def box17503_9_gram745_run24 : Option (Grid 11) := box17503_9_gram745_run24Rows.map Grid.ofRows
private theorem box17503_9_gram745_run24_eq : (box17503_9_gram745_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8)) = box17503_9_gram745_run24 := by decide +kernel

private def box17503_9_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram745_run24.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1))).map Grid.toRows)
private def box17503_9_gram745_run32 : Option (Grid 11) := box17503_9_gram745_run32Rows.map Grid.ofRows
private theorem box17503_9_gram745_run32_eq : (box17503_9_gram745_run24.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661946052657164806120605275a1)) = box17503_9_gram745_run32 := by decide +kernel

private def box17503_9_gram745_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram745_run32.bind (run row17503Orientation.signs 6 0x605260816571869061205098))).map Grid.toRows)
private def box17503_9_gram745_run40 : Option (Grid 11) := box17503_9_gram745_run40Rows.map Grid.ofRows
private theorem box17503_9_gram745_run40_eq : (box17503_9_gram745_run32.bind (run row17503Orientation.signs 6 0x605260816571869061205098)) = box17503_9_gram745_run40 := by decide +kernel

private theorem box17503_9_gram745_run : box17503_9_gram743_right.bind (run row17503Orientation.signs 46 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a850a8718387a184a1a381a08190818031) = box17503_9_gram745_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a850a8718387a184a1a381a08190818031 box17503_9_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a8 box17503_9_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a19381 box17503_9_gram745_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8 box17503_9_gram745_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x605260816571869061205098907661946052657164806120605275a1 box17503_9_gram745_run32_eq (box17503_9_gram745_run40_eq)))))

def box17503_9_gram745 : Tree 11 := .close 46 0x605260816571869061205098907661946052657164806120605275a1867165715198619475a18490612095a8519864a79543605297a174a154a1938143817451a941703175a853a891a851a850a8718387a184a1a381a08190818031
private theorem box17503_9_gram745_checked : box17503_9_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram745_run (by decide +kernel)

def box17503_9_gram743 : Tree 11 := .split 4 0x504354a153a851a8 1 8 (137542440410966) box17503_9_gram744 box17503_9_gram745
private theorem box17503_9_gram743_checked : box17503_9_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram739_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram743_run box17503_9_gram743_left_eq box17503_9_gram743_right_eq box17503_9_gram744_checked box17503_9_gram745_checked

def box17503_9_gram739 : Tree 11 := .split 4 0x438184a140a1a371 8 10 (-135645544046629) box17503_9_gram740 box17503_9_gram743
private theorem box17503_9_gram739_checked : box17503_9_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram739_run box17503_9_gram739_left_eq box17503_9_gram739_right_eq box17503_9_gram740_checked box17503_9_gram743_checked

private def box17503_9_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram738_right.bind (run row17503Orientation.signs 8 0x75a15198619495a364a953a89381a371a94175a891a891a4718387a1))).map Grid.toRows)
private def box17503_9_gram746_run0 : Option (Grid 11) := box17503_9_gram746_run0Rows.map Grid.ofRows
private theorem box17503_9_gram746_run0_eq : (box17503_9_gram738_right.bind (run row17503Orientation.signs 8 0x75a15198619495a364a953a89381a371a94175a891a891a4718387a1)) = box17503_9_gram746_run0 := by decide +kernel

private def box17503_9_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram746_run0.bind (run row17503Orientation.signs 6 0x75a15198619495a364a953a8))).map Grid.toRows)
private def box17503_9_gram746_run8 : Option (Grid 11) := box17503_9_gram746_run8Rows.map Grid.ofRows
private theorem box17503_9_gram746_run8_eq : (box17503_9_gram746_run0.bind (run row17503Orientation.signs 6 0x75a15198619495a364a953a8)) = box17503_9_gram746_run8 := by decide +kernel

private theorem box17503_9_gram746_run : box17503_9_gram738_right.bind (run row17503Orientation.signs 14 0x75a15198619495a364a953a89381a371a94175a891a891a4718387a1) = box17503_9_gram746_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x75a15198619495a364a953a89381a371a94175a891a891a4718387a1 box17503_9_gram746_run0_eq (box17503_9_gram746_run8_eq)

private def box17503_9_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram746_run8 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram746_left : Option (Grid 11) := box17503_9_gram746_leftRows.map Grid.ofRows
private theorem box17503_9_gram746_left_eq : splitChild? row17503Orientation.signs box17503_9_gram746_run8 0 0 8 10 (-135645544046629) false = box17503_9_gram746_left := by decide +kernel

private def box17503_9_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram746_run8 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram746_right : Option (Grid 11) := box17503_9_gram746_rightRows.map Grid.ofRows
private theorem box17503_9_gram746_right_eq : splitChild? row17503Orientation.signs box17503_9_gram746_run8 0 0 8 10 (-135645544046629) true = box17503_9_gram746_right := by decide +kernel

private def box17503_9_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram746_left.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8519895a3718387a184a150a1a981a081))).map Grid.toRows)
private def box17503_9_gram747_run0 : Option (Grid 11) := box17503_9_gram747_run0Rows.map Grid.ofRows
private theorem box17503_9_gram747_run0_eq : (box17503_9_gram746_left.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8519895a3718387a184a150a1a981a081)) = box17503_9_gram747_run0 := by decide +kernel

private def box17503_9_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram747_run0.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8))).map Grid.toRows)
private def box17503_9_gram747_run8 : Option (Grid 11) := box17503_9_gram747_run8Rows.map Grid.ofRows
private theorem box17503_9_gram747_run8_eq : (box17503_9_gram747_run0.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8)) = box17503_9_gram747_run8 := by decide +kernel

private def box17503_9_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram747_run8.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a184918671))).map Grid.toRows)
private def box17503_9_gram747_run16 : Option (Grid 11) := box17503_9_gram747_run16Rows.map Grid.ofRows
private theorem box17503_9_gram747_run16_eq : (box17503_9_gram747_run8.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a184918671)) = box17503_9_gram747_run16 := by decide +kernel

private def box17503_9_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram747_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a96194))).map Grid.toRows)
private def box17503_9_gram747_run24 : Option (Grid 11) := box17503_9_gram747_run24Rows.map Grid.ofRows
private theorem box17503_9_gram747_run24_eq : (box17503_9_gram747_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619460846152605286716571725142519031648061a96194)) = box17503_9_gram747_run24 := by decide +kernel

private def box17503_9_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram747_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052))).map Grid.toRows)
private def box17503_9_gram747_run32 : Option (Grid 11) := box17503_9_gram747_run32Rows.map Grid.ofRows
private theorem box17503_9_gram747_run32_eq : (box17503_9_gram747_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194608461526052)) = box17503_9_gram747_run32 := by decide +kernel

private theorem box17503_9_gram747_run : box17503_9_gram746_left.bind (run row17503Orientation.signs 40 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8519895a3718387a184a150a1a981a081) = box17503_9_gram747_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8519895a3718387a184a150a1a981a081 box17503_9_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8 box17503_9_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a184918671 box17503_9_gram747_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409621769076619460846152605286716571725142519031648061a96194 box17503_9_gram747_run24_eq (box17503_9_gram747_run32_eq))))

def box17503_9_gram747 : Tree 11 := .close 40 0x4210409621769076619460846152605286716571725142519031648061a961945084605297a175a154a140a1849186716571a941703164a961a991a851a850a8519895a3718387a184a150a1a981a081
private theorem box17503_9_gram747_checked : box17503_9_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram746_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram747_run (by decide +kernel)

private def box17503_9_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram746_right.bind (run row17503Orientation.signs 2 0x54a195a8))).map Grid.toRows)
private def box17503_9_gram748_run0 : Option (Grid 11) := box17503_9_gram748_run0Rows.map Grid.ofRows
private theorem box17503_9_gram748_run0_eq : (box17503_9_gram746_right.bind (run row17503Orientation.signs 2 0x54a195a8)) = box17503_9_gram748_run0 := by decide +kernel

private theorem box17503_9_gram748_run : box17503_9_gram746_right.bind (run row17503Orientation.signs 2 0x54a195a8) = box17503_9_gram748_run0 :=
  box17503_9_gram748_run0_eq

private def box17503_9_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram748_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram748_left : Option (Grid 11) := box17503_9_gram748_leftRows.map Grid.ofRows
private theorem box17503_9_gram748_left_eq : splitChild? row17503Orientation.signs box17503_9_gram748_run0 0 0 1 8 (137542440410966) false = box17503_9_gram748_left := by decide +kernel

private def box17503_9_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram748_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram748_right : Option (Grid 11) := box17503_9_gram748_rightRows.map Grid.ofRows
private theorem box17503_9_gram748_right_eq : splitChild? row17503Orientation.signs box17503_9_gram748_run0 0 0 1 8 (137542440410966) true = box17503_9_gram748_right := by decide +kernel

private def box17503_9_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram748_left.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083504384a197814381a081908140818031))).map Grid.toRows)
private def box17503_9_gram749_run0 : Option (Grid 11) := box17503_9_gram749_run0Rows.map Grid.ofRows
private theorem box17503_9_gram749_run0_eq : (box17503_9_gram748_left.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083504384a197814381a081908140818031)) = box17503_9_gram749_run0 := by decide +kernel

private def box17503_9_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram749_run0.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083))).map Grid.toRows)
private def box17503_9_gram749_run8 : Option (Grid 11) := box17503_9_gram749_run8Rows.map Grid.ofRows
private theorem box17503_9_gram749_run8_eq : (box17503_9_gram749_run0.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083)) = box17503_9_gram749_run8 := by decide +kernel

private def box17503_9_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram749_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081))).map Grid.toRows)
private def box17503_9_gram749_run16 : Option (Grid 11) := box17503_9_gram749_run16Rows.map Grid.ofRows
private theorem box17503_9_gram749_run16_eq : (box17503_9_gram749_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571725164806120605297a175a14081)) = box17503_9_gram749_run16 := by decide +kernel

private def box17503_9_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram749_run16.bind (run row17503Orientation.signs 7 0x5120509821769076619461526052))).map Grid.toRows)
private def box17503_9_gram749_run24 : Option (Grid 11) := box17503_9_gram749_run24Rows.map Grid.ofRows
private theorem box17503_9_gram749_run24_eq : (box17503_9_gram749_run16.bind (run row17503Orientation.signs 7 0x5120509821769076619461526052)) = box17503_9_gram749_run24 := by decide +kernel

private theorem box17503_9_gram749_run : box17503_9_gram748_left.bind (run row17503Orientation.signs 31 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083504384a197814381a081908140818031) = box17503_9_gram749_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083504384a197814381a081908140818031 box17503_9_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083 box17503_9_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x51205098217690766194615260526571725164806120605297a175a14081 box17503_9_gram749_run16_eq (box17503_9_gram749_run24_eq)))

def box17503_9_gram749 : Tree 11 := .close 31 0x51205098217690766194615260526571725164806120605297a175a14081867170318490215050a85198a0987083504384a197814381a081908140818031
private theorem box17503_9_gram749_checked : box17503_9_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram748_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram749_run (by decide +kernel)

private def box17503_9_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram748_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a09850a1a981a08190818031))).map Grid.toRows)
private def box17503_9_gram750_run0 : Option (Grid 11) := box17503_9_gram750_run0Rows.map Grid.ofRows
private theorem box17503_9_gram750_run0_eq : (box17503_9_gram748_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a09850a1a981a08190818031)) = box17503_9_gram750_run0 := by decide +kernel

private def box17503_9_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram750_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a8))).map Grid.toRows)
private def box17503_9_gram750_run8 : Option (Grid 11) := box17503_9_gram750_run8Rows.map Grid.ofRows
private theorem box17503_9_gram750_run8_eq : (box17503_9_gram750_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a8)) = box17503_9_gram750_run8 := by decide +kernel

private def box17503_9_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram750_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571))).map Grid.toRows)
private def box17503_9_gram750_run16 : Option (Grid 11) := box17503_9_gram750_run16Rows.map Grid.ofRows
private theorem box17503_9_gram750_run16_eq : (box17503_9_gram750_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a193816571)) = box17503_9_gram750_run16 := by decide +kernel

private def box17503_9_gram750_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram750_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram750_run24 : Option (Grid 11) := box17503_9_gram750_run24Rows.map Grid.ofRows
private theorem box17503_9_gram750_run24_eq : (box17503_9_gram750_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram750_run24 := by decide +kernel

private theorem box17503_9_gram750_run : box17503_9_gram748_right.bind (run row17503Orientation.signs 25 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a09850a1a981a08190818031) = box17503_9_gram750_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a09850a1a981a08190818031 box17503_9_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a8 box17503_9_gram750_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a9927621766194615297a193816571 box17503_9_gram750_run16_eq (box17503_9_gram750_run24_eq)))

def box17503_9_gram750 : Tree 11 := .close 25 0x321032a9927621766194615297a193816571a2517251a941215064a991a861a851a850a85198a09850a1a981a08190818031
private theorem box17503_9_gram750_checked : box17503_9_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram748_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram750_run (by decide +kernel)

def box17503_9_gram748 : Tree 11 := .split 2 0x54a195a8 1 8 (137542440410966) box17503_9_gram749 box17503_9_gram750
private theorem box17503_9_gram748_checked : box17503_9_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram748_run box17503_9_gram748_left_eq box17503_9_gram748_right_eq box17503_9_gram749_checked box17503_9_gram750_checked

def box17503_9_gram746 : Tree 11 := .split 14 0x75a15198619495a364a953a89381a371a94175a891a891a4718387a1 8 10 (-135645544046629) box17503_9_gram747 box17503_9_gram748
private theorem box17503_9_gram746_checked : box17503_9_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram746_run box17503_9_gram746_left_eq box17503_9_gram746_right_eq box17503_9_gram747_checked box17503_9_gram748_checked

def box17503_9_gram738 : Tree 11 := .split 5 0x903191a89381a0818031 1 10 (135645544046627) box17503_9_gram739 box17503_9_gram746
private theorem box17503_9_gram738_checked : box17503_9_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram722_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram738_run box17503_9_gram738_left_eq box17503_9_gram738_right_eq box17503_9_gram739_checked box17503_9_gram746_checked

def box17503_9_gram722 : Tree 11 := .split 2 0x82a5a285 1 8 (125347651575098) box17503_9_gram723 box17503_9_gram738
theorem box17503_9_gram722_checked : box17503_9_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram722_run box17503_9_gram722_left_eq box17503_9_gram722_right_eq box17503_9_gram723_checked box17503_9_gram738_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
