module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12.Bounds

/-! # Gram checks for row 11439 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_12_gram32_run : box11439_12_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram4_right

private def box11439_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram4_right 0 0 3 5 (-71108139688007) false).map Grid.toRows)
private def box11439_12_gram32_left : Option (Grid 12) := box11439_12_gram32_leftRows.map Grid.ofRows
private theorem box11439_12_gram32_left_eq : splitChild? row11439Orientation.signs box11439_12_gram4_right 0 0 3 5 (-71108139688007) false = box11439_12_gram32_left := by decide +kernel

private def box11439_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram4_right 0 0 3 5 (-71108139688007) true).map Grid.toRows)
private def box11439_12_gram32_right : Option (Grid 12) := box11439_12_gram32_rightRows.map Grid.ofRows
private theorem box11439_12_gram32_right_eq : splitChild? row11439Orientation.signs box11439_12_gram4_right 0 0 3 5 (-71108139688007) true = box11439_12_gram32_right := by decide +kernel

private def box11439_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253))).map Grid.toRows)
private def box11439_12_gram33_run0 : Option (Grid 12) := box11439_12_gram33_run0Rows.map Grid.ofRows
private theorem box11439_12_gram33_run0_eq : (box11439_12_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253)) = box11439_12_gram33_run0 := by decide +kernel

private theorem box11439_12_gram33_run : box11439_12_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253) = box11439_12_gram33_run0 :=
  box11439_12_gram33_run0_eq

private def box11439_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram33_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram33_left : Option (Grid 12) := box11439_12_gram33_leftRows.map Grid.ofRows
private theorem box11439_12_gram33_left_eq : splitChild? row11439Orientation.signs box11439_12_gram33_run0 0 0 0 5 (70153573028455) false = box11439_12_gram33_left := by decide +kernel

private def box11439_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram33_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram33_right : Option (Grid 12) := box11439_12_gram33_rightRows.map Grid.ofRows
private theorem box11439_12_gram33_right_eq : splitChild? row11439Orientation.signs box11439_12_gram33_run0 0 0 0 5 (70153573028455) true = box11439_12_gram33_right := by decide +kernel

private def box11439_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram33_left.bind (run row11439Orientation.signs 32 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a72121305120321072a521a5a751a72121305120321021a5a25121305120321021a5a152a271213051203210a152a27121303210a1838150213051203210213032102150))).map Grid.toRows)
private def box11439_12_gram34_run0 : Option (Grid 12) := box11439_12_gram34_run0Rows.map Grid.ofRows
private theorem box11439_12_gram34_run0_eq : (box11439_12_gram33_left.bind (run row11439Orientation.signs 32 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a72121305120321072a521a5a751a72121305120321021a5a25121305120321021a5a152a271213051203210a152a27121303210a1838150213051203210213032102150)) = box11439_12_gram34_run0 := by decide +kernel

private def box11439_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram34_run0.bind (run row11439Orientation.signs 32 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a7212130))).map Grid.toRows)
private def box11439_12_gram34_run32 : Option (Grid 12) := box11439_12_gram34_run32Rows.map Grid.ofRows
private theorem box11439_12_gram34_run32_eq : (box11439_12_gram34_run0.bind (run row11439Orientation.signs 32 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a7212130)) = box11439_12_gram34_run32 := by decide +kernel

private def box11439_12_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram34_run32.bind (run row11439Orientation.signs 10 0x52a1a27172a521a551a2a152713272a1a271a751))).map Grid.toRows)
private def box11439_12_gram34_run64 : Option (Grid 12) := box11439_12_gram34_run64Rows.map Grid.ofRows
private theorem box11439_12_gram34_run64_eq : (box11439_12_gram34_run32.bind (run row11439Orientation.signs 10 0x52a1a27172a521a551a2a152713272a1a271a751)) = box11439_12_gram34_run64 := by decide +kernel

private theorem box11439_12_gram34_run : box11439_12_gram33_left.bind (run row11439Orientation.signs 74 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a72121305120321072a521a5a751a72121305120321021a5a25121305120321021a5a152a271213051203210a152a27121303210a1838150213051203210213032102150) = box11439_12_gram34_run64 :=
  run_from_eq row11439Orientation.signs 32 42 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a72121305120321072a521a5a751a72121305120321021a5a25121305120321021a5a152a271213051203210a152a27121303210a1838150213051203210213032102150 box11439_12_gram34_run0_eq (run_from_eq row11439Orientation.signs 32 10 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a7212130 box11439_12_gram34_run32_eq (box11439_12_gram34_run64_eq))

def box11439_12_gram34 : Tree 12 := .close 74 0x52a1a27172a521a551a2a152713272a1a271a751a72121305120321072a521a551a2a1527132a751a251a72121305120321072a521a5a1527132a751a251a72121305120321072a521a5a1527132a251a72121305120321072a521a5a751a72121305120321021a5a25121305120321021a5a152a271213051203210a152a27121303210a1838150213051203210213032102150
private theorem box11439_12_gram34_checked : box11439_12_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram34_run (by decide +kernel)

private def box11439_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram33_right.bind (run row11439Orientation.signs 2 0x70535130))).map Grid.toRows)
private def box11439_12_gram35_run0 : Option (Grid 12) := box11439_12_gram35_run0Rows.map Grid.ofRows
private theorem box11439_12_gram35_run0_eq : (box11439_12_gram33_right.bind (run row11439Orientation.signs 2 0x70535130)) = box11439_12_gram35_run0 := by decide +kernel

private theorem box11439_12_gram35_run : box11439_12_gram33_right.bind (run row11439Orientation.signs 2 0x70535130) = box11439_12_gram35_run0 :=
  box11439_12_gram35_run0_eq

private def box11439_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram35_run0 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box11439_12_gram35_left : Option (Grid 12) := box11439_12_gram35_leftRows.map Grid.ofRows
private theorem box11439_12_gram35_left_eq : splitChild? row11439Orientation.signs box11439_12_gram35_run0 0 0 3 10 (-140339654262072) false = box11439_12_gram35_left := by decide +kernel

private def box11439_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram35_run0 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box11439_12_gram35_right : Option (Grid 12) := box11439_12_gram35_rightRows.map Grid.ofRows
private theorem box11439_12_gram35_right_eq : splitChild? row11439Orientation.signs box11439_12_gram35_run0 0 0 3 10 (-140339654262072) true = box11439_12_gram35_right := by decide +kernel

private def box11439_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram35_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_12_gram36_run0 : Option (Grid 12) := box11439_12_gram36_run0Rows.map Grid.ofRows
private theorem box11439_12_gram36_run0_eq : (box11439_12_gram35_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753)) = box11439_12_gram36_run0 := by decide +kernel

private theorem box11439_12_gram36_run : box11439_12_gram35_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753) = box11439_12_gram36_run0 :=
  box11439_12_gram36_run0_eq

private def box11439_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram36_run0 0 0 3 5 (-93368128789781) false).map Grid.toRows)
private def box11439_12_gram36_left : Option (Grid 12) := box11439_12_gram36_leftRows.map Grid.ofRows
private theorem box11439_12_gram36_left_eq : splitChild? row11439Orientation.signs box11439_12_gram36_run0 0 0 3 5 (-93368128789781) false = box11439_12_gram36_left := by decide +kernel

private def box11439_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram36_run0 0 0 3 5 (-93368128789781) true).map Grid.toRows)
private def box11439_12_gram36_right : Option (Grid 12) := box11439_12_gram36_rightRows.map Grid.ofRows
private theorem box11439_12_gram36_right_eq : splitChild? row11439Orientation.signs box11439_12_gram36_run0 0 0 3 5 (-93368128789781) true = box11439_12_gram36_right := by decide +kernel

private def box11439_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram36_left.bind (run row11439Orientation.signs 8 0x80a5a08585a3a0835083a07380538530))).map Grid.toRows)
private def box11439_12_gram37_run0 : Option (Grid 12) := box11439_12_gram37_run0Rows.map Grid.ofRows
private theorem box11439_12_gram37_run0_eq : (box11439_12_gram36_left.bind (run row11439Orientation.signs 8 0x80a5a08585a3a0835083a07380538530)) = box11439_12_gram37_run0 := by decide +kernel

private theorem box11439_12_gram37_run : box11439_12_gram36_left.bind (run row11439Orientation.signs 8 0x80a5a08585a3a0835083a07380538530) = box11439_12_gram37_run0 :=
  box11439_12_gram37_run0_eq

def box11439_12_gram37 : Tree 12 := .close 8 0x80a5a08585a3a0835083a07380538530
private theorem box11439_12_gram37_checked : box11439_12_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram37_run (by decide +kernel)

private def box11439_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram36_right.bind (run row11439Orientation.signs 14 0x72a540a1a271215072a5a1835183a07381308053a271815085a3a753))).map Grid.toRows)
private def box11439_12_gram38_run0 : Option (Grid 12) := box11439_12_gram38_run0Rows.map Grid.ofRows
private theorem box11439_12_gram38_run0_eq : (box11439_12_gram36_right.bind (run row11439Orientation.signs 14 0x72a540a1a271215072a5a1835183a07381308053a271815085a3a753)) = box11439_12_gram38_run0 := by decide +kernel

private theorem box11439_12_gram38_run : box11439_12_gram36_right.bind (run row11439Orientation.signs 14 0x72a540a1a271215072a5a1835183a07381308053a271815085a3a753) = box11439_12_gram38_run0 :=
  box11439_12_gram38_run0_eq

private def box11439_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram38_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11439_12_gram38_left : Option (Grid 12) := box11439_12_gram38_leftRows.map Grid.ofRows
private theorem box11439_12_gram38_left_eq : splitChild? row11439Orientation.signs box11439_12_gram38_run0 0 0 0 5 (91936278800453) false = box11439_12_gram38_left := by decide +kernel

private def box11439_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram38_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11439_12_gram38_right : Option (Grid 12) := box11439_12_gram38_rightRows.map Grid.ofRows
private theorem box11439_12_gram38_right_eq : splitChild? row11439Orientation.signs box11439_12_gram38_run0 0 0 0 5 (91936278800453) true = box11439_12_gram38_right := by decide +kernel

private def box11439_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram38_left.bind (run row11439Orientation.signs 32 0x52a1a24121305120321021a442a1a2414210a4757453a15243214250215021305120a71032107432703240a1a2714321402151a0a15021303210a053a0524250215021303210))).map Grid.toRows)
private def box11439_12_gram39_run0 : Option (Grid 12) := box11439_12_gram39_run0Rows.map Grid.ofRows
private theorem box11439_12_gram39_run0_eq : (box11439_12_gram38_left.bind (run row11439Orientation.signs 32 0x52a1a24121305120321021a442a1a2414210a4757453a15243214250215021305120a71032107432703240a1a2714321402151a0a15021303210a053a0524250215021303210)) = box11439_12_gram39_run0 := by decide +kernel

private def box11439_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram39_run0.bind (run row11439Orientation.signs 3 0x52a1a2412130))).map Grid.toRows)
private def box11439_12_gram39_run32 : Option (Grid 12) := box11439_12_gram39_run32Rows.map Grid.ofRows
private theorem box11439_12_gram39_run32_eq : (box11439_12_gram39_run0.bind (run row11439Orientation.signs 3 0x52a1a2412130)) = box11439_12_gram39_run32 := by decide +kernel

private theorem box11439_12_gram39_run : box11439_12_gram38_left.bind (run row11439Orientation.signs 35 0x52a1a24121305120321021a442a1a2414210a4757453a15243214250215021305120a71032107432703240a1a2714321402151a0a15021303210a053a0524250215021303210) = box11439_12_gram39_run32 :=
  run_from_eq row11439Orientation.signs 32 3 0x52a1a24121305120321021a442a1a2414210a4757453a15243214250215021305120a71032107432703240a1a2714321402151a0a15021303210a053a0524250215021303210 box11439_12_gram39_run0_eq (box11439_12_gram39_run32_eq)

def box11439_12_gram39 : Tree 12 := .close 35 0x52a1a24121305120321021a442a1a2414210a4757453a15243214250215021305120a71032107432703240a1a2714321402151a0a15021303210a053a0524250215021303210
private theorem box11439_12_gram39_checked : box11439_12_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram39_run (by decide +kernel)

private def box11439_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram38_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_12_gram40_run0 : Option (Grid 12) := box11439_12_gram40_run0Rows.map Grid.ofRows
private theorem box11439_12_gram40_run0_eq : (box11439_12_gram38_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_12_gram40_run0 := by decide +kernel

private theorem box11439_12_gram40_run : box11439_12_gram38_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_12_gram40_run0 :=
  box11439_12_gram40_run0_eq

def box11439_12_gram40 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_12_gram40_checked : box11439_12_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram40_run (by decide +kernel)

def box11439_12_gram38 : Tree 12 := .split 14 0x72a540a1a271215072a5a1835183a07381308053a271815085a3a753 0 5 (91936278800453) box11439_12_gram39 box11439_12_gram40
private theorem box11439_12_gram38_checked : box11439_12_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram38_run box11439_12_gram38_left_eq box11439_12_gram38_right_eq box11439_12_gram39_checked box11439_12_gram40_checked

def box11439_12_gram36 : Tree 12 := .split 10 0xa052a27121303270a1837083815087a385a3a753 3 5 (-93368128789781) box11439_12_gram37 box11439_12_gram38
private theorem box11439_12_gram36_checked : box11439_12_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram36_run box11439_12_gram36_left_eq box11439_12_gram36_right_eq box11439_12_gram37_checked box11439_12_gram38_checked

private def box11439_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram35_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_12_gram41_run0 : Option (Grid 12) := box11439_12_gram41_run0Rows.map Grid.ofRows
private theorem box11439_12_gram41_run0_eq : (box11439_12_gram35_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753)) = box11439_12_gram41_run0 := by decide +kernel

private theorem box11439_12_gram41_run : box11439_12_gram35_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753) = box11439_12_gram41_run0 :=
  box11439_12_gram41_run0_eq

private def box11439_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram41_run0 0 0 3 5 (-93368128789781) false).map Grid.toRows)
private def box11439_12_gram41_left : Option (Grid 12) := box11439_12_gram41_leftRows.map Grid.ofRows
private theorem box11439_12_gram41_left_eq : splitChild? row11439Orientation.signs box11439_12_gram41_run0 0 0 3 5 (-93368128789781) false = box11439_12_gram41_left := by decide +kernel

private def box11439_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram41_run0 0 0 3 5 (-93368128789781) true).map Grid.toRows)
private def box11439_12_gram41_right : Option (Grid 12) := box11439_12_gram41_rightRows.map Grid.ofRows
private theorem box11439_12_gram41_right_eq : splitChild? row11439Orientation.signs box11439_12_gram41_run0 0 0 3 5 (-93368128789781) true = box11439_12_gram41_right := by decide +kernel

private def box11439_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram41_left.bind (run row11439Orientation.signs 19 0x71a2a17272a1a271a1502130321021a7a085a1835183a0835083a073a7538053815085305130))).map Grid.toRows)
private def box11439_12_gram42_run0 : Option (Grid 12) := box11439_12_gram42_run0Rows.map Grid.ofRows
private theorem box11439_12_gram42_run0_eq : (box11439_12_gram41_left.bind (run row11439Orientation.signs 19 0x71a2a17272a1a271a1502130321021a7a085a1835183a0835083a073a7538053815085305130)) = box11439_12_gram42_run0 := by decide +kernel

private theorem box11439_12_gram42_run : box11439_12_gram41_left.bind (run row11439Orientation.signs 19 0x71a2a17272a1a271a1502130321021a7a085a1835183a0835083a073a7538053815085305130) = box11439_12_gram42_run0 :=
  box11439_12_gram42_run0_eq

def box11439_12_gram42 : Tree 12 := .close 19 0x71a2a17272a1a271a1502130321021a7a085a1835183a0835083a073a7538053815085305130
private theorem box11439_12_gram42_checked : box11439_12_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram42_run (by decide +kernel)

private def box11439_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram41_right.bind (run row11439Orientation.signs 32 0xa72171a0a1707230a1302130321021a732a570a5a183a08370838073a052a27187a08170213032a570a5a1837083a07380738753a052a271815085a3a7537053))).map Grid.toRows)
private def box11439_12_gram43_run0 : Option (Grid 12) := box11439_12_gram43_run0Rows.map Grid.ofRows
private theorem box11439_12_gram43_run0_eq : (box11439_12_gram41_right.bind (run row11439Orientation.signs 32 0xa72171a0a1707230a1302130321021a732a570a5a183a08370838073a052a27187a08170213032a570a5a1837083a07380738753a052a271815085a3a7537053)) = box11439_12_gram43_run0 := by decide +kernel

private theorem box11439_12_gram43_run : box11439_12_gram41_right.bind (run row11439Orientation.signs 32 0xa72171a0a1707230a1302130321021a732a570a5a183a08370838073a052a27187a08170213032a570a5a1837083a07380738753a052a271815085a3a7537053) = box11439_12_gram43_run0 :=
  box11439_12_gram43_run0_eq

def box11439_12_gram43 : Tree 12 := .close 32 0xa72171a0a1707230a1302130321021a732a570a5a183a08370838073a052a27187a08170213032a570a5a1837083a07380738753a052a271815085a3a7537053
private theorem box11439_12_gram43_checked : box11439_12_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram43_run (by decide +kernel)

def box11439_12_gram41 : Tree 12 := .split 8 0x21303270a1837083815087a385a3a753 3 5 (-93368128789781) box11439_12_gram42 box11439_12_gram43
private theorem box11439_12_gram41_checked : box11439_12_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram41_run box11439_12_gram41_left_eq box11439_12_gram41_right_eq box11439_12_gram42_checked box11439_12_gram43_checked

def box11439_12_gram35 : Tree 12 := .split 2 0x70535130 3 10 (-140339654262072) box11439_12_gram36 box11439_12_gram41
private theorem box11439_12_gram35_checked : box11439_12_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram35_run box11439_12_gram35_left_eq box11439_12_gram35_right_eq box11439_12_gram36_checked box11439_12_gram41_checked

def box11439_12_gram33 : Tree 12 := .split 3 0x85a3a7534253 0 5 (70153573028455) box11439_12_gram34 box11439_12_gram35
private theorem box11439_12_gram33_checked : box11439_12_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram33_run box11439_12_gram33_left_eq box11439_12_gram33_right_eq box11439_12_gram34_checked box11439_12_gram35_checked

private theorem box11439_12_gram44_run : box11439_12_gram32_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram32_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram32_right

private def box11439_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram32_right 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11439_12_gram44_left : Option (Grid 12) := box11439_12_gram44_leftRows.map Grid.ofRows
private theorem box11439_12_gram44_left_eq : splitChild? row11439Orientation.signs box11439_12_gram32_right 0 0 0 5 (70153573028455) false = box11439_12_gram44_left := by decide +kernel

private def box11439_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram32_right 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11439_12_gram44_right : Option (Grid 12) := box11439_12_gram44_rightRows.map Grid.ofRows
private theorem box11439_12_gram44_right_eq : splitChild? row11439Orientation.signs box11439_12_gram32_right 0 0 0 5 (70153573028455) true = box11439_12_gram44_right := by decide +kernel

private def box11439_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_12_gram45_run0 : Option (Grid 12) := box11439_12_gram45_run0Rows.map Grid.ofRows
private theorem box11439_12_gram45_run0_eq : (box11439_12_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_12_gram45_run0 := by decide +kernel

private theorem box11439_12_gram45_run : box11439_12_gram44_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_12_gram45_run0 :=
  box11439_12_gram45_run0_eq

def box11439_12_gram45 : Tree 12 := .close 3 0x312021505130
private theorem box11439_12_gram45_checked : box11439_12_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram45_run (by decide +kernel)

private theorem box11439_12_gram46_run : box11439_12_gram44_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram44_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram44_right

private def box11439_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram44_right 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box11439_12_gram46_left : Option (Grid 12) := box11439_12_gram46_leftRows.map Grid.ofRows
private theorem box11439_12_gram46_left_eq : splitChild? row11439Orientation.signs box11439_12_gram44_right 0 0 3 10 (-140339654262072) false = box11439_12_gram46_left := by decide +kernel

private def box11439_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram44_right 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box11439_12_gram46_right : Option (Grid 12) := box11439_12_gram46_rightRows.map Grid.ofRows
private theorem box11439_12_gram46_right_eq : splitChild? row11439Orientation.signs box11439_12_gram44_right 0 0 3 10 (-140339654262072) true = box11439_12_gram46_right := by decide +kernel

private def box11439_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram46_left.bind (run row11439Orientation.signs 2 0x708387a3))).map Grid.toRows)
private def box11439_12_gram47_run0 : Option (Grid 12) := box11439_12_gram47_run0Rows.map Grid.ofRows
private theorem box11439_12_gram47_run0_eq : (box11439_12_gram46_left.bind (run row11439Orientation.signs 2 0x708387a3)) = box11439_12_gram47_run0 := by decide +kernel

private theorem box11439_12_gram47_run : box11439_12_gram46_left.bind (run row11439Orientation.signs 2 0x708387a3) = box11439_12_gram47_run0 :=
  box11439_12_gram47_run0_eq

private def box11439_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram47_run0 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram47_left : Option (Grid 12) := box11439_12_gram47_leftRows.map Grid.ofRows
private theorem box11439_12_gram47_left_eq : splitChild? row11439Orientation.signs box11439_12_gram47_run0 0 0 3 5 (-48848150586233) false = box11439_12_gram47_left := by decide +kernel

private def box11439_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram47_run0 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram47_right : Option (Grid 12) := box11439_12_gram47_rightRows.map Grid.ofRows
private theorem box11439_12_gram47_right_eq : splitChild? row11439Orientation.signs box11439_12_gram47_run0 0 0 3 5 (-48848150586233) true = box11439_12_gram47_right := by decide +kernel

private def box11439_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram47_left.bind (run row11439Orientation.signs 32 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150213032105183817221508230213032105183817221508230213032105183815021502130518370838073875332708170a27676a582a585a3a753875342537053))).map Grid.toRows)
private def box11439_12_gram48_run0 : Option (Grid 12) := box11439_12_gram48_run0Rows.map Grid.ofRows
private theorem box11439_12_gram48_run0_eq : (box11439_12_gram47_left.bind (run row11439Orientation.signs 32 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150213032105183817221508230213032105183817221508230213032105183815021502130518370838073875332708170a27676a582a585a3a753875342537053)) = box11439_12_gram48_run0 := by decide +kernel

private def box11439_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram48_run0.bind (run row11439Orientation.signs 32 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150))).map Grid.toRows)
private def box11439_12_gram48_run32 : Option (Grid 12) := box11439_12_gram48_run32Rows.map Grid.ofRows
private theorem box11439_12_gram48_run32_eq : (box11439_12_gram48_run0.bind (run row11439Orientation.signs 32 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150)) = box11439_12_gram48_run32 := by decide +kernel

private def box11439_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram48_run32.bind (run row11439Orientation.signs 2 0x63a56452))).map Grid.toRows)
private def box11439_12_gram48_run64 : Option (Grid 12) := box11439_12_gram48_run64Rows.map Grid.ofRows
private theorem box11439_12_gram48_run64_eq : (box11439_12_gram48_run32.bind (run row11439Orientation.signs 2 0x63a56452)) = box11439_12_gram48_run64 := by decide +kernel

private theorem box11439_12_gram48_run : box11439_12_gram47_left.bind (run row11439Orientation.signs 66 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150213032105183817221508230213032105183817221508230213032105183815021502130518370838073875332708170a27676a582a585a3a753875342537053) = box11439_12_gram48_run64 :=
  run_from_eq row11439Orientation.signs 32 34 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150213032105183817221508230213032105183817221508230213032105183815021502130518370838073875332708170a27676a582a585a3a753875342537053 box11439_12_gram48_run0_eq (run_from_eq row11439Orientation.signs 32 2 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150 box11439_12_gram48_run32_eq (box11439_12_gram48_run64_eq))

private def box11439_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram48_run64 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11439_12_gram48_left : Option (Grid 12) := box11439_12_gram48_leftRows.map Grid.ofRows
private theorem box11439_12_gram48_left_eq : splitChild? row11439Orientation.signs box11439_12_gram48_run64 0 0 0 5 (91936278800453) false = box11439_12_gram48_left := by decide +kernel

private def box11439_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram48_run64 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11439_12_gram48_right : Option (Grid 12) := box11439_12_gram48_rightRows.map Grid.ofRows
private theorem box11439_12_gram48_right_eq : splitChild? row11439Orientation.signs box11439_12_gram48_run64 0 0 0 5 (91936278800453) true = box11439_12_gram48_right := by decide +kernel

private def box11439_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram48_left.bind (run row11439Orientation.signs 13 0x52a1a2512130321021a55183a152532051203210213032102150))).map Grid.toRows)
private def box11439_12_gram49_run0 : Option (Grid 12) := box11439_12_gram49_run0Rows.map Grid.ofRows
private theorem box11439_12_gram49_run0_eq : (box11439_12_gram48_left.bind (run row11439Orientation.signs 13 0x52a1a2512130321021a55183a152532051203210213032102150)) = box11439_12_gram49_run0 := by decide +kernel

private theorem box11439_12_gram49_run : box11439_12_gram48_left.bind (run row11439Orientation.signs 13 0x52a1a2512130321021a55183a152532051203210213032102150) = box11439_12_gram49_run0 :=
  box11439_12_gram49_run0_eq

def box11439_12_gram49 : Tree 12 := .close 13 0x52a1a2512130321021a55183a152532051203210213032102150
private theorem box11439_12_gram49_checked : box11439_12_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram49_run (by decide +kernel)

private def box11439_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram48_right.bind (run row11439Orientation.signs 32 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a8865380536052653285a065a051a02130321063a860a863a48653a053a043653264326032432142502130321063a480534053a052643240a1432142503250215021303210))).map Grid.toRows)
private def box11439_12_gram50_run0 : Option (Grid 12) := box11439_12_gram50_run0Rows.map Grid.ofRows
private theorem box11439_12_gram50_run0_eq : (box11439_12_gram48_right.bind (run row11439Orientation.signs 32 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a8865380536052653285a065a051a02130321063a860a863a48653a053a043653264326032432142502130321063a480534053a052643240a1432142503250215021303210)) = box11439_12_gram50_run0 := by decide +kernel

private def box11439_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram50_run0.bind (run row11439Orientation.signs 32 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a886538053))).map Grid.toRows)
private def box11439_12_gram50_run32 : Option (Grid 12) := box11439_12_gram50_run32Rows.map Grid.ofRows
private theorem box11439_12_gram50_run32_eq : (box11439_12_gram50_run0.bind (run row11439Orientation.signs 32 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a886538053)) = box11439_12_gram50_run32 := by decide +kernel

private def box11439_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram50_run32.bind (run row11439Orientation.signs 7 0x3182813282312180825021308520))).map Grid.toRows)
private def box11439_12_gram50_run64 : Option (Grid 12) := box11439_12_gram50_run64Rows.map Grid.ofRows
private theorem box11439_12_gram50_run64_eq : (box11439_12_gram50_run32.bind (run row11439Orientation.signs 7 0x3182813282312180825021308520)) = box11439_12_gram50_run64 := by decide +kernel

private theorem box11439_12_gram50_run : box11439_12_gram48_right.bind (run row11439Orientation.signs 71 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a8865380536052653285a065a051a02130321063a860a863a48653a053a043653264326032432142502130321063a480534053a052643240a1432142503250215021303210) = box11439_12_gram50_run64 :=
  run_from_eq row11439Orientation.signs 32 39 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a8865380536052653285a065a051a02130321063a860a863a48653a053a043653264326032432142502130321063a480534053a052643240a1432142503250215021303210 box11439_12_gram50_run0_eq (run_from_eq row11439Orientation.signs 32 7 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a886538053 box11439_12_gram50_run32_eq (box11439_12_gram50_run64_eq))

def box11439_12_gram50 : Tree 12 := .close 71 0x3182813282312180825021308520321082a621835082813286a02130321082a62183a0838052605286a065a082502130321060a882a68053605286a085a065a0865021502130321060a8865380536052653285a065a051a02130321063a860a863a48653a053a043653264326032432142502130321063a480534053a052643240a1432142503250215021303210
private theorem box11439_12_gram50_checked : box11439_12_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram50_run (by decide +kernel)

def box11439_12_gram48 : Tree 12 := .split 66 0x63a56452a152653240a121304210321063a55183a25365a28172a15240a121303210a1835183a073a25381722150213032105183817221502130321051838172a0522150213032105183817221508230213032105183817221508230213032105183815021502130518370838073875332708170a27676a582a585a3a753875342537053 0 5 (91936278800453) box11439_12_gram49 box11439_12_gram50
private theorem box11439_12_gram48_checked : box11439_12_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram48_run box11439_12_gram48_left_eq box11439_12_gram48_right_eq box11439_12_gram49_checked box11439_12_gram50_checked

private def box11439_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram47_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_12_gram51_run0 : Option (Grid 12) := box11439_12_gram51_run0Rows.map Grid.ofRows
private theorem box11439_12_gram51_run0_eq : (box11439_12_gram47_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_12_gram51_run0 := by decide +kernel

private theorem box11439_12_gram51_run : box11439_12_gram47_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_12_gram51_run0 :=
  box11439_12_gram51_run0_eq

def box11439_12_gram51 : Tree 12 := .close 2 0xa076a753
private theorem box11439_12_gram51_checked : box11439_12_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram51_run (by decide +kernel)

def box11439_12_gram47 : Tree 12 := .split 2 0x708387a3 3 5 (-48848150586233) box11439_12_gram48 box11439_12_gram51
private theorem box11439_12_gram47_checked : box11439_12_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box11439_12_gram47_run box11439_12_gram47_left_eq box11439_12_gram47_right_eq box11439_12_gram48_checked box11439_12_gram51_checked

private theorem box11439_12_gram52_run : box11439_12_gram46_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram46_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram46_right

private def box11439_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram46_right 0 0 3 5 (-48848150586233) false).map Grid.toRows)
private def box11439_12_gram52_left : Option (Grid 12) := box11439_12_gram52_leftRows.map Grid.ofRows
private theorem box11439_12_gram52_left_eq : splitChild? row11439Orientation.signs box11439_12_gram46_right 0 0 3 5 (-48848150586233) false = box11439_12_gram52_left := by decide +kernel

private def box11439_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram46_right 0 0 3 5 (-48848150586233) true).map Grid.toRows)
private def box11439_12_gram52_right : Option (Grid 12) := box11439_12_gram52_rightRows.map Grid.ofRows
private theorem box11439_12_gram52_right_eq : splitChild? row11439Orientation.signs box11439_12_gram46_right 0 0 3 5 (-48848150586233) true = box11439_12_gram52_right := by decide +kernel

private def box11439_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram52_left.bind (run row11439Orientation.signs 32 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a05221502130321051838172215021303210518381722150213032105183817221508230213032105183817282302130321021502130a2765183a073327081707083875376a582a585a3a7537053))).map Grid.toRows)
private def box11439_12_gram53_run0 : Option (Grid 12) := box11439_12_gram53_run0Rows.map Grid.ofRows
private theorem box11439_12_gram53_run0_eq : (box11439_12_gram52_left.bind (run row11439Orientation.signs 32 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a05221502130321051838172215021303210518381722150213032105183817221508230213032105183817282302130321021502130a2765183a073327081707083875376a582a585a3a7537053)) = box11439_12_gram53_run0 := by decide +kernel

private def box11439_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram53_run0.bind (run row11439Orientation.signs 32 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a052215021303210518381722150))).map Grid.toRows)
private def box11439_12_gram53_run32 : Option (Grid 12) := box11439_12_gram53_run32Rows.map Grid.ofRows
private theorem box11439_12_gram53_run32_eq : (box11439_12_gram53_run0.bind (run row11439Orientation.signs 32 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a052215021303210518381722150)) = box11439_12_gram53_run32 := by decide +kernel

private def box11439_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram53_run32.bind (run row11439Orientation.signs 8 0xa05250323241a0415021402121502130))).map Grid.toRows)
private def box11439_12_gram53_run64 : Option (Grid 12) := box11439_12_gram53_run64Rows.map Grid.ofRows
private theorem box11439_12_gram53_run64_eq : (box11439_12_gram53_run32.bind (run row11439Orientation.signs 8 0xa05250323241a0415021402121502130)) = box11439_12_gram53_run64 := by decide +kernel

private theorem box11439_12_gram53_run : box11439_12_gram52_left.bind (run row11439Orientation.signs 72 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a05221502130321051838172215021303210518381722150213032105183817221508230213032105183817282302130321021502130a2765183a073327081707083875376a582a585a3a7537053) = box11439_12_gram53_run64 :=
  run_from_eq row11439Orientation.signs 32 40 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a05221502130321051838172215021303210518381722150213032105183817221508230213032105183817282302130321021502130a2765183a073327081707083875376a582a585a3a7537053 box11439_12_gram53_run0_eq (run_from_eq row11439Orientation.signs 32 8 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a052215021303210518381722150 box11439_12_gram53_run32_eq (box11439_12_gram53_run64_eq))

def box11439_12_gram53 : Tree 12 := .close 72 0xa05250323241a041502140212150213043204210321032a5a1835183a2534253817240a1a271402121502130321032a5a183518342538172a27121303210a1838172a05221502130321051838172215021303210518381722150213032105183817221508230213032105183817282302130321021502130a2765183a073327081707083875376a582a585a3a7537053
private theorem box11439_12_gram53_checked : box11439_12_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box11439_12_gram53_run (by decide +kernel)

private def box11439_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_gram52_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130))).map Grid.toRows)
private def box11439_12_gram54_run0 : Option (Grid 12) := box11439_12_gram54_run0Rows.map Grid.ofRows
private theorem box11439_12_gram54_run0_eq : (box11439_12_gram52_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130)) = box11439_12_gram54_run0 := by decide +kernel

private theorem box11439_12_gram54_run : box11439_12_gram52_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130) = box11439_12_gram54_run0 :=
  box11439_12_gram54_run0_eq

def box11439_12_gram54 : Tree 12 := .close 6 0x312032a5a276a75321505130
private theorem box11439_12_gram54_checked : box11439_12_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box11439_12_gram54_run (by decide +kernel)

def box11439_12_gram52 : Tree 12 := .split 0 0x0 3 5 (-48848150586233) box11439_12_gram53 box11439_12_gram54
private theorem box11439_12_gram52_checked : box11439_12_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram52_run box11439_12_gram52_left_eq box11439_12_gram52_right_eq box11439_12_gram53_checked box11439_12_gram54_checked

def box11439_12_gram46 : Tree 12 := .split 0 0x0 3 10 (-140339654262072) box11439_12_gram47 box11439_12_gram52
private theorem box11439_12_gram46_checked : box11439_12_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram46_run box11439_12_gram46_left_eq box11439_12_gram46_right_eq box11439_12_gram47_checked box11439_12_gram52_checked

def box11439_12_gram44 : Tree 12 := .split 0 0x0 0 5 (70153573028455) box11439_12_gram45 box11439_12_gram46
private theorem box11439_12_gram44_checked : box11439_12_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram44_run box11439_12_gram44_left_eq box11439_12_gram44_right_eq box11439_12_gram45_checked box11439_12_gram46_checked

def box11439_12_gram32 : Tree 12 := .split 0 0x0 3 5 (-71108139688007) box11439_12_gram33 box11439_12_gram44
theorem box11439_12_gram32_checked : box11439_12_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_12_gram32_run box11439_12_gram32_left_eq box11439_12_gram32_right_eq box11439_12_gram33_checked box11439_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
