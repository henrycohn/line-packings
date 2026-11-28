module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box09.Bounds

/-! # Gram checks for row 29713 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_9_gram26_run : box29713_9_gram0_right.bind (run row29713Orientation.signs 0 0x0) = box29713_9_gram0_right :=
  run_from_zero row29713Orientation.signs 0 box29713_9_gram0_right

private def box29713_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram0_right 0 0 5 10 (-73002110586650) false).map Grid.toRows)
private def box29713_9_gram26_left : Option (Grid 12) := box29713_9_gram26_leftRows.map Grid.ofRows
private theorem box29713_9_gram26_left_eq : splitChild? row29713Orientation.signs box29713_9_gram0_right 0 0 5 10 (-73002110586650) false = box29713_9_gram26_left := by decide +kernel

private def box29713_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram0_right 0 0 5 10 (-73002110586650) true).map Grid.toRows)
private def box29713_9_gram26_right : Option (Grid 12) := box29713_9_gram26_rightRows.map Grid.ofRows
private theorem box29713_9_gram26_right_eq : splitChild? row29713Orientation.signs box29713_9_gram0_right 0 0 5 10 (-73002110586650) true = box29713_9_gram26_right := by decide +kernel

private def box29713_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram26_left.bind (run row29713Orientation.signs 2 0x872171a5))).map Grid.toRows)
private def box29713_9_gram27_run0 : Option (Grid 12) := box29713_9_gram27_run0Rows.map Grid.ofRows
private theorem box29713_9_gram27_run0_eq : (box29713_9_gram26_left.bind (run row29713Orientation.signs 2 0x872171a5)) = box29713_9_gram27_run0 := by decide +kernel

private theorem box29713_9_gram27_run : box29713_9_gram26_left.bind (run row29713Orientation.signs 2 0x872171a5) = box29713_9_gram27_run0 :=
  box29713_9_gram27_run0_eq

private def box29713_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram27_run0 0 0 1 10 (142555250630694) false).map Grid.toRows)
private def box29713_9_gram27_left : Option (Grid 12) := box29713_9_gram27_leftRows.map Grid.ofRows
private theorem box29713_9_gram27_left_eq : splitChild? row29713Orientation.signs box29713_9_gram27_run0 0 0 1 10 (142555250630694) false = box29713_9_gram27_left := by decide +kernel

private def box29713_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram27_run0 0 0 1 10 (142555250630694) true).map Grid.toRows)
private def box29713_9_gram27_right : Option (Grid 12) := box29713_9_gram27_rightRows.map Grid.ofRows
private theorem box29713_9_gram27_right_eq : splitChild? row29713Orientation.signs box29713_9_gram27_run0 0 0 1 10 (142555250630694) true = box29713_9_gram27_right := by decide +kernel

private def box29713_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram27_left.bind (run row29713Orientation.signs 5 0x71a0a87443a1a451a031))).map Grid.toRows)
private def box29713_9_gram28_run0 : Option (Grid 12) := box29713_9_gram28_run0Rows.map Grid.ofRows
private theorem box29713_9_gram28_run0_eq : (box29713_9_gram27_left.bind (run row29713Orientation.signs 5 0x71a0a87443a1a451a031)) = box29713_9_gram28_run0 := by decide +kernel

private theorem box29713_9_gram28_run : box29713_9_gram27_left.bind (run row29713Orientation.signs 5 0x71a0a87443a1a451a031) = box29713_9_gram28_run0 :=
  box29713_9_gram28_run0_eq

private def box29713_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram28_run0 0 0 5 10 (-88215274770273) false).map Grid.toRows)
private def box29713_9_gram28_left : Option (Grid 12) := box29713_9_gram28_leftRows.map Grid.ofRows
private theorem box29713_9_gram28_left_eq : splitChild? row29713Orientation.signs box29713_9_gram28_run0 0 0 5 10 (-88215274770273) false = box29713_9_gram28_left := by decide +kernel

private def box29713_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram28_run0 0 0 5 10 (-88215274770273) true).map Grid.toRows)
private def box29713_9_gram28_right : Option (Grid 12) := box29713_9_gram28_rightRows.map Grid.ofRows
private theorem box29713_9_gram28_right_eq : splitChild? row29713Orientation.signs box29713_9_gram28_run0 0 0 5 10 (-88215274770273) true = box29713_9_gram28_right := by decide +kernel

private def box29713_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram28_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_9_gram29_run0 : Option (Grid 12) := box29713_9_gram29_run0Rows.map Grid.ofRows
private theorem box29713_9_gram29_run0_eq : (box29713_9_gram28_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_9_gram29_run0 := by decide +kernel

private theorem box29713_9_gram29_run : box29713_9_gram28_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_9_gram29_run0 :=
  box29713_9_gram29_run0_eq

def box29713_9_gram29 : Tree 12 := .close 1 0x41a5
private theorem box29713_9_gram29_checked : box29713_9_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram29_run (by decide +kernel)

private def box29713_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram28_right.bind (run row29713Orientation.signs 32 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a43183b985a64386836461838672b861a83164b5a874817487538543867287a185a1b461a83163ba83b964b576a5b3a5b36596b1b861b46176b5b6a5b4a573a561a5))).map Grid.toRows)
private def box29713_9_gram30_run0 : Option (Grid 12) := box29713_9_gram30_run0Rows.map Grid.ofRows
private theorem box29713_9_gram30_run0_eq : (box29713_9_gram28_right.bind (run row29713Orientation.signs 32 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a43183b985a64386836461838672b861a83164b5a874817487538543867287a185a1b461a83163ba83b964b576a5b3a5b36596b1b861b46176b5b6a5b4a573a561a5)) = box29713_9_gram30_run0 := by decide +kernel

private def box29713_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram30_run0.bind (run row29713Orientation.signs 32 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a431))).map Grid.toRows)
private def box29713_9_gram30_run32 : Option (Grid 12) := box29713_9_gram30_run32Rows.map Grid.ofRows
private theorem box29713_9_gram30_run32_eq : (box29713_9_gram30_run0.bind (run row29713Orientation.signs 32 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a431)) = box29713_9_gram30_run32 := by decide +kernel

private def box29713_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram30_run32.bind (run row29713Orientation.signs 6 0x806286b1b891b681803183b9))).map Grid.toRows)
private def box29713_9_gram30_run64 : Option (Grid 12) := box29713_9_gram30_run64Rows.map Grid.ofRows
private theorem box29713_9_gram30_run64_eq : (box29713_9_gram30_run32.bind (run row29713Orientation.signs 6 0x806286b1b891b681803183b9)) = box29713_9_gram30_run64 := by decide +kernel

private theorem box29713_9_gram30_run : box29713_9_gram28_right.bind (run row29713Orientation.signs 70 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a43183b985a64386836461838672b861a83164b5a874817487538543867287a185a1b461a83163ba83b964b576a5b3a5b36596b1b861b46176b5b6a5b4a573a561a5) = box29713_9_gram30_run64 :=
  run_from_eq row29713Orientation.signs 32 38 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a43183b985a64386836461838672b861a83164b5a874817487538543867287a185a1b461a83163ba83b964b576a5b3a5b36596b1b861b46176b5b6a5b4a573a561a5 box29713_9_gram30_run0_eq (run_from_eq row29713Orientation.signs 32 6 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a431 box29713_9_gram30_run32_eq (box29713_9_gram30_run64_eq))

def box29713_9_gram30 : Tree 12 := .close 70 0x806286b1b891b681803183b981b9b198b3a5b185836481546093618390838543604396b143a1b8919681b8615341a431803183b985a6438664b5b4a5a874815461838543b861b461a831a43183b985a64386836461838672b861a83164b5a874817487538543867287a185a1b461a83163ba83b964b576a5b3a5b36596b1b861b46176b5b6a5b4a573a561a5
private theorem box29713_9_gram30_checked : box29713_9_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram30_run (by decide +kernel)

def box29713_9_gram28 : Tree 12 := .split 5 0x71a0a87443a1a451a031 5 10 (-88215274770273) box29713_9_gram29 box29713_9_gram30
private theorem box29713_9_gram28_checked : box29713_9_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram28_run box29713_9_gram28_left_eq box29713_9_gram28_right_eq box29713_9_gram29_checked box29713_9_gram30_checked

private def box29713_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram27_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_9_gram31_run0 : Option (Grid 12) := box29713_9_gram31_run0Rows.map Grid.ofRows
private theorem box29713_9_gram31_run0_eq : (box29713_9_gram27_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_9_gram31_run0 := by decide +kernel

private theorem box29713_9_gram31_run : box29713_9_gram27_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_9_gram31_run0 :=
  box29713_9_gram31_run0_eq

def box29713_9_gram31 : Tree 12 := .close 1 0xa051
private theorem box29713_9_gram31_checked : box29713_9_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram31_run (by decide +kernel)

def box29713_9_gram27 : Tree 12 := .split 2 0x872171a5 1 10 (142555250630694) box29713_9_gram28 box29713_9_gram31
private theorem box29713_9_gram27_checked : box29713_9_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram27_run box29713_9_gram27_left_eq box29713_9_gram27_right_eq box29713_9_gram28_checked box29713_9_gram31_checked

private def box29713_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram26_right.bind (run row29713Orientation.signs 4 0xa5b6b6a5a5b6b6a5))).map Grid.toRows)
private def box29713_9_gram32_run0 : Option (Grid 12) := box29713_9_gram32_run0Rows.map Grid.ofRows
private theorem box29713_9_gram32_run0_eq : (box29713_9_gram26_right.bind (run row29713Orientation.signs 4 0xa5b6b6a5a5b6b6a5)) = box29713_9_gram32_run0 := by decide +kernel

private theorem box29713_9_gram32_run : box29713_9_gram26_right.bind (run row29713Orientation.signs 4 0xa5b6b6a5a5b6b6a5) = box29713_9_gram32_run0 :=
  box29713_9_gram32_run0_eq

private def box29713_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram32_run0 0 0 1 10 (150335789613059) false).map Grid.toRows)
private def box29713_9_gram32_left : Option (Grid 12) := box29713_9_gram32_leftRows.map Grid.ofRows
private theorem box29713_9_gram32_left_eq : splitChild? row29713Orientation.signs box29713_9_gram32_run0 0 0 1 10 (150335789613059) false = box29713_9_gram32_left := by decide +kernel

private def box29713_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram32_run0 0 0 1 10 (150335789613059) true).map Grid.toRows)
private def box29713_9_gram32_right : Option (Grid 12) := box29713_9_gram32_rightRows.map Grid.ofRows
private theorem box29713_9_gram32_right_eq : splitChild? row29713Orientation.signs box29713_9_gram32_run0 0 0 1 10 (150335789613059) true = box29713_9_gram32_right := by decide +kernel

private def box29713_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram32_left.bind (run row29713Orientation.signs 7 0xb86161a5b36596b1a5b676b5b6a5))).map Grid.toRows)
private def box29713_9_gram33_run0 : Option (Grid 12) := box29713_9_gram33_run0Rows.map Grid.ofRows
private theorem box29713_9_gram33_run0_eq : (box29713_9_gram32_left.bind (run row29713Orientation.signs 7 0xb86161a5b36596b1a5b676b5b6a5)) = box29713_9_gram33_run0 := by decide +kernel

private theorem box29713_9_gram33_run : box29713_9_gram32_left.bind (run row29713Orientation.signs 7 0xb86161a5b36596b1a5b676b5b6a5) = box29713_9_gram33_run0 :=
  box29713_9_gram33_run0_eq

private def box29713_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram33_run0 0 0 1 10 (132940854688177) false).map Grid.toRows)
private def box29713_9_gram33_left : Option (Grid 12) := box29713_9_gram33_leftRows.map Grid.ofRows
private theorem box29713_9_gram33_left_eq : splitChild? row29713Orientation.signs box29713_9_gram33_run0 0 0 1 10 (132940854688177) false = box29713_9_gram33_left := by decide +kernel

private def box29713_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram33_run0 0 0 1 10 (132940854688177) true).map Grid.toRows)
private def box29713_9_gram33_right : Option (Grid 12) := box29713_9_gram33_rightRows.map Grid.ofRows
private theorem box29713_9_gram33_right_eq : splitChild? row29713Orientation.signs box29713_9_gram33_run0 0 0 1 10 (132940854688177) true = box29713_9_gram33_right := by decide +kernel

private def box29713_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram33_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031))).map Grid.toRows)
private def box29713_9_gram34_run0 : Option (Grid 12) := box29713_9_gram34_run0Rows.map Grid.ofRows
private theorem box29713_9_gram34_run0_eq : (box29713_9_gram33_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031)) = box29713_9_gram34_run0 := by decide +kernel

private theorem box29713_9_gram34_run : box29713_9_gram33_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031) = box29713_9_gram34_run0 :=
  box29713_9_gram34_run0_eq

private def box29713_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram34_run0 0 0 5 10 (-63054022320495) false).map Grid.toRows)
private def box29713_9_gram34_left : Option (Grid 12) := box29713_9_gram34_leftRows.map Grid.ofRows
private theorem box29713_9_gram34_left_eq : splitChild? row29713Orientation.signs box29713_9_gram34_run0 0 0 5 10 (-63054022320495) false = box29713_9_gram34_left := by decide +kernel

private def box29713_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_9_gram34_run0 0 0 5 10 (-63054022320495) true).map Grid.toRows)
private def box29713_9_gram34_right : Option (Grid 12) := box29713_9_gram34_rightRows.map Grid.ofRows
private theorem box29713_9_gram34_right_eq : splitChild? row29713Orientation.signs box29713_9_gram34_run0 0 0 5 10 (-63054022320495) true = box29713_9_gram34_right := by decide +kernel

private def box29713_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram34_left.bind (run row29713Orientation.signs 31 0x863163ba83b9b398b3a5836481548563854343a1b8615341a43183b9438664b5836461838563867287a1b861b461a83163ba83b9b6a576a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_9_gram35_run0 : Option (Grid 12) := box29713_9_gram35_run0Rows.map Grid.ofRows
private theorem box29713_9_gram35_run0_eq : (box29713_9_gram34_left.bind (run row29713Orientation.signs 31 0x863163ba83b9b398b3a5836481548563854343a1b8615341a43183b9438664b5836461838563867287a1b861b461a83163ba83b9b6a576a5b4a5b3a561a5)) = box29713_9_gram35_run0 := by decide +kernel

private theorem box29713_9_gram35_run : box29713_9_gram34_left.bind (run row29713Orientation.signs 31 0x863163ba83b9b398b3a5836481548563854343a1b8615341a43183b9438664b5836461838563867287a1b861b461a83163ba83b9b6a576a5b4a5b3a561a5) = box29713_9_gram35_run0 :=
  box29713_9_gram35_run0_eq

def box29713_9_gram35 : Tree 12 := .close 31 0x863163ba83b9b398b3a5836481548563854343a1b8615341a43183b9438664b5836461838563867287a1b861b461a83163ba83b9b6a576a5b4a5b3a561a5
private theorem box29713_9_gram35_checked : box29713_9_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box29713_9_gram35_run (by decide +kernel)

private def box29713_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram34_right.bind (run row29713Orientation.signs 1 0xba65))).map Grid.toRows)
private def box29713_9_gram36_run0 : Option (Grid 12) := box29713_9_gram36_run0Rows.map Grid.ofRows
private theorem box29713_9_gram36_run0_eq : (box29713_9_gram34_right.bind (run row29713Orientation.signs 1 0xba65)) = box29713_9_gram36_run0 := by decide +kernel

private theorem box29713_9_gram36_run : box29713_9_gram34_right.bind (run row29713Orientation.signs 1 0xba65) = box29713_9_gram36_run0 :=
  box29713_9_gram36_run0_eq

def box29713_9_gram36 : Tree 12 := .close 1 0xba65
private theorem box29713_9_gram36_checked : box29713_9_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram36_run (by decide +kernel)

def box29713_9_gram34 : Tree 12 := .split 6 0xa87487b143a171a0a470a031 5 10 (-63054022320495) box29713_9_gram35 box29713_9_gram36
private theorem box29713_9_gram34_checked : box29713_9_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram34_run box29713_9_gram34_left_eq box29713_9_gram34_right_eq box29713_9_gram35_checked box29713_9_gram36_checked

private def box29713_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram33_right.bind (run row29713Orientation.signs 9 0xb196b18696b186b1b891968161a591a3a9b1))).map Grid.toRows)
private def box29713_9_gram37_run0 : Option (Grid 12) := box29713_9_gram37_run0Rows.map Grid.ofRows
private theorem box29713_9_gram37_run0_eq : (box29713_9_gram33_right.bind (run row29713Orientation.signs 9 0xb196b18696b186b1b891968161a591a3a9b1)) = box29713_9_gram37_run0 := by decide +kernel

private theorem box29713_9_gram37_run : box29713_9_gram33_right.bind (run row29713Orientation.signs 9 0xb196b18696b186b1b891968161a591a3a9b1) = box29713_9_gram37_run0 :=
  box29713_9_gram37_run0_eq

def box29713_9_gram37 : Tree 12 := .close 9 0xb196b18696b186b1b891968161a591a3a9b1
private theorem box29713_9_gram37_checked : box29713_9_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram37_run (by decide +kernel)

def box29713_9_gram33 : Tree 12 := .split 7 0xb86161a5b36596b1a5b676b5b6a5 1 10 (132940854688177) box29713_9_gram34 box29713_9_gram37
private theorem box29713_9_gram33_checked : box29713_9_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box29713_9_gram33_run box29713_9_gram33_left_eq box29713_9_gram33_right_eq box29713_9_gram34_checked box29713_9_gram37_checked

private def box29713_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_9_gram32_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_9_gram38_run0 : Option (Grid 12) := box29713_9_gram38_run0Rows.map Grid.ofRows
private theorem box29713_9_gram38_run0_eq : (box29713_9_gram32_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_9_gram38_run0 := by decide +kernel

private theorem box29713_9_gram38_run : box29713_9_gram32_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_9_gram38_run0 :=
  box29713_9_gram38_run0_eq

def box29713_9_gram38 : Tree 12 := .close 1 0xa051
private theorem box29713_9_gram38_checked : box29713_9_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box29713_9_gram38_run (by decide +kernel)

def box29713_9_gram32 : Tree 12 := .split 4 0xa5b6b6a5a5b6b6a5 1 10 (150335789613059) box29713_9_gram33 box29713_9_gram38
private theorem box29713_9_gram32_checked : box29713_9_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram32_run box29713_9_gram32_left_eq box29713_9_gram32_right_eq box29713_9_gram33_checked box29713_9_gram38_checked

def box29713_9_gram26 : Tree 12 := .split 0 0x0 5 10 (-73002110586650) box29713_9_gram27 box29713_9_gram32
theorem box29713_9_gram26_checked : box29713_9_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_9_gram26_run box29713_9_gram26_left_eq box29713_9_gram26_right_eq box29713_9_gram27_checked box29713_9_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
