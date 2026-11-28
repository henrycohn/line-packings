module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box03.Bounds

/-! # Gram checks for row 27029 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
private def box27029_3_gram26_run0 : Option (Grid 12) := box27029_3_gram26_run0Rows.map Grid.ofRows
private theorem box27029_3_gram26_run0_eq : (box27029_3_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_3_gram26_run0 := by decide +kernel

private theorem box27029_3_gram26_run : box27029_3_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_3_gram26_run0 :=
  box27029_3_gram26_run0_eq

private def box27029_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram26_run0 0 0 3 11 (-78806111863024) false).map Grid.toRows)
private def box27029_3_gram26_left : Option (Grid 12) := box27029_3_gram26_leftRows.map Grid.ofRows
private theorem box27029_3_gram26_left_eq : splitChild? row27029Orientation.signs box27029_3_gram26_run0 0 0 3 11 (-78806111863024) false = box27029_3_gram26_left := by decide +kernel

private def box27029_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram26_run0 0 0 3 11 (-78806111863024) true).map Grid.toRows)
private def box27029_3_gram26_right : Option (Grid 12) := box27029_3_gram26_rightRows.map Grid.ofRows
private theorem box27029_3_gram26_right_eq : splitChild? row27029Orientation.signs box27029_3_gram26_run0 0 0 3 11 (-78806111863024) true = box27029_3_gram26_right := by decide +kernel

private def box27029_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram26_left.bind (run row27029Orientation.signs 21 0xa341a431a143a341a4b0a0b4b043b431a4b0b143b4a0b043b051a051b431a153a053b143a3b8a3b5b483))).map Grid.toRows)
private def box27029_3_gram27_run0 : Option (Grid 12) := box27029_3_gram27_run0Rows.map Grid.ofRows
private theorem box27029_3_gram27_run0_eq : (box27029_3_gram26_left.bind (run row27029Orientation.signs 21 0xa341a431a143a341a4b0a0b4b043b431a4b0b143b4a0b043b051a051b431a153a053b143a3b8a3b5b483)) = box27029_3_gram27_run0 := by decide +kernel

private theorem box27029_3_gram27_run : box27029_3_gram26_left.bind (run row27029Orientation.signs 21 0xa341a431a143a341a4b0a0b4b043b431a4b0b143b4a0b043b051a051b431a153a053b143a3b8a3b5b483) = box27029_3_gram27_run0 :=
  box27029_3_gram27_run0_eq

def box27029_3_gram27 : Tree 12 := .close 21 0xa341a431a143a341a4b0a0b4b043b431a4b0b143b4a0b043b051a051b431a153a053b143a3b8a3b5b483
private theorem box27029_3_gram27_checked : box27029_3_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram27_run (by decide +kernel)

private theorem box27029_3_gram28_run : box27029_3_gram26_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram26_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram26_right

private def box27029_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram26_right 0 0 1 11 (160269809620902) false).map Grid.toRows)
private def box27029_3_gram28_left : Option (Grid 12) := box27029_3_gram28_leftRows.map Grid.ofRows
private theorem box27029_3_gram28_left_eq : splitChild? row27029Orientation.signs box27029_3_gram26_right 0 0 1 11 (160269809620902) false = box27029_3_gram28_left := by decide +kernel

private def box27029_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram26_right 0 0 1 11 (160269809620902) true).map Grid.toRows)
private def box27029_3_gram28_right : Option (Grid 12) := box27029_3_gram28_rightRows.map Grid.ofRows
private theorem box27029_3_gram28_right_eq : splitChild? row27029Orientation.signs box27029_3_gram26_right 0 0 1 11 (160269809620902) true = box27029_3_gram28_right := by decide +kernel

private def box27029_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_3_gram29_run0 : Option (Grid 12) := box27029_3_gram29_run0Rows.map Grid.ofRows
private theorem box27029_3_gram29_run0_eq : (box27029_3_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_3_gram29_run0 := by decide +kernel

private theorem box27029_3_gram29_run : box27029_3_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_3_gram29_run0 :=
  box27029_3_gram29_run0_eq

private def box27029_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram29_run0 0 0 3 11 (-47817188509833) false).map Grid.toRows)
private def box27029_3_gram29_left : Option (Grid 12) := box27029_3_gram29_leftRows.map Grid.ofRows
private theorem box27029_3_gram29_left_eq : splitChild? row27029Orientation.signs box27029_3_gram29_run0 0 0 3 11 (-47817188509833) false = box27029_3_gram29_left := by decide +kernel

private def box27029_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram29_run0 0 0 3 11 (-47817188509833) true).map Grid.toRows)
private def box27029_3_gram29_right : Option (Grid 12) := box27029_3_gram29_rightRows.map Grid.ofRows
private theorem box27029_3_gram29_right_eq : splitChild? row27029Orientation.signs box27029_3_gram29_run0 0 0 3 11 (-47817188509833) true = box27029_3_gram29_right := by decide +kernel

private def box27029_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_3_gram30_run0 : Option (Grid 12) := box27029_3_gram30_run0Rows.map Grid.ofRows
private theorem box27029_3_gram30_run0_eq : (box27029_3_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_3_gram30_run0 := by decide +kernel

private theorem box27029_3_gram30_run : box27029_3_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_3_gram30_run0 :=
  box27029_3_gram30_run0_eq

private def box27029_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram30_run0 0 0 1 11 (137771901048230) false).map Grid.toRows)
private def box27029_3_gram30_left : Option (Grid 12) := box27029_3_gram30_leftRows.map Grid.ofRows
private theorem box27029_3_gram30_left_eq : splitChild? row27029Orientation.signs box27029_3_gram30_run0 0 0 1 11 (137771901048230) false = box27029_3_gram30_left := by decide +kernel

private def box27029_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram30_run0 0 0 1 11 (137771901048230) true).map Grid.toRows)
private def box27029_3_gram30_right : Option (Grid 12) := box27029_3_gram30_rightRows.map Grid.ofRows
private theorem box27029_3_gram30_right_eq : splitChild? row27029Orientation.signs box27029_3_gram30_run0 0 0 1 11 (137771901048230) true = box27029_3_gram30_right := by decide +kernel

private def box27029_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram30_left.bind (run row27029Orientation.signs 4 0xa1b550b1b451b031))).map Grid.toRows)
private def box27029_3_gram31_run0 : Option (Grid 12) := box27029_3_gram31_run0Rows.map Grid.ofRows
private theorem box27029_3_gram31_run0_eq : (box27029_3_gram30_left.bind (run row27029Orientation.signs 4 0xa1b550b1b451b031)) = box27029_3_gram31_run0 := by decide +kernel

private theorem box27029_3_gram31_run : box27029_3_gram30_left.bind (run row27029Orientation.signs 4 0xa1b550b1b451b031) = box27029_3_gram31_run0 :=
  box27029_3_gram31_run0_eq

private def box27029_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram31_run0 0 0 3 11 (-63311650186429) false).map Grid.toRows)
private def box27029_3_gram31_left : Option (Grid 12) := box27029_3_gram31_leftRows.map Grid.ofRows
private theorem box27029_3_gram31_left_eq : splitChild? row27029Orientation.signs box27029_3_gram31_run0 0 0 3 11 (-63311650186429) false = box27029_3_gram31_left := by decide +kernel

private def box27029_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram31_run0 0 0 3 11 (-63311650186429) true).map Grid.toRows)
private def box27029_3_gram31_right : Option (Grid 12) := box27029_3_gram31_rightRows.map Grid.ofRows
private theorem box27029_3_gram31_right_eq : splitChild? row27029Orientation.signs box27029_3_gram31_run0 0 0 3 11 (-63311650186429) true = box27029_3_gram31_right := by decide +kernel

private def box27029_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram31_left.bind (run row27029Orientation.signs 20 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1a051a3b8b053b04350b1b431b031))).map Grid.toRows)
private def box27029_3_gram32_run0 : Option (Grid 12) := box27029_3_gram32_run0Rows.map Grid.ofRows
private theorem box27029_3_gram32_run0_eq : (box27029_3_gram31_left.bind (run row27029Orientation.signs 20 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1a051a3b8b053b04350b1b431b031)) = box27029_3_gram32_run0 := by decide +kernel

private theorem box27029_3_gram32_run : box27029_3_gram31_left.bind (run row27029Orientation.signs 20 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1a051a3b8b053b04350b1b431b031) = box27029_3_gram32_run0 :=
  box27029_3_gram32_run0_eq

def box27029_3_gram32 : Tree 12 := .close 20 0x73b873b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a05350b1a051a3b8b053b04350b1b431b031
private theorem box27029_3_gram32_checked : box27029_3_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram32_run (by decide +kernel)

private def box27029_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram31_right.bind (run row27029Orientation.signs 3 0xb410b031b053))).map Grid.toRows)
private def box27029_3_gram33_run0 : Option (Grid 12) := box27029_3_gram33_run0Rows.map Grid.ofRows
private theorem box27029_3_gram33_run0_eq : (box27029_3_gram31_right.bind (run row27029Orientation.signs 3 0xb410b031b053)) = box27029_3_gram33_run0 := by decide +kernel

private theorem box27029_3_gram33_run : box27029_3_gram31_right.bind (run row27029Orientation.signs 3 0xb410b031b053) = box27029_3_gram33_run0 :=
  box27029_3_gram33_run0_eq

private def box27029_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram33_run0 0 0 1 11 (126522946761894) false).map Grid.toRows)
private def box27029_3_gram33_left : Option (Grid 12) := box27029_3_gram33_leftRows.map Grid.ofRows
private theorem box27029_3_gram33_left_eq : splitChild? row27029Orientation.signs box27029_3_gram33_run0 0 0 1 11 (126522946761894) false = box27029_3_gram33_left := by decide +kernel

private def box27029_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram33_run0 0 0 1 11 (126522946761894) true).map Grid.toRows)
private def box27029_3_gram33_right : Option (Grid 12) := box27029_3_gram33_rightRows.map Grid.ofRows
private theorem box27029_3_gram33_right_eq : splitChild? row27029Orientation.signs box27029_3_gram33_run0 0 0 1 11 (126522946761894) true = box27029_3_gram33_right := by decide +kernel

private def box27029_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram33_left.bind (run row27029Orientation.signs 29 0x329595a493a4a3949354a4b354b395a3b4a3ba5392539352a3b892b6a3b4b9a495a4b253a3413250a4b893b484b354b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_3_gram34_run0 : Option (Grid 12) := box27029_3_gram34_run0Rows.map Grid.ofRows
private theorem box27029_3_gram34_run0_eq : (box27029_3_gram33_left.bind (run row27029Orientation.signs 29 0x329595a493a4a3949354a4b354b395a3b4a3ba5392539352a3b892b6a3b4b9a495a4b253a3413250a4b893b484b354b354b153b150b1b431b031)) = box27029_3_gram34_run0 := by decide +kernel

private theorem box27029_3_gram34_run : box27029_3_gram33_left.bind (run row27029Orientation.signs 29 0x329595a493a4a3949354a4b354b395a3b4a3ba5392539352a3b892b6a3b4b9a495a4b253a3413250a4b893b484b354b354b153b150b1b431b031) = box27029_3_gram34_run0 :=
  box27029_3_gram34_run0_eq

def box27029_3_gram34 : Tree 12 := .close 29 0x329595a493a4a3949354a4b354b395a3b4a3ba5392539352a3b892b6a3b4b9a495a4b253a3413250a4b893b484b354b354b153b150b1b431b031
private theorem box27029_3_gram34_checked : box27029_3_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram34_run (by decide +kernel)

private def box27029_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram33_right.bind (run row27029Orientation.signs 15 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031))).map Grid.toRows)
private def box27029_3_gram35_run0 : Option (Grid 12) := box27029_3_gram35_run0Rows.map Grid.ofRows
private theorem box27029_3_gram35_run0_eq : (box27029_3_gram33_right.bind (run row27029Orientation.signs 15 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031)) = box27029_3_gram35_run0 := by decide +kernel

private theorem box27029_3_gram35_run : box27029_3_gram33_right.bind (run row27029Orientation.signs 15 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031) = box27029_3_gram35_run0 :=
  box27029_3_gram35_run0_eq

def box27029_3_gram35 : Tree 12 := .close 15 0xba83ba43a3b8a372a3b4a253a3413250a4b873b884b350b1b781b431b031
private theorem box27029_3_gram35_checked : box27029_3_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram35_run (by decide +kernel)

def box27029_3_gram33 : Tree 12 := .split 3 0xb410b031b053 1 11 (126522946761894) box27029_3_gram34 box27029_3_gram35
private theorem box27029_3_gram33_checked : box27029_3_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram33_run box27029_3_gram33_left_eq box27029_3_gram33_right_eq box27029_3_gram34_checked box27029_3_gram35_checked

def box27029_3_gram31 : Tree 12 := .split 4 0xa1b550b1b451b031 3 11 (-63311650186429) box27029_3_gram32 box27029_3_gram33
private theorem box27029_3_gram31_checked : box27029_3_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram31_run box27029_3_gram31_left_eq box27029_3_gram31_right_eq box27029_3_gram32_checked box27029_3_gram33_checked

private def box27029_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram30_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184bab3a873a5a3b4a253a341a4b3a153a3b8a372b451a2535471a34174317483a481a4b8a175a0b484b3b4517351a0513250541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_3_gram36_run0 : Option (Grid 12) := box27029_3_gram36_run0Rows.map Grid.ofRows
private theorem box27029_3_gram36_run0_eq : (box27029_3_gram30_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184bab3a873a5a3b4a253a341a4b3a153a3b8a372b451a2535471a34174317483a481a4b8a175a0b484b3b4517351a0513250541073b871b550b1b781b051b431b031)) = box27029_3_gram36_run0 := by decide +kernel

private def box27029_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram36_run0.bind (run row27029Orientation.signs 12 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184ba))).map Grid.toRows)
private def box27029_3_gram36_run32 : Option (Grid 12) := box27029_3_gram36_run32Rows.map Grid.ofRows
private theorem box27029_3_gram36_run32_eq : (box27029_3_gram36_run0.bind (run row27029Orientation.signs 12 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184ba)) = box27029_3_gram36_run32 := by decide +kernel

private theorem box27029_3_gram36_run : box27029_3_gram30_right.bind (run row27029Orientation.signs 44 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184bab3a873a5a3b4a253a341a4b3a153a3b8a372b451a2535471a34174317483a481a4b8a175a0b484b3b4517351a0513250541073b871b550b1b781b051b431b031) = box27029_3_gram36_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184bab3a873a5a3b4a253a341a4b3a153a3b8a372b451a2535471a34174317483a481a4b8a175a0b484b3b4517351a0513250541073b871b550b1b781b051b431b031 box27029_3_gram36_run0_eq (box27029_3_gram36_run32_eq)

def box27029_3_gram36 : Tree 12 := .close 44 0x80a4a084a8b3a4b384b3b4a380a3ba83a072b431703184bab3a873a5a3b4a253a341a4b3a153a3b8a372b451a2535471a34174317483a481a4b8a175a0b484b3b4517351a0513250541073b871b550b1b781b051b431b031
private theorem box27029_3_gram36_checked : box27029_3_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram36_run (by decide +kernel)

def box27029_3_gram30 : Tree 12 := .split 1 0xa3b5 1 11 (137771901048230) box27029_3_gram31 box27029_3_gram36
private theorem box27029_3_gram30_checked : box27029_3_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram30_run box27029_3_gram30_left_eq box27029_3_gram30_right_eq box27029_3_gram31_checked box27029_3_gram36_checked

private theorem box27029_3_gram37_run : box27029_3_gram29_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram29_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram29_right

private def box27029_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram29_right 0 0 1 11 (137771901048230) false).map Grid.toRows)
private def box27029_3_gram37_left : Option (Grid 12) := box27029_3_gram37_leftRows.map Grid.ofRows
private theorem box27029_3_gram37_left_eq : splitChild? row27029Orientation.signs box27029_3_gram29_right 0 0 1 11 (137771901048230) false = box27029_3_gram37_left := by decide +kernel

private def box27029_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram29_right 0 0 1 11 (137771901048230) true).map Grid.toRows)
private def box27029_3_gram37_right : Option (Grid 12) := box27029_3_gram37_rightRows.map Grid.ofRows
private theorem box27029_3_gram37_right_eq : splitChild? row27029Orientation.signs box27029_3_gram29_right 0 0 1 11 (137771901048230) true = box27029_3_gram37_right := by decide +kernel

private def box27029_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram37_left.bind (run row27029Orientation.signs 3 0xb430a1b5b031))).map Grid.toRows)
private def box27029_3_gram38_run0 : Option (Grid 12) := box27029_3_gram38_run0Rows.map Grid.ofRows
private theorem box27029_3_gram38_run0_eq : (box27029_3_gram37_left.bind (run row27029Orientation.signs 3 0xb430a1b5b031)) = box27029_3_gram38_run0 := by decide +kernel

private theorem box27029_3_gram38_run : box27029_3_gram37_left.bind (run row27029Orientation.signs 3 0xb430a1b5b031) = box27029_3_gram38_run0 :=
  box27029_3_gram38_run0_eq

private def box27029_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram38_run0 0 0 3 11 (-32322726833238) false).map Grid.toRows)
private def box27029_3_gram38_left : Option (Grid 12) := box27029_3_gram38_leftRows.map Grid.ofRows
private theorem box27029_3_gram38_left_eq : splitChild? row27029Orientation.signs box27029_3_gram38_run0 0 0 3 11 (-32322726833238) false = box27029_3_gram38_left := by decide +kernel

private def box27029_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram38_run0 0 0 3 11 (-32322726833238) true).map Grid.toRows)
private def box27029_3_gram38_right : Option (Grid 12) := box27029_3_gram38_rightRows.map Grid.ofRows
private theorem box27029_3_gram38_right_eq : splitChild? row27029Orientation.signs box27029_3_gram38_run0 0 0 3 11 (-32322726833238) true = box27029_3_gram38_right := by decide +kernel

private def box27029_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram38_left.bind (run row27029Orientation.signs 11 0x827121808271218042838143804384b382b3b253b431))).map Grid.toRows)
private def box27029_3_gram39_run0 : Option (Grid 12) := box27029_3_gram39_run0Rows.map Grid.ofRows
private theorem box27029_3_gram39_run0_eq : (box27029_3_gram38_left.bind (run row27029Orientation.signs 11 0x827121808271218042838143804384b382b3b253b431)) = box27029_3_gram39_run0 := by decide +kernel

private theorem box27029_3_gram39_run : box27029_3_gram38_left.bind (run row27029Orientation.signs 11 0x827121808271218042838143804384b382b3b253b431) = box27029_3_gram39_run0 :=
  box27029_3_gram39_run0_eq

private def box27029_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram39_run0 0 0 1 11 (126522946761894) false).map Grid.toRows)
private def box27029_3_gram39_left : Option (Grid 12) := box27029_3_gram39_leftRows.map Grid.ofRows
private theorem box27029_3_gram39_left_eq : splitChild? row27029Orientation.signs box27029_3_gram39_run0 0 0 1 11 (126522946761894) false = box27029_3_gram39_left := by decide +kernel

private def box27029_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram39_run0 0 0 1 11 (126522946761894) true).map Grid.toRows)
private def box27029_3_gram39_right : Option (Grid 12) := box27029_3_gram39_rightRows.map Grid.ofRows
private theorem box27029_3_gram39_right_eq : splitChild? row27029Orientation.signs box27029_3_gram39_run0 0 0 1 11 (126522946761894) true = box27029_3_gram39_right := by decide +kernel

private def box27029_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram39_left.bind (run row27029Orientation.signs 17 0x43213240321042b6b2532180321064a9a4b880b353b18271b4314231b03121803210))).map Grid.toRows)
private def box27029_3_gram40_run0 : Option (Grid 12) := box27029_3_gram40_run0Rows.map Grid.ofRows
private theorem box27029_3_gram40_run0_eq : (box27029_3_gram39_left.bind (run row27029Orientation.signs 17 0x43213240321042b6b2532180321064a9a4b880b353b18271b4314231b03121803210)) = box27029_3_gram40_run0 := by decide +kernel

private theorem box27029_3_gram40_run : box27029_3_gram39_left.bind (run row27029Orientation.signs 17 0x43213240321042b6b2532180321064a9a4b880b353b18271b4314231b03121803210) = box27029_3_gram40_run0 :=
  box27029_3_gram40_run0_eq

def box27029_3_gram40 : Tree 12 := .close 17 0x43213240321042b6b2532180321064a9a4b880b353b18271b4314231b03121803210
private theorem box27029_3_gram40_checked : box27029_3_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram40_run (by decide +kernel)

private def box27029_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram39_right.bind (run row27029Orientation.signs 16 0x43213240214042b6b2534250325064a9a4b884b354b353b150b1b4314231b031))).map Grid.toRows)
private def box27029_3_gram41_run0 : Option (Grid 12) := box27029_3_gram41_run0Rows.map Grid.ofRows
private theorem box27029_3_gram41_run0_eq : (box27029_3_gram39_right.bind (run row27029Orientation.signs 16 0x43213240214042b6b2534250325064a9a4b884b354b353b150b1b4314231b031)) = box27029_3_gram41_run0 := by decide +kernel

private theorem box27029_3_gram41_run : box27029_3_gram39_right.bind (run row27029Orientation.signs 16 0x43213240214042b6b2534250325064a9a4b884b354b353b150b1b4314231b031) = box27029_3_gram41_run0 :=
  box27029_3_gram41_run0_eq

def box27029_3_gram41 : Tree 12 := .close 16 0x43213240214042b6b2534250325064a9a4b884b354b353b150b1b4314231b031
private theorem box27029_3_gram41_checked : box27029_3_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram41_run (by decide +kernel)

def box27029_3_gram39 : Tree 12 := .split 11 0x827121808271218042838143804384b382b3b253b431 1 11 (126522946761894) box27029_3_gram40 box27029_3_gram41
private theorem box27029_3_gram39_checked : box27029_3_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram39_run box27029_3_gram39_left_eq box27029_3_gram39_right_eq box27029_3_gram40_checked box27029_3_gram41_checked

private def box27029_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram38_right.bind (run row27029Orientation.signs 32 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a072615221806320321065b382b3218063203210a28782b3b253a0817081328021803210804365b160b18271a05161b0218063b484b382b380b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_3_gram42_run0 : Option (Grid 12) := box27029_3_gram42_run0Rows.map Grid.ofRows
private theorem box27029_3_gram42_run0_eq : (box27029_3_gram38_right.bind (run row27029Orientation.signs 32 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a072615221806320321065b382b3218063203210a28782b3b253a0817081328021803210804365b160b18271a05161b0218063b484b382b380b3b25353b150b1b431b031)) = box27029_3_gram42_run0 := by decide +kernel

private def box27029_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram42_run0.bind (run row27029Orientation.signs 24 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a0726152))).map Grid.toRows)
private def box27029_3_gram42_run32 : Option (Grid 12) := box27029_3_gram42_run32Rows.map Grid.ofRows
private theorem box27029_3_gram42_run32_eq : (box27029_3_gram42_run0.bind (run row27029Orientation.signs 24 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a0726152)) = box27029_3_gram42_run32 := by decide +kernel

private theorem box27029_3_gram42_run : box27029_3_gram38_right.bind (run row27029Orientation.signs 56 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a072615221806320321065b382b3218063203210a28782b3b253a0817081328021803210804365b160b18271a05161b0218063b484b382b380b3b25353b150b1b431b031) = box27029_3_gram42_run32 :=
  run_from_eq row27029Orientation.signs 32 24 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a072615221806320321065b382b3218063203210a28782b3b253a0817081328021803210804365b160b18271a05161b0218063b484b382b380b3b25353b150b1b431b031 box27029_3_gram42_run0_eq (box27029_3_gram42_run32_eq)

private def box27029_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram42_run32 0 0 1 11 (126522946761894) false).map Grid.toRows)
private def box27029_3_gram42_left : Option (Grid 12) := box27029_3_gram42_leftRows.map Grid.ofRows
private theorem box27029_3_gram42_left_eq : splitChild? row27029Orientation.signs box27029_3_gram42_run32 0 0 1 11 (126522946761894) false = box27029_3_gram42_left := by decide +kernel

private def box27029_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram42_run32 0 0 1 11 (126522946761894) true).map Grid.toRows)
private def box27029_3_gram42_right : Option (Grid 12) := box27029_3_gram42_rightRows.map Grid.ofRows
private theorem box27029_3_gram42_right_eq : splitChild? row27029Orientation.signs box27029_3_gram42_run32 0 0 1 11 (126522946761894) true = box27029_3_gram42_right := by decide +kernel

private def box27029_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram42_left.bind (run row27029Orientation.signs 12 0xb462423164a942b6a67565b364b3b253635253b1b431a480))).map Grid.toRows)
private def box27029_3_gram43_run0 : Option (Grid 12) := box27029_3_gram43_run0Rows.map Grid.ofRows
private theorem box27029_3_gram43_run0_eq : (box27029_3_gram42_left.bind (run row27029Orientation.signs 12 0xb462423164a942b6a67565b364b3b253635253b1b431a480)) = box27029_3_gram43_run0 := by decide +kernel

private theorem box27029_3_gram43_run : box27029_3_gram42_left.bind (run row27029Orientation.signs 12 0xb462423164a942b6a67565b364b3b253635253b1b431a480) = box27029_3_gram43_run0 :=
  box27029_3_gram43_run0_eq

def box27029_3_gram43 : Tree 12 := .close 12 0xb462423164a942b6a67565b364b3b253635253b1b431a480
private theorem box27029_3_gram43_checked : box27029_3_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram43_run (by decide +kernel)

private def box27029_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram42_right.bind (run row27029Orientation.signs 19 0x506465b364b354b363526052321064a9a67563b465b3635253b150b1b431b0317621a4802180))).map Grid.toRows)
private def box27029_3_gram44_run0 : Option (Grid 12) := box27029_3_gram44_run0Rows.map Grid.ofRows
private theorem box27029_3_gram44_run0_eq : (box27029_3_gram42_right.bind (run row27029Orientation.signs 19 0x506465b364b354b363526052321064a9a67563b465b3635253b150b1b431b0317621a4802180)) = box27029_3_gram44_run0 := by decide +kernel

private theorem box27029_3_gram44_run : box27029_3_gram42_right.bind (run row27029Orientation.signs 19 0x506465b364b354b363526052321064a9a67563b465b3635253b150b1b431b0317621a4802180) = box27029_3_gram44_run0 :=
  box27029_3_gram44_run0_eq

def box27029_3_gram44 : Tree 12 := .close 19 0x506465b364b354b363526052321064a9a67563b465b3635253b150b1b431b0317621a4802180
private theorem box27029_3_gram44_checked : box27029_3_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram44_run (by decide +kernel)

def box27029_3_gram42 : Tree 12 := .split 56 0x615265b382b3a08263727621321073b86152a251b721218065b382b3b253321076818621218082b3b253a172a072615221806320321065b382b3218063203210a28782b3b253a0817081328021803210804365b160b18271a05161b0218063b484b382b380b3b25353b150b1b431b031 1 11 (126522946761894) box27029_3_gram43 box27029_3_gram44
private theorem box27029_3_gram42_checked : box27029_3_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram42_run box27029_3_gram42_left_eq box27029_3_gram42_right_eq box27029_3_gram43_checked box27029_3_gram44_checked

def box27029_3_gram38 : Tree 12 := .split 3 0xb430a1b5b031 3 11 (-32322726833238) box27029_3_gram39 box27029_3_gram42
private theorem box27029_3_gram38_checked : box27029_3_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram38_run box27029_3_gram38_left_eq box27029_3_gram38_right_eq box27029_3_gram39_checked box27029_3_gram42_checked

private def box27029_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram37_right.bind (run row27029Orientation.signs 14 0x4230a17521758671b451a0513250541071b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_3_gram45_run0 : Option (Grid 12) := box27029_3_gram45_run0Rows.map Grid.ofRows
private theorem box27029_3_gram45_run0_eq : (box27029_3_gram37_right.bind (run row27029Orientation.signs 14 0x4230a17521758671b451a0513250541071b561b550b1b781b051b031)) = box27029_3_gram45_run0 := by decide +kernel

private theorem box27029_3_gram45_run : box27029_3_gram37_right.bind (run row27029Orientation.signs 14 0x4230a17521758671b451a0513250541071b561b550b1b781b051b031) = box27029_3_gram45_run0 :=
  box27029_3_gram45_run0_eq

private def box27029_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram45_run0 0 0 3 11 (-32322726833238) false).map Grid.toRows)
private def box27029_3_gram45_left : Option (Grid 12) := box27029_3_gram45_leftRows.map Grid.ofRows
private theorem box27029_3_gram45_left_eq : splitChild? row27029Orientation.signs box27029_3_gram45_run0 0 0 3 11 (-32322726833238) false = box27029_3_gram45_left := by decide +kernel

private def box27029_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram45_run0 0 0 3 11 (-32322726833238) true).map Grid.toRows)
private def box27029_3_gram45_right : Option (Grid 12) := box27029_3_gram45_rightRows.map Grid.ofRows
private theorem box27029_3_gram45_right_eq : splitChild? row27029Orientation.signs box27029_3_gram45_run0 0 0 3 11 (-32322726833238) true = box27029_3_gram45_right := by decide +kernel

private def box27029_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram45_left.bind (run row27029Orientation.signs 7 0xa28780438271215073b884b3b431))).map Grid.toRows)
private def box27029_3_gram46_run0 : Option (Grid 12) := box27029_3_gram46_run0Rows.map Grid.ofRows
private theorem box27029_3_gram46_run0_eq : (box27029_3_gram45_left.bind (run row27029Orientation.signs 7 0xa28780438271215073b884b3b431)) = box27029_3_gram46_run0 := by decide +kernel

private theorem box27029_3_gram46_run : box27029_3_gram45_left.bind (run row27029Orientation.signs 7 0xa28780438271215073b884b3b431) = box27029_3_gram46_run0 :=
  box27029_3_gram46_run0_eq

private def box27029_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram46_run0 0 0 1 11 (149020855334566) false).map Grid.toRows)
private def box27029_3_gram46_left : Option (Grid 12) := box27029_3_gram46_leftRows.map Grid.ofRows
private theorem box27029_3_gram46_left_eq : splitChild? row27029Orientation.signs box27029_3_gram46_run0 0 0 1 11 (149020855334566) false = box27029_3_gram46_left := by decide +kernel

private def box27029_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram46_run0 0 0 1 11 (149020855334566) true).map Grid.toRows)
private def box27029_3_gram46_right : Option (Grid 12) := box27029_3_gram46_rightRows.map Grid.ofRows
private theorem box27029_3_gram46_right_eq : splitChild? row27029Orientation.signs box27029_3_gram46_run0 0 0 1 11 (149020855334566) true = box27029_3_gram46_right := by decide +kernel

private def box27029_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram46_left.bind (run row27029Orientation.signs 32 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3b2a3ba53a253a382a372a283a372a172a2802180a3b498b382b3b2538043a072a28170818271a34121803250a4b8a0b484b354b380b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_3_gram47_run0 : Option (Grid 12) := box27029_3_gram47_run0Rows.map Grid.ofRows
private theorem box27029_3_gram47_run0_eq : (box27029_3_gram46_left.bind (run row27029Orientation.signs 32 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3b2a3ba53a253a382a372a283a372a172a2802180a3b498b382b3b2538043a072a28170818271a34121803250a4b8a0b484b354b380b354b153b150b1b431b031)) = box27029_3_gram47_run0 := by decide +kernel

private def box27029_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram47_run0.bind (run row27029Orientation.signs 31 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3))).map Grid.toRows)
private def box27029_3_gram47_run32 : Option (Grid 12) := box27029_3_gram47_run32Rows.map Grid.ofRows
private theorem box27029_3_gram47_run32_eq : (box27029_3_gram47_run0.bind (run row27029Orientation.signs 31 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3)) = box27029_3_gram47_run32 := by decide +kernel

private theorem box27029_3_gram47_run : box27029_3_gram46_left.bind (run row27029Orientation.signs 63 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3b2a3ba53a253a382a372a283a372a172a2802180a3b498b382b3b2538043a072a28170818271a34121803250a4b8a0b484b354b380b354b153b150b1b431b031) = box27029_3_gram47_run32 :=
  run_from_eq row27029Orientation.signs 32 31 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3b2a3ba53a253a382a372a283a372a172a2802180a3b498b382b3b2538043a072a28170818271a34121803250a4b8a0b484b354b380b354b153b150b1b431b031 box27029_3_gram47_run0_eq (box27029_3_gram47_run32_eq)

def box27029_3_gram47 : Tree 12 := .close 63 0xa094905454b395a39053a382a072907293527052703297819281827193419041543198215321213032a852a792b673a5a3b4b9a495a491a4a8b3a4b382b3b2a3ba53a253a382a372a283a372a172a2802180a3b498b382b3b2538043a072a28170818271a34121803250a4b8a0b484b354b380b354b153b150b1b431b031
private theorem box27029_3_gram47_checked : box27029_3_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram47_run (by decide +kernel)

private def box27029_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram46_right.bind (run row27029Orientation.signs 32 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382a372b732b2718271a280a35032502130a2872175a0b482b3b2538043a07250b1b4517031325073b873b571b584b354b380b3b05350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_3_gram48_run0 : Option (Grid 12) := box27029_3_gram48_run0Rows.map Grid.ofRows
private theorem box27029_3_gram48_run0_eq : (box27029_3_gram46_right.bind (run row27029Orientation.signs 32 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382a372b732b2718271a280a35032502130a2872175a0b482b3b2538043a07250b1b4517031325073b873b571b584b354b380b3b05350b1b781b451b051b431b031)) = box27029_3_gram48_run0 := by decide +kernel

private def box27029_3_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram48_run0.bind (run row27029Orientation.signs 12 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382))).map Grid.toRows)
private def box27029_3_gram48_run32 : Option (Grid 12) := box27029_3_gram48_run32Rows.map Grid.ofRows
private theorem box27029_3_gram48_run32_eq : (box27029_3_gram48_run0.bind (run row27029Orientation.signs 12 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382)) = box27029_3_gram48_run32 := by decide +kernel

private theorem box27029_3_gram48_run : box27029_3_gram46_right.bind (run row27029Orientation.signs 44 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382a372b732b2718271a280a35032502130a2872175a0b482b3b2538043a07250b1b4517031325073b873b571b584b354b380b3b05350b1b781b451b051b431b031) = box27029_3_gram48_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382a372b732b2718271a280a35032502130a2872175a0b482b3b2538043a07250b1b4517031325073b873b571b584b354b380b3b05350b1b781b451b051b431b031 box27029_3_gram48_run0_eq (box27029_3_gram48_run32_eq)

def box27029_3_gram48 : Tree 12 := .close 44 0xa043a072a35270525271213032a871b5a3b4a4b382b3a382a372b732b2718271a280a35032502130a2872175a0b482b3b2538043a07250b1b4517031325073b873b571b584b354b380b3b05350b1b781b451b051b431b031
private theorem box27029_3_gram48_checked : box27029_3_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram48_run (by decide +kernel)

def box27029_3_gram46 : Tree 12 := .split 7 0xa28780438271215073b884b3b431 1 11 (149020855334566) box27029_3_gram47 box27029_3_gram48
private theorem box27029_3_gram46_checked : box27029_3_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram46_run box27029_3_gram46_left_eq box27029_3_gram46_right_eq box27029_3_gram47_checked box27029_3_gram48_checked

private def box27029_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram45_right.bind (run row27029Orientation.signs 26 0xa1722180a3b4b2538271a4512180a172a281827121808043827121803250a3b863b873b584b354b382b380b3b25350b1b431b031))).map Grid.toRows)
private def box27029_3_gram49_run0 : Option (Grid 12) := box27029_3_gram49_run0Rows.map Grid.ofRows
private theorem box27029_3_gram49_run0_eq : (box27029_3_gram45_right.bind (run row27029Orientation.signs 26 0xa1722180a3b4b2538271a4512180a172a281827121808043827121803250a3b863b873b584b354b382b380b3b25350b1b431b031)) = box27029_3_gram49_run0 := by decide +kernel

private theorem box27029_3_gram49_run : box27029_3_gram45_right.bind (run row27029Orientation.signs 26 0xa1722180a3b4b2538271a4512180a172a281827121808043827121803250a3b863b873b584b354b382b380b3b25350b1b431b031) = box27029_3_gram49_run0 :=
  box27029_3_gram49_run0_eq

private def box27029_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram49_run0 0 0 1 11 (149020855334566) false).map Grid.toRows)
private def box27029_3_gram49_left : Option (Grid 12) := box27029_3_gram49_leftRows.map Grid.ofRows
private theorem box27029_3_gram49_left_eq : splitChild? row27029Orientation.signs box27029_3_gram49_run0 0 0 1 11 (149020855334566) false = box27029_3_gram49_left := by decide +kernel

private def box27029_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram49_run0 0 0 1 11 (149020855334566) true).map Grid.toRows)
private def box27029_3_gram49_right : Option (Grid 12) := box27029_3_gram49_rightRows.map Grid.ofRows
private theorem box27029_3_gram49_right_eq : splitChild? row27029Orientation.signs box27029_3_gram49_run0 0 0 1 11 (149020855334566) true = box27029_3_gram49_right := by decide +kernel

private def box27029_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram49_left.bind (run row27029Orientation.signs 29 0xa694a6b3a4b364b3ba53a3826352a27182712180325064a9a3b4a6b365b3a4b380b36372735276b165b1a3b173b153b150b1b431b031b7213210))).map Grid.toRows)
private def box27029_3_gram50_run0 : Option (Grid 12) := box27029_3_gram50_run0Rows.map Grid.ofRows
private theorem box27029_3_gram50_run0_eq : (box27029_3_gram49_left.bind (run row27029Orientation.signs 29 0xa694a6b3a4b364b3ba53a3826352a27182712180325064a9a3b4a6b365b3a4b380b36372735276b165b1a3b173b153b150b1b431b031b7213210)) = box27029_3_gram50_run0 := by decide +kernel

private theorem box27029_3_gram50_run : box27029_3_gram49_left.bind (run row27029Orientation.signs 29 0xa694a6b3a4b364b3ba53a3826352a27182712180325064a9a3b4a6b365b3a4b380b36372735276b165b1a3b173b153b150b1b431b031b7213210) = box27029_3_gram50_run0 :=
  box27029_3_gram50_run0_eq

def box27029_3_gram50 : Tree 12 := .close 29 0xa694a6b3a4b364b3ba53a3826352a27182712180325064a9a3b4a6b365b3a4b380b36372735276b165b1a3b173b153b150b1b431b031b7213210
private theorem box27029_3_gram50_checked : box27029_3_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram50_run (by decide +kernel)

private def box27029_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram49_right.bind (run row27029Orientation.signs 32 0xb26464b342b3b2a3b463ba5363b2a3826352b271b25142313250213064a932a871b5a3b4a6b365b3a4b3ba53a382637276b165b1a3b153b150b1b781a2718271b431b0313210))).map Grid.toRows)
private def box27029_3_gram51_run0 : Option (Grid 12) := box27029_3_gram51_run0Rows.map Grid.ofRows
private theorem box27029_3_gram51_run0_eq : (box27029_3_gram49_right.bind (run row27029Orientation.signs 32 0xb26464b342b3b2a3b463ba5363b2a3826352b271b25142313250213064a932a871b5a3b4a6b365b3a4b3ba53a382637276b165b1a3b153b150b1b781a2718271b431b0313210)) = box27029_3_gram51_run0 := by decide +kernel

private def box27029_3_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram51_run0.bind (run row27029Orientation.signs 3 0xb26464b342b3))).map Grid.toRows)
private def box27029_3_gram51_run32 : Option (Grid 12) := box27029_3_gram51_run32Rows.map Grid.ofRows
private theorem box27029_3_gram51_run32_eq : (box27029_3_gram51_run0.bind (run row27029Orientation.signs 3 0xb26464b342b3)) = box27029_3_gram51_run32 := by decide +kernel

private theorem box27029_3_gram51_run : box27029_3_gram49_right.bind (run row27029Orientation.signs 35 0xb26464b342b3b2a3b463ba5363b2a3826352b271b25142313250213064a932a871b5a3b4a6b365b3a4b3ba53a382637276b165b1a3b153b150b1b781a2718271b431b0313210) = box27029_3_gram51_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0xb26464b342b3b2a3b463ba5363b2a3826352b271b25142313250213064a932a871b5a3b4a6b365b3a4b3ba53a382637276b165b1a3b153b150b1b781a2718271b431b0313210 box27029_3_gram51_run0_eq (box27029_3_gram51_run32_eq)

def box27029_3_gram51 : Tree 12 := .close 35 0xb26464b342b3b2a3b463ba5363b2a3826352b271b25142313250213064a932a871b5a3b4a6b365b3a4b3ba53a382637276b165b1a3b153b150b1b781a2718271b431b0313210
private theorem box27029_3_gram51_checked : box27029_3_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram51_run (by decide +kernel)

def box27029_3_gram49 : Tree 12 := .split 26 0xa1722180a3b4b2538271a4512180a172a281827121808043827121803250a3b863b873b584b354b382b380b3b25350b1b431b031 1 11 (149020855334566) box27029_3_gram50 box27029_3_gram51
private theorem box27029_3_gram49_checked : box27029_3_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram49_run box27029_3_gram49_left_eq box27029_3_gram49_right_eq box27029_3_gram50_checked box27029_3_gram51_checked

def box27029_3_gram45 : Tree 12 := .split 14 0x4230a17521758671b451a0513250541071b561b550b1b781b051b031 3 11 (-32322726833238) box27029_3_gram46 box27029_3_gram49
private theorem box27029_3_gram45_checked : box27029_3_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram45_run box27029_3_gram45_left_eq box27029_3_gram45_right_eq box27029_3_gram46_checked box27029_3_gram49_checked

def box27029_3_gram37 : Tree 12 := .split 0 0x0 1 11 (137771901048230) box27029_3_gram38 box27029_3_gram45
private theorem box27029_3_gram37_checked : box27029_3_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram37_run box27029_3_gram37_left_eq box27029_3_gram37_right_eq box27029_3_gram38_checked box27029_3_gram45_checked

def box27029_3_gram29 : Tree 12 := .split 2 0xa1b5b051 3 11 (-47817188509833) box27029_3_gram30 box27029_3_gram37
private theorem box27029_3_gram29_checked : box27029_3_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram29_run box27029_3_gram29_left_eq box27029_3_gram29_right_eq box27029_3_gram30_checked box27029_3_gram37_checked

private def box27029_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781))).map Grid.toRows)
private def box27029_3_gram52_run0 : Option (Grid 12) := box27029_3_gram52_run0Rows.map Grid.ofRows
private theorem box27029_3_gram52_run0_eq : (box27029_3_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781)) = box27029_3_gram52_run0 := by decide +kernel

private theorem box27029_3_gram52_run : box27029_3_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781) = box27029_3_gram52_run0 :=
  box27029_3_gram52_run0_eq

private def box27029_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram52_run0 0 0 3 11 (-45754331246916) false).map Grid.toRows)
private def box27029_3_gram52_left : Option (Grid 12) := box27029_3_gram52_leftRows.map Grid.ofRows
private theorem box27029_3_gram52_left_eq : splitChild? row27029Orientation.signs box27029_3_gram52_run0 0 0 3 11 (-45754331246916) false = box27029_3_gram52_left := by decide +kernel

private def box27029_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram52_run0 0 0 3 11 (-45754331246916) true).map Grid.toRows)
private def box27029_3_gram52_right : Option (Grid 12) := box27029_3_gram52_rightRows.map Grid.ofRows
private theorem box27029_3_gram52_right_eq : splitChild? row27029Orientation.signs box27029_3_gram52_run0 0 0 3 11 (-45754331246916) true = box27029_3_gram52_right := by decide +kernel

private def box27029_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram52_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_3_gram53_run0 : Option (Grid 12) := box27029_3_gram53_run0Rows.map Grid.ofRows
private theorem box27029_3_gram53_run0_eq : (box27029_3_gram52_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_3_gram53_run0 := by decide +kernel

private theorem box27029_3_gram53_run : box27029_3_gram52_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_3_gram53_run0 :=
  box27029_3_gram53_run0_eq

def box27029_3_gram53 : Tree 12 := .close 1 0xb031
private theorem box27029_3_gram53_checked : box27029_3_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram53_run (by decide +kernel)

private theorem box27029_3_gram54_run : box27029_3_gram52_right.bind (run row27029Orientation.signs 0 0x0) = box27029_3_gram52_right :=
  run_from_zero row27029Orientation.signs 0 box27029_3_gram52_right

private def box27029_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram52_right 0 0 1 11 (182767718193573) false).map Grid.toRows)
private def box27029_3_gram54_left : Option (Grid 12) := box27029_3_gram54_leftRows.map Grid.ofRows
private theorem box27029_3_gram54_left_eq : splitChild? row27029Orientation.signs box27029_3_gram52_right 0 0 1 11 (182767718193573) false = box27029_3_gram54_left := by decide +kernel

private def box27029_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram52_right 0 0 1 11 (182767718193573) true).map Grid.toRows)
private def box27029_3_gram54_right : Option (Grid 12) := box27029_3_gram54_rightRows.map Grid.ofRows
private theorem box27029_3_gram54_right_eq : splitChild? row27029Orientation.signs box27029_3_gram52_right 0 0 1 11 (182767718193573) true = box27029_3_gram54_right := by decide +kernel

private def box27029_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram54_left.bind (run row27029Orientation.signs 32 0xa072a280a072a280a0b4b451a4b054b3a072b45170328671a28773b571b576b2b752735282b3b25380438271a0513250541061b584b380b3b04350b1b051b431b031))).map Grid.toRows)
private def box27029_3_gram55_run0 : Option (Grid 12) := box27029_3_gram55_run0Rows.map Grid.ofRows
private theorem box27029_3_gram55_run0_eq : (box27029_3_gram54_left.bind (run row27029Orientation.signs 32 0xa072a280a072a280a0b4b451a4b054b3a072b45170328671a28773b571b576b2b752735282b3b25380438271a0513250541061b584b380b3b04350b1b051b431b031)) = box27029_3_gram55_run0 := by decide +kernel

private def box27029_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram55_run0.bind (run row27029Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27029_3_gram55_run32 : Option (Grid 12) := box27029_3_gram55_run32Rows.map Grid.ofRows
private theorem box27029_3_gram55_run32_eq : (box27029_3_gram55_run0.bind (run row27029Orientation.signs 1 0xa072)) = box27029_3_gram55_run32 := by decide +kernel

private theorem box27029_3_gram55_run : box27029_3_gram54_left.bind (run row27029Orientation.signs 33 0xa072a280a072a280a0b4b451a4b054b3a072b45170328671a28773b571b576b2b752735282b3b25380438271a0513250541061b584b380b3b04350b1b051b431b031) = box27029_3_gram55_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0xa072a280a072a280a0b4b451a4b054b3a072b45170328671a28773b571b576b2b752735282b3b25380438271a0513250541061b584b380b3b04350b1b051b431b031 box27029_3_gram55_run0_eq (box27029_3_gram55_run32_eq)

private def box27029_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram55_run32 0 0 3 11 (-31291298201779) false).map Grid.toRows)
private def box27029_3_gram55_left : Option (Grid 12) := box27029_3_gram55_leftRows.map Grid.ofRows
private theorem box27029_3_gram55_left_eq : splitChild? row27029Orientation.signs box27029_3_gram55_run32 0 0 3 11 (-31291298201779) false = box27029_3_gram55_left := by decide +kernel

private def box27029_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_3_gram55_run32 0 0 3 11 (-31291298201779) true).map Grid.toRows)
private def box27029_3_gram55_right : Option (Grid 12) := box27029_3_gram55_rightRows.map Grid.ofRows
private theorem box27029_3_gram55_right_eq : splitChild? row27029Orientation.signs box27029_3_gram55_run32 0 0 3 11 (-31291298201779) true = box27029_3_gram55_right := by decide +kernel

private def box27029_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram55_left.bind (run row27029Orientation.signs 32 0xb431b321b4a0b2a0213032a832a773a5ba75a3b4a0b4a4b382b3b753b253a382a372a072b4517031a280325073b871b5ba75a0b454b382b380b3b783b04350b1b431b031))).map Grid.toRows)
private def box27029_3_gram56_run0 : Option (Grid 12) := box27029_3_gram56_run0Rows.map Grid.ofRows
private theorem box27029_3_gram56_run0_eq : (box27029_3_gram55_left.bind (run row27029Orientation.signs 32 0xb431b321b4a0b2a0213032a832a773a5ba75a3b4a0b4a4b382b3b753b253a382a372a072b4517031a280325073b871b5ba75a0b454b382b380b3b783b04350b1b431b031)) = box27029_3_gram56_run0 := by decide +kernel

private def box27029_3_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram56_run0.bind (run row27029Orientation.signs 2 0xb431b321))).map Grid.toRows)
private def box27029_3_gram56_run32 : Option (Grid 12) := box27029_3_gram56_run32Rows.map Grid.ofRows
private theorem box27029_3_gram56_run32_eq : (box27029_3_gram56_run0.bind (run row27029Orientation.signs 2 0xb431b321)) = box27029_3_gram56_run32 := by decide +kernel

private theorem box27029_3_gram56_run : box27029_3_gram55_left.bind (run row27029Orientation.signs 34 0xb431b321b4a0b2a0213032a832a773a5ba75a3b4a0b4a4b382b3b753b253a382a372a072b4517031a280325073b871b5ba75a0b454b382b380b3b783b04350b1b431b031) = box27029_3_gram56_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xb431b321b4a0b2a0213032a832a773a5ba75a3b4a0b4a4b382b3b753b253a382a372a072b4517031a280325073b871b5ba75a0b454b382b380b3b783b04350b1b431b031 box27029_3_gram56_run0_eq (box27029_3_gram56_run32_eq)

def box27029_3_gram56 : Tree 12 := .close 34 0xb431b321b4a0b2a0213032a832a773a5ba75a3b4a0b4a4b382b3b753b253a382a372a072b4517031a280325073b871b5ba75a0b454b382b380b3b783b04350b1b431b031
private theorem box27029_3_gram56_checked : box27029_3_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box27029_3_gram56_run (by decide +kernel)

private def box27029_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram55_right.bind (run row27029Orientation.signs 32 0xa27676a5a694a6b376b365b3a4b364b3a253a3826352a3b1b4a0a280325073b5ba75a3b4a0b465b365b2a182a0826372b75250b1b451a480a280218064b9a3b863b854b382b381b380b3b253b053b043b431))).map Grid.toRows)
private def box27029_3_gram57_run0 : Option (Grid 12) := box27029_3_gram57_run0Rows.map Grid.ofRows
private theorem box27029_3_gram57_run0_eq : (box27029_3_gram55_right.bind (run row27029Orientation.signs 32 0xa27676a5a694a6b376b365b3a4b364b3a253a3826352a3b1b4a0a280325073b5ba75a3b4a0b465b365b2a182a0826372b75250b1b451a480a280218064b9a3b863b854b382b381b380b3b253b053b043b431)) = box27029_3_gram57_run0 := by decide +kernel

private def box27029_3_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram57_run0.bind (run row27029Orientation.signs 9 0xa27676a5a694a6b376b365b3a4b364b3a253))).map Grid.toRows)
private def box27029_3_gram57_run32 : Option (Grid 12) := box27029_3_gram57_run32Rows.map Grid.ofRows
private theorem box27029_3_gram57_run32_eq : (box27029_3_gram57_run0.bind (run row27029Orientation.signs 9 0xa27676a5a694a6b376b365b3a4b364b3a253)) = box27029_3_gram57_run32 := by decide +kernel

private theorem box27029_3_gram57_run : box27029_3_gram55_right.bind (run row27029Orientation.signs 41 0xa27676a5a694a6b376b365b3a4b364b3a253a3826352a3b1b4a0a280325073b5ba75a3b4a0b465b365b2a182a0826372b75250b1b451a480a280218064b9a3b863b854b382b381b380b3b253b053b043b431) = box27029_3_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0xa27676a5a694a6b376b365b3a4b364b3a253a3826352a3b1b4a0a280325073b5ba75a3b4a0b465b365b2a182a0826372b75250b1b451a480a280218064b9a3b863b854b382b381b380b3b253b053b043b431 box27029_3_gram57_run0_eq (box27029_3_gram57_run32_eq)

def box27029_3_gram57 : Tree 12 := .close 41 0xa27676a5a694a6b376b365b3a4b364b3a253a3826352a3b1b4a0a280325073b5ba75a3b4a0b465b365b2a182a0826372b75250b1b451a480a280218064b9a3b863b854b382b381b380b3b253b053b043b431
private theorem box27029_3_gram57_checked : box27029_3_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram57_run (by decide +kernel)

def box27029_3_gram55 : Tree 12 := .split 33 0xa072a280a072a280a0b4b451a4b054b3a072b45170328671a28773b571b576b2b752735282b3b25380438271a0513250541061b584b380b3b04350b1b051b431b031 3 11 (-31291298201779) box27029_3_gram56 box27029_3_gram57
private theorem box27029_3_gram55_checked : box27029_3_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box27029_3_gram55_run box27029_3_gram55_left_eq box27029_3_gram55_right_eq box27029_3_gram56_checked box27029_3_gram57_checked

private def box27029_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_3_gram54_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_3_gram58_run0 : Option (Grid 12) := box27029_3_gram58_run0Rows.map Grid.ofRows
private theorem box27029_3_gram58_run0_eq : (box27029_3_gram54_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_3_gram58_run0 := by decide +kernel

private theorem box27029_3_gram58_run : box27029_3_gram54_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_3_gram58_run0 :=
  box27029_3_gram58_run0_eq

def box27029_3_gram58 : Tree 12 := .close 1 0xb031
private theorem box27029_3_gram58_checked : box27029_3_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box27029_3_gram58_run (by decide +kernel)

def box27029_3_gram54 : Tree 12 := .split 0 0x0 1 11 (182767718193573) box27029_3_gram55 box27029_3_gram58
private theorem box27029_3_gram54_checked : box27029_3_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram54_run box27029_3_gram54_left_eq box27029_3_gram54_right_eq box27029_3_gram55_checked box27029_3_gram58_checked

def box27029_3_gram52 : Tree 12 := .split 2 0xb275b781 3 11 (-45754331246916) box27029_3_gram53 box27029_3_gram54
private theorem box27029_3_gram52_checked : box27029_3_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram52_run box27029_3_gram52_left_eq box27029_3_gram52_right_eq box27029_3_gram53_checked box27029_3_gram54_checked

def box27029_3_gram28 : Tree 12 := .split 0 0x0 1 11 (160269809620902) box27029_3_gram29 box27029_3_gram52
private theorem box27029_3_gram28_checked : box27029_3_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram28_run box27029_3_gram28_left_eq box27029_3_gram28_right_eq box27029_3_gram29_checked box27029_3_gram52_checked

def box27029_3_gram26 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-78806111863024) box27029_3_gram27 box27029_3_gram28
theorem box27029_3_gram26_checked : box27029_3_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_3_gram26_run box27029_3_gram26_left_eq box27029_3_gram26_right_eq box27029_3_gram27_checked box27029_3_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
