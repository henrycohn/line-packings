module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram0_right.bind (run row19941Orientation.signs 15 0x6532725361532153632061203210215360526032b3515021823021303210))).map Grid.toRows)
private def box19941_2_gram124_run0 : Option (Grid 12) := box19941_2_gram124_run0Rows.map Grid.ofRows
private theorem box19941_2_gram124_run0_eq : (box19941_2_gram0_right.bind (run row19941Orientation.signs 15 0x6532725361532153632061203210215360526032b3515021823021303210)) = box19941_2_gram124_run0 := by decide +kernel

private theorem box19941_2_gram124_run : box19941_2_gram0_right.bind (run row19941Orientation.signs 15 0x6532725361532153632061203210215360526032b3515021823021303210) = box19941_2_gram124_run0 :=
  box19941_2_gram124_run0_eq

private def box19941_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_run0 0 0 4 11 (109511385614276) false).map Grid.toRows)
private def box19941_2_gram124_left : Option (Grid 12) := box19941_2_gram124_leftRows.map Grid.ofRows
private theorem box19941_2_gram124_left_eq : splitChild? row19941Orientation.signs box19941_2_gram124_run0 0 0 4 11 (109511385614276) false = box19941_2_gram124_left := by decide +kernel

private def box19941_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_run0 0 0 4 11 (109511385614276) true).map Grid.toRows)
private def box19941_2_gram124_right : Option (Grid 12) := box19941_2_gram124_rightRows.map Grid.ofRows
private theorem box19941_2_gram124_right_eq : splitChild? row19941Orientation.signs box19941_2_gram124_run0 0 0 4 11 (109511385614276) true = box19941_2_gram124_right := by decide +kernel

private theorem box19941_2_gram125_run : box19941_2_gram124_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram124_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram124_left

private def box19941_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_left 0 0 3 11 (-81525969723847) false).map Grid.toRows)
private def box19941_2_gram125_left : Option (Grid 12) := box19941_2_gram125_leftRows.map Grid.ofRows
private theorem box19941_2_gram125_left_eq : splitChild? row19941Orientation.signs box19941_2_gram124_left 0 0 3 11 (-81525969723847) false = box19941_2_gram125_left := by decide +kernel

private def box19941_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_left 0 0 3 11 (-81525969723847) true).map Grid.toRows)
private def box19941_2_gram125_right : Option (Grid 12) := box19941_2_gram125_rightRows.map Grid.ofRows
private theorem box19941_2_gram125_right_eq : splitChild? row19941Orientation.signs box19941_2_gram124_left 0 0 3 11 (-81525969723847) true = box19941_2_gram125_right := by decide +kernel

private theorem box19941_2_gram126_run : box19941_2_gram125_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram125_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram125_left

private def box19941_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram125_left 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram126_left : Option (Grid 12) := box19941_2_gram126_leftRows.map Grid.ofRows
private theorem box19941_2_gram126_left_eq : splitChild? row19941Orientation.signs box19941_2_gram125_left 0 0 4 11 (62096059921958) false = box19941_2_gram126_left := by decide +kernel

private def box19941_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram125_left 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram126_right : Option (Grid 12) := box19941_2_gram126_rightRows.map Grid.ofRows
private theorem box19941_2_gram126_right_eq : splitChild? row19941Orientation.signs box19941_2_gram125_left 0 0 4 11 (62096059921958) true = box19941_2_gram126_right := by decide +kernel

private def box19941_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram126_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_2_gram127_run0 : Option (Grid 12) := box19941_2_gram127_run0Rows.map Grid.ofRows
private theorem box19941_2_gram127_run0_eq : (box19941_2_gram126_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_2_gram127_run0 := by decide +kernel

private theorem box19941_2_gram127_run : box19941_2_gram126_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_2_gram127_run0 :=
  box19941_2_gram127_run0_eq

private def box19941_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram127_run0 0 0 1 11 (146101643304585) false).map Grid.toRows)
private def box19941_2_gram127_left : Option (Grid 12) := box19941_2_gram127_leftRows.map Grid.ofRows
private theorem box19941_2_gram127_left_eq : splitChild? row19941Orientation.signs box19941_2_gram127_run0 0 0 1 11 (146101643304585) false = box19941_2_gram127_left := by decide +kernel

private def box19941_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram127_run0 0 0 1 11 (146101643304585) true).map Grid.toRows)
private def box19941_2_gram127_right : Option (Grid 12) := box19941_2_gram127_rightRows.map Grid.ofRows
private theorem box19941_2_gram127_right_eq : splitChild? row19941Orientation.signs box19941_2_gram127_run0 0 0 1 11 (146101643304585) true = box19941_2_gram127_right := by decide +kernel

private def box19941_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram127_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731))).map Grid.toRows)
private def box19941_2_gram128_run0 : Option (Grid 12) := box19941_2_gram128_run0Rows.map Grid.ofRows
private theorem box19941_2_gram128_run0_eq : (box19941_2_gram127_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731)) = box19941_2_gram128_run0 := by decide +kernel

private theorem box19941_2_gram128_run : box19941_2_gram127_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731) = box19941_2_gram128_run0 :=
  box19941_2_gram128_run0_eq

private def box19941_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram128_run0 0 0 3 11 (-109368847010614) false).map Grid.toRows)
private def box19941_2_gram128_left : Option (Grid 12) := box19941_2_gram128_leftRows.map Grid.ofRows
private theorem box19941_2_gram128_left_eq : splitChild? row19941Orientation.signs box19941_2_gram128_run0 0 0 3 11 (-109368847010614) false = box19941_2_gram128_left := by decide +kernel

private def box19941_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram128_run0 0 0 3 11 (-109368847010614) true).map Grid.toRows)
private def box19941_2_gram128_right : Option (Grid 12) := box19941_2_gram128_rightRows.map Grid.ofRows
private theorem box19941_2_gram128_right_eq : splitChild? row19941Orientation.signs box19941_2_gram128_run0 0 0 3 11 (-109368847010614) true = box19941_2_gram128_right := by decide +kernel

private def box19941_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram128_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_2_gram129_run0 : Option (Grid 12) := box19941_2_gram129_run0Rows.map Grid.ofRows
private theorem box19941_2_gram129_run0_eq : (box19941_2_gram128_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_2_gram129_run0 := by decide +kernel

private theorem box19941_2_gram129_run : box19941_2_gram128_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_2_gram129_run0 :=
  box19941_2_gram129_run0_eq

def box19941_2_gram129 : Tree 12 := .close 1 0xb031
private theorem box19941_2_gram129_checked : box19941_2_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram129_run (by decide +kernel)

private def box19941_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram128_right.bind (run row19941Orientation.signs 32 0x327663a5a5b372b3b253536265326320321065a7a5b3215353626052632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_2_gram130_run0 : Option (Grid 12) := box19941_2_gram130_run0Rows.map Grid.ofRows
private theorem box19941_2_gram130_run0_eq : (box19941_2_gram128_right.bind (run row19941Orientation.signs 32 0x327663a5a5b372b3b253536265326320321065a7a5b3215353626052632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253)) = box19941_2_gram130_run0 := by decide +kernel

private def box19941_2_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram130_run0.bind (run row19941Orientation.signs 1 0x3276))).map Grid.toRows)
private def box19941_2_gram130_run32 : Option (Grid 12) := box19941_2_gram130_run32Rows.map Grid.ofRows
private theorem box19941_2_gram130_run32_eq : (box19941_2_gram130_run0.bind (run row19941Orientation.signs 1 0x3276)) = box19941_2_gram130_run32 := by decide +kernel

private theorem box19941_2_gram130_run : box19941_2_gram128_right.bind (run row19941Orientation.signs 33 0x327663a5a5b372b3b253536265326320321065a7a5b3215353626052632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253) = box19941_2_gram130_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x327663a5a5b372b3b253536265326320321065a7a5b3215353626052632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253 box19941_2_gram130_run0_eq (box19941_2_gram130_run32_eq)

def box19941_2_gram130 : Tree 12 := .close 33 0x327663a5a5b372b3b253536265326320321065a7a5b3215353626052632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253
private theorem box19941_2_gram130_checked : box19941_2_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram130_run (by decide +kernel)

def box19941_2_gram128 : Tree 12 := .split 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731 3 11 (-109368847010614) box19941_2_gram129 box19941_2_gram130
private theorem box19941_2_gram128_checked : box19941_2_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram128_run box19941_2_gram128_left_eq box19941_2_gram128_right_eq box19941_2_gram129_checked box19941_2_gram130_checked

private def box19941_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram127_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_2_gram131_run0 : Option (Grid 12) := box19941_2_gram131_run0Rows.map Grid.ofRows
private theorem box19941_2_gram131_run0_eq : (box19941_2_gram127_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_2_gram131_run0 := by decide +kernel

private theorem box19941_2_gram131_run : box19941_2_gram127_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_2_gram131_run0 :=
  box19941_2_gram131_run0_eq

def box19941_2_gram131 : Tree 12 := .close 1 0xb031
private theorem box19941_2_gram131_checked : box19941_2_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram131_run (by decide +kernel)

def box19941_2_gram127 : Tree 12 := .split 1 0xa1b4 1 11 (146101643304585) box19941_2_gram128 box19941_2_gram131
private theorem box19941_2_gram127_checked : box19941_2_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram127_run box19941_2_gram127_left_eq box19941_2_gram127_right_eq box19941_2_gram128_checked box19941_2_gram131_checked

private theorem box19941_2_gram132_run : box19941_2_gram126_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram126_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram126_right

private def box19941_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram126_right 0 0 1 11 (144490197282901) false).map Grid.toRows)
private def box19941_2_gram132_left : Option (Grid 12) := box19941_2_gram132_leftRows.map Grid.ofRows
private theorem box19941_2_gram132_left_eq : splitChild? row19941Orientation.signs box19941_2_gram126_right 0 0 1 11 (144490197282901) false = box19941_2_gram132_left := by decide +kernel

private def box19941_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram126_right 0 0 1 11 (144490197282901) true).map Grid.toRows)
private def box19941_2_gram132_right : Option (Grid 12) := box19941_2_gram132_rightRows.map Grid.ofRows
private theorem box19941_2_gram132_right_eq : splitChild? row19941Orientation.signs box19941_2_gram126_right 0 0 1 11 (144490197282901) true = box19941_2_gram132_right := by decide +kernel

private def box19941_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram132_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731))).map Grid.toRows)
private def box19941_2_gram133_run0 : Option (Grid 12) := box19941_2_gram133_run0Rows.map Grid.ofRows
private theorem box19941_2_gram133_run0_eq : (box19941_2_gram132_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731)) = box19941_2_gram133_run0 := by decide +kernel

private theorem box19941_2_gram133_run : box19941_2_gram132_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731) = box19941_2_gram133_run0 :=
  box19941_2_gram133_run0_eq

private def box19941_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram133_run0 0 0 4 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram133_left : Option (Grid 12) := box19941_2_gram133_leftRows.map Grid.ofRows
private theorem box19941_2_gram133_left_eq : splitChild? row19941Orientation.signs box19941_2_gram133_run0 0 0 4 11 (85803722768117) false = box19941_2_gram133_left := by decide +kernel

private def box19941_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram133_run0 0 0 4 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram133_right : Option (Grid 12) := box19941_2_gram133_rightRows.map Grid.ofRows
private theorem box19941_2_gram133_right_eq : splitChild? row19941Orientation.signs box19941_2_gram133_run0 0 0 4 11 (85803722768117) true = box19941_2_gram133_right := by decide +kernel

private def box19941_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram133_left.bind (run row19941Orientation.signs 10 0x5362635265a7a653a3756375a5b475b4a35454b1))).map Grid.toRows)
private def box19941_2_gram134_run0 : Option (Grid 12) := box19941_2_gram134_run0Rows.map Grid.ofRows
private theorem box19941_2_gram134_run0_eq : (box19941_2_gram133_left.bind (run row19941Orientation.signs 10 0x5362635265a7a653a3756375a5b475b4a35454b1)) = box19941_2_gram134_run0 := by decide +kernel

private theorem box19941_2_gram134_run : box19941_2_gram133_left.bind (run row19941Orientation.signs 10 0x5362635265a7a653a3756375a5b475b4a35454b1) = box19941_2_gram134_run0 :=
  box19941_2_gram134_run0_eq

def box19941_2_gram134 : Tree 12 := .close 10 0x5362635265a7a653a3756375a5b475b4a35454b1
private theorem box19941_2_gram134_checked : box19941_2_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram134_run (by decide +kernel)

private def box19941_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram133_right.bind (run row19941Orientation.signs 10 0x5362635265a775b4a65374baa375a5b475b4a354))).map Grid.toRows)
private def box19941_2_gram135_run0 : Option (Grid 12) := box19941_2_gram135_run0Rows.map Grid.ofRows
private theorem box19941_2_gram135_run0_eq : (box19941_2_gram133_right.bind (run row19941Orientation.signs 10 0x5362635265a775b4a65374baa375a5b475b4a354)) = box19941_2_gram135_run0 := by decide +kernel

private theorem box19941_2_gram135_run : box19941_2_gram133_right.bind (run row19941Orientation.signs 10 0x5362635265a775b4a65374baa375a5b475b4a354) = box19941_2_gram135_run0 :=
  box19941_2_gram135_run0_eq

def box19941_2_gram135 : Tree 12 := .close 10 0x5362635265a775b4a65374baa375a5b475b4a354
private theorem box19941_2_gram135_checked : box19941_2_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram135_run (by decide +kernel)

def box19941_2_gram133 : Tree 12 := .split 6 0x7532435174baa5b454b1b731 4 11 (85803722768117) box19941_2_gram134 box19941_2_gram135
private theorem box19941_2_gram133_checked : box19941_2_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram133_run box19941_2_gram133_left_eq box19941_2_gram133_right_eq box19941_2_gram134_checked box19941_2_gram135_checked

private def box19941_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram132_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_2_gram136_run0 : Option (Grid 12) := box19941_2_gram136_run0Rows.map Grid.ofRows
private theorem box19941_2_gram136_run0_eq : (box19941_2_gram132_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_2_gram136_run0 := by decide +kernel

private theorem box19941_2_gram136_run : box19941_2_gram132_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_2_gram136_run0 :=
  box19941_2_gram136_run0_eq

def box19941_2_gram136 : Tree 12 := .close 1 0xb031
private theorem box19941_2_gram136_checked : box19941_2_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram136_run (by decide +kernel)

def box19941_2_gram132 : Tree 12 := .split 0 0x0 1 11 (144490197282901) box19941_2_gram133 box19941_2_gram136
private theorem box19941_2_gram132_checked : box19941_2_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram126_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram132_run box19941_2_gram132_left_eq box19941_2_gram132_right_eq box19941_2_gram133_checked box19941_2_gram136_checked

def box19941_2_gram126 : Tree 12 := .split 0 0x0 4 11 (62096059921958) box19941_2_gram127 box19941_2_gram132
private theorem box19941_2_gram126_checked : box19941_2_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram126_run box19941_2_gram126_left_eq box19941_2_gram126_right_eq box19941_2_gram127_checked box19941_2_gram132_checked

private def box19941_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram125_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_2_gram137_run0 : Option (Grid 12) := box19941_2_gram137_run0Rows.map Grid.ofRows
private theorem box19941_2_gram137_run0_eq : (box19941_2_gram125_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_2_gram137_run0 := by decide +kernel

private theorem box19941_2_gram137_run : box19941_2_gram125_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_2_gram137_run0 :=
  box19941_2_gram137_run0_eq

private def box19941_2_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram137_run0 0 0 1 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram137_left : Option (Grid 12) := box19941_2_gram137_leftRows.map Grid.ofRows
private theorem box19941_2_gram137_left_eq : splitChild? row19941Orientation.signs box19941_2_gram137_run0 0 0 1 11 (156926711306594) false = box19941_2_gram137_left := by decide +kernel

private def box19941_2_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram137_run0 0 0 1 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram137_right : Option (Grid 12) := box19941_2_gram137_rightRows.map Grid.ofRows
private theorem box19941_2_gram137_right_eq : splitChild? row19941Orientation.signs box19941_2_gram137_run0 0 0 1 11 (156926711306594) true = box19941_2_gram137_right := by decide +kernel

private def box19941_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram137_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_2_gram138_run0 : Option (Grid 12) := box19941_2_gram138_run0Rows.map Grid.ofRows
private theorem box19941_2_gram138_run0_eq : (box19941_2_gram137_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_2_gram138_run0 := by decide +kernel

private theorem box19941_2_gram138_run : box19941_2_gram137_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_2_gram138_run0 :=
  box19941_2_gram138_run0_eq

private def box19941_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram138_run0 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram138_left : Option (Grid 12) := box19941_2_gram138_leftRows.map Grid.ofRows
private theorem box19941_2_gram138_left_eq : splitChild? row19941Orientation.signs box19941_2_gram138_run0 0 0 4 11 (62096059921958) false = box19941_2_gram138_left := by decide +kernel

private def box19941_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram138_run0 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram138_right : Option (Grid 12) := box19941_2_gram138_rightRows.map Grid.ofRows
private theorem box19941_2_gram138_right_eq : splitChild? row19941Orientation.signs box19941_2_gram138_run0 0 0 4 11 (62096059921958) true = box19941_2_gram138_right := by decide +kernel

private def box19941_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram138_left.bind (run row19941Orientation.signs 20 0xa276a675a653a2537253a35175bab754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0))).map Grid.toRows)
private def box19941_2_gram139_run0 : Option (Grid 12) := box19941_2_gram139_run0Rows.map Grid.ofRows
private theorem box19941_2_gram139_run0_eq : (box19941_2_gram138_left.bind (run row19941Orientation.signs 20 0xa276a675a653a2537253a35175bab754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0)) = box19941_2_gram139_run0 := by decide +kernel

private theorem box19941_2_gram139_run : box19941_2_gram138_left.bind (run row19941Orientation.signs 20 0xa276a675a653a2537253a35175bab754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0) = box19941_2_gram139_run0 :=
  box19941_2_gram139_run0_eq

def box19941_2_gram139 : Tree 12 := .close 20 0xa276a675a653a2537253a35175bab754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0
private theorem box19941_2_gram139_checked : box19941_2_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram139_run (by decide +kernel)

private theorem box19941_2_gram140_run : box19941_2_gram138_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram138_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram138_right

private def box19941_2_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram138_right 0 0 3 11 (-48103351976744) false).map Grid.toRows)
private def box19941_2_gram140_left : Option (Grid 12) := box19941_2_gram140_leftRows.map Grid.ofRows
private theorem box19941_2_gram140_left_eq : splitChild? row19941Orientation.signs box19941_2_gram138_right 0 0 3 11 (-48103351976744) false = box19941_2_gram140_left := by decide +kernel

private def box19941_2_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram138_right 0 0 3 11 (-48103351976744) true).map Grid.toRows)
private def box19941_2_gram140_right : Option (Grid 12) := box19941_2_gram140_rightRows.map Grid.ofRows
private theorem box19941_2_gram140_right_eq : splitChild? row19941Orientation.signs box19941_2_gram138_right 0 0 3 11 (-48103351976744) true = box19941_2_gram140_right := by decide +kernel

private def box19941_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram140_left.bind (run row19941Orientation.signs 3 0x74bab721b253))).map Grid.toRows)
private def box19941_2_gram141_run0 : Option (Grid 12) := box19941_2_gram141_run0Rows.map Grid.ofRows
private theorem box19941_2_gram141_run0_eq : (box19941_2_gram140_left.bind (run row19941Orientation.signs 3 0x74bab721b253)) = box19941_2_gram141_run0 := by decide +kernel

private theorem box19941_2_gram141_run : box19941_2_gram140_left.bind (run row19941Orientation.signs 3 0x74bab721b253) = box19941_2_gram141_run0 :=
  box19941_2_gram141_run0_eq

private def box19941_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram141_run0 0 0 1 11 (133219048460435) false).map Grid.toRows)
private def box19941_2_gram141_left : Option (Grid 12) := box19941_2_gram141_leftRows.map Grid.ofRows
private theorem box19941_2_gram141_left_eq : splitChild? row19941Orientation.signs box19941_2_gram141_run0 0 0 1 11 (133219048460435) false = box19941_2_gram141_left := by decide +kernel

private def box19941_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram141_run0 0 0 1 11 (133219048460435) true).map Grid.toRows)
private def box19941_2_gram141_right : Option (Grid 12) := box19941_2_gram141_rightRows.map Grid.ofRows
private theorem box19941_2_gram141_right_eq : splitChild? row19941Orientation.signs box19941_2_gram141_run0 0 0 1 11 (133219048460435) true = box19941_2_gram141_right := by decide +kernel

private def box19941_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram141_left.bind (run row19941Orientation.signs 32 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b6715021b730213063206120321074bab6a721b570b4a354a5b3a653b253605275326532a341502143b0b73021306320321074ba21b5a5b4a1b470b454b1b051b721))).map Grid.toRows)
private def box19941_2_gram142_run0 : Option (Grid 12) := box19941_2_gram142_run0Rows.map Grid.ofRows
private theorem box19941_2_gram142_run0_eq : (box19941_2_gram141_left.bind (run row19941Orientation.signs 32 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b6715021b730213063206120321074bab6a721b570b4a354a5b3a653b253605275326532a341502143b0b73021306320321074ba21b5a5b4a1b470b454b1b051b721)) = box19941_2_gram142_run0 := by decide +kernel

private def box19941_2_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram142_run0.bind (run row19941Orientation.signs 16 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b671))).map Grid.toRows)
private def box19941_2_gram142_run32 : Option (Grid 12) := box19941_2_gram142_run32Rows.map Grid.ofRows
private theorem box19941_2_gram142_run32_eq : (box19941_2_gram142_run0.bind (run row19941Orientation.signs 16 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b671)) = box19941_2_gram142_run32 := by decide +kernel

private theorem box19941_2_gram142_run : box19941_2_gram141_left.bind (run row19941Orientation.signs 48 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b6715021b730213063206120321074bab6a721b570b4a354a5b3a653b253605275326532a341502143b0b73021306320321074ba21b5a5b4a1b470b454b1b051b721) = box19941_2_gram142_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b6715021b730213063206120321074bab6a721b570b4a354a5b3a653b253605275326532a341502143b0b73021306320321074ba21b5a5b4a1b470b454b1b051b721 box19941_2_gram142_run0_eq (box19941_2_gram142_run32_eq)

def box19941_2_gram142 : Tree 12 := .close 48 0x653263b0b630b620b6a765a7637575b460b3b073a6535362605265326032b6715021b730213063206120321074bab6a721b570b4a354a5b3a653b253605275326532a341502143b0b73021306320321074ba21b5a5b4a1b470b454b1b051b721
private theorem box19941_2_gram142_checked : box19941_2_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram142_run (by decide +kernel)

private def box19941_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram141_right.bind (run row19941Orientation.signs 20 0x30626352605265a775b4a5b3a653b73074a570b4a354a5b343517541a34143b0a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_2_gram143_run0 : Option (Grid 12) := box19941_2_gram143_run0Rows.map Grid.ofRows
private theorem box19941_2_gram143_run0_eq : (box19941_2_gram141_right.bind (run row19941Orientation.signs 20 0x30626352605265a775b4a5b3a653b73074a570b4a354a5b343517541a34143b0a5b4a1b454b1b051)) = box19941_2_gram143_run0 := by decide +kernel

private theorem box19941_2_gram143_run : box19941_2_gram141_right.bind (run row19941Orientation.signs 20 0x30626352605265a775b4a5b3a653b73074a570b4a354a5b343517541a34143b0a5b4a1b454b1b051) = box19941_2_gram143_run0 :=
  box19941_2_gram143_run0_eq

def box19941_2_gram143 : Tree 12 := .close 20 0x30626352605265a775b4a5b3a653b73074a570b4a354a5b343517541a34143b0a5b4a1b454b1b051
private theorem box19941_2_gram143_checked : box19941_2_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram143_run (by decide +kernel)

def box19941_2_gram141 : Tree 12 := .split 3 0x74bab721b253 1 11 (133219048460435) box19941_2_gram142 box19941_2_gram143
private theorem box19941_2_gram141_checked : box19941_2_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram141_run box19941_2_gram141_left_eq box19941_2_gram141_right_eq box19941_2_gram142_checked box19941_2_gram143_checked

private def box19941_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram140_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253))).map Grid.toRows)
private def box19941_2_gram144_run0 : Option (Grid 12) := box19941_2_gram144_run0Rows.map Grid.ofRows
private theorem box19941_2_gram144_run0_eq : (box19941_2_gram140_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253)) = box19941_2_gram144_run0 := by decide +kernel

private theorem box19941_2_gram144_run : box19941_2_gram140_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253) = box19941_2_gram144_run0 :=
  box19941_2_gram144_run0_eq

def box19941_2_gram144 : Tree 12 := .close 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253
private theorem box19941_2_gram144_checked : box19941_2_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram144_run (by decide +kernel)

def box19941_2_gram140 : Tree 12 := .split 0 0x0 3 11 (-48103351976744) box19941_2_gram141 box19941_2_gram144
private theorem box19941_2_gram140_checked : box19941_2_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram138_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram140_run box19941_2_gram140_left_eq box19941_2_gram140_right_eq box19941_2_gram141_checked box19941_2_gram144_checked

def box19941_2_gram138 : Tree 12 := .split 1 0xb051 4 11 (62096059921958) box19941_2_gram139 box19941_2_gram140
private theorem box19941_2_gram138_checked : box19941_2_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram138_run box19941_2_gram138_left_eq box19941_2_gram138_right_eq box19941_2_gram139_checked box19941_2_gram140_checked

private def box19941_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram137_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a351743075baa5b37081a351a5b3a34143b5a5b4a1b481b254b1b451b351b051))).map Grid.toRows)
private def box19941_2_gram145_run0 : Option (Grid 12) := box19941_2_gram145_run0Rows.map Grid.ofRows
private theorem box19941_2_gram145_run0_eq : (box19941_2_gram137_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a351743075baa5b37081a351a5b3a34143b5a5b4a1b481b254b1b451b351b051)) = box19941_2_gram145_run0 := by decide +kernel

private theorem box19941_2_gram145_run : box19941_2_gram137_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a351743075baa5b37081a351a5b3a34143b5a5b4a1b481b254b1b451b351b051) = box19941_2_gram145_run0 :=
  box19941_2_gram145_run0_eq

private def box19941_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram145_run0 0 0 3 11 (-46959768560663) false).map Grid.toRows)
private def box19941_2_gram145_left : Option (Grid 12) := box19941_2_gram145_leftRows.map Grid.ofRows
private theorem box19941_2_gram145_left_eq : splitChild? row19941Orientation.signs box19941_2_gram145_run0 0 0 3 11 (-46959768560663) false = box19941_2_gram145_left := by decide +kernel

private def box19941_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram145_run0 0 0 3 11 (-46959768560663) true).map Grid.toRows)
private def box19941_2_gram145_right : Option (Grid 12) := box19941_2_gram145_rightRows.map Grid.ofRows
private theorem box19941_2_gram145_right_eq : splitChild? row19941Orientation.signs box19941_2_gram145_run0 0 0 3 11 (-46959768560663) true = box19941_2_gram145_right := by decide +kernel

private def box19941_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram145_left.bind (run row19941Orientation.signs 1 0xb531))).map Grid.toRows)
private def box19941_2_gram146_run0 : Option (Grid 12) := box19941_2_gram146_run0Rows.map Grid.ofRows
private theorem box19941_2_gram146_run0_eq : (box19941_2_gram145_left.bind (run row19941Orientation.signs 1 0xb531)) = box19941_2_gram146_run0 := by decide +kernel

private theorem box19941_2_gram146_run : box19941_2_gram145_left.bind (run row19941Orientation.signs 1 0xb531) = box19941_2_gram146_run0 :=
  box19941_2_gram146_run0_eq

def box19941_2_gram146 : Tree 12 := .close 1 0xb531
private theorem box19941_2_gram146_checked : box19941_2_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram146_run (by decide +kernel)

private def box19941_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram145_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351))).map Grid.toRows)
private def box19941_2_gram147_run0 : Option (Grid 12) := box19941_2_gram147_run0Rows.map Grid.ofRows
private theorem box19941_2_gram147_run0_eq : (box19941_2_gram145_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351)) = box19941_2_gram147_run0 := by decide +kernel

private theorem box19941_2_gram147_run : box19941_2_gram145_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351) = box19941_2_gram147_run0 :=
  box19941_2_gram147_run0_eq

def box19941_2_gram147 : Tree 12 := .close 11 0x30626352605265a750b475a4a5b354b3b083a653a351
private theorem box19941_2_gram147_checked : box19941_2_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram147_run (by decide +kernel)

def box19941_2_gram145 : Tree 12 := .split 18 0x74a5a5b3a351743075baa5b37081a351a5b3a34143b5a5b4a1b481b254b1b451b351b051 3 11 (-46959768560663) box19941_2_gram146 box19941_2_gram147
private theorem box19941_2_gram145_checked : box19941_2_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram145_run box19941_2_gram145_left_eq box19941_2_gram145_right_eq box19941_2_gram146_checked box19941_2_gram147_checked

def box19941_2_gram137 : Tree 12 := .split 2 0xb083b253 1 11 (156926711306594) box19941_2_gram138 box19941_2_gram145
private theorem box19941_2_gram137_checked : box19941_2_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram137_run box19941_2_gram137_left_eq box19941_2_gram137_right_eq box19941_2_gram138_checked box19941_2_gram145_checked

def box19941_2_gram125 : Tree 12 := .split 0 0x0 3 11 (-81525969723847) box19941_2_gram126 box19941_2_gram137
private theorem box19941_2_gram125_checked : box19941_2_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram125_run box19941_2_gram125_left_eq box19941_2_gram125_right_eq box19941_2_gram126_checked box19941_2_gram137_checked

private theorem box19941_2_gram148_run : box19941_2_gram124_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram124_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram124_right

private def box19941_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_right 0 0 3 11 (-81525969723847) false).map Grid.toRows)
private def box19941_2_gram148_left : Option (Grid 12) := box19941_2_gram148_leftRows.map Grid.ofRows
private theorem box19941_2_gram148_left_eq : splitChild? row19941Orientation.signs box19941_2_gram124_right 0 0 3 11 (-81525969723847) false = box19941_2_gram148_left := by decide +kernel

private def box19941_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram124_right 0 0 3 11 (-81525969723847) true).map Grid.toRows)
private def box19941_2_gram148_right : Option (Grid 12) := box19941_2_gram148_rightRows.map Grid.ofRows
private theorem box19941_2_gram148_right_eq : splitChild? row19941Orientation.signs box19941_2_gram124_right 0 0 3 11 (-81525969723847) true = box19941_2_gram148_right := by decide +kernel

private def box19941_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram148_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153))).map Grid.toRows)
private def box19941_2_gram149_run0 : Option (Grid 12) := box19941_2_gram149_run0Rows.map Grid.ofRows
private theorem box19941_2_gram149_run0_eq : (box19941_2_gram148_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153)) = box19941_2_gram149_run0 := by decide +kernel

private theorem box19941_2_gram149_run : box19941_2_gram148_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153) = box19941_2_gram149_run0 :=
  box19941_2_gram149_run0_eq

private def box19941_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram149_run0 0 0 4 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram149_left : Option (Grid 12) := box19941_2_gram149_leftRows.map Grid.ofRows
private theorem box19941_2_gram149_left_eq : splitChild? row19941Orientation.signs box19941_2_gram149_run0 0 0 4 11 (156926711306594) false = box19941_2_gram149_left := by decide +kernel

private def box19941_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram149_run0 0 0 4 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram149_right : Option (Grid 12) := box19941_2_gram149_rightRows.map Grid.ofRows
private theorem box19941_2_gram149_right_eq : splitChild? row19941Orientation.signs box19941_2_gram149_run0 0 0 4 11 (156926711306594) true = box19941_2_gram149_right := by decide +kernel

private theorem box19941_2_gram150_run : box19941_2_gram149_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram149_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram149_left

private def box19941_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram149_left 0 0 1 11 (146101643304585) false).map Grid.toRows)
private def box19941_2_gram150_left : Option (Grid 12) := box19941_2_gram150_leftRows.map Grid.ofRows
private theorem box19941_2_gram150_left_eq : splitChild? row19941Orientation.signs box19941_2_gram149_left 0 0 1 11 (146101643304585) false = box19941_2_gram150_left := by decide +kernel

private def box19941_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram149_left 0 0 1 11 (146101643304585) true).map Grid.toRows)
private def box19941_2_gram150_right : Option (Grid 12) := box19941_2_gram150_rightRows.map Grid.ofRows
private theorem box19941_2_gram150_right_eq : splitChild? row19941Orientation.signs box19941_2_gram149_left 0 0 1 11 (146101643304585) true = box19941_2_gram150_right := by decide +kernel

private def box19941_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram150_left.bind (run row19941Orientation.signs 32 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a67491749074906264b1b69192719761904174bab6a764a7b7a46194b974a674917464b1b74164b074bab6a764a797b4b7a491a4a974a674a174b671b74174bab051b741))).map Grid.toRows)
private def box19941_2_gram151_run0 : Option (Grid 12) := box19941_2_gram151_run0Rows.map Grid.ofRows
private theorem box19941_2_gram151_run0_eq : (box19941_2_gram150_left.bind (run row19941Orientation.signs 32 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a67491749074906264b1b69192719761904174bab6a764a7b7a46194b974a674917464b1b74164b074bab6a764a797b4b7a491a4a974a674a174b671b74174bab051b741)) = box19941_2_gram151_run0 := by decide +kernel

private def box19941_2_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram151_run0.bind (run row19941Orientation.signs 16 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a6749174))).map Grid.toRows)
private def box19941_2_gram151_run32 : Option (Grid 12) := box19941_2_gram151_run32Rows.map Grid.ofRows
private theorem box19941_2_gram151_run32_eq : (box19941_2_gram151_run0.bind (run row19941Orientation.signs 16 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a6749174)) = box19941_2_gram151_run32 := by decide +kernel

private theorem box19941_2_gram151_run : box19941_2_gram150_left.bind (run row19941Orientation.signs 48 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a67491749074906264b1b69192719761904174bab6a764a7b7a46194b974a674917464b1b74164b074bab6a764a797b4b7a491a4a974a674a174b671b74174bab051b741) = box19941_2_gram151_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a67491749074906264b1b69192719761904174bab6a764a7b7a46194b974a674917464b1b74164b074bab6a764a797b4b7a491a4a974a674a174b671b74174bab051b741 box19941_2_gram151_run0_eq (box19941_2_gram151_run32_eq)

def box19941_2_gram151 : Tree 12 := .close 48 0x6021219091206120921061b960b9b6a790b6219661b4b7a46094b974a67491749074906264b1b69192719761904174bab6a764a7b7a46194b974a674917464b1b74164b074bab6a764a797b4b7a491a4a974a674a174b671b74174bab051b741
private theorem box19941_2_gram151_checked : box19941_2_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram151_run (by decide +kernel)

private def box19941_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram150_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_2_gram152_run0 : Option (Grid 12) := box19941_2_gram152_run0Rows.map Grid.ofRows
private theorem box19941_2_gram152_run0_eq : (box19941_2_gram150_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_2_gram152_run0 := by decide +kernel

private theorem box19941_2_gram152_run : box19941_2_gram150_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_2_gram152_run0 :=
  box19941_2_gram152_run0_eq

def box19941_2_gram152 : Tree 12 := .close 1 0xb031
private theorem box19941_2_gram152_checked : box19941_2_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram152_run (by decide +kernel)

def box19941_2_gram150 : Tree 12 := .split 0 0x0 1 11 (146101643304585) box19941_2_gram151 box19941_2_gram152
private theorem box19941_2_gram150_checked : box19941_2_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram149_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram150_run box19941_2_gram150_left_eq box19941_2_gram150_right_eq box19941_2_gram151_checked box19941_2_gram152_checked

private def box19941_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram149_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0))).map Grid.toRows)
private def box19941_2_gram153_run0 : Option (Grid 12) := box19941_2_gram153_run0Rows.map Grid.ofRows
private theorem box19941_2_gram153_run0_eq : (box19941_2_gram149_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0)) = box19941_2_gram153_run0 := by decide +kernel

private theorem box19941_2_gram153_run : box19941_2_gram149_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0) = box19941_2_gram153_run0 :=
  box19941_2_gram153_run0_eq

def box19941_2_gram153 : Tree 12 := .close 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0
private theorem box19941_2_gram153_checked : box19941_2_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram153_run (by decide +kernel)

def box19941_2_gram149 : Tree 12 := .split 5 0x74bab051b73181b3b153 4 11 (156926711306594) box19941_2_gram150 box19941_2_gram153
private theorem box19941_2_gram149_checked : box19941_2_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram149_run box19941_2_gram149_left_eq box19941_2_gram149_right_eq box19941_2_gram150_checked box19941_2_gram153_checked

private def box19941_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram148_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_2_gram154_run0 : Option (Grid 12) := box19941_2_gram154_run0Rows.map Grid.ofRows
private theorem box19941_2_gram154_run0_eq : (box19941_2_gram148_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_2_gram154_run0 := by decide +kernel

private theorem box19941_2_gram154_run : box19941_2_gram148_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_2_gram154_run0 :=
  box19941_2_gram154_run0_eq

private def box19941_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram154_run0 0 0 1 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram154_left : Option (Grid 12) := box19941_2_gram154_leftRows.map Grid.ofRows
private theorem box19941_2_gram154_left_eq : splitChild? row19941Orientation.signs box19941_2_gram154_run0 0 0 1 11 (156926711306594) false = box19941_2_gram154_left := by decide +kernel

private def box19941_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram154_run0 0 0 1 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram154_right : Option (Grid 12) := box19941_2_gram154_rightRows.map Grid.ofRows
private theorem box19941_2_gram154_right_eq : splitChild? row19941Orientation.signs box19941_2_gram154_run0 0 0 1 11 (156926711306594) true = box19941_2_gram154_right := by decide +kernel

private def box19941_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram154_left.bind (run row19941Orientation.signs 9 0x74bab74174bab74184b081b074bab051b721))).map Grid.toRows)
private def box19941_2_gram155_run0 : Option (Grid 12) := box19941_2_gram155_run0Rows.map Grid.ofRows
private theorem box19941_2_gram155_run0_eq : (box19941_2_gram154_left.bind (run row19941Orientation.signs 9 0x74bab74174bab74184b081b074bab051b721)) = box19941_2_gram155_run0 := by decide +kernel

private theorem box19941_2_gram155_run : box19941_2_gram154_left.bind (run row19941Orientation.signs 9 0x74bab74174bab74184b081b074bab051b721) = box19941_2_gram155_run0 :=
  box19941_2_gram155_run0_eq

private def box19941_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram155_run0 0 0 4 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram155_left : Option (Grid 12) := box19941_2_gram155_leftRows.map Grid.ofRows
private theorem box19941_2_gram155_left_eq : splitChild? row19941Orientation.signs box19941_2_gram155_run0 0 0 4 11 (156926711306594) false = box19941_2_gram155_left := by decide +kernel

private def box19941_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram155_run0 0 0 4 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram155_right : Option (Grid 12) := box19941_2_gram155_rightRows.map Grid.ofRows
private theorem box19941_2_gram155_right_eq : splitChild? row19941Orientation.signs box19941_2_gram155_run0 0 0 4 11 (156926711306594) true = box19941_2_gram155_right := by decide +kernel

private def box19941_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram155_left.bind (run row19941Orientation.signs 29 0xb630632032102196b674917492b397836073615393b263b260b2b671b741874164b074bab6a764a77084b974a674b6718471b741874074bab741))).map Grid.toRows)
private def box19941_2_gram156_run0 : Option (Grid 12) := box19941_2_gram156_run0Rows.map Grid.ofRows
private theorem box19941_2_gram156_run0_eq : (box19941_2_gram155_left.bind (run row19941Orientation.signs 29 0xb630632032102196b674917492b397836073615393b263b260b2b671b741874164b074bab6a764a77084b974a674b6718471b741874074bab741)) = box19941_2_gram156_run0 := by decide +kernel

private theorem box19941_2_gram156_run : box19941_2_gram155_left.bind (run row19941Orientation.signs 29 0xb630632032102196b674917492b397836073615393b263b260b2b671b741874164b074bab6a764a77084b974a674b6718471b741874074bab741) = box19941_2_gram156_run0 :=
  box19941_2_gram156_run0_eq

def box19941_2_gram156 : Tree 12 := .close 29 0xb630632032102196b674917492b397836073615393b263b260b2b671b741874164b074bab6a764a77084b974a674b6718471b741874074bab741
private theorem box19941_2_gram156_checked : box19941_2_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram156_run (by decide +kernel)

private def box19941_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram155_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0))).map Grid.toRows)
private def box19941_2_gram157_run0 : Option (Grid 12) := box19941_2_gram157_run0Rows.map Grid.ofRows
private theorem box19941_2_gram157_run0_eq : (box19941_2_gram155_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0)) = box19941_2_gram157_run0 := by decide +kernel

private theorem box19941_2_gram157_run : box19941_2_gram155_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0) = box19941_2_gram157_run0 :=
  box19941_2_gram157_run0_eq

def box19941_2_gram157 : Tree 12 := .close 10 0x81949174978393b2874174bab7a4b974b74184b0
private theorem box19941_2_gram157_checked : box19941_2_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram157_run (by decide +kernel)

def box19941_2_gram155 : Tree 12 := .split 9 0x74bab74174bab74184b081b074bab051b721 4 11 (156926711306594) box19941_2_gram156 box19941_2_gram157
private theorem box19941_2_gram155_checked : box19941_2_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram155_run box19941_2_gram155_left_eq box19941_2_gram155_right_eq box19941_2_gram156_checked box19941_2_gram157_checked

private def box19941_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram154_right.bind (run row19941Orientation.signs 17 0x907681b29781b08170818731821081b2821081b2821081b082b3b253b351b051b731))).map Grid.toRows)
private def box19941_2_gram158_run0 : Option (Grid 12) := box19941_2_gram158_run0Rows.map Grid.ofRows
private theorem box19941_2_gram158_run0_eq : (box19941_2_gram154_right.bind (run row19941Orientation.signs 17 0x907681b29781b08170818731821081b2821081b2821081b082b3b253b351b051b731)) = box19941_2_gram158_run0 := by decide +kernel

private theorem box19941_2_gram158_run : box19941_2_gram154_right.bind (run row19941Orientation.signs 17 0x907681b29781b08170818731821081b2821081b2821081b082b3b253b351b051b731) = box19941_2_gram158_run0 :=
  box19941_2_gram158_run0_eq

private def box19941_2_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram158_run0 0 0 4 11 (156926711306594) false).map Grid.toRows)
private def box19941_2_gram158_left : Option (Grid 12) := box19941_2_gram158_leftRows.map Grid.ofRows
private theorem box19941_2_gram158_left_eq : splitChild? row19941Orientation.signs box19941_2_gram158_run0 0 0 4 11 (156926711306594) false = box19941_2_gram158_left := by decide +kernel

private def box19941_2_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram158_run0 0 0 4 11 (156926711306594) true).map Grid.toRows)
private def box19941_2_gram158_right : Option (Grid 12) := box19941_2_gram158_rightRows.map Grid.ofRows
private theorem box19941_2_gram158_right_eq : splitChild? row19941Orientation.signs box19941_2_gram158_run0 0 0 4 11 (156926711306594) true = box19941_2_gram158_right := by decide +kernel

private def box19941_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram158_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1))).map Grid.toRows)
private def box19941_2_gram159_run0 : Option (Grid 12) := box19941_2_gram159_run0Rows.map Grid.ofRows
private theorem box19941_2_gram159_run0_eq : (box19941_2_gram158_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1)) = box19941_2_gram159_run0 := by decide +kernel

private theorem box19941_2_gram159_run : box19941_2_gram158_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1) = box19941_2_gram159_run0 :=
  box19941_2_gram159_run0_eq

private def box19941_2_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram159_run0 0 0 3 11 (-42273678635314) false).map Grid.toRows)
private def box19941_2_gram159_left : Option (Grid 12) := box19941_2_gram159_leftRows.map Grid.ofRows
private theorem box19941_2_gram159_left_eq : splitChild? row19941Orientation.signs box19941_2_gram159_run0 0 0 3 11 (-42273678635314) false = box19941_2_gram159_left := by decide +kernel

private def box19941_2_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram159_run0 0 0 3 11 (-42273678635314) true).map Grid.toRows)
private def box19941_2_gram159_right : Option (Grid 12) := box19941_2_gram159_rightRows.map Grid.ofRows
private theorem box19941_2_gram159_right_eq : splitChild? row19941Orientation.signs box19941_2_gram159_run0 0 0 3 11 (-42273678635314) true = box19941_2_gram159_right := by decide +kernel

private def box19941_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram159_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731))).map Grid.toRows)
private def box19941_2_gram160_run0 : Option (Grid 12) := box19941_2_gram160_run0Rows.map Grid.ofRows
private theorem box19941_2_gram160_run0_eq : (box19941_2_gram159_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731)) = box19941_2_gram160_run0 := by decide +kernel

private theorem box19941_2_gram160_run : box19941_2_gram159_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731) = box19941_2_gram160_run0 :=
  box19941_2_gram160_run0_eq

def box19941_2_gram160 : Tree 12 := .close 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731
private theorem box19941_2_gram160_checked : box19941_2_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram160_run (by decide +kernel)

private def box19941_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram159_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b652867187b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_2_gram161_run0 : Option (Grid 12) := box19941_2_gram161_run0Rows.map Grid.ofRows
private theorem box19941_2_gram161_run0_eq : (box19941_2_gram159_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b652867187b382b381b3b683b083b253b730)) = box19941_2_gram161_run0 := by decide +kernel

private theorem box19941_2_gram161_run : box19941_2_gram159_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b652867187b382b381b3b683b083b253b730) = box19941_2_gram161_run0 :=
  box19941_2_gram161_run0_eq

def box19941_2_gram161 : Tree 12 := .close 14 0x206363b260b2b682b062b652867187b382b381b3b683b083b253b730
private theorem box19941_2_gram161_checked : box19941_2_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram161_run (by decide +kernel)

def box19941_2_gram159 : Tree 12 := .split 6 0xa3b7b730b3414351a5b454b1 3 11 (-42273678635314) box19941_2_gram160 box19941_2_gram161
private theorem box19941_2_gram159_checked : box19941_2_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram159_run box19941_2_gram159_left_eq box19941_2_gram159_right_eq box19941_2_gram160_checked box19941_2_gram161_checked

private def box19941_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram158_right.bind (run row19941Orientation.signs 32 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741874184b0b94074bab7a492b393b290b274814081b741874184b0b94074bab7a492b393b290b2906274814081b74184b074bab9a492b393b27481408184b0b940))).map Grid.toRows)
private def box19941_2_gram162_run0 : Option (Grid 12) := box19941_2_gram162_run0Rows.map Grid.ofRows
private theorem box19941_2_gram162_run0_eq : (box19941_2_gram158_right.bind (run row19941Orientation.signs 32 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741874184b0b94074bab7a492b393b290b274814081b741874184b0b94074bab7a492b393b290b2906274814081b74184b074bab9a492b393b27481408184b0b940)) = box19941_2_gram162_run0 := by decide +kernel

private def box19941_2_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram162_run0.bind (run row19941Orientation.signs 32 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741))).map Grid.toRows)
private def box19941_2_gram162_run32 : Option (Grid 12) := box19941_2_gram162_run32Rows.map Grid.ofRows
private theorem box19941_2_gram162_run32_eq : (box19941_2_gram162_run0.bind (run row19941Orientation.signs 32 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741)) = box19941_2_gram162_run32 := by decide +kernel

private theorem box19941_2_gram162_run : box19941_2_gram158_right.bind (run row19941Orientation.signs 64 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741874184b0b94074bab7a492b393b290b274814081b741874184b0b94074bab7a492b393b290b2906274814081b74184b074bab9a492b393b27481408184b0b940) = box19941_2_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741874184b0b94074bab7a492b393b290b274814081b741874184b0b94074bab7a492b393b290b2906274814081b74184b074bab9a492b393b27481408184b0b940 box19941_2_gram162_run0_eq (box19941_2_gram162_run32_eq)

def box19941_2_gram162 : Tree 12 := .close 64 0x9074978393b29062b9817481608140818671937192719741874184b0612074ba72b9b7a48194619491846084b974917492b3978393b27481648140818671b741874184b0b94074bab7a492b393b290b274814081b741874184b0b94074bab7a492b393b290b2906274814081b74184b074bab9a492b393b27481408184b0b940
private theorem box19941_2_gram162_checked : box19941_2_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram162_run (by decide +kernel)

def box19941_2_gram158 : Tree 12 := .split 17 0x907681b29781b08170818731821081b2821081b2821081b082b3b253b351b051b731 4 11 (156926711306594) box19941_2_gram159 box19941_2_gram162
private theorem box19941_2_gram158_checked : box19941_2_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram158_run box19941_2_gram158_left_eq box19941_2_gram158_right_eq box19941_2_gram159_checked box19941_2_gram162_checked

def box19941_2_gram154 : Tree 12 := .split 2 0xb083b253 1 11 (156926711306594) box19941_2_gram155 box19941_2_gram158
private theorem box19941_2_gram154_checked : box19941_2_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram154_run box19941_2_gram154_left_eq box19941_2_gram154_right_eq box19941_2_gram155_checked box19941_2_gram158_checked

def box19941_2_gram148 : Tree 12 := .split 0 0x0 3 11 (-81525969723847) box19941_2_gram149 box19941_2_gram154
private theorem box19941_2_gram148_checked : box19941_2_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram148_run box19941_2_gram148_left_eq box19941_2_gram148_right_eq box19941_2_gram149_checked box19941_2_gram154_checked

def box19941_2_gram124 : Tree 12 := .split 15 0x6532725361532153632061203210215360526032b3515021823021303210 4 11 (109511385614276) box19941_2_gram125 box19941_2_gram148
theorem box19941_2_gram124_checked : box19941_2_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram124_run box19941_2_gram124_left_eq box19941_2_gram124_right_eq box19941_2_gram125_checked box19941_2_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
