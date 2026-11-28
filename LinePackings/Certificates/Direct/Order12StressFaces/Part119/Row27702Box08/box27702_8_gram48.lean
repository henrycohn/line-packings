module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_8_gram48_run0 : Option (Grid 12) := box27702_8_gram48_run0Rows.map Grid.ofRows
private theorem box27702_8_gram48_run0_eq : (box27702_8_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_8_gram48_run0 := by decide +kernel

private theorem box27702_8_gram48_run : box27702_8_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_8_gram48_run0 :=
  box27702_8_gram48_run0_eq

private def box27702_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram48_run0 0 0 1 11 (85159430561877) false).map Grid.toRows)
private def box27702_8_gram48_left : Option (Grid 12) := box27702_8_gram48_leftRows.map Grid.ofRows
private theorem box27702_8_gram48_left_eq : splitChild? row27702Orientation.signs box27702_8_gram48_run0 0 0 1 11 (85159430561877) false = box27702_8_gram48_left := by decide +kernel

private def box27702_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram48_run0 0 0 1 11 (85159430561877) true).map Grid.toRows)
private def box27702_8_gram48_right : Option (Grid 12) := box27702_8_gram48_rightRows.map Grid.ofRows
private theorem box27702_8_gram48_right_eq : splitChild? row27702Orientation.signs box27702_8_gram48_run0 0 0 1 11 (85159430561877) true = box27702_8_gram48_right := by decide +kernel

private theorem box27702_8_gram49_run : box27702_8_gram48_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram48_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram48_left

private def box27702_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram48_left 0 0 3 11 (-106901681690250) false).map Grid.toRows)
private def box27702_8_gram49_left : Option (Grid 12) := box27702_8_gram49_leftRows.map Grid.ofRows
private theorem box27702_8_gram49_left_eq : splitChild? row27702Orientation.signs box27702_8_gram48_left 0 0 3 11 (-106901681690250) false = box27702_8_gram49_left := by decide +kernel

private def box27702_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram48_left 0 0 3 11 (-106901681690250) true).map Grid.toRows)
private def box27702_8_gram49_right : Option (Grid 12) := box27702_8_gram49_rightRows.map Grid.ofRows
private theorem box27702_8_gram49_right_eq : splitChild? row27702Orientation.signs box27702_8_gram48_left 0 0 3 11 (-106901681690250) true = box27702_8_gram49_right := by decide +kernel

private def box27702_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_8_gram50_run0 : Option (Grid 12) := box27702_8_gram50_run0Rows.map Grid.ofRows
private theorem box27702_8_gram50_run0_eq : (box27702_8_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031)) = box27702_8_gram50_run0 := by decide +kernel

private theorem box27702_8_gram50_run : box27702_8_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031) = box27702_8_gram50_run0 :=
  box27702_8_gram50_run0_eq

private def box27702_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram50_run0 0 0 1 11 (74671364534579) false).map Grid.toRows)
private def box27702_8_gram50_left : Option (Grid 12) := box27702_8_gram50_leftRows.map Grid.ofRows
private theorem box27702_8_gram50_left_eq : splitChild? row27702Orientation.signs box27702_8_gram50_run0 0 0 1 11 (74671364534579) false = box27702_8_gram50_left := by decide +kernel

private def box27702_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram50_run0 0 0 1 11 (74671364534579) true).map Grid.toRows)
private def box27702_8_gram50_right : Option (Grid 12) := box27702_8_gram50_rightRows.map Grid.ofRows
private theorem box27702_8_gram50_right_eq : splitChild? row27702Orientation.signs box27702_8_gram50_run0 0 0 1 11 (74671364534579) true = box27702_8_gram50_right := by decide +kernel

private def box27702_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram50_left.bind (run row27702Orientation.signs 6 0x534154b1549084b143b150b1))).map Grid.toRows)
private def box27702_8_gram51_run0 : Option (Grid 12) := box27702_8_gram51_run0Rows.map Grid.ofRows
private theorem box27702_8_gram51_run0_eq : (box27702_8_gram50_left.bind (run row27702Orientation.signs 6 0x534154b1549084b143b150b1)) = box27702_8_gram51_run0 := by decide +kernel

private theorem box27702_8_gram51_run : box27702_8_gram50_left.bind (run row27702Orientation.signs 6 0x534154b1549084b143b150b1) = box27702_8_gram51_run0 :=
  box27702_8_gram51_run0_eq

private def box27702_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram51_run0 0 0 3 11 (-116922794151316) false).map Grid.toRows)
private def box27702_8_gram51_left : Option (Grid 12) := box27702_8_gram51_leftRows.map Grid.ofRows
private theorem box27702_8_gram51_left_eq : splitChild? row27702Orientation.signs box27702_8_gram51_run0 0 0 3 11 (-116922794151316) false = box27702_8_gram51_left := by decide +kernel

private def box27702_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram51_run0 0 0 3 11 (-116922794151316) true).map Grid.toRows)
private def box27702_8_gram51_right : Option (Grid 12) := box27702_8_gram51_rightRows.map Grid.ofRows
private theorem box27702_8_gram51_right_eq : splitChild? row27702Orientation.signs box27702_8_gram51_run0 0 0 3 11 (-116922794151316) true = box27702_8_gram51_right := by decide +kernel

private def box27702_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram51_left.bind (run row27702Orientation.signs 32 0xb42042a7a253a2b152b121b0b2635263b26152b021b03210a4b8b26121b050b1b261b031216061b38493b0836083ba538091914086b963b9a3b8a1b561b598b365b391b3))).map Grid.toRows)
private def box27702_8_gram52_run0 : Option (Grid 12) := box27702_8_gram52_run0Rows.map Grid.ofRows
private theorem box27702_8_gram52_run0_eq : (box27702_8_gram51_left.bind (run row27702Orientation.signs 32 0xb42042a7a253a2b152b121b0b2635263b26152b021b03210a4b8b26121b050b1b261b031216061b38493b0836083ba538091914086b963b9a3b8a1b561b598b365b391b3)) = box27702_8_gram52_run0 := by decide +kernel

private def box27702_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram52_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_8_gram52_run32 : Option (Grid 12) := box27702_8_gram52_run32Rows.map Grid.ofRows
private theorem box27702_8_gram52_run32_eq : (box27702_8_gram52_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_8_gram52_run32 := by decide +kernel

private theorem box27702_8_gram52_run : box27702_8_gram51_left.bind (run row27702Orientation.signs 34 0xb42042a7a253a2b152b121b0b2635263b26152b021b03210a4b8b26121b050b1b261b031216061b38493b0836083ba538091914086b963b9a3b8a1b561b598b365b391b3) = box27702_8_gram52_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7a253a2b152b121b0b2635263b26152b021b03210a4b8b26121b050b1b261b031216061b38493b0836083ba538091914086b963b9a3b8a1b561b598b365b391b3 box27702_8_gram52_run0_eq (box27702_8_gram52_run32_eq)

def box27702_8_gram52 : Tree 12 := .close 34 0xb42042a7a253a2b152b121b0b2635263b26152b021b03210a4b8b26121b050b1b261b031216061b38493b0836083ba538091914086b963b9a3b8a1b561b598b365b391b3
private theorem box27702_8_gram52_checked : box27702_8_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram52_run (by decide +kernel)

private def box27702_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram51_right.bind (run row27702Orientation.signs 15 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b143b1b031))).map Grid.toRows)
private def box27702_8_gram53_run0 : Option (Grid 12) := box27702_8_gram53_run0Rows.map Grid.ofRows
private theorem box27702_8_gram53_run0_eq : (box27702_8_gram51_right.bind (run row27702Orientation.signs 15 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b143b1b031)) = box27702_8_gram53_run0 := by decide +kernel

private theorem box27702_8_gram53_run : box27702_8_gram51_right.bind (run row27702Orientation.signs 15 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b143b1b031) = box27702_8_gram53_run0 :=
  box27702_8_gram53_run0_eq

def box27702_8_gram53 : Tree 12 := .close 15 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b143b1b031
private theorem box27702_8_gram53_checked : box27702_8_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram53_run (by decide +kernel)

def box27702_8_gram51 : Tree 12 := .split 6 0x534154b1549084b143b150b1 3 11 (-116922794151316) box27702_8_gram52 box27702_8_gram53
private theorem box27702_8_gram51_checked : box27702_8_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram51_run box27702_8_gram51_left_eq box27702_8_gram51_right_eq box27702_8_gram52_checked box27702_8_gram53_checked

private def box27702_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram50_right.bind (run row27702Orientation.signs 9 0x8091534152b091b354b143b150b1b041b031))).map Grid.toRows)
private def box27702_8_gram54_run0 : Option (Grid 12) := box27702_8_gram54_run0Rows.map Grid.ofRows
private theorem box27702_8_gram54_run0_eq : (box27702_8_gram50_right.bind (run row27702Orientation.signs 9 0x8091534152b091b354b143b150b1b041b031)) = box27702_8_gram54_run0 := by decide +kernel

private theorem box27702_8_gram54_run : box27702_8_gram50_right.bind (run row27702Orientation.signs 9 0x8091534152b091b354b143b150b1b041b031) = box27702_8_gram54_run0 :=
  box27702_8_gram54_run0_eq

private def box27702_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram54_run0 0 0 3 11 (-116922794151316) false).map Grid.toRows)
private def box27702_8_gram54_left : Option (Grid 12) := box27702_8_gram54_leftRows.map Grid.ofRows
private theorem box27702_8_gram54_left_eq : splitChild? row27702Orientation.signs box27702_8_gram54_run0 0 0 3 11 (-116922794151316) false = box27702_8_gram54_left := by decide +kernel

private def box27702_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram54_run0 0 0 3 11 (-116922794151316) true).map Grid.toRows)
private def box27702_8_gram54_right : Option (Grid 12) := box27702_8_gram54_rightRows.map Grid.ofRows
private theorem box27702_8_gram54_right_eq : splitChild? row27702Orientation.signs box27702_8_gram54_run0 0 0 3 11 (-116922794151316) true = box27702_8_gram54_right := by decide +kernel

private def box27702_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram54_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a253b062b26121603250a4b860835263ba535261b49021603250a3b852b6618486b365b364b361b3849390836083ba5360b243b180b150b1b031))).map Grid.toRows)
private def box27702_8_gram55_run0 : Option (Grid 12) := box27702_8_gram55_run0Rows.map Grid.ofRows
private theorem box27702_8_gram55_run0_eq : (box27702_8_gram54_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a253b062b26121603250a4b860835263ba535261b49021603250a3b852b6618486b365b364b361b3849390836083ba5360b243b180b150b1b031)) = box27702_8_gram55_run0 := by decide +kernel

private theorem box27702_8_gram55_run : box27702_8_gram54_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a253b062b26121603250a4b860835263ba535261b49021603250a3b852b6618486b365b364b361b3849390836083ba5360b243b180b150b1b031) = box27702_8_gram55_run0 :=
  box27702_8_gram55_run0_eq

def box27702_8_gram55 : Tree 12 := .close 32 0xb42042a7b263a253b062b26121603250a4b860835263ba535261b49021603250a3b852b6618486b365b364b361b3849390836083ba5360b243b180b150b1b031
private theorem box27702_8_gram55_checked : box27702_8_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram55_run (by decide +kernel)

private def box27702_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b121b0a4b8b263b261b490321061b38493908321b063b9a1b561b598b365b380b3ba5353b180b1b031))).map Grid.toRows)
private def box27702_8_gram56_run0 : Option (Grid 12) := box27702_8_gram56_run0Rows.map Grid.ofRows
private theorem box27702_8_gram56_run0_eq : (box27702_8_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b121b0a4b8b263b261b490321061b38493908321b063b9a1b561b598b365b380b3ba5353b180b1b031)) = box27702_8_gram56_run0 := by decide +kernel

private theorem box27702_8_gram56_run : box27702_8_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b121b0a4b8b263b261b490321061b38493908321b063b9a1b561b598b365b380b3ba5353b180b1b031) = box27702_8_gram56_run0 :=
  box27702_8_gram56_run0_eq

def box27702_8_gram56 : Tree 12 := .close 23 0xb42042a7a2b121b0a4b8b263b261b490321061b38493908321b063b9a1b561b598b365b380b3ba5353b180b1b031
private theorem box27702_8_gram56_checked : box27702_8_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram56_run (by decide +kernel)

def box27702_8_gram54 : Tree 12 := .split 9 0x8091534152b091b354b143b150b1b041b031 3 11 (-116922794151316) box27702_8_gram55 box27702_8_gram56
private theorem box27702_8_gram54_checked : box27702_8_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram54_run box27702_8_gram54_left_eq box27702_8_gram54_right_eq box27702_8_gram55_checked box27702_8_gram56_checked

def box27702_8_gram50 : Tree 12 := .split 7 0x549063b9a3b898b3ba5350b1b031 1 11 (74671364534579) box27702_8_gram51 box27702_8_gram54
private theorem box27702_8_gram50_checked : box27702_8_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram50_run box27702_8_gram50_left_eq box27702_8_gram50_right_eq box27702_8_gram51_checked box27702_8_gram54_checked

private def box27702_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram49_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3))).map Grid.toRows)
private def box27702_8_gram57_run0 : Option (Grid 12) := box27702_8_gram57_run0Rows.map Grid.ofRows
private theorem box27702_8_gram57_run0_eq : (box27702_8_gram49_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3)) = box27702_8_gram57_run0 := by decide +kernel

private theorem box27702_8_gram57_run : box27702_8_gram49_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3) = box27702_8_gram57_run0 :=
  box27702_8_gram57_run0_eq

private def box27702_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram57_run0 0 0 1 11 (74671364534579) false).map Grid.toRows)
private def box27702_8_gram57_left : Option (Grid 12) := box27702_8_gram57_leftRows.map Grid.ofRows
private theorem box27702_8_gram57_left_eq : splitChild? row27702Orientation.signs box27702_8_gram57_run0 0 0 1 11 (74671364534579) false = box27702_8_gram57_left := by decide +kernel

private def box27702_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram57_run0 0 0 1 11 (74671364534579) true).map Grid.toRows)
private def box27702_8_gram57_right : Option (Grid 12) := box27702_8_gram57_rightRows.map Grid.ofRows
private theorem box27702_8_gram57_right_eq : splitChild? row27702Orientation.signs box27702_8_gram57_run0 0 0 1 11 (74671364534579) true = box27702_8_gram57_right := by decide +kernel

private def box27702_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram57_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b1b2613261213032108163613286b1a2b1b261326121b03210a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031))).map Grid.toRows)
private def box27702_8_gram58_run0 : Option (Grid 12) := box27702_8_gram58_run0Rows.map Grid.ofRows
private theorem box27702_8_gram58_run0_eq : (box27702_8_gram57_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b1b2613261213032108163613286b1a2b1b261326121b03210a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031)) = box27702_8_gram58_run0 := by decide +kernel

private def box27702_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram58_run0.bind (run row27702Orientation.signs 11 0xa274a472a2b142b1b26121303210a4b842a7ba85a253))).map Grid.toRows)
private def box27702_8_gram58_run32 : Option (Grid 12) := box27702_8_gram58_run32Rows.map Grid.ofRows
private theorem box27702_8_gram58_run32_eq : (box27702_8_gram58_run0.bind (run row27702Orientation.signs 11 0xa274a472a2b142b1b26121303210a4b842a7ba85a253)) = box27702_8_gram58_run32 := by decide +kernel

private theorem box27702_8_gram58_run : box27702_8_gram57_left.bind (run row27702Orientation.signs 43 0xa274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b1b2613261213032108163613286b1a2b1b261326121b03210a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031) = box27702_8_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xa274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b1b2613261213032108163613286b1a2b1b261326121b03210a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031 box27702_8_gram58_run0_eq (box27702_8_gram58_run32_eq)

def box27702_8_gram58 : Tree 12 := .close 43 0xa274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b1b2613261213032108163613286b1a2b1b261326121b03210a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031
private theorem box27702_8_gram58_checked : box27702_8_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram58_run (by decide +kernel)

private def box27702_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram57_right.bind (run row27702Orientation.signs 25 0x21b0a9b8ba85b26385b1326121b032108163b26121b061b3b261526121b091408230a1b561b595b365b3905353b150b1b031))).map Grid.toRows)
private def box27702_8_gram59_run0 : Option (Grid 12) := box27702_8_gram59_run0Rows.map Grid.ofRows
private theorem box27702_8_gram59_run0_eq : (box27702_8_gram57_right.bind (run row27702Orientation.signs 25 0x21b0a9b8ba85b26385b1326121b032108163b26121b061b3b261526121b091408230a1b561b595b365b3905353b150b1b031)) = box27702_8_gram59_run0 := by decide +kernel

private theorem box27702_8_gram59_run : box27702_8_gram57_right.bind (run row27702Orientation.signs 25 0x21b0a9b8ba85b26385b1326121b032108163b26121b061b3b261526121b091408230a1b561b595b365b3905353b150b1b031) = box27702_8_gram59_run0 :=
  box27702_8_gram59_run0_eq

private def box27702_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram59_run0 0 0 3 11 (-96880569229184) false).map Grid.toRows)
private def box27702_8_gram59_left : Option (Grid 12) := box27702_8_gram59_leftRows.map Grid.ofRows
private theorem box27702_8_gram59_left_eq : splitChild? row27702Orientation.signs box27702_8_gram59_run0 0 0 3 11 (-96880569229184) false = box27702_8_gram59_left := by decide +kernel

private def box27702_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram59_run0 0 0 3 11 (-96880569229184) true).map Grid.toRows)
private def box27702_8_gram59_right : Option (Grid 12) := box27702_8_gram59_rightRows.map Grid.ofRows
private theorem box27702_8_gram59_right_eq : splitChild? row27702Orientation.signs box27702_8_gram59_run0 0 0 3 11 (-96880569229184) true = box27702_8_gram59_right := by decide +kernel

private def box27702_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram59_left.bind (run row27702Orientation.signs 32 0x4290924042a792b6a4b392b39083b263ba53a253a47252b142b180b14391b261326121b063b9a3b898b391b381b361b380b3b263ba53a25353b143b1a2b152b1b0313210))).map Grid.toRows)
private def box27702_8_gram60_run0 : Option (Grid 12) := box27702_8_gram60_run0Rows.map Grid.ofRows
private theorem box27702_8_gram60_run0_eq : (box27702_8_gram59_left.bind (run row27702Orientation.signs 32 0x4290924042a792b6a4b392b39083b263ba53a253a47252b142b180b14391b261326121b063b9a3b898b391b381b361b380b3b263ba53a25353b143b1a2b152b1b0313210)) = box27702_8_gram60_run0 := by decide +kernel

private def box27702_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram60_run0.bind (run row27702Orientation.signs 2 0x42909240))).map Grid.toRows)
private def box27702_8_gram60_run32 : Option (Grid 12) := box27702_8_gram60_run32Rows.map Grid.ofRows
private theorem box27702_8_gram60_run32_eq : (box27702_8_gram60_run0.bind (run row27702Orientation.signs 2 0x42909240)) = box27702_8_gram60_run32 := by decide +kernel

private theorem box27702_8_gram60_run : box27702_8_gram59_left.bind (run row27702Orientation.signs 34 0x4290924042a792b6a4b392b39083b263ba53a253a47252b142b180b14391b261326121b063b9a3b898b391b381b361b380b3b263ba53a25353b143b1a2b152b1b0313210) = box27702_8_gram60_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x4290924042a792b6a4b392b39083b263ba53a253a47252b142b180b14391b261326121b063b9a3b898b391b381b361b380b3b263ba53a25353b143b1a2b152b1b0313210 box27702_8_gram60_run0_eq (box27702_8_gram60_run32_eq)

def box27702_8_gram60 : Tree 12 := .close 34 0x4290924042a792b6a4b392b39083b263ba53a253a47252b142b180b14391b261326121b063b9a3b898b391b381b361b380b3b263ba53a25353b143b1a2b152b1b0313210
private theorem box27702_8_gram60_checked : box27702_8_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram60_run (by decide +kernel)

private def box27702_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram59_right.bind (run row27702Orientation.signs 32 0x42a7a295a27492835263a472a2b152b142b1b2618261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b3b263ba53a2539053613253b143b1a2b152b132b150b1b0313210))).map Grid.toRows)
private def box27702_8_gram61_run0 : Option (Grid 12) := box27702_8_gram61_run0Rows.map Grid.ofRows
private theorem box27702_8_gram61_run0_eq : (box27702_8_gram59_right.bind (run row27702Orientation.signs 32 0x42a7a295a27492835263a472a2b152b142b1b2618261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b3b263ba53a2539053613253b143b1a2b152b132b150b1b0313210)) = box27702_8_gram61_run0 := by decide +kernel

private def box27702_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram61_run0.bind (run row27702Orientation.signs 10 0x42a7a295a27492835263a472a2b152b142b1b261))).map Grid.toRows)
private def box27702_8_gram61_run32 : Option (Grid 12) := box27702_8_gram61_run32Rows.map Grid.ofRows
private theorem box27702_8_gram61_run32_eq : (box27702_8_gram61_run0.bind (run row27702Orientation.signs 10 0x42a7a295a27492835263a472a2b152b142b1b261)) = box27702_8_gram61_run32 := by decide +kernel

private theorem box27702_8_gram61_run : box27702_8_gram59_right.bind (run row27702Orientation.signs 42 0x42a7a295a27492835263a472a2b152b142b1b2618261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b3b263ba53a2539053613253b143b1a2b152b132b150b1b0313210) = box27702_8_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0x42a7a295a27492835263a472a2b152b142b1b2618261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b3b263ba53a2539053613253b143b1a2b152b132b150b1b0313210 box27702_8_gram61_run0_eq (box27702_8_gram61_run32_eq)

def box27702_8_gram61 : Tree 12 := .close 42 0x42a7a295a27492835263a472a2b152b142b1b2618261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b3b263ba53a2539053613253b143b1a2b152b132b150b1b0313210
private theorem box27702_8_gram61_checked : box27702_8_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram61_run (by decide +kernel)

def box27702_8_gram59 : Tree 12 := .split 25 0x21b0a9b8ba85b26385b1326121b032108163b26121b061b3b261526121b091408230a1b561b595b365b3905353b150b1b031 3 11 (-96880569229184) box27702_8_gram60 box27702_8_gram61
private theorem box27702_8_gram59_checked : box27702_8_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram59_run box27702_8_gram59_left_eq box27702_8_gram59_right_eq box27702_8_gram60_checked box27702_8_gram61_checked

def box27702_8_gram57 : Tree 12 := .split 4 0x856365b363b998b3 1 11 (74671364534579) box27702_8_gram58 box27702_8_gram59
private theorem box27702_8_gram57_checked : box27702_8_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram57_run box27702_8_gram57_left_eq box27702_8_gram57_right_eq box27702_8_gram58_checked box27702_8_gram59_checked

def box27702_8_gram49 : Tree 12 := .split 0 0x0 3 11 (-106901681690250) box27702_8_gram50 box27702_8_gram57
private theorem box27702_8_gram49_checked : box27702_8_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram49_run box27702_8_gram49_left_eq box27702_8_gram49_right_eq box27702_8_gram50_checked box27702_8_gram57_checked

private def box27702_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_8_gram62_run0 : Option (Grid 12) := box27702_8_gram62_run0Rows.map Grid.ofRows
private theorem box27702_8_gram62_run0_eq : (box27702_8_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_8_gram62_run0 := by decide +kernel

private theorem box27702_8_gram62_run : box27702_8_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_8_gram62_run0 :=
  box27702_8_gram62_run0_eq

private def box27702_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram62_run0 0 0 3 11 (-106901681690250) false).map Grid.toRows)
private def box27702_8_gram62_left : Option (Grid 12) := box27702_8_gram62_leftRows.map Grid.ofRows
private theorem box27702_8_gram62_left_eq : splitChild? row27702Orientation.signs box27702_8_gram62_run0 0 0 3 11 (-106901681690250) false = box27702_8_gram62_left := by decide +kernel

private def box27702_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram62_run0 0 0 3 11 (-106901681690250) true).map Grid.toRows)
private def box27702_8_gram62_right : Option (Grid 12) := box27702_8_gram62_rightRows.map Grid.ofRows
private theorem box27702_8_gram62_right_eq : splitChild? row27702Orientation.signs box27702_8_gram62_run0 0 0 3 11 (-106901681690250) true = box27702_8_gram62_right := by decide +kernel

private def box27702_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram62_left.bind (run row27702Orientation.signs 16 0xb490a6b565b361b3849390838091403186b963b9a3b898b391b3ba5343b1b031))).map Grid.toRows)
private def box27702_8_gram63_run0 : Option (Grid 12) := box27702_8_gram63_run0Rows.map Grid.ofRows
private theorem box27702_8_gram63_run0_eq : (box27702_8_gram62_left.bind (run row27702Orientation.signs 16 0xb490a6b565b361b3849390838091403186b963b9a3b898b391b3ba5343b1b031)) = box27702_8_gram63_run0 := by decide +kernel

private theorem box27702_8_gram63_run : box27702_8_gram62_left.bind (run row27702Orientation.signs 16 0xb490a6b565b361b3849390838091403186b963b9a3b898b391b3ba5343b1b031) = box27702_8_gram63_run0 :=
  box27702_8_gram63_run0_eq

private def box27702_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram63_run0 0 0 1 11 (95647496589175) false).map Grid.toRows)
private def box27702_8_gram63_left : Option (Grid 12) := box27702_8_gram63_leftRows.map Grid.ofRows
private theorem box27702_8_gram63_left_eq : splitChild? row27702Orientation.signs box27702_8_gram63_run0 0 0 1 11 (95647496589175) false = box27702_8_gram63_left := by decide +kernel

private def box27702_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram63_run0 0 0 1 11 (95647496589175) true).map Grid.toRows)
private def box27702_8_gram63_right : Option (Grid 12) := box27702_8_gram63_rightRows.map Grid.ofRows
private theorem box27702_8_gram63_right_eq : splitChild? row27702Orientation.signs box27702_8_gram63_run0 0 0 1 11 (95647496589175) true = box27702_8_gram63_right := by decide +kernel

private def box27702_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram63_left.bind (run row27702Orientation.signs 13 0x80b4618454b1b490908380b465b35341b49084b154b150b1b031))).map Grid.toRows)
private def box27702_8_gram64_run0 : Option (Grid 12) := box27702_8_gram64_run0Rows.map Grid.ofRows
private theorem box27702_8_gram64_run0_eq : (box27702_8_gram63_left.bind (run row27702Orientation.signs 13 0x80b4618454b1b490908380b465b35341b49084b154b150b1b031)) = box27702_8_gram64_run0 := by decide +kernel

private theorem box27702_8_gram64_run : box27702_8_gram63_left.bind (run row27702Orientation.signs 13 0x80b4618454b1b490908380b465b35341b49084b154b150b1b031) = box27702_8_gram64_run0 :=
  box27702_8_gram64_run0_eq

private def box27702_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram64_run0 0 0 3 11 (-116922794151316) false).map Grid.toRows)
private def box27702_8_gram64_left : Option (Grid 12) := box27702_8_gram64_leftRows.map Grid.ofRows
private theorem box27702_8_gram64_left_eq : splitChild? row27702Orientation.signs box27702_8_gram64_run0 0 0 3 11 (-116922794151316) false = box27702_8_gram64_left := by decide +kernel

private def box27702_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram64_run0 0 0 3 11 (-116922794151316) true).map Grid.toRows)
private def box27702_8_gram64_right : Option (Grid 12) := box27702_8_gram64_rightRows.map Grid.ofRows
private theorem box27702_8_gram64_right_eq : splitChild? row27702Orientation.signs box27702_8_gram64_run0 0 0 3 11 (-116922794151316) true = box27702_8_gram64_right := by decide +kernel

private def box27702_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram64_left.bind (run row27702Orientation.signs 21 0xa274a263a653a472a2b142b032b021b0b490b26063b960b9a4b8a3b8a1b565b3ba5360b253b1b431b031))).map Grid.toRows)
private def box27702_8_gram65_run0 : Option (Grid 12) := box27702_8_gram65_run0Rows.map Grid.ofRows
private theorem box27702_8_gram65_run0_eq : (box27702_8_gram64_left.bind (run row27702Orientation.signs 21 0xa274a263a653a472a2b142b032b021b0b490b26063b960b9a4b8a3b8a1b565b3ba5360b253b1b431b031)) = box27702_8_gram65_run0 := by decide +kernel

private theorem box27702_8_gram65_run : box27702_8_gram64_left.bind (run row27702Orientation.signs 21 0xa274a263a653a472a2b142b032b021b0b490b26063b960b9a4b8a3b8a1b565b3ba5360b253b1b431b031) = box27702_8_gram65_run0 :=
  box27702_8_gram65_run0_eq

def box27702_8_gram65 : Tree 12 := .close 21 0xa274a263a653a472a2b142b032b021b0b490b26063b960b9a4b8a3b8a1b565b3ba5360b253b1b431b031
private theorem box27702_8_gram65_checked : box27702_8_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram65_run (by decide +kernel)

private def box27702_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram64_right.bind (run row27702Orientation.signs 32 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190216032509140a4b892b652b6618465b361b3849390836083b26152616451b490216086b963b9a1b5618498b386b365b364b391b361b380b390836083ba536451))).map Grid.toRows)
private def box27702_8_gram66_run0 : Option (Grid 12) := box27702_8_gram66_run0Rows.map Grid.ofRows
private theorem box27702_8_gram66_run0_eq : (box27702_8_gram64_right.bind (run row27702Orientation.signs 32 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190216032509140a4b892b652b6618465b361b3849390836083b26152616451b490216086b963b9a1b5618498b386b365b364b391b361b380b390836083ba536451)) = box27702_8_gram66_run0 := by decide +kernel

private def box27702_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram66_run0.bind (run row27702Orientation.signs 20 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190))).map Grid.toRows)
private def box27702_8_gram66_run32 : Option (Grid 12) := box27702_8_gram66_run32Rows.map Grid.ofRows
private theorem box27702_8_gram66_run32_eq : (box27702_8_gram66_run0.bind (run row27702Orientation.signs 20 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190)) = box27702_8_gram66_run32 := by decide +kernel

private theorem box27702_8_gram66_run : box27702_8_gram64_right.bind (run row27702Orientation.signs 52 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190216032509140a4b892b652b6618465b361b3849390836083b26152616451b490216086b963b9a1b5618498b386b365b364b391b361b380b390836083ba536451) = box27702_8_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190216032509140a4b892b652b6618465b361b3849390836083b26152616451b490216086b963b9a1b5618498b386b365b364b391b361b380b390836083ba536451 box27702_8_gram66_run0_eq (box27702_8_gram66_run32_eq)

def box27702_8_gram66 : Tree 12 := .close 52 0xa274a263a672a4727642a2b1645142b032b02190a4b842a792b6b263a65354b1a2b1b261b4902190216032509140a4b892b652b6618465b361b3849390836083b26152616451b490216086b963b9a1b5618498b386b365b364b391b361b380b390836083ba536451
private theorem box27702_8_gram66_checked : box27702_8_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram66_run (by decide +kernel)

def box27702_8_gram64 : Tree 12 := .split 13 0x80b4618454b1b490908380b465b35341b49084b154b150b1b031 3 11 (-116922794151316) box27702_8_gram65 box27702_8_gram66
private theorem box27702_8_gram64_checked : box27702_8_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram64_run box27702_8_gram64_left_eq box27702_8_gram64_right_eq box27702_8_gram65_checked box27702_8_gram66_checked

private def box27702_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram63_right.bind (run row27702Orientation.signs 24 0xa274a263a653a472a2b1534165b042b032b021b0b490b260b31060b9a4b8a1b560b284b154b150b140b1b041b431b031))).map Grid.toRows)
private def box27702_8_gram67_run0 : Option (Grid 12) := box27702_8_gram67_run0Rows.map Grid.ofRows
private theorem box27702_8_gram67_run0_eq : (box27702_8_gram63_right.bind (run row27702Orientation.signs 24 0xa274a263a653a472a2b1534165b042b032b021b0b490b260b31060b9a4b8a1b560b284b154b150b140b1b041b431b031)) = box27702_8_gram67_run0 := by decide +kernel

private theorem box27702_8_gram67_run : box27702_8_gram63_right.bind (run row27702Orientation.signs 24 0xa274a263a653a472a2b1534165b042b032b021b0b490b260b31060b9a4b8a1b560b284b154b150b140b1b041b431b031) = box27702_8_gram67_run0 :=
  box27702_8_gram67_run0_eq

def box27702_8_gram67 : Tree 12 := .close 24 0xa274a263a653a472a2b1534165b042b032b021b0b490b260b31060b9a4b8a1b560b284b154b150b140b1b041b431b031
private theorem box27702_8_gram67_checked : box27702_8_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram67_run (by decide +kernel)

def box27702_8_gram63 : Tree 12 := .split 16 0xb490a6b565b361b3849390838091403186b963b9a3b898b391b3ba5343b1b031 1 11 (95647496589175) box27702_8_gram64 box27702_8_gram67
private theorem box27702_8_gram63_checked : box27702_8_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram63_run box27702_8_gram63_left_eq box27702_8_gram63_right_eq box27702_8_gram64_checked box27702_8_gram67_checked

private def box27702_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram62_right.bind (run row27702Orientation.signs 4 0xa6b565b363b998b3))).map Grid.toRows)
private def box27702_8_gram68_run0 : Option (Grid 12) := box27702_8_gram68_run0Rows.map Grid.ofRows
private theorem box27702_8_gram68_run0_eq : (box27702_8_gram62_right.bind (run row27702Orientation.signs 4 0xa6b565b363b998b3)) = box27702_8_gram68_run0 := by decide +kernel

private theorem box27702_8_gram68_run : box27702_8_gram62_right.bind (run row27702Orientation.signs 4 0xa6b565b363b998b3) = box27702_8_gram68_run0 :=
  box27702_8_gram68_run0_eq

private def box27702_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram68_run0 0 0 1 11 (95647496589175) false).map Grid.toRows)
private def box27702_8_gram68_left : Option (Grid 12) := box27702_8_gram68_leftRows.map Grid.ofRows
private theorem box27702_8_gram68_left_eq : splitChild? row27702Orientation.signs box27702_8_gram68_run0 0 0 1 11 (95647496589175) false = box27702_8_gram68_left := by decide +kernel

private def box27702_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram68_run0 0 0 1 11 (95647496589175) true).map Grid.toRows)
private def box27702_8_gram68_right : Option (Grid 12) := box27702_8_gram68_rightRows.map Grid.ofRows
private theorem box27702_8_gram68_right_eq : splitChild? row27702Orientation.signs box27702_8_gram68_run0 0 0 1 11 (95647496589175) true = box27702_8_gram68_right := by decide +kernel

private def box27702_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram68_left.bind (run row27702Orientation.signs 11 0x82309140321061b565b3534121b084b154b143b1b031))).map Grid.toRows)
private def box27702_8_gram69_run0 : Option (Grid 12) := box27702_8_gram69_run0Rows.map Grid.ofRows
private theorem box27702_8_gram69_run0_eq : (box27702_8_gram68_left.bind (run row27702Orientation.signs 11 0x82309140321061b565b3534121b084b154b143b1b031)) = box27702_8_gram69_run0 := by decide +kernel

private theorem box27702_8_gram69_run : box27702_8_gram68_left.bind (run row27702Orientation.signs 11 0x82309140321061b565b3534121b084b154b143b1b031) = box27702_8_gram69_run0 :=
  box27702_8_gram69_run0_eq

private def box27702_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram69_run0 0 0 3 11 (-96880569229184) false).map Grid.toRows)
private def box27702_8_gram69_left : Option (Grid 12) := box27702_8_gram69_leftRows.map Grid.ofRows
private theorem box27702_8_gram69_left_eq : splitChild? row27702Orientation.signs box27702_8_gram69_run0 0 0 3 11 (-96880569229184) false = box27702_8_gram69_left := by decide +kernel

private def box27702_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram69_run0 0 0 3 11 (-96880569229184) true).map Grid.toRows)
private def box27702_8_gram69_right : Option (Grid 12) := box27702_8_gram69_rightRows.map Grid.ofRows
private theorem box27702_8_gram69_right_eq : splitChild? row27702Orientation.signs box27702_8_gram69_run0 0 0 3 11 (-96880569229184) true = box27702_8_gram69_right := by decide +kernel

private def box27702_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram69_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a2b1a4b8b263b4903210908321b065b380b38493b263ba538091b261403121b063b9a3b8a1b598b391b361b3ba5343b1b031))).map Grid.toRows)
private def box27702_8_gram70_run0 : Option (Grid 12) := box27702_8_gram70_run0Rows.map Grid.ofRows
private theorem box27702_8_gram70_run0_eq : (box27702_8_gram69_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a2b1a4b8b263b4903210908321b065b380b38493b263ba538091b261403121b063b9a3b8a1b598b391b361b3ba5343b1b031)) = box27702_8_gram70_run0 := by decide +kernel

private theorem box27702_8_gram70_run : box27702_8_gram69_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a2b1a4b8b263b4903210908321b065b380b38493b263ba538091b261403121b063b9a3b8a1b598b391b361b3ba5343b1b031) = box27702_8_gram70_run0 :=
  box27702_8_gram70_run0_eq

def box27702_8_gram70 : Tree 12 := .close 29 0xb42042a7a263a653a2b1a4b8b263b4903210908321b065b380b38493b263ba538091b261403121b063b9a3b8a1b598b391b361b3ba5343b1b031
private theorem box27702_8_gram70_checked : box27702_8_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram70_run (by decide +kernel)

private def box27702_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram69_right.bind (run row27702Orientation.signs 32 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8a1b5a095ba8586b361b3849385638163ba53a2b18091b261903121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b391b361b3856353b150b1b031))).map Grid.toRows)
private def box27702_8_gram71_run0 : Option (Grid 12) := box27702_8_gram71_run0Rows.map Grid.ofRows
private theorem box27702_8_gram71_run0_eq : (box27702_8_gram69_right.bind (run row27702Orientation.signs 32 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8a1b5a095ba8586b361b3849385638163ba53a2b18091b261903121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b391b361b3856353b150b1b031)) = box27702_8_gram71_run0 := by decide +kernel

private def box27702_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram71_run0.bind (run row27702Orientation.signs 28 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8))).map Grid.toRows)
private def box27702_8_gram71_run32 : Option (Grid 12) := box27702_8_gram71_run32Rows.map Grid.ofRows
private theorem box27702_8_gram71_run32_eq : (box27702_8_gram71_run0.bind (run row27702Orientation.signs 28 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8)) = box27702_8_gram71_run32 := by decide +kernel

private theorem box27702_8_gram71_run : box27702_8_gram69_right.bind (run row27702Orientation.signs 60 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8a1b5a095ba8586b361b3849385638163ba53a2b18091b261903121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b391b361b3856353b150b1b031) = box27702_8_gram71_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8a1b5a095ba8586b361b3849385638163ba53a2b18091b261903121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b391b361b3856353b150b1b031 box27702_8_gram71_run0_eq (box27702_8_gram71_run32_eq)

def box27702_8_gram71 : Tree 12 := .close 60 0xa08480b3849340b2a092a472b0429042a281826192418421432121b0b240a4b842a7a1b5ba53a472a281826142b021b03210a9b8a4b8a3b8a1b5a095ba8586b361b3849385638163ba53a2b18091b261903121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b391b361b3856353b150b1b031
private theorem box27702_8_gram71_checked : box27702_8_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram71_run (by decide +kernel)

def box27702_8_gram69 : Tree 12 := .split 11 0x82309140321061b565b3534121b084b154b143b1b031 3 11 (-96880569229184) box27702_8_gram70 box27702_8_gram71
private theorem box27702_8_gram69_checked : box27702_8_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram69_run box27702_8_gram69_left_eq box27702_8_gram69_right_eq box27702_8_gram70_checked box27702_8_gram71_checked

private def box27702_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram68_right.bind (run row27702Orientation.signs 13 0x3210534121b0a3b8a1b580b4849384b154b143b1ba81b041b031))).map Grid.toRows)
private def box27702_8_gram72_run0 : Option (Grid 12) := box27702_8_gram72_run0Rows.map Grid.ofRows
private theorem box27702_8_gram72_run0_eq : (box27702_8_gram68_right.bind (run row27702Orientation.signs 13 0x3210534121b0a3b8a1b580b4849384b154b143b1ba81b041b031)) = box27702_8_gram72_run0 := by decide +kernel

private theorem box27702_8_gram72_run : box27702_8_gram68_right.bind (run row27702Orientation.signs 13 0x3210534121b0a3b8a1b580b4849384b154b143b1ba81b041b031) = box27702_8_gram72_run0 :=
  box27702_8_gram72_run0_eq

private def box27702_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram72_run0 0 0 3 11 (-96880569229184) false).map Grid.toRows)
private def box27702_8_gram72_left : Option (Grid 12) := box27702_8_gram72_leftRows.map Grid.ofRows
private theorem box27702_8_gram72_left_eq : splitChild? row27702Orientation.signs box27702_8_gram72_run0 0 0 3 11 (-96880569229184) false = box27702_8_gram72_left := by decide +kernel

private def box27702_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram72_run0 0 0 3 11 (-96880569229184) true).map Grid.toRows)
private def box27702_8_gram72_right : Option (Grid 12) := box27702_8_gram72_rightRows.map Grid.ofRows
private theorem box27702_8_gram72_right_eq : splitChild? row27702Orientation.signs box27702_8_gram72_run0 0 0 3 11 (-96880569229184) true = box27702_8_gram72_right := by decide +kernel

private def box27702_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b684939083b263ba53b26121b0914063b9a3b8618498b386b365b364b391b361b380b3b4938493ba5343b1b031))).map Grid.toRows)
private def box27702_8_gram73_run0 : Option (Grid 12) := box27702_8_gram73_run0Rows.map Grid.ofRows
private theorem box27702_8_gram73_run0_eq : (box27702_8_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b684939083b263ba53b26121b0914063b9a3b8618498b386b365b364b391b361b380b3b4938493ba5343b1b031)) = box27702_8_gram73_run0 := by decide +kernel

private theorem box27702_8_gram73_run : box27702_8_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b684939083b263ba53b26121b0914063b9a3b8618498b386b365b364b391b361b380b3b4938493ba5343b1b031) = box27702_8_gram73_run0 :=
  box27702_8_gram73_run0_eq

def box27702_8_gram73 : Tree 12 := .close 31 0x42a7a263a653a2b142b032b02190a4b892b684939083b263ba53b26121b0914063b9a3b8618498b386b365b364b391b361b380b3b4938493ba5343b1b031
private theorem box27702_8_gram73_checked : box27702_8_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram73_run (by decide +kernel)

private def box27702_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram72_right.bind (run row27702Orientation.signs 32 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b0321042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b882b686b365b38493b263b261526121b063b961b598b395b365b361b3ba53b031))).map Grid.toRows)
private def box27702_8_gram74_run0 : Option (Grid 12) := box27702_8_gram74_run0Rows.map Grid.ofRows
private theorem box27702_8_gram74_run0_eq : (box27702_8_gram72_right.bind (run row27702Orientation.signs 32 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b0321042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b882b686b365b38493b263b261526121b063b961b598b395b365b361b3ba53b031)) = box27702_8_gram74_run0 := by decide +kernel

private def box27702_8_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram74_run0.bind (run row27702Orientation.signs 21 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b03210))).map Grid.toRows)
private def box27702_8_gram74_run32 : Option (Grid 12) := box27702_8_gram74_run32Rows.map Grid.ofRows
private theorem box27702_8_gram74_run32_eq : (box27702_8_gram74_run0.bind (run row27702Orientation.signs 21 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b03210)) = box27702_8_gram74_run32 := by decide +kernel

private theorem box27702_8_gram74_run : box27702_8_gram72_right.bind (run row27702Orientation.signs 53 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b0321042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b882b686b365b38493b263b261526121b063b961b598b395b365b361b3ba53b031) = box27702_8_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b0321042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b882b686b365b38493b263b261526121b063b961b598b395b365b361b3ba53b031 box27702_8_gram74_run0_eq (box27702_8_gram74_run32_eq)

def box27702_8_gram74 : Tree 12 := .close 53 0x321032b821a882a582b452a4a274a472a2b152b142b021b0b24042a7a274b263a472a2b142b021b0321042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b882b686b365b38493b263b261526121b063b961b598b395b365b361b3ba53b031
private theorem box27702_8_gram74_checked : box27702_8_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram74_run (by decide +kernel)

def box27702_8_gram72 : Tree 12 := .split 13 0x3210534121b0a3b8a1b580b4849384b154b143b1ba81b041b031 3 11 (-96880569229184) box27702_8_gram73 box27702_8_gram74
private theorem box27702_8_gram72_checked : box27702_8_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram72_run box27702_8_gram72_left_eq box27702_8_gram72_right_eq box27702_8_gram73_checked box27702_8_gram74_checked

def box27702_8_gram68 : Tree 12 := .split 4 0xa6b565b363b998b3 1 11 (95647496589175) box27702_8_gram69 box27702_8_gram72
private theorem box27702_8_gram68_checked : box27702_8_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram68_run box27702_8_gram68_left_eq box27702_8_gram68_right_eq box27702_8_gram69_checked box27702_8_gram72_checked

def box27702_8_gram62 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-106901681690250) box27702_8_gram63 box27702_8_gram68
private theorem box27702_8_gram62_checked : box27702_8_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram62_run box27702_8_gram62_left_eq box27702_8_gram62_right_eq box27702_8_gram63_checked box27702_8_gram68_checked

def box27702_8_gram48 : Tree 12 := .split 2 0xa3b8ba53 1 11 (85159430561877) box27702_8_gram49 box27702_8_gram62
theorem box27702_8_gram48_checked : box27702_8_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram48_run box27702_8_gram48_left_eq box27702_8_gram48_right_eq box27702_8_gram49_checked box27702_8_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
