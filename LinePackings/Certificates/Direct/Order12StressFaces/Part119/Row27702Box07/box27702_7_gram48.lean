module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_7_gram48_run0 : Option (Grid 12) := box27702_7_gram48_run0Rows.map Grid.ofRows
private theorem box27702_7_gram48_run0_eq : (box27702_7_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_7_gram48_run0 := by decide +kernel

private theorem box27702_7_gram48_run : box27702_7_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_7_gram48_run0 :=
  box27702_7_gram48_run0_eq

private def box27702_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram48_run0 0 0 1 11 (84762265434220) false).map Grid.toRows)
private def box27702_7_gram48_left : Option (Grid 12) := box27702_7_gram48_leftRows.map Grid.ofRows
private theorem box27702_7_gram48_left_eq : splitChild? row27702Orientation.signs box27702_7_gram48_run0 0 0 1 11 (84762265434220) false = box27702_7_gram48_left := by decide +kernel

private def box27702_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram48_run0 0 0 1 11 (84762265434220) true).map Grid.toRows)
private def box27702_7_gram48_right : Option (Grid 12) := box27702_7_gram48_rightRows.map Grid.ofRows
private theorem box27702_7_gram48_right_eq : splitChild? row27702Orientation.signs box27702_7_gram48_run0 0 0 1 11 (84762265434220) true = box27702_7_gram48_right := by decide +kernel

private theorem box27702_7_gram49_run : box27702_7_gram48_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram48_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram48_left

private def box27702_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram48_left 0 0 3 11 (-106288038649254) false).map Grid.toRows)
private def box27702_7_gram49_left : Option (Grid 12) := box27702_7_gram49_leftRows.map Grid.ofRows
private theorem box27702_7_gram49_left_eq : splitChild? row27702Orientation.signs box27702_7_gram48_left 0 0 3 11 (-106288038649254) false = box27702_7_gram49_left := by decide +kernel

private def box27702_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram48_left 0 0 3 11 (-106288038649254) true).map Grid.toRows)
private def box27702_7_gram49_right : Option (Grid 12) := box27702_7_gram49_rightRows.map Grid.ofRows
private theorem box27702_7_gram49_right_eq : splitChild? row27702Orientation.signs box27702_7_gram48_left 0 0 3 11 (-106288038649254) true = box27702_7_gram49_right := by decide +kernel

private def box27702_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_7_gram50_run0 : Option (Grid 12) := box27702_7_gram50_run0Rows.map Grid.ofRows
private theorem box27702_7_gram50_run0_eq : (box27702_7_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031)) = box27702_7_gram50_run0 := by decide +kernel

private theorem box27702_7_gram50_run : box27702_7_gram49_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031) = box27702_7_gram50_run0 :=
  box27702_7_gram50_run0_eq

private def box27702_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram50_run0 0 0 1 11 (74159654773980) false).map Grid.toRows)
private def box27702_7_gram50_left : Option (Grid 12) := box27702_7_gram50_leftRows.map Grid.ofRows
private theorem box27702_7_gram50_left_eq : splitChild? row27702Orientation.signs box27702_7_gram50_run0 0 0 1 11 (74159654773980) false = box27702_7_gram50_left := by decide +kernel

private def box27702_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram50_run0 0 0 1 11 (74159654773980) true).map Grid.toRows)
private def box27702_7_gram50_right : Option (Grid 12) := box27702_7_gram50_rightRows.map Grid.ofRows
private theorem box27702_7_gram50_right_eq : splitChild? row27702Orientation.signs box27702_7_gram50_run0 0 0 1 11 (74159654773980) true = box27702_7_gram50_right := by decide +kernel

private def box27702_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram50_left.bind (run row27702Orientation.signs 5 0x534154b1549043b150b1))).map Grid.toRows)
private def box27702_7_gram51_run0 : Option (Grid 12) := box27702_7_gram51_run0Rows.map Grid.ofRows
private theorem box27702_7_gram51_run0_eq : (box27702_7_gram50_left.bind (run row27702Orientation.signs 5 0x534154b1549043b150b1)) = box27702_7_gram51_run0 := by decide +kernel

private theorem box27702_7_gram51_run : box27702_7_gram50_left.bind (run row27702Orientation.signs 5 0x534154b1549043b150b1) = box27702_7_gram51_run0 :=
  box27702_7_gram51_run0_eq

private def box27702_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram51_run0 0 0 3 11 (-116333571823726) false).map Grid.toRows)
private def box27702_7_gram51_left : Option (Grid 12) := box27702_7_gram51_leftRows.map Grid.ofRows
private theorem box27702_7_gram51_left_eq : splitChild? row27702Orientation.signs box27702_7_gram51_run0 0 0 3 11 (-116333571823726) false = box27702_7_gram51_left := by decide +kernel

private def box27702_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram51_run0 0 0 3 11 (-116333571823726) true).map Grid.toRows)
private def box27702_7_gram51_right : Option (Grid 12) := box27702_7_gram51_rightRows.map Grid.ofRows
private theorem box27702_7_gram51_right_eq : splitChild? row27702Orientation.signs box27702_7_gram51_run0 0 0 3 11 (-116333571823726) true = box27702_7_gram51_right := by decide +kernel

private def box27702_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram51_left.bind (run row27702Orientation.signs 31 0x42a7a253a2b152b142b021b032b9a4b892b6b2635263b26152b0b4903210a1b561b384939083ba5321b063b9a3b861b598b365b3ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_7_gram52_run0 : Option (Grid 12) := box27702_7_gram52_run0Rows.map Grid.ofRows
private theorem box27702_7_gram52_run0_eq : (box27702_7_gram51_left.bind (run row27702Orientation.signs 31 0x42a7a253a2b152b142b021b032b9a4b892b6b2635263b26152b0b4903210a1b561b384939083ba5321b063b9a3b861b598b365b3ba5343b180b150b1b031)) = box27702_7_gram52_run0 := by decide +kernel

private theorem box27702_7_gram52_run : box27702_7_gram51_left.bind (run row27702Orientation.signs 31 0x42a7a253a2b152b142b021b032b9a4b892b6b2635263b26152b0b4903210a1b561b384939083ba5321b063b9a3b861b598b365b3ba5343b180b150b1b031) = box27702_7_gram52_run0 :=
  box27702_7_gram52_run0_eq

def box27702_7_gram52 : Tree 12 := .close 31 0x42a7a253a2b152b142b021b032b9a4b892b6b2635263b26152b0b4903210a1b561b384939083ba5321b063b9a3b861b598b365b3ba5343b180b150b1b031
private theorem box27702_7_gram52_checked : box27702_7_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram52_run (by decide +kernel)

private def box27702_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram51_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b261403121b0a1b561b565b3a4b3ba5353b143b1b031))).map Grid.toRows)
private def box27702_7_gram53_run0 : Option (Grid 12) := box27702_7_gram53_run0Rows.map Grid.ofRows
private theorem box27702_7_gram53_run0_eq : (box27702_7_gram51_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b261403121b0a1b561b565b3a4b3ba5353b143b1b031)) = box27702_7_gram53_run0 := by decide +kernel

private theorem box27702_7_gram53_run : box27702_7_gram51_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b261403121b0a1b561b565b3a4b3ba5353b143b1b031) = box27702_7_gram53_run0 :=
  box27702_7_gram53_run0_eq

def box27702_7_gram53 : Tree 12 := .close 14 0xb42042a7a2b1b261403121b0a1b561b565b3a4b3ba5353b143b1b031
private theorem box27702_7_gram53_checked : box27702_7_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram53_run (by decide +kernel)

def box27702_7_gram51 : Tree 12 := .split 5 0x534154b1549043b150b1 3 11 (-116333571823726) box27702_7_gram52 box27702_7_gram53
private theorem box27702_7_gram51_checked : box27702_7_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram51_run box27702_7_gram51_left_eq box27702_7_gram51_right_eq box27702_7_gram52_checked box27702_7_gram53_checked

private def box27702_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram50_right.bind (run row27702Orientation.signs 6 0x8091534191b354b143b1b041))).map Grid.toRows)
private def box27702_7_gram54_run0 : Option (Grid 12) := box27702_7_gram54_run0Rows.map Grid.ofRows
private theorem box27702_7_gram54_run0_eq : (box27702_7_gram50_right.bind (run row27702Orientation.signs 6 0x8091534191b354b143b1b041)) = box27702_7_gram54_run0 := by decide +kernel

private theorem box27702_7_gram54_run : box27702_7_gram50_right.bind (run row27702Orientation.signs 6 0x8091534191b354b143b1b041) = box27702_7_gram54_run0 :=
  box27702_7_gram54_run0_eq

private def box27702_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram54_run0 0 0 3 11 (-116333571823726) false).map Grid.toRows)
private def box27702_7_gram54_left : Option (Grid 12) := box27702_7_gram54_leftRows.map Grid.ofRows
private theorem box27702_7_gram54_left_eq : splitChild? row27702Orientation.signs box27702_7_gram54_run0 0 0 3 11 (-116333571823726) false = box27702_7_gram54_left := by decide +kernel

private def box27702_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram54_run0 0 0 3 11 (-116333571823726) true).map Grid.toRows)
private def box27702_7_gram54_right : Option (Grid 12) := box27702_7_gram54_rightRows.map Grid.ofRows
private theorem box27702_7_gram54_right_eq : splitChild? row27702Orientation.signs box27702_7_gram54_run0 0 0 3 11 (-116333571823726) true = box27702_7_gram54_right := by decide +kernel

private def box27702_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram54_left.bind (run row27702Orientation.signs 32 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a792b6a2b3b2635263b062b2615261b49021603250a4b852b6a1b5618465b361b3849390836083ba5352b063b9a3b898b386b395b364b3ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_7_gram55_run0 : Option (Grid 12) := box27702_7_gram55_run0Rows.map Grid.ofRows
private theorem box27702_7_gram55_run0_eq : (box27702_7_gram54_left.bind (run row27702Orientation.signs 32 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a792b6a2b3b2635263b062b2615261b49021603250a4b852b6a1b5618465b361b3849390836083ba5352b063b9a3b898b386b395b364b3ba5343b180b150b1b031)) = box27702_7_gram55_run0 := by decide +kernel

private def box27702_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram55_run0.bind (run row27702Orientation.signs 14 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a7))).map Grid.toRows)
private def box27702_7_gram55_run32 : Option (Grid 12) := box27702_7_gram55_run32Rows.map Grid.ofRows
private theorem box27702_7_gram55_run32_eq : (box27702_7_gram55_run0.bind (run row27702Orientation.signs 14 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a7)) = box27702_7_gram55_run32 := by decide +kernel

private theorem box27702_7_gram55_run : box27702_7_gram54_left.bind (run row27702Orientation.signs 46 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a792b6a2b3b2635263b062b2615261b49021603250a4b852b6a1b5618465b361b3849390836083ba5352b063b9a3b898b386b395b364b3ba5343b180b150b1b031) = box27702_7_gram55_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a792b6a2b3b2635263b062b2615261b49021603250a4b852b6a1b5618465b361b3849390836083ba5352b063b9a3b898b386b395b364b3ba5343b180b150b1b031 box27702_7_gram55_run0_eq (box27702_7_gram55_run32_eq)

def box27702_7_gram55 : Tree 12 := .close 46 0x32a5a27452a3a253a472a2b142b032b0b4905290213032b9a4b842a792b6a2b3b2635263b062b2615261b49021603250a4b852b6a1b5618465b361b3849390836083ba5352b063b9a3b898b386b395b364b3ba5343b180b150b1b031
private theorem box27702_7_gram55_checked : box27702_7_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram55_run (by decide +kernel)

private def box27702_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b1b26121b0b490a4b884939083b263b26121b063b9a1b561b598b365b361b380b3ba5353b180b1b031))).map Grid.toRows)
private def box27702_7_gram56_run0 : Option (Grid 12) := box27702_7_gram56_run0Rows.map Grid.ofRows
private theorem box27702_7_gram56_run0_eq : (box27702_7_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b1b26121b0b490a4b884939083b263b26121b063b9a1b561b598b365b361b380b3ba5353b180b1b031)) = box27702_7_gram56_run0 := by decide +kernel

private theorem box27702_7_gram56_run : box27702_7_gram54_right.bind (run row27702Orientation.signs 23 0xb42042a7a2b1b26121b0b490a4b884939083b263b26121b063b9a1b561b598b365b361b380b3ba5353b180b1b031) = box27702_7_gram56_run0 :=
  box27702_7_gram56_run0_eq

def box27702_7_gram56 : Tree 12 := .close 23 0xb42042a7a2b1b26121b0b490a4b884939083b263b26121b063b9a1b561b598b365b361b380b3ba5353b180b1b031
private theorem box27702_7_gram56_checked : box27702_7_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram56_run (by decide +kernel)

def box27702_7_gram54 : Tree 12 := .split 6 0x8091534191b354b143b1b041 3 11 (-116333571823726) box27702_7_gram55 box27702_7_gram56
private theorem box27702_7_gram54_checked : box27702_7_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram54_run box27702_7_gram54_left_eq box27702_7_gram54_right_eq box27702_7_gram55_checked box27702_7_gram56_checked

def box27702_7_gram50 : Tree 12 := .split 7 0x549063b9a3b898b3ba5350b1b031 1 11 (74159654773980) box27702_7_gram51 box27702_7_gram54
private theorem box27702_7_gram50_checked : box27702_7_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram50_run box27702_7_gram50_left_eq box27702_7_gram50_right_eq box27702_7_gram51_checked box27702_7_gram54_checked

private def box27702_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram49_right.bind (run row27702Orientation.signs 23 0xb26332b121b03210b26332b121b0b2638263321052b021b0b263321021b063b961b598b365b361b353b150b1b031))).map Grid.toRows)
private def box27702_7_gram57_run0 : Option (Grid 12) := box27702_7_gram57_run0Rows.map Grid.ofRows
private theorem box27702_7_gram57_run0_eq : (box27702_7_gram49_right.bind (run row27702Orientation.signs 23 0xb26332b121b03210b26332b121b0b2638263321052b021b0b263321021b063b961b598b365b361b353b150b1b031)) = box27702_7_gram57_run0 := by decide +kernel

private theorem box27702_7_gram57_run : box27702_7_gram49_right.bind (run row27702Orientation.signs 23 0xb26332b121b03210b26332b121b0b2638263321052b021b0b263321021b063b961b598b365b361b353b150b1b031) = box27702_7_gram57_run0 :=
  box27702_7_gram57_run0_eq

private def box27702_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram57_run0 0 0 1 11 (74159654773980) false).map Grid.toRows)
private def box27702_7_gram57_left : Option (Grid 12) := box27702_7_gram57_leftRows.map Grid.ofRows
private theorem box27702_7_gram57_left_eq : splitChild? row27702Orientation.signs box27702_7_gram57_run0 0 0 1 11 (74159654773980) false = box27702_7_gram57_left := by decide +kernel

private def box27702_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram57_run0 0 0 1 11 (74159654773980) true).map Grid.toRows)
private def box27702_7_gram57_right : Option (Grid 12) := box27702_7_gram57_rightRows.map Grid.ofRows
private theorem box27702_7_gram57_right_eq : splitChild? row27702Orientation.signs box27702_7_gram57_run0 0 0 1 11 (74159654773980) true = box27702_7_gram57_right := by decide +kernel

private def box27702_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram57_left.bind (run row27702Orientation.signs 32 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5ba858163a253613286b185b184b154b1a2b152b142b1b2613261549021303210a4b8a1b595b381b361b384938563ba53613284b153b143b132b150b121b03210))).map Grid.toRows)
private def box27702_7_gram58_run0 : Option (Grid 12) := box27702_7_gram58_run0Rows.map Grid.ofRows
private theorem box27702_7_gram58_run0_eq : (box27702_7_gram57_left.bind (run row27702Orientation.signs 32 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5ba858163a253613286b185b184b154b1a2b152b142b1b2613261549021303210a4b8a1b595b381b361b384938563ba53613284b153b143b132b150b121b03210)) = box27702_7_gram58_run0 := by decide +kernel

private def box27702_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram58_run0.bind (run row27702Orientation.signs 20 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5))).map Grid.toRows)
private def box27702_7_gram58_run32 : Option (Grid 12) := box27702_7_gram58_run32Rows.map Grid.ofRows
private theorem box27702_7_gram58_run32_eq : (box27702_7_gram58_run0.bind (run row27702Orientation.signs 20 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5)) = box27702_7_gram58_run32 := by decide +kernel

private theorem box27702_7_gram58_run : box27702_7_gram57_left.bind (run row27702Orientation.signs 52 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5ba858163a253613286b185b184b154b1a2b152b142b1b2613261549021303210a4b8a1b595b381b361b384938563ba53613284b153b143b132b150b121b03210) = box27702_7_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5ba858163a253613286b185b184b154b1a2b152b142b1b2613261549021303210a4b8a1b595b381b361b384938563ba53613284b153b143b132b150b121b03210 box27702_7_gram58_run0_eq (box27702_7_gram58_run32_eq)

def box27702_7_gram58 : Tree 12 := .close 52 0x32a5a3b4a274ba53a253a472ba3252b142b1a281b261826132615341432121303210a4b842a7a1b5ba858163a253613286b185b184b154b1a2b152b142b1b2613261549021303210a4b8a1b595b381b361b384938563ba53613284b153b143b132b150b121b03210
private theorem box27702_7_gram58_checked : box27702_7_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram58_run (by decide +kernel)

private def box27702_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram57_right.bind (run row27702Orientation.signs 32 0x42a7b263a2b1326121303210b263613232612130321021306132326121b03210a9b8a4b8a1b5ba85b263613285b184b121b032108563b2638163326121b095b361b3849353b1b031))).map Grid.toRows)
private def box27702_7_gram59_run0 : Option (Grid 12) := box27702_7_gram59_run0Rows.map Grid.ofRows
private theorem box27702_7_gram59_run0_eq : (box27702_7_gram57_right.bind (run row27702Orientation.signs 32 0x42a7b263a2b1326121303210b263613232612130321021306132326121b03210a9b8a4b8a1b5ba85b263613285b184b121b032108563b2638163326121b095b361b3849353b1b031)) = box27702_7_gram59_run0 := by decide +kernel

private def box27702_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram59_run0.bind (run row27702Orientation.signs 4 0x42a7b263a2b13261))).map Grid.toRows)
private def box27702_7_gram59_run32 : Option (Grid 12) := box27702_7_gram59_run32Rows.map Grid.ofRows
private theorem box27702_7_gram59_run32_eq : (box27702_7_gram59_run0.bind (run row27702Orientation.signs 4 0x42a7b263a2b13261)) = box27702_7_gram59_run32 := by decide +kernel

private theorem box27702_7_gram59_run : box27702_7_gram57_right.bind (run row27702Orientation.signs 36 0x42a7b263a2b1326121303210b263613232612130321021306132326121b03210a9b8a4b8a1b5ba85b263613285b184b121b032108563b2638163326121b095b361b3849353b1b031) = box27702_7_gram59_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x42a7b263a2b1326121303210b263613232612130321021306132326121b03210a9b8a4b8a1b5ba85b263613285b184b121b032108563b2638163326121b095b361b3849353b1b031 box27702_7_gram59_run0_eq (box27702_7_gram59_run32_eq)

private def box27702_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram59_run32 0 0 3 11 (-96242505474782) false).map Grid.toRows)
private def box27702_7_gram59_left : Option (Grid 12) := box27702_7_gram59_leftRows.map Grid.ofRows
private theorem box27702_7_gram59_left_eq : splitChild? row27702Orientation.signs box27702_7_gram59_run32 0 0 3 11 (-96242505474782) false = box27702_7_gram59_left := by decide +kernel

private def box27702_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram59_run32 0 0 3 11 (-96242505474782) true).map Grid.toRows)
private def box27702_7_gram59_right : Option (Grid 12) := box27702_7_gram59_rightRows.map Grid.ofRows
private theorem box27702_7_gram59_right_eq : splitChild? row27702Orientation.signs box27702_7_gram59_run32 0 0 3 11 (-96242505474782) true = box27702_7_gram59_right := by decide +kernel

private def box27702_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram59_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a253a47252b142b1a281b261826121b0a49086b963b9a9b8a3b8a1b5a0b5a095ba8598b395b385b365b361b3b263ba53905353b182b150b1b031))).map Grid.toRows)
private def box27702_7_gram60_run0 : Option (Grid 12) := box27702_7_gram60_run0Rows.map Grid.ofRows
private theorem box27702_7_gram60_run0_eq : (box27702_7_gram59_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a253a47252b142b1a281b261826121b0a49086b963b9a9b8a3b8a1b5a0b5a095ba8598b395b385b365b361b3b263ba53905353b182b150b1b031)) = box27702_7_gram60_run0 := by decide +kernel

private theorem box27702_7_gram60_run : box27702_7_gram59_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a253a47252b142b1a281b261826121b0a49086b963b9a9b8a3b8a1b5a0b5a095ba8598b395b385b365b361b3b263ba53905353b182b150b1b031) = box27702_7_gram60_run0 :=
  box27702_7_gram60_run0_eq

def box27702_7_gram60 : Tree 12 := .close 32 0x32a5a2745263a253a47252b142b1a281b261826121b0a49086b963b9a9b8a3b8a1b5a0b5a095ba8598b395b385b365b361b3b263ba53905353b182b150b1b031
private theorem box27702_7_gram60_checked : box27702_7_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram60_run (by decide +kernel)

private def box27702_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram59_right.bind (run row27702Orientation.signs 32 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9a9b8a3b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b38493ba53a253905343b2a472613253b143b1a2b152b142b132b150b140b1b03121303210))).map Grid.toRows)
private def box27702_7_gram61_run0 : Option (Grid 12) := box27702_7_gram61_run0Rows.map Grid.ofRows
private theorem box27702_7_gram61_run0_eq : (box27702_7_gram59_right.bind (run row27702Orientation.signs 32 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9a9b8a3b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b38493ba53a253905343b2a472613253b143b1a2b152b142b132b150b140b1b03121303210)) = box27702_7_gram61_run0 := by decide +kernel

private def box27702_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram61_run0.bind (run row27702Orientation.signs 19 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9))).map Grid.toRows)
private def box27702_7_gram61_run32 : Option (Grid 12) := box27702_7_gram61_run32Rows.map Grid.ofRows
private theorem box27702_7_gram61_run32_eq : (box27702_7_gram61_run0.bind (run row27702Orientation.signs 19 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9)) = box27702_7_gram61_run32 := by decide +kernel

private theorem box27702_7_gram61_run : box27702_7_gram59_right.bind (run row27702Orientation.signs 51 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9a9b8a3b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b38493ba53a253905343b2a472613253b143b1a2b152b142b132b150b140b1b03121303210) = box27702_7_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9a9b8a3b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b38493ba53a253905343b2a472613253b143b1a2b152b142b132b150b140b1b03121303210 box27702_7_gram61_run0_eq (box27702_7_gram61_run32_eq)

def box27702_7_gram61 : Tree 12 := .close 51 0xa274a263a653a672a4727642a2b16481b2613261643142314321a490a9402130321086b963b9a9b8a3b842a7a1b5a0b5a095ba8598b395b385b365b3a4b381b361b38493ba53a253905343b2a472613253b143b1a2b152b142b132b150b140b1b03121303210
private theorem box27702_7_gram61_checked : box27702_7_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram61_run (by decide +kernel)

def box27702_7_gram59 : Tree 12 := .split 36 0x42a7b263a2b1326121303210b263613232612130321021306132326121b03210a9b8a4b8a1b5ba85b263613285b184b121b032108563b2638163326121b095b361b3849353b1b031 3 11 (-96242505474782) box27702_7_gram60 box27702_7_gram61
private theorem box27702_7_gram59_checked : box27702_7_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram59_run box27702_7_gram59_left_eq box27702_7_gram59_right_eq box27702_7_gram60_checked box27702_7_gram61_checked

def box27702_7_gram57 : Tree 12 := .split 23 0xb26332b121b03210b26332b121b0b2638263321052b021b0b263321021b063b961b598b365b361b353b150b1b031 1 11 (74159654773980) box27702_7_gram58 box27702_7_gram59
private theorem box27702_7_gram57_checked : box27702_7_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram57_run box27702_7_gram57_left_eq box27702_7_gram57_right_eq box27702_7_gram58_checked box27702_7_gram59_checked

def box27702_7_gram49 : Tree 12 := .split 0 0x0 3 11 (-106288038649254) box27702_7_gram50 box27702_7_gram57
private theorem box27702_7_gram49_checked : box27702_7_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram49_run box27702_7_gram49_left_eq box27702_7_gram49_right_eq box27702_7_gram50_checked box27702_7_gram57_checked

private def box27702_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_7_gram62_run0 : Option (Grid 12) := box27702_7_gram62_run0Rows.map Grid.ofRows
private theorem box27702_7_gram62_run0_eq : (box27702_7_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_7_gram62_run0 := by decide +kernel

private theorem box27702_7_gram62_run : box27702_7_gram48_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_7_gram62_run0 :=
  box27702_7_gram62_run0_eq

private def box27702_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram62_run0 0 0 3 11 (-106288038649254) false).map Grid.toRows)
private def box27702_7_gram62_left : Option (Grid 12) := box27702_7_gram62_leftRows.map Grid.ofRows
private theorem box27702_7_gram62_left_eq : splitChild? row27702Orientation.signs box27702_7_gram62_run0 0 0 3 11 (-106288038649254) false = box27702_7_gram62_left := by decide +kernel

private def box27702_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram62_run0 0 0 3 11 (-106288038649254) true).map Grid.toRows)
private def box27702_7_gram62_right : Option (Grid 12) := box27702_7_gram62_rightRows.map Grid.ofRows
private theorem box27702_7_gram62_right_eq : splitChild? row27702Orientation.signs box27702_7_gram62_run0 0 0 3 11 (-106288038649254) true = box27702_7_gram62_right := by decide +kernel

private def box27702_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram62_left.bind (run row27702Orientation.signs 11 0xa6b565b38493809186b963b9a3b898b391b3ba5343b1))).map Grid.toRows)
private def box27702_7_gram63_run0 : Option (Grid 12) := box27702_7_gram63_run0Rows.map Grid.ofRows
private theorem box27702_7_gram63_run0_eq : (box27702_7_gram62_left.bind (run row27702Orientation.signs 11 0xa6b565b38493809186b963b9a3b898b391b3ba5343b1)) = box27702_7_gram63_run0 := by decide +kernel

private theorem box27702_7_gram63_run : box27702_7_gram62_left.bind (run row27702Orientation.signs 11 0xa6b565b38493809186b963b9a3b898b391b3ba5343b1) = box27702_7_gram63_run0 :=
  box27702_7_gram63_run0_eq

private def box27702_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram63_run0 0 0 1 11 (95364876094460) false).map Grid.toRows)
private def box27702_7_gram63_left : Option (Grid 12) := box27702_7_gram63_leftRows.map Grid.ofRows
private theorem box27702_7_gram63_left_eq : splitChild? row27702Orientation.signs box27702_7_gram63_run0 0 0 1 11 (95364876094460) false = box27702_7_gram63_left := by decide +kernel

private def box27702_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram63_run0 0 0 1 11 (95364876094460) true).map Grid.toRows)
private def box27702_7_gram63_right : Option (Grid 12) := box27702_7_gram63_rightRows.map Grid.ofRows
private theorem box27702_7_gram63_right_eq : splitChild? row27702Orientation.signs box27702_7_gram63_run0 0 0 1 11 (95364876094460) true = box27702_7_gram63_right := by decide +kernel

private def box27702_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram63_left.bind (run row27702Orientation.signs 3 0x534154b1b031))).map Grid.toRows)
private def box27702_7_gram64_run0 : Option (Grid 12) := box27702_7_gram64_run0Rows.map Grid.ofRows
private theorem box27702_7_gram64_run0_eq : (box27702_7_gram63_left.bind (run row27702Orientation.signs 3 0x534154b1b031)) = box27702_7_gram64_run0 := by decide +kernel

private theorem box27702_7_gram64_run : box27702_7_gram63_left.bind (run row27702Orientation.signs 3 0x534154b1b031) = box27702_7_gram64_run0 :=
  box27702_7_gram64_run0_eq

private def box27702_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram64_run0 0 0 3 11 (-116333571823726) false).map Grid.toRows)
private def box27702_7_gram64_left : Option (Grid 12) := box27702_7_gram64_leftRows.map Grid.ofRows
private theorem box27702_7_gram64_left_eq : splitChild? row27702Orientation.signs box27702_7_gram64_run0 0 0 3 11 (-116333571823726) false = box27702_7_gram64_left := by decide +kernel

private def box27702_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram64_run0 0 0 3 11 (-116333571823726) true).map Grid.toRows)
private def box27702_7_gram64_right : Option (Grid 12) := box27702_7_gram64_rightRows.map Grid.ofRows
private theorem box27702_7_gram64_right_eq : splitChild? row27702Orientation.signs box27702_7_gram64_run0 0 0 3 11 (-116333571823726) true = box27702_7_gram64_right := by decide +kernel

private def box27702_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram64_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b032b021b0b26060b9a4b8a3b890838463ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_7_gram65_run0 : Option (Grid 12) := box27702_7_gram65_run0Rows.map Grid.ofRows
private theorem box27702_7_gram65_run0_eq : (box27702_7_gram64_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b032b021b0b26060b9a4b8a3b890838463ba5360b243b180b1b031)) = box27702_7_gram65_run0 := by decide +kernel

private theorem box27702_7_gram65_run : box27702_7_gram64_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b032b021b0b26060b9a4b8a3b890838463ba5360b243b180b1b031) = box27702_7_gram65_run0 :=
  box27702_7_gram65_run0_eq

def box27702_7_gram65 : Tree 12 := .close 18 0x42a7a25352b152b042b032b021b0b26060b9a4b8a3b890838463ba5360b243b180b1b031
private theorem box27702_7_gram65_checked : box27702_7_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram65_run (by decide +kernel)

private def box27702_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram64_right.bind (run row27702Orientation.signs 32 0x42a7a263a2b142b021903210a4b892b6b263a653b261b490219021609140321092b665b3849390836083b261216086b963b9a1b5618498b364b391b361b380b36083ba53))).map Grid.toRows)
private def box27702_7_gram66_run0 : Option (Grid 12) := box27702_7_gram66_run0Rows.map Grid.ofRows
private theorem box27702_7_gram66_run0_eq : (box27702_7_gram64_right.bind (run row27702Orientation.signs 32 0x42a7a263a2b142b021903210a4b892b6b263a653b261b490219021609140321092b665b3849390836083b261216086b963b9a1b5618498b364b391b361b380b36083ba53)) = box27702_7_gram66_run0 := by decide +kernel

private def box27702_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram66_run0.bind (run row27702Orientation.signs 2 0x42a7a263))).map Grid.toRows)
private def box27702_7_gram66_run32 : Option (Grid 12) := box27702_7_gram66_run32Rows.map Grid.ofRows
private theorem box27702_7_gram66_run32_eq : (box27702_7_gram66_run0.bind (run row27702Orientation.signs 2 0x42a7a263)) = box27702_7_gram66_run32 := by decide +kernel

private theorem box27702_7_gram66_run : box27702_7_gram64_right.bind (run row27702Orientation.signs 34 0x42a7a263a2b142b021903210a4b892b6b263a653b261b490219021609140321092b665b3849390836083b261216086b963b9a1b5618498b364b391b361b380b36083ba53) = box27702_7_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x42a7a263a2b142b021903210a4b892b6b263a653b261b490219021609140321092b665b3849390836083b261216086b963b9a1b5618498b364b391b361b380b36083ba53 box27702_7_gram66_run0_eq (box27702_7_gram66_run32_eq)

def box27702_7_gram66 : Tree 12 := .close 34 0x42a7a263a2b142b021903210a4b892b6b263a653b261b490219021609140321092b665b3849390836083b261216086b963b9a1b5618498b364b391b361b380b36083ba53
private theorem box27702_7_gram66_checked : box27702_7_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram66_run (by decide +kernel)

def box27702_7_gram64 : Tree 12 := .split 3 0x534154b1b031 3 11 (-116333571823726) box27702_7_gram65 box27702_7_gram66
private theorem box27702_7_gram64_checked : box27702_7_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram64_run box27702_7_gram64_left_eq box27702_7_gram64_right_eq box27702_7_gram65_checked box27702_7_gram66_checked

private def box27702_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram63_right.bind (run row27702Orientation.signs 32 0x32a632a5a674a274a2635263a653a4727642a2b1ba816451534165b064b052b042b032b061b021b0b490b26060b9a4b8a1b581b461b3b4938493908360b254b143b180b150b140b1b041b431b031))).map Grid.toRows)
private def box27702_7_gram67_run0 : Option (Grid 12) := box27702_7_gram67_run0Rows.map Grid.ofRows
private theorem box27702_7_gram67_run0_eq : (box27702_7_gram63_right.bind (run row27702Orientation.signs 32 0x32a632a5a674a274a2635263a653a4727642a2b1ba816451534165b064b052b042b032b061b021b0b490b26060b9a4b8a1b581b461b3b4938493908360b254b143b180b150b140b1b041b431b031)) = box27702_7_gram67_run0 := by decide +kernel

private def box27702_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram67_run0.bind (run row27702Orientation.signs 7 0x32a632a5a674a274a2635263a653))).map Grid.toRows)
private def box27702_7_gram67_run32 : Option (Grid 12) := box27702_7_gram67_run32Rows.map Grid.ofRows
private theorem box27702_7_gram67_run32_eq : (box27702_7_gram67_run0.bind (run row27702Orientation.signs 7 0x32a632a5a674a274a2635263a653)) = box27702_7_gram67_run32 := by decide +kernel

private theorem box27702_7_gram67_run : box27702_7_gram63_right.bind (run row27702Orientation.signs 39 0x32a632a5a674a274a2635263a653a4727642a2b1ba816451534165b064b052b042b032b061b021b0b490b26060b9a4b8a1b581b461b3b4938493908360b254b143b180b150b140b1b041b431b031) = box27702_7_gram67_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x32a632a5a674a274a2635263a653a4727642a2b1ba816451534165b064b052b042b032b061b021b0b490b26060b9a4b8a1b581b461b3b4938493908360b254b143b180b150b140b1b041b431b031 box27702_7_gram67_run0_eq (box27702_7_gram67_run32_eq)

def box27702_7_gram67 : Tree 12 := .close 39 0x32a632a5a674a274a2635263a653a4727642a2b1ba816451534165b064b052b042b032b061b021b0b490b26060b9a4b8a1b581b461b3b4938493908360b254b143b180b150b140b1b041b431b031
private theorem box27702_7_gram67_checked : box27702_7_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram67_run (by decide +kernel)

def box27702_7_gram63 : Tree 12 := .split 11 0xa6b565b38493809186b963b9a3b898b391b3ba5343b1 1 11 (95364876094460) box27702_7_gram64 box27702_7_gram67
private theorem box27702_7_gram63_checked : box27702_7_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram63_run box27702_7_gram63_left_eq box27702_7_gram63_right_eq box27702_7_gram64_checked box27702_7_gram67_checked

private def box27702_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram62_right.bind (run row27702Orientation.signs 2 0x65b363b9))).map Grid.toRows)
private def box27702_7_gram68_run0 : Option (Grid 12) := box27702_7_gram68_run0Rows.map Grid.ofRows
private theorem box27702_7_gram68_run0_eq : (box27702_7_gram62_right.bind (run row27702Orientation.signs 2 0x65b363b9)) = box27702_7_gram68_run0 := by decide +kernel

private theorem box27702_7_gram68_run : box27702_7_gram62_right.bind (run row27702Orientation.signs 2 0x65b363b9) = box27702_7_gram68_run0 :=
  box27702_7_gram68_run0_eq

private def box27702_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram68_run0 0 0 1 11 (95364876094460) false).map Grid.toRows)
private def box27702_7_gram68_left : Option (Grid 12) := box27702_7_gram68_leftRows.map Grid.ofRows
private theorem box27702_7_gram68_left_eq : splitChild? row27702Orientation.signs box27702_7_gram68_run0 0 0 1 11 (95364876094460) false = box27702_7_gram68_left := by decide +kernel

private def box27702_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram68_run0 0 0 1 11 (95364876094460) true).map Grid.toRows)
private def box27702_7_gram68_right : Option (Grid 12) := box27702_7_gram68_rightRows.map Grid.ofRows
private theorem box27702_7_gram68_right_eq : splitChild? row27702Orientation.signs box27702_7_gram68_run0 0 0 1 11 (95364876094460) true = box27702_7_gram68_right := by decide +kernel

private def box27702_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram68_left.bind (run row27702Orientation.signs 7 0x823061b565b35341a6b554b143b1))).map Grid.toRows)
private def box27702_7_gram69_run0 : Option (Grid 12) := box27702_7_gram69_run0Rows.map Grid.ofRows
private theorem box27702_7_gram69_run0_eq : (box27702_7_gram68_left.bind (run row27702Orientation.signs 7 0x823061b565b35341a6b554b143b1)) = box27702_7_gram69_run0 := by decide +kernel

private theorem box27702_7_gram69_run : box27702_7_gram68_left.bind (run row27702Orientation.signs 7 0x823061b565b35341a6b554b143b1) = box27702_7_gram69_run0 :=
  box27702_7_gram69_run0_eq

private def box27702_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram69_run0 0 0 3 11 (-96242505474782) false).map Grid.toRows)
private def box27702_7_gram69_left : Option (Grid 12) := box27702_7_gram69_leftRows.map Grid.ofRows
private theorem box27702_7_gram69_left_eq : splitChild? row27702Orientation.signs box27702_7_gram69_run0 0 0 3 11 (-96242505474782) false = box27702_7_gram69_left := by decide +kernel

private def box27702_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram69_run0 0 0 3 11 (-96242505474782) true).map Grid.toRows)
private def box27702_7_gram69_right : Option (Grid 12) := box27702_7_gram69_rightRows.map Grid.ofRows
private theorem box27702_7_gram69_right_eq : splitChild? row27702Orientation.signs box27702_7_gram69_run0 0 0 3 11 (-96242505474782) true = box27702_7_gram69_right := by decide +kernel

private def box27702_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram69_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a2b121b03210b263a65321b03210a4b865b38493b263ba53b26121b063b9a3b8a1b598b361b3ba5353b143b1b031))).map Grid.toRows)
private def box27702_7_gram70_run0 : Option (Grid 12) := box27702_7_gram70_run0Rows.map Grid.ofRows
private theorem box27702_7_gram70_run0_eq : (box27702_7_gram69_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a2b121b03210b263a65321b03210a4b865b38493b263ba53b26121b063b9a3b8a1b598b361b3ba5353b143b1b031)) = box27702_7_gram70_run0 := by decide +kernel

private theorem box27702_7_gram70_run : box27702_7_gram69_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a2b121b03210b263a65321b03210a4b865b38493b263ba53b26121b063b9a3b8a1b598b361b3ba5353b143b1b031) = box27702_7_gram70_run0 :=
  box27702_7_gram70_run0_eq

def box27702_7_gram70 : Tree 12 := .close 27 0xb42042a7b263a263a2b121b03210b263a65321b03210a4b865b38493b263ba53b26121b063b9a3b8a1b598b361b3ba5353b143b1b031
private theorem box27702_7_gram70_checked : box27702_7_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram69_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram70_run (by decide +kernel)

private def box27702_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram69_right.bind (run row27702Orientation.signs 32 0x4290924042a792b6a472a281b261826142b021b0a490a9b8a1b5a095ba8585638163ba539053a2b1b26121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b361b3856353b150b1b031))).map Grid.toRows)
private def box27702_7_gram71_run0 : Option (Grid 12) := box27702_7_gram71_run0Rows.map Grid.ofRows
private theorem box27702_7_gram71_run0_eq : (box27702_7_gram69_right.bind (run row27702Orientation.signs 32 0x4290924042a792b6a472a281b261826142b021b0a490a9b8a1b5a095ba8585638163ba539053a2b1b26121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b361b3856353b150b1b031)) = box27702_7_gram71_run0 := by decide +kernel

private def box27702_7_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram71_run0.bind (run row27702Orientation.signs 7 0x4290924042a792b6a472a281b261))).map Grid.toRows)
private def box27702_7_gram71_run32 : Option (Grid 12) := box27702_7_gram71_run32Rows.map Grid.ofRows
private theorem box27702_7_gram71_run32_eq : (box27702_7_gram71_run0.bind (run row27702Orientation.signs 7 0x4290924042a792b6a472a281b261)) = box27702_7_gram71_run32 := by decide +kernel

private theorem box27702_7_gram71_run : box27702_7_gram69_right.bind (run row27702Orientation.signs 39 0x4290924042a792b6a472a281b261826142b021b0a490a9b8a1b5a095ba8585638163ba539053a2b1b26121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b361b3856353b150b1b031) = box27702_7_gram71_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x4290924042a792b6a472a281b261826142b021b0a490a9b8a1b5a095ba8585638163ba539053a2b1b26121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b361b3856353b150b1b031 box27702_7_gram71_run0_eq (box27702_7_gram71_run32_eq)

def box27702_7_gram71 : Tree 12 := .close 39 0x4290924042a792b6a472a281b261826142b021b0a490a9b8a1b5a095ba8585638163ba539053a2b1b26121b086b963b9a9b8a3b8a1b5a0b5ba8598b386b395b385b365b361b3856353b150b1b031
private theorem box27702_7_gram71_checked : box27702_7_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram69_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram71_run (by decide +kernel)

def box27702_7_gram69 : Tree 12 := .split 7 0x823061b565b35341a6b554b143b1 3 11 (-96242505474782) box27702_7_gram70 box27702_7_gram71
private theorem box27702_7_gram69_checked : box27702_7_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram69_run box27702_7_gram69_left_eq box27702_7_gram69_right_eq box27702_7_gram70_checked box27702_7_gram71_checked

private def box27702_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram68_right.bind (run row27702Orientation.signs 13 0x32108091534121b0a6b5a1b591b384b154b143b1ba81b041b031))).map Grid.toRows)
private def box27702_7_gram72_run0 : Option (Grid 12) := box27702_7_gram72_run0Rows.map Grid.ofRows
private theorem box27702_7_gram72_run0_eq : (box27702_7_gram68_right.bind (run row27702Orientation.signs 13 0x32108091534121b0a6b5a1b591b384b154b143b1ba81b041b031)) = box27702_7_gram72_run0 := by decide +kernel

private theorem box27702_7_gram72_run : box27702_7_gram68_right.bind (run row27702Orientation.signs 13 0x32108091534121b0a6b5a1b591b384b154b143b1ba81b041b031) = box27702_7_gram72_run0 :=
  box27702_7_gram72_run0_eq

private def box27702_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram72_run0 0 0 3 11 (-96242505474782) false).map Grid.toRows)
private def box27702_7_gram72_left : Option (Grid 12) := box27702_7_gram72_leftRows.map Grid.ofRows
private theorem box27702_7_gram72_left_eq : splitChild? row27702Orientation.signs box27702_7_gram72_run0 0 0 3 11 (-96242505474782) false = box27702_7_gram72_left := by decide +kernel

private def box27702_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram72_run0 0 0 3 11 (-96242505474782) true).map Grid.toRows)
private def box27702_7_gram72_right : Option (Grid 12) := box27702_7_gram72_rightRows.map Grid.ofRows
private theorem box27702_7_gram72_right_eq : splitChild? row27702Orientation.signs box27702_7_gram72_run0 0 0 3 11 (-96242505474782) true = box27702_7_gram72_right := by decide +kernel

private def box27702_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b021903210a4b892b665b3b263ba53b261b49021609140618484939083608363b9a3b898b364b391b361b380b3ba5380b1b031))).map Grid.toRows)
private def box27702_7_gram73_run0 : Option (Grid 12) := box27702_7_gram73_run0Rows.map Grid.ofRows
private theorem box27702_7_gram73_run0_eq : (box27702_7_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b021903210a4b892b665b3b263ba53b261b49021609140618484939083608363b9a3b898b364b391b361b380b3ba5380b1b031)) = box27702_7_gram73_run0 := by decide +kernel

private theorem box27702_7_gram73_run : box27702_7_gram72_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b021903210a4b892b665b3b263ba53b261b49021609140618484939083608363b9a3b898b364b391b361b380b3ba5380b1b031) = box27702_7_gram73_run0 :=
  box27702_7_gram73_run0_eq

def box27702_7_gram73 : Tree 12 := .close 31 0x42a7a263a653a2b142b032b021903210a4b892b665b3b263ba53b261b49021609140618484939083608363b9a3b898b364b391b361b380b3ba5380b1b031
private theorem box27702_7_gram73_checked : box27702_7_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram73_run (by decide +kernel)

private def box27702_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram72_right.bind (run row27702Orientation.signs 32 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b8ba8586b365b384938563b263b261526121b086b963b961b598b395b365b361b3b031))).map Grid.toRows)
private def box27702_7_gram74_run0 : Option (Grid 12) := box27702_7_gram74_run0Rows.map Grid.ofRows
private theorem box27702_7_gram74_run0_eq : (box27702_7_gram72_right.bind (run row27702Orientation.signs 32 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b8ba8586b365b384938563b263b261526121b086b963b961b598b395b365b361b3b031)) = box27702_7_gram74_run0 := by decide +kernel

private def box27702_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram74_run0.bind (run row27702Orientation.signs 14 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7))).map Grid.toRows)
private def box27702_7_gram74_run32 : Option (Grid 12) := box27702_7_gram74_run32Rows.map Grid.ofRows
private theorem box27702_7_gram74_run32_eq : (box27702_7_gram74_run0.bind (run row27702Orientation.signs 14 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7)) = box27702_7_gram74_run32 := by decide +kernel

private theorem box27702_7_gram74_run : box27702_7_gram72_right.bind (run row27702Orientation.signs 46 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b8ba8586b365b384938563b263b261526121b086b963b961b598b395b365b361b3b031) = box27702_7_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b8ba8586b365b384938563b263b261526121b086b963b961b598b395b365b361b3b031 box27702_7_gram74_run0_eq (box27702_7_gram74_run32_eq)

def box27702_7_gram74 : Tree 12 := .close 46 0xb1a2a142a2b1ba2121b0b24042a7a274a472b042a2b142b021b042a7a295b2635263a2b152b121b03210a9b892b6ba858563b26321b03210a4b8ba8586b365b384938563b263b261526121b086b963b961b598b395b365b361b3b031
private theorem box27702_7_gram74_checked : box27702_7_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram74_run (by decide +kernel)

def box27702_7_gram72 : Tree 12 := .split 13 0x32108091534121b0a6b5a1b591b384b154b143b1ba81b041b031 3 11 (-96242505474782) box27702_7_gram73 box27702_7_gram74
private theorem box27702_7_gram72_checked : box27702_7_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram72_run box27702_7_gram72_left_eq box27702_7_gram72_right_eq box27702_7_gram73_checked box27702_7_gram74_checked

def box27702_7_gram68 : Tree 12 := .split 2 0x65b363b9 1 11 (95364876094460) box27702_7_gram69 box27702_7_gram72
private theorem box27702_7_gram68_checked : box27702_7_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram68_run box27702_7_gram68_left_eq box27702_7_gram68_right_eq box27702_7_gram69_checked box27702_7_gram72_checked

def box27702_7_gram62 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-106288038649254) box27702_7_gram63 box27702_7_gram68
private theorem box27702_7_gram62_checked : box27702_7_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram62_run box27702_7_gram62_left_eq box27702_7_gram62_right_eq box27702_7_gram63_checked box27702_7_gram68_checked

def box27702_7_gram48 : Tree 12 := .split 2 0xa3b8ba53 1 11 (84762265434220) box27702_7_gram49 box27702_7_gram62
theorem box27702_7_gram48_checked : box27702_7_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram48_run box27702_7_gram48_left_eq box27702_7_gram48_right_eq box27702_7_gram49_checked box27702_7_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
