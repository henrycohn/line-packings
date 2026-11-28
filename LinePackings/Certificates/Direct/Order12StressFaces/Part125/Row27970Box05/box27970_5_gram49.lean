module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

/-! # Gram checks for row 27970 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_5_gram49_run : box27970_5_gram39_right.bind (run row27970Orientation.signs 0 0x0) = box27970_5_gram39_right :=
  run_from_zero row27970Orientation.signs 0 box27970_5_gram39_right

private def box27970_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram39_right 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box27970_5_gram49_left : Option (Grid 12) := box27970_5_gram49_leftRows.map Grid.ofRows
private theorem box27970_5_gram49_left_eq : splitChild? row27970Orientation.signs box27970_5_gram39_right 0 0 3 11 (-65738790323292) false = box27970_5_gram49_left := by decide +kernel

private def box27970_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram39_right 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box27970_5_gram49_right : Option (Grid 12) := box27970_5_gram49_rightRows.map Grid.ofRows
private theorem box27970_5_gram49_right_eq : splitChild? row27970Orientation.signs box27970_5_gram39_right 0 0 3 11 (-65738790323292) true = box27970_5_gram49_right := by decide +kernel

private theorem box27970_5_gram50_run : box27970_5_gram49_left.bind (run row27970Orientation.signs 0 0x0) = box27970_5_gram49_left :=
  run_from_zero row27970Orientation.signs 0 box27970_5_gram49_left

private def box27970_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram49_left 0 0 1 11 (89116408366095) false).map Grid.toRows)
private def box27970_5_gram50_left : Option (Grid 12) := box27970_5_gram50_leftRows.map Grid.ofRows
private theorem box27970_5_gram50_left_eq : splitChild? row27970Orientation.signs box27970_5_gram49_left 0 0 1 11 (89116408366095) false = box27970_5_gram50_left := by decide +kernel

private def box27970_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram49_left 0 0 1 11 (89116408366095) true).map Grid.toRows)
private def box27970_5_gram50_right : Option (Grid 12) := box27970_5_gram50_rightRows.map Grid.ofRows
private theorem box27970_5_gram50_right_eq : splitChild? row27970Orientation.signs box27970_5_gram49_left 0 0 1 11 (89116408366095) true = box27970_5_gram50_right := by decide +kernel

private def box27970_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram50_left.bind (run row27970Orientation.signs 8 0x71b4b274b78175b471b4b781b451b031))).map Grid.toRows)
private def box27970_5_gram51_run0 : Option (Grid 12) := box27970_5_gram51_run0Rows.map Grid.ofRows
private theorem box27970_5_gram51_run0_eq : (box27970_5_gram50_left.bind (run row27970Orientation.signs 8 0x71b4b274b78175b471b4b781b451b031)) = box27970_5_gram51_run0 := by decide +kernel

private theorem box27970_5_gram51_run : box27970_5_gram50_left.bind (run row27970Orientation.signs 8 0x71b4b274b78175b471b4b781b451b031) = box27970_5_gram51_run0 :=
  box27970_5_gram51_run0_eq

private def box27970_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram51_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27970_5_gram51_left : Option (Grid 12) := box27970_5_gram51_leftRows.map Grid.ofRows
private theorem box27970_5_gram51_left_eq : splitChild? row27970Orientation.signs box27970_5_gram51_run0 0 0 3 11 (-89116408366095) false = box27970_5_gram51_left := by decide +kernel

private def box27970_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram51_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27970_5_gram51_right : Option (Grid 12) := box27970_5_gram51_rightRows.map Grid.ofRows
private theorem box27970_5_gram51_right_eq : splitChild? row27970Orientation.signs box27970_5_gram51_run0 0 0 3 11 (-89116408366095) true = box27970_5_gram51_right := by decide +kernel

private def box27970_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram51_left.bind (run row27970Orientation.signs 2 0x43b898b3))).map Grid.toRows)
private def box27970_5_gram52_run0 : Option (Grid 12) := box27970_5_gram52_run0Rows.map Grid.ofRows
private theorem box27970_5_gram52_run0_eq : (box27970_5_gram51_left.bind (run row27970Orientation.signs 2 0x43b898b3)) = box27970_5_gram52_run0 := by decide +kernel

private theorem box27970_5_gram52_run : box27970_5_gram51_left.bind (run row27970Orientation.signs 2 0x43b898b3) = box27970_5_gram52_run0 :=
  box27970_5_gram52_run0_eq

private def box27970_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram52_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box27970_5_gram52_left : Option (Grid 12) := box27970_5_gram52_leftRows.map Grid.ofRows
private theorem box27970_5_gram52_left_eq : splitChild? row27970Orientation.signs box27970_5_gram52_run0 0 0 1 11 (77427599344693) false = box27970_5_gram52_left := by decide +kernel

private def box27970_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram52_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box27970_5_gram52_right : Option (Grid 12) := box27970_5_gram52_rightRows.map Grid.ofRows
private theorem box27970_5_gram52_right_eq : splitChild? row27970Orientation.signs box27970_5_gram52_run0 0 0 1 11 (77427599344693) true = box27970_5_gram52_right := by decide +kernel

private def box27970_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram52_left.bind (run row27970Orientation.signs 32 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6ba53a253a14352b1b27152b021b0a3b9b2a6a253ba4360b150b1b781b031a3b963b961b896b463b461b4527481b39453ba43b04375b153b143b152b1b781b451))).map Grid.toRows)
private def box27970_5_gram53_run0 : Option (Grid 12) := box27970_5_gram53_run0Rows.map Grid.ofRows
private theorem box27970_5_gram53_run0_eq : (box27970_5_gram52_left.bind (run row27970Orientation.signs 32 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6ba53a253a14352b1b27152b021b0a3b9b2a6a253ba4360b150b1b781b031a3b963b961b896b463b461b4527481b39453ba43b04375b153b143b152b1b781b451)) = box27970_5_gram53_run0 := by decide +kernel

private def box27970_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram53_run0.bind (run row27970Orientation.signs 18 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6))).map Grid.toRows)
private def box27970_5_gram53_run32 : Option (Grid 12) := box27970_5_gram53_run32Rows.map Grid.ofRows
private theorem box27970_5_gram53_run32_eq : (box27970_5_gram53_run0.bind (run row27970Orientation.signs 18 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6)) = box27970_5_gram53_run32 := by decide +kernel

private theorem box27970_5_gram53_run : box27970_5_gram52_left.bind (run row27970Orientation.signs 50 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6ba53a253a14352b1b27152b021b0a3b9b2a6a253ba4360b150b1b781b031a3b963b961b896b463b461b4527481b39453ba43b04375b153b143b152b1b781b451) = box27970_5_gram53_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6ba53a253a14352b1b27152b021b0a3b9b2a6a253ba4360b150b1b781b031a3b963b961b896b463b461b4527481b39453ba43b04375b153b143b152b1b781b451 box27970_5_gram53_run0_eq (box27970_5_gram53_run32_eq)

def box27970_5_gram53 : Tree 12 := .close 50 0xb0a6a0536053ba4365b2a0b260b2ba62a062a35252b1b281a281827121b03210a8b9b2a6ba53a253a14352b1b27152b021b0a3b9b2a6a253ba4360b150b1b781b031a3b963b961b896b463b461b4527481b39453ba43b04375b153b143b152b1b781b451
private theorem box27970_5_gram53_checked : box27970_5_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram53_run (by decide +kernel)

private def box27970_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram52_right.bind (run row27970Orientation.signs 32 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b021b0b2a6ba53a253a05360b163b9a39596b471b461b4527461b350b140b1b781b74175415341b03163b994b896b463b471b494b3b04384b143b152b1b781b451))).map Grid.toRows)
private def box27970_5_gram54_run0 : Option (Grid 12) := box27970_5_gram54_run0Rows.map Grid.ofRows
private theorem box27970_5_gram54_run0_eq : (box27970_5_gram52_right.bind (run row27970Orientation.signs 32 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b021b0b2a6ba53a253a05360b163b9a39596b471b461b4527461b350b140b1b781b74175415341b03163b994b896b463b471b494b3b04384b143b152b1b781b451)) = box27970_5_gram54_run0 := by decide +kernel

private def box27970_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram54_run0.bind (run row27970Orientation.signs 32 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b0))).map Grid.toRows)
private def box27970_5_gram54_run32 : Option (Grid 12) := box27970_5_gram54_run32Rows.map Grid.ofRows
private theorem box27970_5_gram54_run32_eq : (box27970_5_gram54_run0.bind (run row27970Orientation.signs 32 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b0)) = box27970_5_gram54_run32 := by decide +kernel

private def box27970_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram54_run32.bind (run row27970Orientation.signs 17 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0))).map Grid.toRows)
private def box27970_5_gram54_run64 : Option (Grid 12) := box27970_5_gram54_run64Rows.map Grid.ofRows
private theorem box27970_5_gram54_run64_eq : (box27970_5_gram54_run32.bind (run row27970Orientation.signs 17 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0)) = box27970_5_gram54_run64 := by decide +kernel

private theorem box27970_5_gram54_run : box27970_5_gram52_right.bind (run row27970Orientation.signs 81 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b021b0b2a6ba53a253a05360b163b9a39596b471b461b4527461b350b140b1b781b74175415341b03163b994b896b463b471b494b3b04384b143b152b1b781b451) = box27970_5_gram54_run64 :=
  run_from_eq row27970Orientation.signs 32 49 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b021b0b2a6ba53a253a05360b163b9a39596b471b461b4527461b350b140b1b781b74175415341b03163b994b896b463b471b494b3b04384b143b152b1b781b451 box27970_5_gram54_run0_eq (run_from_eq row27970Orientation.signs 32 17 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b0 box27970_5_gram54_run32_eq (box27970_5_gram54_run64_eq))

def box27970_5_gram54 : Tree 12 := .close 81 0x21b66182b27182712130321032b9b2a692a552749283a25352b142b1827142b021b0ba4092b6b2a6a253a062ba4032105274a253a06252b142b1754152b042b021b0b2a671b4a253605352b121b03210b2a665b45274a25364b152b1b781754142b021b0b2a6ba53a253a05360b163b9a39596b471b461b4527461b350b140b1b781b74175415341b03163b994b896b463b471b494b3b04384b143b152b1b781b451
private theorem box27970_5_gram54_checked : box27970_5_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram54_run (by decide +kernel)

def box27970_5_gram52 : Tree 12 := .split 2 0x43b898b3 1 11 (77427599344693) box27970_5_gram53 box27970_5_gram54
private theorem box27970_5_gram52_checked : box27970_5_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram52_run box27970_5_gram52_left_eq box27970_5_gram52_right_eq box27970_5_gram53_checked box27970_5_gram54_checked

private def box27970_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram51_right.bind (run row27970Orientation.signs 32 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39598b381b3b043504353b143b1))).map Grid.toRows)
private def box27970_5_gram55_run0 : Option (Grid 12) := box27970_5_gram55_run0Rows.map Grid.ofRows
private theorem box27970_5_gram55_run0_eq : (box27970_5_gram51_right.bind (run row27970Orientation.signs 32 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39598b381b3b043504353b143b1)) = box27970_5_gram55_run0 := by decide +kernel

private def box27970_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram55_run0.bind (run row27970Orientation.signs 23 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a65274))).map Grid.toRows)
private def box27970_5_gram55_run32 : Option (Grid 12) := box27970_5_gram55_run32Rows.map Grid.ofRows
private theorem box27970_5_gram55_run32_eq : (box27970_5_gram55_run0.bind (run row27970Orientation.signs 23 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a65274)) = box27970_5_gram55_run32 := by decide +kernel

private theorem box27970_5_gram55_run : box27970_5_gram51_right.bind (run row27970Orientation.signs 55 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39598b381b3b043504353b143b1) = box27970_5_gram55_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39598b381b3b043504353b143b1 box27970_5_gram55_run0_eq (box27970_5_gram55_run32_eq)

def box27970_5_gram55 : Tree 12 := .close 55 0xb2a6a286ba43a3b2ba62a85252b1b281827121303210a2b6b2a6a25352b132b1b281827121303210b2a682a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39598b381b3b043504353b143b1
private theorem box27970_5_gram55_checked : box27970_5_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram55_run (by decide +kernel)

def box27970_5_gram51 : Tree 12 := .split 8 0x71b4b274b78175b471b4b781b451b031 3 11 (-89116408366095) box27970_5_gram52 box27970_5_gram55
private theorem box27970_5_gram51_checked : box27970_5_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram51_run box27970_5_gram51_left_eq box27970_5_gram51_right_eq box27970_5_gram52_checked box27970_5_gram55_checked

private def box27970_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram50_right.bind (run row27970Orientation.signs 32 0x71b4b154b781b45143b885b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b154b451b154b451b154b45175b471b4b154b781b451))).map Grid.toRows)
private def box27970_5_gram56_run0 : Option (Grid 12) := box27970_5_gram56_run0Rows.map Grid.ofRows
private theorem box27970_5_gram56_run0_eq : (box27970_5_gram50_right.bind (run row27970Orientation.signs 32 0x71b4b154b781b45143b885b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b154b451b154b451b154b45175b471b4b154b781b451)) = box27970_5_gram56_run0 := by decide +kernel

private def box27970_5_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram56_run0.bind (run row27970Orientation.signs 5 0x71b4b154b781b45143b8))).map Grid.toRows)
private def box27970_5_gram56_run32 : Option (Grid 12) := box27970_5_gram56_run32Rows.map Grid.ofRows
private theorem box27970_5_gram56_run32_eq : (box27970_5_gram56_run0.bind (run row27970Orientation.signs 5 0x71b4b154b781b45143b8)) = box27970_5_gram56_run32 := by decide +kernel

private theorem box27970_5_gram56_run : box27970_5_gram50_right.bind (run row27970Orientation.signs 37 0x71b4b154b781b45143b885b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b154b451b154b451b154b45175b471b4b154b781b451) = box27970_5_gram56_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x71b4b154b781b45143b885b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b154b451b154b451b154b45175b471b4b154b781b451 box27970_5_gram56_run0_eq (box27970_5_gram56_run32_eq)

private def box27970_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram56_run32 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27970_5_gram56_left : Option (Grid 12) := box27970_5_gram56_leftRows.map Grid.ofRows
private theorem box27970_5_gram56_left_eq : splitChild? row27970Orientation.signs box27970_5_gram56_run32 0 0 3 11 (-89116408366095) false = box27970_5_gram56_left := by decide +kernel

private def box27970_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram56_run32 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27970_5_gram56_right : Option (Grid 12) := box27970_5_gram56_rightRows.map Grid.ofRows
private theorem box27970_5_gram56_right_eq : splitChild? row27970Orientation.signs box27970_5_gram56_run32 0 0 3 11 (-89116408366095) true = box27970_5_gram56_right := by decide +kernel

private def box27970_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram56_left.bind (run row27970Orientation.signs 8 0xb041b031403184b143b18271b7417541))).map Grid.toRows)
private def box27970_5_gram57_run0 : Option (Grid 12) := box27970_5_gram57_run0Rows.map Grid.ofRows
private theorem box27970_5_gram57_run0_eq : (box27970_5_gram56_left.bind (run row27970Orientation.signs 8 0xb041b031403184b143b18271b7417541)) = box27970_5_gram57_run0 := by decide +kernel

private theorem box27970_5_gram57_run : box27970_5_gram56_left.bind (run row27970Orientation.signs 8 0xb041b031403184b143b18271b7417541) = box27970_5_gram57_run0 :=
  box27970_5_gram57_run0_eq

private def box27970_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram57_run0 0 0 3 11 (-100805217387497) false).map Grid.toRows)
private def box27970_5_gram57_left : Option (Grid 12) := box27970_5_gram57_leftRows.map Grid.ofRows
private theorem box27970_5_gram57_left_eq : splitChild? row27970Orientation.signs box27970_5_gram57_run0 0 0 3 11 (-100805217387497) false = box27970_5_gram57_left := by decide +kernel

private def box27970_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram57_run0 0 0 3 11 (-100805217387497) true).map Grid.toRows)
private def box27970_5_gram57_right : Option (Grid 12) := box27970_5_gram57_rightRows.map Grid.ofRows
private theorem box27970_5_gram57_right_eq : splitChild? row27970Orientation.signs box27970_5_gram57_run0 0 0 3 11 (-100805217387497) true = box27970_5_gram57_right := by decide +kernel

private def box27970_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram57_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a25350b1928142b0219052b6b2a692a665b3ba53a253b05363b992b75287a39595b385939683908352738091534163b997b873b843b863b498b391b343b150b1b031))).map Grid.toRows)
private def box27970_5_gram58_run0 : Option (Grid 12) := box27970_5_gram58_run0Rows.map Grid.ofRows
private theorem box27970_5_gram58_run0_eq : (box27970_5_gram57_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a25350b1928142b0219052b6b2a692a665b3ba53a253b05363b992b75287a39595b385939683908352738091534163b997b873b843b863b498b391b343b150b1b031)) = box27970_5_gram58_run0 := by decide +kernel

private def box27970_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram58_run0.bind (run row27970Orientation.signs 17 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a253))).map Grid.toRows)
private def box27970_5_gram58_run32 : Option (Grid 12) := box27970_5_gram58_run32Rows.map Grid.ofRows
private theorem box27970_5_gram58_run32_eq : (box27970_5_gram58_run0.bind (run row27970Orientation.signs 17 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a253)) = box27970_5_gram58_run32 := by decide +kernel

private theorem box27970_5_gram58_run : box27970_5_gram57_left.bind (run row27970Orientation.signs 49 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a25350b1928142b0219052b6b2a692a665b3ba53a253b05363b992b75287a39595b385939683908352738091534163b997b873b843b863b498b391b343b150b1b031) = box27970_5_gram58_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a25350b1928142b0219052b6b2a692a665b3ba53a253b05363b992b75287a39595b385939683908352738091534163b997b873b843b863b498b391b343b150b1b031 box27970_5_gram58_run0_eq (box27970_5_gram58_run32_eq)

def box27970_5_gram58 : Tree 12 := .close 49 0x321032b92197b2a692a55274a25342b192818271529021903210b2a692a65274a25350b1928142b0219052b6b2a692a665b3ba53a253b05363b992b75287a39595b385939683908352738091534163b997b873b843b863b498b391b343b150b1b031
private theorem box27970_5_gram58_checked : box27970_5_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram58_run (by decide +kernel)

private def box27970_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram57_right.bind (run row27970Orientation.signs 14 0x5274a8b961b3ba53b05350b163b9a39596b495b3534194b843b898b3))).map Grid.toRows)
private def box27970_5_gram59_run0 : Option (Grid 12) := box27970_5_gram59_run0Rows.map Grid.ofRows
private theorem box27970_5_gram59_run0_eq : (box27970_5_gram57_right.bind (run row27970Orientation.signs 14 0x5274a8b961b3ba53b05350b163b9a39596b495b3534194b843b898b3)) = box27970_5_gram59_run0 := by decide +kernel

private theorem box27970_5_gram59_run : box27970_5_gram57_right.bind (run row27970Orientation.signs 14 0x5274a8b961b3ba53b05350b163b9a39596b495b3534194b843b898b3) = box27970_5_gram59_run0 :=
  box27970_5_gram59_run0_eq

private def box27970_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram59_run0 0 0 1 11 (98225887440331) false).map Grid.toRows)
private def box27970_5_gram59_left : Option (Grid 12) := box27970_5_gram59_leftRows.map Grid.ofRows
private theorem box27970_5_gram59_left_eq : splitChild? row27970Orientation.signs box27970_5_gram59_run0 0 0 1 11 (98225887440331) false = box27970_5_gram59_left := by decide +kernel

private def box27970_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram59_run0 0 0 1 11 (98225887440331) true).map Grid.toRows)
private def box27970_5_gram59_right : Option (Grid 12) := box27970_5_gram59_rightRows.map Grid.ofRows
private theorem box27970_5_gram59_right_eq : splitChild? row27970Orientation.signs box27970_5_gram59_run0 0 0 1 11 (98225887440331) true = box27970_5_gram59_right := by decide +kernel

private def box27970_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram59_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b09450a8b960b994b8b2a696b480b4a18494b381b3ba53a2539053a143607284b153b143b152b170b160b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_5_gram60_run0 : Option (Grid 12) := box27970_5_gram60_run0Rows.map Grid.ofRows
private theorem box27970_5_gram60_run0_eq : (box27970_5_gram59_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b09450a8b960b994b8b2a696b480b4a18494b381b3ba53a2539053a143607284b153b143b152b170b160b150b140b1b451b741b031)) = box27970_5_gram60_run0 := by decide +kernel

private theorem box27970_5_gram60_run : box27970_5_gram59_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b09450a8b960b994b8b2a696b480b4a18494b381b3ba53a2539053a143607284b153b143b152b170b160b150b140b1b451b741b031) = box27970_5_gram60_run0 :=
  box27970_5_gram60_run0_eq

def box27970_5_gram60 : Tree 12 := .close 32 0x90a49083a062a281827121b09450a8b960b994b8b2a696b480b4a18494b381b3ba53a2539053a143607284b153b143b152b170b160b150b140b1b451b741b031
private theorem box27970_5_gram60_checked : box27970_5_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram59_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram60_run (by decide +kernel)

private def box27970_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram59_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_5_gram61_run0 : Option (Grid 12) := box27970_5_gram61_run0Rows.map Grid.ofRows
private theorem box27970_5_gram61_run0_eq : (box27970_5_gram59_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_5_gram61_run0 := by decide +kernel

private theorem box27970_5_gram61_run : box27970_5_gram59_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_5_gram61_run0 :=
  box27970_5_gram61_run0_eq

def box27970_5_gram61 : Tree 12 := .close 1 0x41b5
private theorem box27970_5_gram61_checked : box27970_5_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram61_run (by decide +kernel)

def box27970_5_gram59 : Tree 12 := .split 14 0x5274a8b961b3ba53b05350b163b9a39596b495b3534194b843b898b3 1 11 (98225887440331) box27970_5_gram60 box27970_5_gram61
private theorem box27970_5_gram59_checked : box27970_5_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram59_run box27970_5_gram59_left_eq box27970_5_gram59_right_eq box27970_5_gram60_checked box27970_5_gram61_checked

def box27970_5_gram57 : Tree 12 := .split 8 0xb041b031403184b143b18271b7417541 3 11 (-100805217387497) box27970_5_gram58 box27970_5_gram59
private theorem box27970_5_gram57_checked : box27970_5_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram57_run box27970_5_gram57_left_eq box27970_5_gram57_right_eq box27970_5_gram58_checked box27970_5_gram59_checked

private def box27970_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram56_right.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a39585b471b45274b154ba53a25384b143b140b1b7818271b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541))).map Grid.toRows)
private def box27970_5_gram62_run0 : Option (Grid 12) := box27970_5_gram62_run0Rows.map Grid.ofRows
private theorem box27970_5_gram62_run0_eq : (box27970_5_gram56_right.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a39585b471b45274b154ba53a25384b143b140b1b7818271b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541)) = box27970_5_gram62_run0 := by decide +kernel

private def box27970_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run0.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a395))).map Grid.toRows)
private def box27970_5_gram62_run32 : Option (Grid 12) := box27970_5_gram62_run32Rows.map Grid.ofRows
private theorem box27970_5_gram62_run32_eq : (box27970_5_gram62_run0.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a395)) = box27970_5_gram62_run32 := by decide +kernel

private def box27970_5_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run32.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a395))).map Grid.toRows)
private def box27970_5_gram62_run64 : Option (Grid 12) := box27970_5_gram62_run64Rows.map Grid.ofRows
private theorem box27970_5_gram62_run64_eq : (box27970_5_gram62_run32.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a395)) = box27970_5_gram62_run64 := by decide +kernel

private def box27970_5_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run64.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a395))).map Grid.toRows)
private def box27970_5_gram62_run96 : Option (Grid 12) := box27970_5_gram62_run96Rows.map Grid.ofRows
private theorem box27970_5_gram62_run96_eq : (box27970_5_gram62_run64.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a395)) = box27970_5_gram62_run96 := by decide +kernel

private def box27970_5_gram62_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run96.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154))).map Grid.toRows)
private def box27970_5_gram62_run128 : Option (Grid 12) := box27970_5_gram62_run128Rows.map Grid.ofRows
private theorem box27970_5_gram62_run128_eq : (box27970_5_gram62_run96.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154)) = box27970_5_gram62_run128 := by decide +kernel

private def box27970_5_gram62_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run128.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b9))).map Grid.toRows)
private def box27970_5_gram62_run160 : Option (Grid 12) := box27970_5_gram62_run160Rows.map Grid.ofRows
private theorem box27970_5_gram62_run160_eq : (box27970_5_gram62_run128.bind (run row27970Orientation.signs 32 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b9)) = box27970_5_gram62_run160 := by decide +kernel

private def box27970_5_gram62_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram62_run160.bind (run row27970Orientation.signs 18 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53))).map Grid.toRows)
private def box27970_5_gram62_run192 : Option (Grid 12) := box27970_5_gram62_run192Rows.map Grid.ofRows
private theorem box27970_5_gram62_run192_eq : (box27970_5_gram62_run160.bind (run row27970Orientation.signs 18 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53)) = box27970_5_gram62_run192 := by decide +kernel

private theorem box27970_5_gram62_run : box27970_5_gram56_right.bind (run row27970Orientation.signs 210 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a39585b471b45274b154ba53a25384b143b140b1b7818271b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541) = box27970_5_gram62_run192 :=
  run_from_eq row27970Orientation.signs 32 178 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a39585b471b45274b154ba53a25384b143b140b1b7818271b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541 box27970_5_gram62_run0_eq (run_from_eq row27970Orientation.signs 32 146 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a395 box27970_5_gram62_run32_eq (run_from_eq row27970Orientation.signs 32 114 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a395 box27970_5_gram62_run64_eq (run_from_eq row27970Orientation.signs 32 82 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a395 box27970_5_gram62_run96_eq (run_from_eq row27970Orientation.signs 32 50 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154 box27970_5_gram62_run128_eq (run_from_eq row27970Orientation.signs 32 18 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b9 box27970_5_gram62_run160_eq (box27970_5_gram62_run192_eq))))))

def box27970_5_gram62 : Tree 12 := .close 210 0xb0a4a053a0b2ba62a06240b1b271b741b0312130321032b9a2b6b2a692a571b4b154ba53a253ba62a35252b150b1b271b451b7415341b7212130321032b95297b2a692a5a39571b4b1549283ba53a25343b152b18271b4515341b72197212130321032b997b85297b2a682a692a5a39581b45274b15492b3ba53a25384b143b152b142b1b7819271b451b741534121b03210a8b997b892b6b2a632a5a39571b45274b154ba53a25343b152b142b1b781b451b7415341b03121b03210b2a6a39571b45274b1549283ba53a25343b152b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b1b781b4515341b03142b021b03210b2a671b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b4515341b03142b021b03210b2a6a3955274b154ba53a25343b140b1b45175415341b03142b021b05287b2a6a39585b471b45274b154ba53a25384b143b140b1b7818271b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541
private theorem box27970_5_gram62_checked : box27970_5_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram62_run (by decide +kernel)

def box27970_5_gram56 : Tree 12 := .split 37 0x71b4b154b781b45143b885b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b154b451b154b451b154b45175b471b4b154b781b451 3 11 (-89116408366095) box27970_5_gram57 box27970_5_gram62
private theorem box27970_5_gram56_checked : box27970_5_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram56_run box27970_5_gram56_left_eq box27970_5_gram56_right_eq box27970_5_gram57_checked box27970_5_gram62_checked

def box27970_5_gram50 : Tree 12 := .split 0 0x0 1 11 (89116408366095) box27970_5_gram51 box27970_5_gram56
private theorem box27970_5_gram50_checked : box27970_5_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram50_run box27970_5_gram50_left_eq box27970_5_gram50_right_eq box27970_5_gram51_checked box27970_5_gram56_checked

private def box27970_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram49_right.bind (run row27970Orientation.signs 14 0xa8b9b39898b3b39898b3ba53b39898b3b39898b363b8b39898b3b093))).map Grid.toRows)
private def box27970_5_gram63_run0 : Option (Grid 12) := box27970_5_gram63_run0Rows.map Grid.ofRows
private theorem box27970_5_gram63_run0_eq : (box27970_5_gram49_right.bind (run row27970Orientation.signs 14 0xa8b9b39898b3b39898b3ba53b39898b3b39898b363b8b39898b3b093)) = box27970_5_gram63_run0 := by decide +kernel

private theorem box27970_5_gram63_run : box27970_5_gram49_right.bind (run row27970Orientation.signs 14 0xa8b9b39898b3b39898b3ba53b39898b3b39898b363b8b39898b3b093) = box27970_5_gram63_run0 :=
  box27970_5_gram63_run0_eq

private def box27970_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram63_run0 0 0 1 11 (89116408366095) false).map Grid.toRows)
private def box27970_5_gram63_left : Option (Grid 12) := box27970_5_gram63_leftRows.map Grid.ofRows
private theorem box27970_5_gram63_left_eq : splitChild? row27970Orientation.signs box27970_5_gram63_run0 0 0 1 11 (89116408366095) false = box27970_5_gram63_left := by decide +kernel

private def box27970_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram63_run0 0 0 1 11 (89116408366095) true).map Grid.toRows)
private def box27970_5_gram63_right : Option (Grid 12) := box27970_5_gram63_rightRows.map Grid.ofRows
private theorem box27970_5_gram63_right_eq : splitChild? row27970Orientation.signs box27970_5_gram63_run0 0 0 1 11 (89116408366095) true = box27970_5_gram63_right := by decide +kernel

private def box27970_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram63_left.bind (run row27970Orientation.signs 19 0x61b261828271b261826161b021b0b21061a8a194b27494b391b381b361b343b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram64_run0 : Option (Grid 12) := box27970_5_gram64_run0Rows.map Grid.ofRows
private theorem box27970_5_gram64_run0_eq : (box27970_5_gram63_left.bind (run row27970Orientation.signs 19 0x61b261828271b261826161b021b0b21061a8a194b27494b391b381b361b343b1b781b451b031)) = box27970_5_gram64_run0 := by decide +kernel

private theorem box27970_5_gram64_run : box27970_5_gram63_left.bind (run row27970Orientation.signs 19 0x61b261828271b261826161b021b0b21061a8a194b27494b391b381b361b343b1b781b451b031) = box27970_5_gram64_run0 :=
  box27970_5_gram64_run0_eq

def box27970_5_gram64 : Tree 12 := .close 19 0x61b261828271b261826161b021b0b21061a8a194b27494b391b381b361b343b1b781b451b031
private theorem box27970_5_gram64_checked : box27970_5_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram64_run (by decide +kernel)

private def box27970_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram63_right.bind (run row27970Orientation.signs 27 0xb064607240b1709197817681b451b03161b097b864a860a8b398a0b6a0956084b15498b364b391b381b380b384b143b150b1b451b031))).map Grid.toRows)
private def box27970_5_gram65_run0 : Option (Grid 12) := box27970_5_gram65_run0Rows.map Grid.ofRows
private theorem box27970_5_gram65_run0_eq : (box27970_5_gram63_right.bind (run row27970Orientation.signs 27 0xb064607240b1709197817681b451b03161b097b864a860a8b398a0b6a0956084b15498b364b391b381b380b384b143b150b1b451b031)) = box27970_5_gram65_run0 := by decide +kernel

private theorem box27970_5_gram65_run : box27970_5_gram63_right.bind (run row27970Orientation.signs 27 0xb064607240b1709197817681b451b03161b097b864a860a8b398a0b6a0956084b15498b364b391b381b380b384b143b150b1b451b031) = box27970_5_gram65_run0 :=
  box27970_5_gram65_run0_eq

def box27970_5_gram65 : Tree 12 := .close 27 0xb064607240b1709197817681b451b03161b097b864a860a8b398a0b6a0956084b15498b364b391b381b380b384b143b150b1b451b031
private theorem box27970_5_gram65_checked : box27970_5_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram65_run (by decide +kernel)

def box27970_5_gram63 : Tree 12 := .split 14 0xa8b9b39898b3b39898b3ba53b39898b3b39898b363b8b39898b3b093 1 11 (89116408366095) box27970_5_gram64 box27970_5_gram65
private theorem box27970_5_gram63_checked : box27970_5_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram63_run box27970_5_gram63_left_eq box27970_5_gram63_right_eq box27970_5_gram64_checked box27970_5_gram65_checked

def box27970_5_gram49 : Tree 12 := .split 0 0x0 3 11 (-65738790323292) box27970_5_gram50 box27970_5_gram63
theorem box27970_5_gram49_checked : box27970_5_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram49_run box27970_5_gram49_left_eq box27970_5_gram49_right_eq box27970_5_gram50_checked box27970_5_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
