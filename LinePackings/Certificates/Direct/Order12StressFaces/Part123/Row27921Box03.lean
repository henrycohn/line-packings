module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box27921_3_start : Option (Grid 12) := box27921_3_startRows.map Grid.ofRows
private theorem box27921_3_start_eq : (some (angleStart row27921Pattern row27921Cuts (206004498580110, 206743370393976))) = box27921_3_start := by decide +kernel

private def box27921_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_start.bind (run row27921Orientation.signs 10 0x63b864a861a892b5a18461848593b09361525021))).map Grid.toRows)
private def box27921_3_gram0_run0 : Option (Grid 12) := box27921_3_gram0_run0Rows.map Grid.ofRows
private theorem box27921_3_gram0_run0_eq : (box27921_3_start.bind (run row27921Orientation.signs 10 0x63b864a861a892b5a18461848593b09361525021)) = box27921_3_gram0_run0 := by decide +kernel

private theorem box27921_3_gram0_run : box27921_3_start.bind (run row27921Orientation.signs 10 0x63b864a861a892b5a18461848593b09361525021) = box27921_3_gram0_run0 :=
  box27921_3_gram0_run0_eq

private def box27921_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram0_run0 0 0 1 11 (100286186188211) false).map Grid.toRows)
private def box27921_3_gram0_left : Option (Grid 12) := box27921_3_gram0_leftRows.map Grid.ofRows
private theorem box27921_3_gram0_left_eq : splitChild? row27921Orientation.signs box27921_3_gram0_run0 0 0 1 11 (100286186188211) false = box27921_3_gram0_left := by decide +kernel

private def box27921_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram0_run0 0 0 1 11 (100286186188211) true).map Grid.toRows)
private def box27921_3_gram0_right : Option (Grid 12) := box27921_3_gram0_rightRows.map Grid.ofRows
private theorem box27921_3_gram0_right_eq : splitChild? row27921Orientation.signs box27921_3_gram0_run0 0 0 1 11 (100286186188211) true = box27921_3_gram0_right := by decide +kernel

private def box27921_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram0_left.bind (run row27921Orientation.signs 2 0x215091b8))).map Grid.toRows)
private def box27921_3_gram1_run0 : Option (Grid 12) := box27921_3_gram1_run0Rows.map Grid.ofRows
private theorem box27921_3_gram1_run0_eq : (box27921_3_gram0_left.bind (run row27921Orientation.signs 2 0x215091b8)) = box27921_3_gram1_run0 := by decide +kernel

private theorem box27921_3_gram1_run : box27921_3_gram0_left.bind (run row27921Orientation.signs 2 0x215091b8) = box27921_3_gram1_run0 :=
  box27921_3_gram1_run0_eq

private def box27921_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram1_run0 0 0 1 11 (64486815438524) false).map Grid.toRows)
private def box27921_3_gram1_left : Option (Grid 12) := box27921_3_gram1_leftRows.map Grid.ofRows
private theorem box27921_3_gram1_left_eq : splitChild? row27921Orientation.signs box27921_3_gram1_run0 0 0 1 11 (64486815438524) false = box27921_3_gram1_left := by decide +kernel

private def box27921_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram1_run0 0 0 1 11 (64486815438524) true).map Grid.toRows)
private def box27921_3_gram1_right : Option (Grid 12) := box27921_3_gram1_rightRows.map Grid.ofRows
private theorem box27921_3_gram1_right_eq : splitChild? row27921Orientation.signs box27921_3_gram1_run0 0 0 1 11 (64486815438524) true = box27921_3_gram1_right := by decide +kernel

private def box27921_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b210b251b051b031))).map Grid.toRows)
private def box27921_3_gram2_run0 : Option (Grid 12) := box27921_3_gram2_run0Rows.map Grid.ofRows
private theorem box27921_3_gram2_run0_eq : (box27921_3_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b210b251b051b031)) = box27921_3_gram2_run0 := by decide +kernel

private theorem box27921_3_gram2_run : box27921_3_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b210b251b051b031) = box27921_3_gram2_run0 :=
  box27921_3_gram2_run0_eq

def box27921_3_gram2 : Tree 12 := .close 7 0xb26161b021b0b210b251b051b031
private theorem box27921_3_gram2_checked : box27921_3_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_3_gram2_run (by decide +kernel)

private def box27921_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram1_right.bind (run row27921Orientation.signs 32 0x321021b621b3b25332b1321061a85287b2a682a6ba81a2812130321082b332b1b26121303210a184819332b1b26161b021b061a8a184608485b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27921_3_gram3_run0 : Option (Grid 12) := box27921_3_gram3_run0Rows.map Grid.ofRows
private theorem box27921_3_gram3_run0_eq : (box27921_3_gram1_right.bind (run row27921Orientation.signs 32 0x321021b621b3b25332b1321061a85287b2a682a6ba81a2812130321082b332b1b26121303210a184819332b1b26161b021b061a8a184608485b391b381b380b3b25353b1b031)) = box27921_3_gram3_run0 := by decide +kernel

private def box27921_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram3_run0.bind (run row27921Orientation.signs 3 0x321021b621b3))).map Grid.toRows)
private def box27921_3_gram3_run32 : Option (Grid 12) := box27921_3_gram3_run32Rows.map Grid.ofRows
private theorem box27921_3_gram3_run32_eq : (box27921_3_gram3_run0.bind (run row27921Orientation.signs 3 0x321021b621b3)) = box27921_3_gram3_run32 := by decide +kernel

private theorem box27921_3_gram3_run : box27921_3_gram1_right.bind (run row27921Orientation.signs 35 0x321021b621b3b25332b1321061a85287b2a682a6ba81a2812130321082b332b1b26121303210a184819332b1b26161b021b061a8a184608485b391b381b380b3b25353b1b031) = box27921_3_gram3_run32 :=
  run_from_eq row27921Orientation.signs 32 3 0x321021b621b3b25332b1321061a85287b2a682a6ba81a2812130321082b332b1b26121303210a184819332b1b26161b021b061a8a184608485b391b381b380b3b25353b1b031 box27921_3_gram3_run0_eq (box27921_3_gram3_run32_eq)

def box27921_3_gram3 : Tree 12 := .close 35 0x321021b621b3b25332b1321061a85287b2a682a6ba81a2812130321082b332b1b26121303210a184819332b1b26161b021b061a8a184608485b391b381b380b3b25353b1b031
private theorem box27921_3_gram3_checked : box27921_3_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27921_3_gram3_run (by decide +kernel)

def box27921_3_gram1 : Tree 12 := .split 2 0x215091b8 1 11 (64486815438524) box27921_3_gram2 box27921_3_gram3
private theorem box27921_3_gram1_checked : box27921_3_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_3_gram1_run box27921_3_gram1_left_eq box27921_3_gram1_right_eq box27921_3_gram2_checked box27921_3_gram3_checked

private def box27921_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram0_right.bind (run row27921Orientation.signs 18 0xb184b451b184b451b184b451b184b4513210b184b451b0535091547171b591b3b781b481))).map Grid.toRows)
private def box27921_3_gram4_run0 : Option (Grid 12) := box27921_3_gram4_run0Rows.map Grid.ofRows
private theorem box27921_3_gram4_run0_eq : (box27921_3_gram0_right.bind (run row27921Orientation.signs 18 0xb184b451b184b451b184b451b184b4513210b184b451b0535091547171b591b3b781b481)) = box27921_3_gram4_run0 := by decide +kernel

private theorem box27921_3_gram4_run : box27921_3_gram0_right.bind (run row27921Orientation.signs 18 0xb184b451b184b451b184b451b184b4513210b184b451b0535091547171b591b3b781b481) = box27921_3_gram4_run0 :=
  box27921_3_gram4_run0_eq

private def box27921_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram4_run0 0 0 1 11 (131589970747652) false).map Grid.toRows)
private def box27921_3_gram4_left : Option (Grid 12) := box27921_3_gram4_leftRows.map Grid.ofRows
private theorem box27921_3_gram4_left_eq : splitChild? row27921Orientation.signs box27921_3_gram4_run0 0 0 1 11 (131589970747652) false = box27921_3_gram4_left := by decide +kernel

private def box27921_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_3_gram4_run0 0 0 1 11 (131589970747652) true).map Grid.toRows)
private def box27921_3_gram4_right : Option (Grid 12) := box27921_3_gram4_rightRows.map Grid.ofRows
private theorem box27921_3_gram4_right_eq : splitChild? row27921Orientation.signs box27921_3_gram4_run0 0 0 1 11 (131589970747652) true = box27921_3_gram4_right := by decide +kernel

private def box27921_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram4_left.bind (run row27921Orientation.signs 32 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a58660b4a57465b350b1a7815471b0316310a3b994b871b563b471b461b460b4b06495b385b3b043b78153414031a3b843b881b471b460b4ba8454b143b1b451b031))).map Grid.toRows)
private def box27921_3_gram5_run0 : Option (Grid 12) := box27921_3_gram5_run0Rows.map Grid.ofRows
private theorem box27921_3_gram5_run0_eq : (box27921_3_gram4_left.bind (run row27921Orientation.signs 32 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a58660b4a57465b350b1a7815471b0316310a3b994b871b563b471b461b460b4b06495b385b3b043b78153414031a3b843b881b471b460b4ba8454b143b1b451b031)) = box27921_3_gram5_run0 := by decide +kernel

private def box27921_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram5_run0.bind (run row27921Orientation.signs 30 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a586))).map Grid.toRows)
private def box27921_3_gram5_run32 : Option (Grid 12) := box27921_3_gram5_run32Rows.map Grid.ofRows
private theorem box27921_3_gram5_run32_eq : (box27921_3_gram5_run0.bind (run row27921Orientation.signs 30 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a586)) = box27921_3_gram5_run32 := by decide +kernel

private theorem box27921_3_gram5_run : box27921_3_gram4_left.bind (run row27921Orientation.signs 62 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a58660b4a57465b350b1a7815471b0316310a3b994b871b563b471b461b460b4b06495b385b3b043b78153414031a3b843b881b471b460b4ba8454b143b1b451b031) = box27921_3_gram5_run32 :=
  run_from_eq row27921Orientation.signs 32 30 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a58660b4a57465b350b1a7815471b0316310a3b994b871b563b471b461b460b4b06495b385b3b043b78153414031a3b843b881b471b460b4ba8454b143b1b451b031 box27921_3_gram5_run0_eq (box27921_3_gram5_run32_eq)

def box27921_3_gram5 : Tree 12 := .close 62 0x321032b992b6b2a621b5b253a25332502130962032b95287a2b692b6b2a682a6b253a25392533250528782a6a58665b382b3a253325096406310a58660b4a57465b350b1a7815471b0316310a3b994b871b563b471b461b460b4b06495b385b3b043b78153414031a3b843b881b471b460b4ba8454b143b1b451b031
private theorem box27921_3_gram5_checked : box27921_3_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27921_3_gram5_run (by decide +kernel)

private def box27921_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_3_gram4_right.bind (run row27921Orientation.signs 6 0x51b4b18484b154b1b481b451))).map Grid.toRows)
private def box27921_3_gram6_run0 : Option (Grid 12) := box27921_3_gram6_run0Rows.map Grid.ofRows
private theorem box27921_3_gram6_run0_eq : (box27921_3_gram4_right.bind (run row27921Orientation.signs 6 0x51b4b18484b154b1b481b451)) = box27921_3_gram6_run0 := by decide +kernel

private theorem box27921_3_gram6_run : box27921_3_gram4_right.bind (run row27921Orientation.signs 6 0x51b4b18484b154b1b481b451) = box27921_3_gram6_run0 :=
  box27921_3_gram6_run0_eq

def box27921_3_gram6 : Tree 12 := .close 6 0x51b4b18484b154b1b481b451
private theorem box27921_3_gram6_checked : box27921_3_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27921_3_gram6_run (by decide +kernel)

def box27921_3_gram4 : Tree 12 := .split 18 0xb184b451b184b451b184b451b184b4513210b184b451b0535091547171b591b3b781b481 1 11 (131589970747652) box27921_3_gram5 box27921_3_gram6
private theorem box27921_3_gram4_checked : box27921_3_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_3_gram4_run box27921_3_gram4_left_eq box27921_3_gram4_right_eq box27921_3_gram5_checked box27921_3_gram6_checked

def box27921_3_gram0 : Tree 12 := .split 10 0x63b864a861a892b5a18461848593b09361525021 1 11 (100286186188211) box27921_3_gram1 box27921_3_gram4
private theorem box27921_3_gram0_checked : box27921_3_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_3_start = true :=
  Tree.checkToFrom_split_eq box27921_3_gram0_run box27921_3_gram0_left_eq box27921_3_gram0_right_eq box27921_3_gram1_checked box27921_3_gram4_checked

def box27921_3 : CoherenceTree 12 := .box box27921_3_gram0

theorem box27921_3_checked : box27921_3.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box27921_3_gram0)
    box27921_3_start_eq box27921_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
