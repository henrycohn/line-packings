module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27921_5_start : Option (Grid 12) := box27921_5_startRows.map Grid.ofRows
private theorem box27921_5_start_eq : (some (angleStart row27921Pattern row27921Cuts (207482242207841, 207851678114774))) = box27921_5_start := by decide +kernel

private def box27921_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_start.bind (run row27921Orientation.signs 8 0x64a8b1988593b093b253b15261523210))).map Grid.toRows)
private def box27921_5_gram0_run0 : Option (Grid 12) := box27921_5_gram0_run0Rows.map Grid.ofRows
private theorem box27921_5_gram0_run0_eq : (box27921_5_start.bind (run row27921Orientation.signs 8 0x64a8b1988593b093b253b15261523210)) = box27921_5_gram0_run0 := by decide +kernel

private theorem box27921_5_gram0_run : box27921_5_start.bind (run row27921Orientation.signs 8 0x64a8b1988593b093b253b15261523210) = box27921_5_gram0_run0 :=
  box27921_5_gram0_run0_eq

private def box27921_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram0_run0 0 0 1 11 (101086315265072) false).map Grid.toRows)
private def box27921_5_gram0_left : Option (Grid 12) := box27921_5_gram0_leftRows.map Grid.ofRows
private theorem box27921_5_gram0_left_eq : splitChild? row27921Orientation.signs box27921_5_gram0_run0 0 0 1 11 (101086315265072) false = box27921_5_gram0_left := by decide +kernel

private def box27921_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram0_run0 0 0 1 11 (101086315265072) true).map Grid.toRows)
private def box27921_5_gram0_right : Option (Grid 12) := box27921_5_gram0_rightRows.map Grid.ofRows
private theorem box27921_5_gram0_right_eq : splitChild? row27921Orientation.signs box27921_5_gram0_run0 0 0 1 11 (101086315265072) true = box27921_5_gram0_right := by decide +kernel

private def box27921_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram0_left.bind (run row27921Orientation.signs 7 0xb05354815021215091b881b3b031))).map Grid.toRows)
private def box27921_5_gram1_run0 : Option (Grid 12) := box27921_5_gram1_run0Rows.map Grid.ofRows
private theorem box27921_5_gram1_run0_eq : (box27921_5_gram0_left.bind (run row27921Orientation.signs 7 0xb05354815021215091b881b3b031)) = box27921_5_gram1_run0 := by decide +kernel

private theorem box27921_5_gram1_run : box27921_5_gram0_left.bind (run row27921Orientation.signs 7 0xb05354815021215091b881b3b031) = box27921_5_gram1_run0 :=
  box27921_5_gram1_run0_eq

private def box27921_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram1_run0 0 0 1 11 (69180044796925) false).map Grid.toRows)
private def box27921_5_gram1_left : Option (Grid 12) := box27921_5_gram1_leftRows.map Grid.ofRows
private theorem box27921_5_gram1_left_eq : splitChild? row27921Orientation.signs box27921_5_gram1_run0 0 0 1 11 (69180044796925) false = box27921_5_gram1_left := by decide +kernel

private def box27921_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram1_run0 0 0 1 11 (69180044796925) true).map Grid.toRows)
private def box27921_5_gram1_right : Option (Grid 12) := box27921_5_gram1_rightRows.map Grid.ofRows
private theorem box27921_5_gram1_right_eq : splitChild? row27921Orientation.signs box27921_5_gram1_run0 0 0 1 11 (69180044796925) true = box27921_5_gram1_right := by decide +kernel

private def box27921_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b2106184b051b031))).map Grid.toRows)
private def box27921_5_gram2_run0 : Option (Grid 12) := box27921_5_gram2_run0Rows.map Grid.ofRows
private theorem box27921_5_gram2_run0_eq : (box27921_5_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b2106184b051b031)) = box27921_5_gram2_run0 := by decide +kernel

private theorem box27921_5_gram2_run : box27921_5_gram1_left.bind (run row27921Orientation.signs 7 0xb26161b021b0b2106184b051b031) = box27921_5_gram2_run0 :=
  box27921_5_gram2_run0_eq

def box27921_5_gram2 : Tree 12 := .close 7 0xb26161b021b0b2106184b051b031
private theorem box27921_5_gram2_checked : box27921_5_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_5_gram2_run (by decide +kernel)

private def box27921_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram1_right.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8a0b660b4a18482b3819332b18091b2618261b4519031502161b021b06310321094b854b861a8a184608495b385b391b381b380b3b25353b1b481b451b03121b0))).map Grid.toRows)
private def box27921_5_gram3_run0 : Option (Grid 12) := box27921_5_gram3_run0Rows.map Grid.ofRows
private theorem box27921_5_gram3_run0_eq : (box27921_5_gram1_right.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8a0b660b4a18482b3819332b18091b2618261b4519031502161b021b06310321094b854b861a8a184608495b385b391b381b380b3b25353b1b481b451b03121b0)) = box27921_5_gram3_run0 := by decide +kernel

private def box27921_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram3_run0.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8))).map Grid.toRows)
private def box27921_5_gram3_run32 : Option (Grid 12) := box27921_5_gram3_run32Rows.map Grid.ofRows
private theorem box27921_5_gram3_run32_eq : (box27921_5_gram3_run0.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8)) = box27921_5_gram3_run32 := by decide +kernel

private def box27921_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram3_run32.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a6))).map Grid.toRows)
private def box27921_5_gram3_run64 : Option (Grid 12) := box27921_5_gram3_run64Rows.map Grid.ofRows
private theorem box27921_5_gram3_run64_eq : (box27921_5_gram3_run32.bind (run row27921Orientation.signs 32 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a6)) = box27921_5_gram3_run64 := by decide +kernel

private def box27921_5_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram3_run64.bind (run row27921Orientation.signs 11 0x21b661b321b3b263b2536352b13263b132b1b2615321))).map Grid.toRows)
private def box27921_5_gram3_run96 : Option (Grid 12) := box27921_5_gram3_run96Rows.map Grid.ofRows
private theorem box27921_5_gram3_run96_eq : (box27921_5_gram3_run64.bind (run row27921Orientation.signs 11 0x21b661b321b3b263b2536352b13263b132b1b2615321)) = box27921_5_gram3_run96 := by decide +kernel

private theorem box27921_5_gram3_run : box27921_5_gram1_right.bind (run row27921Orientation.signs 107 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8a0b660b4a18482b3819332b18091b2618261b4519031502161b021b06310321094b854b861a8a184608495b385b391b381b380b3b25353b1b481b451b03121b0) = box27921_5_gram3_run96 :=
  run_from_eq row27921Orientation.signs 32 75 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8a0b660b4a18482b3819332b18091b2618261b4519031502161b021b06310321094b854b861a8a184608495b385b391b381b380b3b25353b1b481b451b03121b0 box27921_5_gram3_run0_eq (run_from_eq row27921Orientation.signs 32 43 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8 box27921_5_gram3_run32_eq (run_from_eq row27921Orientation.signs 32 11 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a6 box27921_5_gram3_run64_eq (box27921_5_gram3_run96_eq)))

def box27921_5_gram3 : Tree 12 := .close 107 0x21b661b321b3b263b2536352b13263b132b1b26153212130321061a85287a18685b365b361b3b25363b132b1b2315321213063203210b2a6615232b1ba81a19021303210b2a665b3a06232b1a281213063203210b2a682b332b1a281213032105287b2a682a682b332b1a28121b03210b2a682a663b4b06482b332b1ba81b481a281a0814081b261b45161b021b05490321043b861a8a0b660b4a18482b3819332b18091b2618261b4519031502161b021b06310321094b854b861a8a184608495b385b391b381b380b3b25353b1b481b451b03121b0
private theorem box27921_5_gram3_checked : box27921_5_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27921_5_gram3_run (by decide +kernel)

def box27921_5_gram1 : Tree 12 := .split 7 0xb05354815021215091b881b3b031 1 11 (69180044796925) box27921_5_gram2 box27921_5_gram3
private theorem box27921_5_gram1_checked : box27921_5_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_5_gram1_run box27921_5_gram1_left_eq box27921_5_gram1_right_eq box27921_5_gram2_checked box27921_5_gram3_checked

private def box27921_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram0_right.bind (run row27921Orientation.signs 23 0x43b871b5b184a184b043b781b45171b4b184b451b184b451a3b843b8ba84b184b451b184b451547171b5b781b481))).map Grid.toRows)
private def box27921_5_gram4_run0 : Option (Grid 12) := box27921_5_gram4_run0Rows.map Grid.ofRows
private theorem box27921_5_gram4_run0_eq : (box27921_5_gram0_right.bind (run row27921Orientation.signs 23 0x43b871b5b184a184b043b781b45171b4b184b451b184b451a3b843b8ba84b184b451b184b451547171b5b781b481)) = box27921_5_gram4_run0 := by decide +kernel

private theorem box27921_5_gram4_run : box27921_5_gram0_right.bind (run row27921Orientation.signs 23 0x43b871b5b184a184b043b781b45171b4b184b451b184b451a3b843b8ba84b184b451b184b451547171b5b781b481) = box27921_5_gram4_run0 :=
  box27921_5_gram4_run0_eq

private def box27921_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram4_run0 0 0 1 11 (123687136702621) false).map Grid.toRows)
private def box27921_5_gram4_left : Option (Grid 12) := box27921_5_gram4_leftRows.map Grid.ofRows
private theorem box27921_5_gram4_left_eq : splitChild? row27921Orientation.signs box27921_5_gram4_run0 0 0 1 11 (123687136702621) false = box27921_5_gram4_left := by decide +kernel

private def box27921_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_5_gram4_run0 0 0 1 11 (123687136702621) true).map Grid.toRows)
private def box27921_5_gram4_right : Option (Grid 12) := box27921_5_gram4_rightRows.map Grid.ofRows
private theorem box27921_5_gram4_right_eq : splitChild? row27921Orientation.signs box27921_5_gram4_run0 0 0 1 11 (123687136702621) true = box27921_5_gram4_right := by decide +kernel

private def box27921_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram4_left.bind (run row27921Orientation.signs 32 0x21b661b5b253653221b0325063405287b2a682a686b463b485b382b3a253a5435341403132506340a3b943b864a886b460b4ba846184a57484b154b153b143b150b1a781b451b031))).map Grid.toRows)
private def box27921_5_gram5_run0 : Option (Grid 12) := box27921_5_gram5_run0Rows.map Grid.ofRows
private theorem box27921_5_gram5_run0_eq : (box27921_5_gram4_left.bind (run row27921Orientation.signs 32 0x21b661b5b253653221b0325063405287b2a682a686b463b485b382b3a253a5435341403132506340a3b943b864a886b460b4ba846184a57484b154b153b143b150b1a781b451b031)) = box27921_5_gram5_run0 := by decide +kernel

private def box27921_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram5_run0.bind (run row27921Orientation.signs 4 0x21b661b5b2536532))).map Grid.toRows)
private def box27921_5_gram5_run32 : Option (Grid 12) := box27921_5_gram5_run32Rows.map Grid.ofRows
private theorem box27921_5_gram5_run32_eq : (box27921_5_gram5_run0.bind (run row27921Orientation.signs 4 0x21b661b5b2536532)) = box27921_5_gram5_run32 := by decide +kernel

private theorem box27921_5_gram5_run : box27921_5_gram4_left.bind (run row27921Orientation.signs 36 0x21b661b5b253653221b0325063405287b2a682a686b463b485b382b3a253a5435341403132506340a3b943b864a886b460b4ba846184a57484b154b153b143b150b1a781b451b031) = box27921_5_gram5_run32 :=
  run_from_eq row27921Orientation.signs 32 4 0x21b661b5b253653221b0325063405287b2a682a686b463b485b382b3a253a5435341403132506340a3b943b864a886b460b4ba846184a57484b154b153b143b150b1a781b451b031 box27921_5_gram5_run0_eq (box27921_5_gram5_run32_eq)

def box27921_5_gram5 : Tree 12 := .close 36 0x21b661b5b253653221b0325063405287b2a682a686b463b485b382b3a253a5435341403132506340a3b943b864a886b460b4ba846184a57484b154b153b143b150b1a781b451b031
private theorem box27921_5_gram5_checked : box27921_5_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27921_5_gram5_run (by decide +kernel)

private def box27921_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_5_gram4_right.bind (run row27921Orientation.signs 9 0xb174b754b154b48354b143b1b781b481b451))).map Grid.toRows)
private def box27921_5_gram6_run0 : Option (Grid 12) := box27921_5_gram6_run0Rows.map Grid.ofRows
private theorem box27921_5_gram6_run0_eq : (box27921_5_gram4_right.bind (run row27921Orientation.signs 9 0xb174b754b154b48354b143b1b781b481b451)) = box27921_5_gram6_run0 := by decide +kernel

private theorem box27921_5_gram6_run : box27921_5_gram4_right.bind (run row27921Orientation.signs 9 0xb174b754b154b48354b143b1b781b481b451) = box27921_5_gram6_run0 :=
  box27921_5_gram6_run0_eq

def box27921_5_gram6 : Tree 12 := .close 9 0xb174b754b154b48354b143b1b781b481b451
private theorem box27921_5_gram6_checked : box27921_5_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27921_5_gram6_run (by decide +kernel)

def box27921_5_gram4 : Tree 12 := .split 23 0x43b871b5b184a184b043b781b45171b4b184b451b184b451a3b843b8ba84b184b451b184b451547171b5b781b481 1 11 (123687136702621) box27921_5_gram5 box27921_5_gram6
private theorem box27921_5_gram4_checked : box27921_5_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_5_gram4_run box27921_5_gram4_left_eq box27921_5_gram4_right_eq box27921_5_gram5_checked box27921_5_gram6_checked

def box27921_5_gram0 : Tree 12 := .split 8 0x64a8b1988593b093b253b15261523210 1 11 (101086315265072) box27921_5_gram1 box27921_5_gram4
private theorem box27921_5_gram0_checked : box27921_5_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_5_start = true :=
  Tree.checkToFrom_split_eq box27921_5_gram0_run box27921_5_gram0_left_eq box27921_5_gram0_right_eq box27921_5_gram1_checked box27921_5_gram4_checked

def box27921_5 : CoherenceTree 12 := .box box27921_5_gram0

theorem box27921_5_checked : box27921_5.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27921_5_gram0)
    box27921_5_start_eq box27921_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
