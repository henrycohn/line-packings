module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box27921_4_start : Option (Grid 12) := box27921_4_startRows.map Grid.ofRows
private theorem box27921_4_start_eq : (some (angleStart row27921Pattern row27921Cuts (206743370393976, 207482242207841))) = box27921_4_start := by decide +kernel

private def box27921_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_start.bind (run row27921Orientation.signs 6 0x63b864a88593b093b1526152))).map Grid.toRows)
private def box27921_4_gram0_run0 : Option (Grid 12) := box27921_4_gram0_run0Rows.map Grid.ofRows
private theorem box27921_4_gram0_run0_eq : (box27921_4_start.bind (run row27921Orientation.signs 6 0x63b864a88593b093b1526152)) = box27921_4_gram0_run0 := by decide +kernel

private theorem box27921_4_gram0_run : box27921_4_start.bind (run row27921Orientation.signs 6 0x63b864a88593b093b1526152) = box27921_4_gram0_run0 :=
  box27921_4_gram0_run0_eq

private def box27921_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram0_run0 0 0 1 11 (101030988041545) false).map Grid.toRows)
private def box27921_4_gram0_left : Option (Grid 12) := box27921_4_gram0_leftRows.map Grid.ofRows
private theorem box27921_4_gram0_left_eq : splitChild? row27921Orientation.signs box27921_4_gram0_run0 0 0 1 11 (101030988041545) false = box27921_4_gram0_left := by decide +kernel

private def box27921_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram0_run0 0 0 1 11 (101030988041545) true).map Grid.toRows)
private def box27921_4_gram0_right : Option (Grid 12) := box27921_4_gram0_rightRows.map Grid.ofRows
private theorem box27921_4_gram0_right_eq : splitChild? row27921Orientation.signs box27921_4_gram0_run0 0 0 1 11 (101030988041545) true = box27921_4_gram0_right := by decide +kernel

private def box27921_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram0_left.bind (run row27921Orientation.signs 4 0x5021215091b881b3))).map Grid.toRows)
private def box27921_4_gram1_run0 : Option (Grid 12) := box27921_4_gram1_run0Rows.map Grid.ofRows
private theorem box27921_4_gram1_run0_eq : (box27921_4_gram0_left.bind (run row27921Orientation.signs 4 0x5021215091b881b3)) = box27921_4_gram1_run0 := by decide +kernel

private theorem box27921_4_gram1_run : box27921_4_gram0_left.bind (run row27921Orientation.signs 4 0x5021215091b881b3) = box27921_4_gram1_run0 :=
  box27921_4_gram1_run0_eq

private def box27921_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram1_run0 0 0 1 11 (66946530975930) false).map Grid.toRows)
private def box27921_4_gram1_left : Option (Grid 12) := box27921_4_gram1_leftRows.map Grid.ofRows
private theorem box27921_4_gram1_left_eq : splitChild? row27921Orientation.signs box27921_4_gram1_run0 0 0 1 11 (66946530975930) false = box27921_4_gram1_left := by decide +kernel

private def box27921_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram1_run0 0 0 1 11 (66946530975930) true).map Grid.toRows)
private def box27921_4_gram1_right : Option (Grid 12) := box27921_4_gram1_rightRows.map Grid.ofRows
private theorem box27921_4_gram1_right_eq : splitChild? row27921Orientation.signs box27921_4_gram1_run0 0 0 1 11 (66946530975930) true = box27921_4_gram1_right := by decide +kernel

private def box27921_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram1_left.bind (run row27921Orientation.signs 8 0xb26161b021b0b2106184b251b051b031))).map Grid.toRows)
private def box27921_4_gram2_run0 : Option (Grid 12) := box27921_4_gram2_run0Rows.map Grid.ofRows
private theorem box27921_4_gram2_run0_eq : (box27921_4_gram1_left.bind (run row27921Orientation.signs 8 0xb26161b021b0b2106184b251b051b031)) = box27921_4_gram2_run0 := by decide +kernel

private theorem box27921_4_gram2_run : box27921_4_gram1_left.bind (run row27921Orientation.signs 8 0xb26161b021b0b2106184b251b051b031) = box27921_4_gram2_run0 :=
  box27921_4_gram2_run0_eq

def box27921_4_gram2 : Tree 12 := .close 8 0xb26161b021b0b2106184b251b051b031
private theorem box27921_4_gram2_checked : box27921_4_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_4_gram2_run (by decide +kernel)

private def box27921_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram1_right.bind (run row27921Orientation.signs 32 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a682b332b1a2812130b2a682b332b1a281b2a682a6a28182b332b1ba81b26121b0321061a8a1848193b26161b021b06184608485b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27921_4_gram3_run0 : Option (Grid 12) := box27921_4_gram3_run0Rows.map Grid.ofRows
private theorem box27921_4_gram3_run0_eq : (box27921_4_gram1_right.bind (run row27921Orientation.signs 32 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a682b332b1a2812130b2a682b332b1a281b2a682a6a28182b332b1ba81b26121b0321061a8a1848193b26161b021b06184608485b391b381b380b3b25353b1b031)) = box27921_4_gram3_run0 := by decide +kernel

private def box27921_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram3_run0.bind (run row27921Orientation.signs 32 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a6))).map Grid.toRows)
private def box27921_4_gram3_run32 : Option (Grid 12) := box27921_4_gram3_run32Rows.map Grid.ofRows
private theorem box27921_4_gram3_run32_eq : (box27921_4_gram3_run0.bind (run row27921Orientation.signs 32 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a6)) = box27921_4_gram3_run32 := by decide +kernel

private def box27921_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram3_run32.bind (run row27921Orientation.signs 4 0x321021b661b3b253))).map Grid.toRows)
private def box27921_4_gram3_run64 : Option (Grid 12) := box27921_4_gram3_run64Rows.map Grid.ofRows
private theorem box27921_4_gram3_run64_eq : (box27921_4_gram3_run32.bind (run row27921Orientation.signs 4 0x321021b661b3b253)) = box27921_4_gram3_run64 := by decide +kernel

private theorem box27921_4_gram3_run : box27921_4_gram1_right.bind (run row27921Orientation.signs 68 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a682b332b1a2812130b2a682b332b1a281b2a682a6a28182b332b1ba81b26121b0321061a8a1848193b26161b021b06184608485b391b381b380b3b25353b1b031) = box27921_4_gram3_run64 :=
  run_from_eq row27921Orientation.signs 32 36 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a682b332b1a2812130b2a682b332b1a281b2a682a6a28182b332b1ba81b26121b0321061a8a1848193b26161b021b06184608485b391b381b380b3b25353b1b031 box27921_4_gram3_run0_eq (run_from_eq row27921Orientation.signs 32 4 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a6 box27921_4_gram3_run32_eq (box27921_4_gram3_run64_eq))

def box27921_4_gram3 : Tree 12 := .close 68 0x321021b661b3b2536152532121303210528785b365b332b15321213063203210b2a632b1a28121303210b2a632b1a281213032105287b2a682a682b332b1a28121303210b2a682a682b332b1a2812130b2a682b332b1a281b2a682a6a28182b332b1ba81b26121b0321061a8a1848193b26161b021b06184608485b391b381b380b3b25353b1b031
private theorem box27921_4_gram3_checked : box27921_4_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27921_4_gram3_run (by decide +kernel)

def box27921_4_gram1 : Tree 12 := .split 4 0x5021215091b881b3 1 11 (66946530975930) box27921_4_gram2 box27921_4_gram3
private theorem box27921_4_gram1_checked : box27921_4_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_4_gram1_run box27921_4_gram1_left_eq box27921_4_gram1_right_eq box27921_4_gram2_checked box27921_4_gram3_checked

private def box27921_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram0_right.bind (run row27921Orientation.signs 16 0xb184b45143b8b184b451b184b4513210b184b4518091547171b591b3b781b481))).map Grid.toRows)
private def box27921_4_gram4_run0 : Option (Grid 12) := box27921_4_gram4_run0Rows.map Grid.ofRows
private theorem box27921_4_gram4_run0_eq : (box27921_4_gram0_right.bind (run row27921Orientation.signs 16 0xb184b45143b8b184b451b184b4513210b184b4518091547171b591b3b781b481)) = box27921_4_gram4_run0 := by decide +kernel

private theorem box27921_4_gram4_run : box27921_4_gram0_right.bind (run row27921Orientation.signs 16 0xb184b45143b8b184b451b184b4513210b184b4518091547171b591b3b781b481) = box27921_4_gram4_run0 :=
  box27921_4_gram4_run0_eq

private def box27921_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram4_run0 0 0 1 11 (128893753368219) false).map Grid.toRows)
private def box27921_4_gram4_left : Option (Grid 12) := box27921_4_gram4_leftRows.map Grid.ofRows
private theorem box27921_4_gram4_left_eq : splitChild? row27921Orientation.signs box27921_4_gram4_run0 0 0 1 11 (128893753368219) false = box27921_4_gram4_left := by decide +kernel

private def box27921_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_4_gram4_run0 0 0 1 11 (128893753368219) true).map Grid.toRows)
private def box27921_4_gram4_right : Option (Grid 12) := box27921_4_gram4_rightRows.map Grid.ofRows
private theorem box27921_4_gram4_right_eq : splitChild? row27921Orientation.signs box27921_4_gram4_run0 0 0 1 11 (128893753368219) true = box27921_4_gram4_right := by decide +kernel

private def box27921_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram4_left.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b460b4ba84a57480b350b1b781a781b4815471b03171b563b471b4a184b06495b385b3b043b78153414031a3b843b881b471b460b4ba84b04354b143b1b451b031))).map Grid.toRows)
private def box27921_4_gram5_run0 : Option (Grid 12) := box27921_4_gram5_run0Rows.map Grid.ofRows
private theorem box27921_4_gram5_run0_eq : (box27921_4_gram4_left.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b460b4ba84a57480b350b1b781a781b4815471b03171b563b471b4a184b06495b385b3b043b78153414031a3b843b881b471b460b4ba84b04354b143b1b451b031)) = box27921_4_gram5_run0 := by decide +kernel

private def box27921_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram5_run0.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b4))).map Grid.toRows)
private def box27921_4_gram5_run32 : Option (Grid 12) := box27921_4_gram5_run32Rows.map Grid.ofRows
private theorem box27921_4_gram5_run32_eq : (box27921_4_gram5_run0.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b4)) = box27921_4_gram5_run32 := by decide +kernel

private def box27921_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram5_run32.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471))).map Grid.toRows)
private def box27921_4_gram5_run64 : Option (Grid 12) := box27921_4_gram5_run64Rows.map Grid.ofRows
private theorem box27921_4_gram5_run64_eq : (box27921_4_gram5_run32.bind (run row27921Orientation.signs 32 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471)) = box27921_4_gram5_run64 := by decide +kernel

private def box27921_4_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram5_run64.bind (run row27921Orientation.signs 6 0x52b6b2536532632032105287))).map Grid.toRows)
private def box27921_4_gram5_run96 : Option (Grid 12) := box27921_4_gram5_run96Rows.map Grid.ofRows
private theorem box27921_4_gram5_run96_eq : (box27921_4_gram5_run64.bind (run row27921Orientation.signs 6 0x52b6b2536532632032105287)) = box27921_4_gram5_run96 := by decide +kernel

private theorem box27921_4_gram5_run : box27921_4_gram4_left.bind (run row27921Orientation.signs 102 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b460b4ba84a57480b350b1b781a781b4815471b03171b563b471b4a184b06495b385b3b043b78153414031a3b843b881b471b460b4ba84b04354b143b1b451b031) = box27921_4_gram5_run96 :=
  run_from_eq row27921Orientation.signs 32 70 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b460b4ba84a57480b350b1b781a781b4815471b03171b563b471b4a184b06495b385b3b043b78153414031a3b843b881b471b460b4ba84b04354b143b1b451b031 box27921_4_gram5_run0_eq (run_from_eq row27921Orientation.signs 32 38 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b4 box27921_4_gram5_run32_eq (run_from_eq row27921Orientation.signs 32 6 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471 box27921_4_gram5_run64_eq (box27921_4_gram5_run96_eq)))

def box27921_4_gram5 : Tree 12 := .close 102 0x52b6b253653263203210528782a632b521b582b321b0a2b6b2a6b253a253a5903250528782a6a574a253a062a7813250528782a671b5a253a5903250528782a6a574a253a062b781a7815471a5903250528782a671b571b4a253a053a0623210528782a6a574a253b781a781547121b0b2a671b571b4a57482b39083a253b781a78154713250a3b971b571b460b4ba84a57480b350b1b781a781b4815471b03171b563b471b4a184b06495b385b3b043b78153414031a3b843b881b471b460b4ba84b04354b143b1b451b031
private theorem box27921_4_gram5_checked : box27921_4_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27921_4_gram5_run (by decide +kernel)

private def box27921_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_4_gram4_right.bind (run row27921Orientation.signs 5 0x51b4b18454b1b481b451))).map Grid.toRows)
private def box27921_4_gram6_run0 : Option (Grid 12) := box27921_4_gram6_run0Rows.map Grid.ofRows
private theorem box27921_4_gram6_run0_eq : (box27921_4_gram4_right.bind (run row27921Orientation.signs 5 0x51b4b18454b1b481b451)) = box27921_4_gram6_run0 := by decide +kernel

private theorem box27921_4_gram6_run : box27921_4_gram4_right.bind (run row27921Orientation.signs 5 0x51b4b18454b1b481b451) = box27921_4_gram6_run0 :=
  box27921_4_gram6_run0_eq

def box27921_4_gram6 : Tree 12 := .close 5 0x51b4b18454b1b481b451
private theorem box27921_4_gram6_checked : box27921_4_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27921_4_gram6_run (by decide +kernel)

def box27921_4_gram4 : Tree 12 := .split 16 0xb184b45143b8b184b451b184b4513210b184b4518091547171b591b3b781b481 1 11 (128893753368219) box27921_4_gram5 box27921_4_gram6
private theorem box27921_4_gram4_checked : box27921_4_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_4_gram4_run box27921_4_gram4_left_eq box27921_4_gram4_right_eq box27921_4_gram5_checked box27921_4_gram6_checked

def box27921_4_gram0 : Tree 12 := .split 6 0x63b864a88593b093b1526152 1 11 (101030988041545) box27921_4_gram1 box27921_4_gram4
private theorem box27921_4_gram0_checked : box27921_4_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_4_start = true :=
  Tree.checkToFrom_split_eq box27921_4_gram0_run box27921_4_gram0_left_eq box27921_4_gram0_right_eq box27921_4_gram1_checked box27921_4_gram4_checked

def box27921_4 : CoherenceTree 12 := .box box27921_4_gram0

theorem box27921_4_checked : box27921_4.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box27921_4_gram0)
    box27921_4_start_eq box27921_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
