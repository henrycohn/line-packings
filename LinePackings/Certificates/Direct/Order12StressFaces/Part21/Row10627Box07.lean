module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10627_7_start : Option (Grid 12) := box10627_7_startRows.map Grid.ofRows
private theorem box10627_7_start_eq : (some (angleStart row10627Pattern row10627Cuts (207112806300908, 207482242207841))) = box10627_7_start := by decide +kernel

private def box10627_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_start.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a052403186a043802130431085b6a2b5ba856052403186a05062a05260524380431085baa2b5ba855062605240314380a08350626052))).map Grid.toRows)
private def box10627_7_gram0_run0 : Option (Grid 12) := box10627_7_gram0_run0Rows.map Grid.ofRows
private theorem box10627_7_gram0_run0_eq : (box10627_7_start.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a052403186a043802130431085b6a2b5ba856052403186a05062a05260524380431085baa2b5ba855062605240314380a08350626052)) = box10627_7_gram0_run0 := by decide +kernel

private def box10627_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram0_run0.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310))).map Grid.toRows)
private def box10627_7_gram0_run32 : Option (Grid 12) := box10627_7_gram0_run32Rows.map Grid.ofRows
private theorem box10627_7_gram0_run32_eq : (box10627_7_gram0_run0.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310)) = box10627_7_gram0_run32 := by decide +kernel

private def box10627_7_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram0_run32.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0))).map Grid.toRows)
private def box10627_7_gram0_run64 : Option (Grid 12) := box10627_7_gram0_run64Rows.map Grid.ofRows
private theorem box10627_7_gram0_run64_eq : (box10627_7_gram0_run32.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0)) = box10627_7_gram0_run64 := by decide +kernel

private def box10627_7_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram0_run64.bind (run row10627Orientation.signs 8 0x85b686b5a2b5ba85a052403186a04380))).map Grid.toRows)
private def box10627_7_gram0_run96 : Option (Grid 12) := box10627_7_gram0_run96Rows.map Grid.ofRows
private theorem box10627_7_gram0_run96_eq : (box10627_7_gram0_run64.bind (run row10627Orientation.signs 8 0x85b686b5a2b5ba85a052403186a04380)) = box10627_7_gram0_run96 := by decide +kernel

private theorem box10627_7_gram0_run : box10627_7_start.bind (run row10627Orientation.signs 104 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a052403186a043802130431085b6a2b5ba856052403186a05062a05260524380431085baa2b5ba855062605240314380a08350626052) = box10627_7_gram0_run96 :=
  run_from_eq row10627Orientation.signs 32 72 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a052403186a043802130431085b6a2b5ba856052403186a05062a05260524380431085baa2b5ba855062605240314380a08350626052 box10627_7_gram0_run0_eq (run_from_eq row10627Orientation.signs 32 40 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310 box10627_7_gram0_run32_eq (run_from_eq row10627Orientation.signs 32 8 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0 box10627_7_gram0_run64_eq (box10627_7_gram0_run96_eq)))

private def box10627_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram0_run96 0 0 4 5 (115399824534877) false).map Grid.toRows)
private def box10627_7_gram0_left : Option (Grid 12) := box10627_7_gram0_leftRows.map Grid.ofRows
private theorem box10627_7_gram0_left_eq : splitChild? row10627Orientation.signs box10627_7_gram0_run96 0 0 4 5 (115399824534877) false = box10627_7_gram0_left := by decide +kernel

private def box10627_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram0_run96 0 0 4 5 (115399824534877) true).map Grid.toRows)
private def box10627_7_gram0_right : Option (Grid 12) := box10627_7_gram0_rightRows.map Grid.ofRows
private theorem box10627_7_gram0_right_eq : splitChild? row10627Orientation.signs box10627_7_gram0_run96 0 0 4 5 (115399824534877) true = box10627_7_gram0_right := by decide +kernel

private def box10627_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram0_left.bind (run row10627Orientation.signs 32 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0))).map Grid.toRows)
private def box10627_7_gram1_run0 : Option (Grid 12) := box10627_7_gram1_run0Rows.map Grid.ofRows
private theorem box10627_7_gram1_run0_eq : (box10627_7_gram0_left.bind (run row10627Orientation.signs 32 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0)) = box10627_7_gram1_run0 := by decide +kernel

private def box10627_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram1_run0.bind (run row10627Orientation.signs 32 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85))).map Grid.toRows)
private def box10627_7_gram1_run32 : Option (Grid 12) := box10627_7_gram1_run32Rows.map Grid.ofRows
private theorem box10627_7_gram1_run32_eq : (box10627_7_gram1_run0.bind (run row10627Orientation.signs 32 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85)) = box10627_7_gram1_run32 := by decide +kernel

private def box10627_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram1_run32.bind (run row10627Orientation.signs 18 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a0))).map Grid.toRows)
private def box10627_7_gram1_run64 : Option (Grid 12) := box10627_7_gram1_run64Rows.map Grid.ofRows
private theorem box10627_7_gram1_run64_eq : (box10627_7_gram1_run32.bind (run row10627Orientation.signs 18 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a0)) = box10627_7_gram1_run64 := by decide +kernel

private theorem box10627_7_gram1_run : box10627_7_gram0_left.bind (run row10627Orientation.signs 82 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0) = box10627_7_gram1_run64 :=
  run_from_eq row10627Orientation.signs 32 50 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0 box10627_7_gram1_run0_eq (run_from_eq row10627Orientation.signs 32 18 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85 box10627_7_gram1_run32_eq (box10627_7_gram1_run64_eq))

private def box10627_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram1_run64 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box10627_7_gram1_left : Option (Grid 12) := box10627_7_gram1_leftRows.map Grid.ofRows
private theorem box10627_7_gram1_left_eq : splitChild? row10627Orientation.signs box10627_7_gram1_run64 0 0 4 6 (-115399824534878) false = box10627_7_gram1_left := by decide +kernel

private def box10627_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram1_run64 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box10627_7_gram1_right : Option (Grid 12) := box10627_7_gram1_rightRows.map Grid.ofRows
private theorem box10627_7_gram1_right_eq : splitChild? row10627Orientation.signs box10627_7_gram1_run64 0 0 4 6 (-115399824534878) true = box10627_7_gram1_right := by decide +kernel

private def box10627_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram1_left.bind (run row10627Orientation.signs 32 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605260a885b686b5a2b5ba855062a05260a885b686b5a2b5ba85a05285b686b5a2b5ba8585b686b585b686b585b686b586a440314310))).map Grid.toRows)
private def box10627_7_gram2_run0 : Option (Grid 12) := box10627_7_gram2_run0Rows.map Grid.ofRows
private theorem box10627_7_gram2_run0_eq : (box10627_7_gram1_left.bind (run row10627Orientation.signs 32 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605260a885b686b5a2b5ba855062a05260a885b686b5a2b5ba85a05285b686b5a2b5ba8585b686b585b686b585b686b586a440314310)) = box10627_7_gram2_run0 := by decide +kernel

private def box10627_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram2_run0.bind (run row10627Orientation.signs 32 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b6))).map Grid.toRows)
private def box10627_7_gram2_run32 : Option (Grid 12) := box10627_7_gram2_run32Rows.map Grid.ofRows
private theorem box10627_7_gram2_run32_eq : (box10627_7_gram2_run0.bind (run row10627Orientation.signs 32 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b6)) = box10627_7_gram2_run32 := by decide +kernel

private def box10627_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram2_run32.bind (run row10627Orientation.signs 13 0x85b640a6a086508686b5506260528650854060a885b686b55062))).map Grid.toRows)
private def box10627_7_gram2_run64 : Option (Grid 12) := box10627_7_gram2_run64Rows.map Grid.ofRows
private theorem box10627_7_gram2_run64_eq : (box10627_7_gram2_run32.bind (run row10627Orientation.signs 13 0x85b640a6a086508686b5506260528650854060a885b686b55062)) = box10627_7_gram2_run64 := by decide +kernel

private theorem box10627_7_gram2_run : box10627_7_gram1_left.bind (run row10627Orientation.signs 77 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605260a885b686b5a2b5ba855062a05260a885b686b5a2b5ba85a05285b686b5a2b5ba8585b686b585b686b585b686b586a440314310) = box10627_7_gram2_run64 :=
  run_from_eq row10627Orientation.signs 32 45 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605260a885b686b5a2b5ba855062a05260a885b686b5a2b5ba85a05285b686b5a2b5ba8585b686b585b686b585b686b586a440314310 box10627_7_gram2_run0_eq (run_from_eq row10627Orientation.signs 32 13 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b6 box10627_7_gram2_run32_eq (box10627_7_gram2_run64_eq))

private def box10627_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram2_run64 0 0 4 5 (69358615698395) false).map Grid.toRows)
private def box10627_7_gram2_left : Option (Grid 12) := box10627_7_gram2_leftRows.map Grid.ofRows
private theorem box10627_7_gram2_left_eq : splitChild? row10627Orientation.signs box10627_7_gram2_run64 0 0 4 5 (69358615698395) false = box10627_7_gram2_left := by decide +kernel

private def box10627_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_7_gram2_run64 0 0 4 5 (69358615698395) true).map Grid.toRows)
private def box10627_7_gram2_right : Option (Grid 12) := box10627_7_gram2_rightRows.map Grid.ofRows
private theorem box10627_7_gram2_right_eq : splitChild? row10627Orientation.signs box10627_7_gram2_run64 0 0 4 5 (69358615698395) true = box10627_7_gram2_right := by decide +kernel

private def box10627_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram2_left.bind (run row10627Orientation.signs 1 0x8540))).map Grid.toRows)
private def box10627_7_gram3_run0 : Option (Grid 12) := box10627_7_gram3_run0Rows.map Grid.ofRows
private theorem box10627_7_gram3_run0_eq : (box10627_7_gram2_left.bind (run row10627Orientation.signs 1 0x8540)) = box10627_7_gram3_run0 := by decide +kernel

private theorem box10627_7_gram3_run : box10627_7_gram2_left.bind (run row10627Orientation.signs 1 0x8540) = box10627_7_gram3_run0 :=
  box10627_7_gram3_run0_eq

def box10627_7_gram3 : Tree 12 := .close 1 0x8540
private theorem box10627_7_gram3_checked : box10627_7_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box10627_7_gram3_run (by decide +kernel)

private def box10627_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram2_right.bind (run row10627Orientation.signs 2 0x86508540))).map Grid.toRows)
private def box10627_7_gram4_run0 : Option (Grid 12) := box10627_7_gram4_run0Rows.map Grid.ofRows
private theorem box10627_7_gram4_run0_eq : (box10627_7_gram2_right.bind (run row10627Orientation.signs 2 0x86508540)) = box10627_7_gram4_run0 := by decide +kernel

private theorem box10627_7_gram4_run : box10627_7_gram2_right.bind (run row10627Orientation.signs 2 0x86508540) = box10627_7_gram4_run0 :=
  box10627_7_gram4_run0_eq

def box10627_7_gram4 : Tree 12 := .close 2 0x86508540
private theorem box10627_7_gram4_checked : box10627_7_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box10627_7_gram4_run (by decide +kernel)

def box10627_7_gram2 : Tree 12 := .split 77 0x85b640a6a086508686b5506260528650854060a885b686b55062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a052605260a885b686b5a2b5ba855062a05260a885b686b5a2b5ba85a05285b686b5a2b5ba8585b686b585b686b585b686b586a440314310 4 5 (69358615698395) box10627_7_gram3 box10627_7_gram4
private theorem box10627_7_gram2_checked : box10627_7_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box10627_7_gram2_run box10627_7_gram2_left_eq box10627_7_gram2_right_eq box10627_7_gram3_checked box10627_7_gram4_checked

private def box10627_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram1_right.bind (run row10627Orientation.signs 10 0x408686b560528540506260a885b686b585b68640))).map Grid.toRows)
private def box10627_7_gram5_run0 : Option (Grid 12) := box10627_7_gram5_run0Rows.map Grid.ofRows
private theorem box10627_7_gram5_run0_eq : (box10627_7_gram1_right.bind (run row10627Orientation.signs 10 0x408686b560528540506260a885b686b585b68640)) = box10627_7_gram5_run0 := by decide +kernel

private theorem box10627_7_gram5_run : box10627_7_gram1_right.bind (run row10627Orientation.signs 10 0x408686b560528540506260a885b686b585b68640) = box10627_7_gram5_run0 :=
  box10627_7_gram5_run0_eq

def box10627_7_gram5 : Tree 12 := .close 10 0x408686b560528540506260a885b686b585b68640
private theorem box10627_7_gram5_checked : box10627_7_gram5.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box10627_7_gram5_run (by decide +kernel)

def box10627_7_gram1 : Tree 12 := .split 82 0x85b686b586a0438085b686b5a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0 4 6 (-115399824534878) box10627_7_gram2 box10627_7_gram5
private theorem box10627_7_gram1_checked : box10627_7_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10627_7_gram1_run box10627_7_gram1_left_eq box10627_7_gram1_right_eq box10627_7_gram2_checked box10627_7_gram5_checked

private def box10627_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_7_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210))).map Grid.toRows)
private def box10627_7_gram6_run0 : Option (Grid 12) := box10627_7_gram6_run0Rows.map Grid.ofRows
private theorem box10627_7_gram6_run0_eq : (box10627_7_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210)) = box10627_7_gram6_run0 := by decide +kernel

private theorem box10627_7_gram6_run : box10627_7_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210) = box10627_7_gram6_run0 :=
  box10627_7_gram6_run0_eq

def box10627_7_gram6 : Tree 12 := .close 7 0x8143432042a54031438043104210
private theorem box10627_7_gram6_checked : box10627_7_gram6.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box10627_7_gram6_run (by decide +kernel)

def box10627_7_gram0 : Tree 12 := .split 104 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a085b6a2b5ba855062a05286a0438021304310321085b6a2b5ba85a0526052403186a0438021304310321085b6a2b5ba855062a0526052403186a0438021304310321085b6a2b5ba855062a052403186a043802130431085b6a2b5ba856052403186a05062a05260524380431085baa2b5ba855062605240314380a08350626052 4 5 (115399824534877) box10627_7_gram1 box10627_7_gram6
private theorem box10627_7_gram0_checked : box10627_7_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_7_start = true :=
  Tree.checkToFrom_split_eq box10627_7_gram0_run box10627_7_gram0_left_eq box10627_7_gram0_right_eq box10627_7_gram1_checked box10627_7_gram6_checked

def box10627_7 : CoherenceTree 12 := .box box10627_7_gram0

theorem box10627_7_checked : box10627_7.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10627_7_gram0)
    box10627_7_start_eq box10627_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
