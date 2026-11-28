module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box23072_2_start : Option (Grid 12) := box23072_2_startRows.map Grid.ofRows
private theorem box23072_2_start_eq : (some (angleStart row23072Pattern row23072Cuts (204526754952379, 204896190859312))) = box23072_2_start := by decide +kernel

private def box23072_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_start.bind (run row23072Orientation.signs 15 0x2153213032102153213032107183215373856194a06476a2a06264902130))).map Grid.toRows)
private def box23072_2_gram0_run0 : Option (Grid 12) := box23072_2_gram0_run0Rows.map Grid.ofRows
private theorem box23072_2_gram0_run0_eq : (box23072_2_start.bind (run row23072Orientation.signs 15 0x2153213032102153213032107183215373856194a06476a2a06264902130)) = box23072_2_gram0_run0 := by decide +kernel

private theorem box23072_2_gram0_run : box23072_2_start.bind (run row23072Orientation.signs 15 0x2153213032102153213032107183215373856194a06476a2a06264902130) = box23072_2_gram0_run0 :=
  box23072_2_gram0_run0_eq

private def box23072_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram0_run0 0 0 1 11 (110324860391599) false).map Grid.toRows)
private def box23072_2_gram0_left : Option (Grid 12) := box23072_2_gram0_leftRows.map Grid.ofRows
private theorem box23072_2_gram0_left_eq : splitChild? row23072Orientation.signs box23072_2_gram0_run0 0 0 1 11 (110324860391599) false = box23072_2_gram0_left := by decide +kernel

private def box23072_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram0_run0 0 0 1 11 (110324860391599) true).map Grid.toRows)
private def box23072_2_gram0_right : Option (Grid 12) := box23072_2_gram0_rightRows.map Grid.ofRows
private theorem box23072_2_gram0_right_eq : splitChild? row23072Orientation.signs box23072_2_gram0_run0 0 0 1 11 (110324860391599) true = box23072_2_gram0_right := by decide +kernel

private def box23072_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram0_left.bind (run row23072Orientation.signs 28 0x7532738575327385657275327385753250212130321073858253215375322130321073852153753221303210215321303210215321303210))).map Grid.toRows)
private def box23072_2_gram1_run0 : Option (Grid 12) := box23072_2_gram1_run0Rows.map Grid.ofRows
private theorem box23072_2_gram1_run0_eq : (box23072_2_gram0_left.bind (run row23072Orientation.signs 28 0x7532738575327385657275327385753250212130321073858253215375322130321073852153753221303210215321303210215321303210)) = box23072_2_gram1_run0 := by decide +kernel

private theorem box23072_2_gram1_run : box23072_2_gram0_left.bind (run row23072Orientation.signs 28 0x7532738575327385657275327385753250212130321073858253215375322130321073852153753221303210215321303210215321303210) = box23072_2_gram1_run0 :=
  box23072_2_gram1_run0_eq

private def box23072_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram1_run0 0 0 1 11 (63039195157742) false).map Grid.toRows)
private def box23072_2_gram1_left : Option (Grid 12) := box23072_2_gram1_leftRows.map Grid.ofRows
private theorem box23072_2_gram1_left_eq : splitChild? row23072Orientation.signs box23072_2_gram1_run0 0 0 1 11 (63039195157742) false = box23072_2_gram1_left := by decide +kernel

private def box23072_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram1_run0 0 0 1 11 (63039195157742) true).map Grid.toRows)
private def box23072_2_gram1_right : Option (Grid 12) := box23072_2_gram1_rightRows.map Grid.ofRows
private theorem box23072_2_gram1_right_eq : splitChild? row23072Orientation.signs box23072_2_gram1_run0 0 0 1 11 (63039195157742) true = box23072_2_gram1_right := by decide +kernel

private theorem box23072_2_gram2_run : box23072_2_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_2_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_2_gram1_left

private def box23072_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram1_left 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box23072_2_gram2_left : Option (Grid 12) := box23072_2_gram2_leftRows.map Grid.ofRows
private theorem box23072_2_gram2_left_eq : splitChild? row23072Orientation.signs box23072_2_gram1_left 0 0 0 5 (161737369898638) false = box23072_2_gram2_left := by decide +kernel

private def box23072_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram1_left 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box23072_2_gram2_right : Option (Grid 12) := box23072_2_gram2_rightRows.map Grid.ofRows
private theorem box23072_2_gram2_right_eq : splitChild? row23072Orientation.signs box23072_2_gram1_left 0 0 0 5 (161737369898638) true = box23072_2_gram2_right := by decide +kernel

private def box23072_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram2_left.bind (run row23072Orientation.signs 17 0x81baa1b8a8b7a1646152b781b751a160213032107185715365726152753221505310))).map Grid.toRows)
private def box23072_2_gram3_run0 : Option (Grid 12) := box23072_2_gram3_run0Rows.map Grid.ofRows
private theorem box23072_2_gram3_run0_eq : (box23072_2_gram2_left.bind (run row23072Orientation.signs 17 0x81baa1b8a8b7a1646152b781b751a160213032107185715365726152753221505310)) = box23072_2_gram3_run0 := by decide +kernel

private theorem box23072_2_gram3_run : box23072_2_gram2_left.bind (run row23072Orientation.signs 17 0x81baa1b8a8b7a1646152b781b751a160213032107185715365726152753221505310) = box23072_2_gram3_run0 :=
  box23072_2_gram3_run0_eq

def box23072_2_gram3 : Tree 12 := .close 17 0x81baa1b8a8b7a1646152b781b751a160213032107185715365726152753221505310
private theorem box23072_2_gram3_checked : box23072_2_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_2_gram3_run (by decide +kernel)

private def box23072_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram2_right.bind (run row23072Orientation.signs 3 0x7185b460b051))).map Grid.toRows)
private def box23072_2_gram4_run0 : Option (Grid 12) := box23072_2_gram4_run0Rows.map Grid.ofRows
private theorem box23072_2_gram4_run0_eq : (box23072_2_gram2_right.bind (run row23072Orientation.signs 3 0x7185b460b051)) = box23072_2_gram4_run0 := by decide +kernel

private theorem box23072_2_gram4_run : box23072_2_gram2_right.bind (run row23072Orientation.signs 3 0x7185b460b051) = box23072_2_gram4_run0 :=
  box23072_2_gram4_run0_eq

private def box23072_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram4_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box23072_2_gram4_left : Option (Grid 12) := box23072_2_gram4_leftRows.map Grid.ofRows
private theorem box23072_2_gram4_left_eq : splitChild? row23072Orientation.signs box23072_2_gram4_run0 0 0 1 11 (39396362540814) false = box23072_2_gram4_left := by decide +kernel

private def box23072_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram4_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box23072_2_gram4_right : Option (Grid 12) := box23072_2_gram4_rightRows.map Grid.ofRows
private theorem box23072_2_gram4_right_eq : splitChild? row23072Orientation.signs box23072_2_gram4_run0 0 0 1 11 (39396362540814) true = box23072_2_gram4_right := by decide +kernel

private def box23072_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram4_left.bind (run row23072Orientation.signs 9 0xb4a1b460a1b8a8b781b5a1b4b781b751b051))).map Grid.toRows)
private def box23072_2_gram5_run0 : Option (Grid 12) := box23072_2_gram5_run0Rows.map Grid.ofRows
private theorem box23072_2_gram5_run0_eq : (box23072_2_gram4_left.bind (run row23072Orientation.signs 9 0xb4a1b460a1b8a8b781b5a1b4b781b751b051)) = box23072_2_gram5_run0 := by decide +kernel

private theorem box23072_2_gram5_run : box23072_2_gram4_left.bind (run row23072Orientation.signs 9 0xb4a1b460a1b8a8b781b5a1b4b781b751b051) = box23072_2_gram5_run0 :=
  box23072_2_gram5_run0_eq

def box23072_2_gram5 : Tree 12 := .close 9 0xb4a1b460a1b8a8b781b5a1b4b781b751b051
private theorem box23072_2_gram5_checked : box23072_2_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_2_gram5_run (by decide +kernel)

private def box23072_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram4_right.bind (run row23072Orientation.signs 7 0xa8b1a861a16461b0a16061b5b051))).map Grid.toRows)
private def box23072_2_gram6_run0 : Option (Grid 12) := box23072_2_gram6_run0Rows.map Grid.ofRows
private theorem box23072_2_gram6_run0_eq : (box23072_2_gram4_right.bind (run row23072Orientation.signs 7 0xa8b1a861a16461b0a16061b5b051)) = box23072_2_gram6_run0 := by decide +kernel

private theorem box23072_2_gram6_run : box23072_2_gram4_right.bind (run row23072Orientation.signs 7 0xa8b1a861a16461b0a16061b5b051) = box23072_2_gram6_run0 :=
  box23072_2_gram6_run0_eq

def box23072_2_gram6 : Tree 12 := .close 7 0xa8b1a861a16461b0a16061b5b051
private theorem box23072_2_gram6_checked : box23072_2_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box23072_2_gram6_run (by decide +kernel)

def box23072_2_gram4 : Tree 12 := .split 3 0x7185b460b051 1 11 (39396362540814) box23072_2_gram5 box23072_2_gram6
private theorem box23072_2_gram4_checked : box23072_2_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_2_gram4_run box23072_2_gram4_left_eq box23072_2_gram4_right_eq box23072_2_gram5_checked box23072_2_gram6_checked

def box23072_2_gram2 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box23072_2_gram3 box23072_2_gram4
private theorem box23072_2_gram2_checked : box23072_2_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_2_gram2_run box23072_2_gram2_left_eq box23072_2_gram2_right_eq box23072_2_gram3_checked box23072_2_gram4_checked

private def box23072_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram1_right.bind (run row23072Orientation.signs 32 0xa287a164a5b1a85161b5a164657261b576a26572a28776a2a851a287a5b1a851a164a5b161b5a164657261b576a26572a28776a2a851a287a5b1a861a164a16061b5))).map Grid.toRows)
private def box23072_2_gram7_run0 : Option (Grid 12) := box23072_2_gram7_run0Rows.map Grid.ofRows
private theorem box23072_2_gram7_run0_eq : (box23072_2_gram1_right.bind (run row23072Orientation.signs 32 0xa287a164a5b1a85161b5a164657261b576a26572a28776a2a851a287a5b1a851a164a5b161b5a164657261b576a26572a28776a2a851a287a5b1a861a164a16061b5)) = box23072_2_gram7_run0 := by decide +kernel

private def box23072_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram7_run0.bind (run row23072Orientation.signs 1 0xa287))).map Grid.toRows)
private def box23072_2_gram7_run32 : Option (Grid 12) := box23072_2_gram7_run32Rows.map Grid.ofRows
private theorem box23072_2_gram7_run32_eq : (box23072_2_gram7_run0.bind (run row23072Orientation.signs 1 0xa287)) = box23072_2_gram7_run32 := by decide +kernel

private theorem box23072_2_gram7_run : box23072_2_gram1_right.bind (run row23072Orientation.signs 33 0xa287a164a5b1a85161b5a164657261b576a26572a28776a2a851a287a5b1a851a164a5b161b5a164657261b576a26572a28776a2a851a287a5b1a861a164a16061b5) = box23072_2_gram7_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0xa287a164a5b1a85161b5a164657261b576a26572a28776a2a851a287a5b1a851a164a5b161b5a164657261b576a26572a28776a2a851a287a5b1a861a164a16061b5 box23072_2_gram7_run0_eq (box23072_2_gram7_run32_eq)

private def box23072_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram7_run32 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box23072_2_gram7_left : Option (Grid 12) := box23072_2_gram7_leftRows.map Grid.ofRows
private theorem box23072_2_gram7_left_eq : splitChild? row23072Orientation.signs box23072_2_gram7_run32 0 0 0 5 (161737369898638) false = box23072_2_gram7_left := by decide +kernel

private def box23072_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram7_run32 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box23072_2_gram7_right : Option (Grid 12) := box23072_2_gram7_rightRows.map Grid.ofRows
private theorem box23072_2_gram7_right_eq : splitChild? row23072Orientation.signs box23072_2_gram7_run32 0 0 0 5 (161737369898638) true = box23072_2_gram7_right := by decide +kernel

private def box23072_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram7_left.bind (run row23072Orientation.signs 32 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a18761b573857185a16482537153805376a2657260527532a861b051502161b02150213053203210a28761b57385825376a265727532a851b0518051502121505310))).map Grid.toRows)
private def box23072_2_gram8_run0 : Option (Grid 12) := box23072_2_gram8_run0Rows.map Grid.ofRows
private theorem box23072_2_gram8_run0_eq : (box23072_2_gram7_left.bind (run row23072Orientation.signs 32 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a18761b573857185a16482537153805376a2657260527532a861b051502161b02150213053203210a28761b57385825376a265727532a851b0518051502121505310)) = box23072_2_gram8_run0 := by decide +kernel

private def box23072_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram8_run0.bind (run row23072Orientation.signs 24 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a187))).map Grid.toRows)
private def box23072_2_gram8_run32 : Option (Grid 12) := box23072_2_gram8_run32Rows.map Grid.ofRows
private theorem box23072_2_gram8_run32_eq : (box23072_2_gram8_run0.bind (run row23072Orientation.signs 24 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a187)) = box23072_2_gram8_run32 := by decide +kernel

private theorem box23072_2_gram8_run : box23072_2_gram7_left.bind (run row23072Orientation.signs 56 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a18761b573857185a16482537153805376a2657260527532a861b051502161b02150213053203210a28761b57385825376a265727532a851b0518051502121505310) = box23072_2_gram8_run32 :=
  run_from_eq row23072Orientation.signs 32 24 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a18761b573857185a16482537153805376a2657260527532a861b051502161b02150213053203210a28761b57385825376a265727532a851b0518051502121505310 box23072_2_gram8_run0_eq (box23072_2_gram8_run32_eq)

def box23072_2_gram8 : Tree 12 := .close 56 0x71a881a7a1b571a4a164a573615275327132a8b17461a821a32161b06490a35021508130213053103210a387a287a18761b573857185a16482537153805376a2657260527532a861b051502161b02150213053203210a28761b57385825376a265727532a851b0518051502121505310
private theorem box23072_2_gram8_checked : box23072_2_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_2_gram8_run (by decide +kernel)

private def box23072_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram7_right.bind (run row23072Orientation.signs 4 0xa287a86161b0b051))).map Grid.toRows)
private def box23072_2_gram9_run0 : Option (Grid 12) := box23072_2_gram9_run0Rows.map Grid.ofRows
private theorem box23072_2_gram9_run0_eq : (box23072_2_gram7_right.bind (run row23072Orientation.signs 4 0xa287a86161b0b051)) = box23072_2_gram9_run0 := by decide +kernel

private theorem box23072_2_gram9_run : box23072_2_gram7_right.bind (run row23072Orientation.signs 4 0xa287a86161b0b051) = box23072_2_gram9_run0 :=
  box23072_2_gram9_run0_eq

private def box23072_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram9_run0 0 0 1 11 (86682027774670) false).map Grid.toRows)
private def box23072_2_gram9_left : Option (Grid 12) := box23072_2_gram9_leftRows.map Grid.ofRows
private theorem box23072_2_gram9_left_eq : splitChild? row23072Orientation.signs box23072_2_gram9_run0 0 0 1 11 (86682027774670) false = box23072_2_gram9_left := by decide +kernel

private def box23072_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram9_run0 0 0 1 11 (86682027774670) true).map Grid.toRows)
private def box23072_2_gram9_right : Option (Grid 12) := box23072_2_gram9_rightRows.map Grid.ofRows
private theorem box23072_2_gram9_right_eq : splitChild? row23072Orientation.signs box23072_2_gram9_run0 0 0 1 11 (86682027774670) true = box23072_2_gram9_right := by decide +kernel

private def box23072_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram9_left.bind (run row23072Orientation.signs 10 0xa1b8a164a8b1a85161b5a1646572a5b161b576a2))).map Grid.toRows)
private def box23072_2_gram10_run0 : Option (Grid 12) := box23072_2_gram10_run0Rows.map Grid.ofRows
private theorem box23072_2_gram10_run0_eq : (box23072_2_gram9_left.bind (run row23072Orientation.signs 10 0xa1b8a164a8b1a85161b5a1646572a5b161b576a2)) = box23072_2_gram10_run0 := by decide +kernel

private theorem box23072_2_gram10_run : box23072_2_gram9_left.bind (run row23072Orientation.signs 10 0xa1b8a164a8b1a85161b5a1646572a5b161b576a2) = box23072_2_gram10_run0 :=
  box23072_2_gram10_run0_eq

def box23072_2_gram10 : Tree 12 := .close 10 0xa1b8a164a8b1a85161b5a1646572a5b161b576a2
private theorem box23072_2_gram10_checked : box23072_2_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_2_gram10_run (by decide +kernel)

private def box23072_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram9_right.bind (run row23072Orientation.signs 15 0x85a7a587a875a8b1a5b1a851a587a164a851a58761b5a164a5b1a86161b0))).map Grid.toRows)
private def box23072_2_gram11_run0 : Option (Grid 12) := box23072_2_gram11_run0Rows.map Grid.ofRows
private theorem box23072_2_gram11_run0_eq : (box23072_2_gram9_right.bind (run row23072Orientation.signs 15 0x85a7a587a875a8b1a5b1a851a587a164a851a58761b5a164a5b1a86161b0)) = box23072_2_gram11_run0 := by decide +kernel

private theorem box23072_2_gram11_run : box23072_2_gram9_right.bind (run row23072Orientation.signs 15 0x85a7a587a875a8b1a5b1a851a587a164a851a58761b5a164a5b1a86161b0) = box23072_2_gram11_run0 :=
  box23072_2_gram11_run0_eq

def box23072_2_gram11 : Tree 12 := .close 15 0x85a7a587a875a8b1a5b1a851a587a164a851a58761b5a164a5b1a86161b0
private theorem box23072_2_gram11_checked : box23072_2_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box23072_2_gram11_run (by decide +kernel)

def box23072_2_gram9 : Tree 12 := .split 4 0xa287a86161b0b051 1 11 (86682027774670) box23072_2_gram10 box23072_2_gram11
private theorem box23072_2_gram9_checked : box23072_2_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box23072_2_gram9_run box23072_2_gram9_left_eq box23072_2_gram9_right_eq box23072_2_gram10_checked box23072_2_gram11_checked

def box23072_2_gram7 : Tree 12 := .split 33 0xa287a164a5b1a85161b5a164657261b576a26572a28776a2a851a287a5b1a851a164a5b161b5a164657261b576a26572a28776a2a851a287a5b1a861a164a16061b5 0 5 (161737369898638) box23072_2_gram8 box23072_2_gram9
private theorem box23072_2_gram7_checked : box23072_2_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_2_gram7_run box23072_2_gram7_left_eq box23072_2_gram7_right_eq box23072_2_gram8_checked box23072_2_gram9_checked

def box23072_2_gram1 : Tree 12 := .split 28 0x7532738575327385657275327385753250212130321073858253215375322130321073852153753221303210215321303210215321303210 1 11 (63039195157742) box23072_2_gram2 box23072_2_gram7
private theorem box23072_2_gram1_checked : box23072_2_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_2_gram1_run box23072_2_gram1_left_eq box23072_2_gram1_right_eq box23072_2_gram2_checked box23072_2_gram7_checked

private def box23072_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram0_right.bind (run row23072Orientation.signs 11 0x50212130753232108253215321303210215321303210))).map Grid.toRows)
private def box23072_2_gram12_run0 : Option (Grid 12) := box23072_2_gram12_run0Rows.map Grid.ofRows
private theorem box23072_2_gram12_run0_eq : (box23072_2_gram0_right.bind (run row23072Orientation.signs 11 0x50212130753232108253215321303210215321303210)) = box23072_2_gram12_run0 := by decide +kernel

private theorem box23072_2_gram12_run : box23072_2_gram0_right.bind (run row23072Orientation.signs 11 0x50212130753232108253215321303210215321303210) = box23072_2_gram12_run0 :=
  box23072_2_gram12_run0_eq

private def box23072_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram12_run0 0 0 1 11 (157610525625455) false).map Grid.toRows)
private def box23072_2_gram12_left : Option (Grid 12) := box23072_2_gram12_leftRows.map Grid.ofRows
private theorem box23072_2_gram12_left_eq : splitChild? row23072Orientation.signs box23072_2_gram12_run0 0 0 1 11 (157610525625455) false = box23072_2_gram12_left := by decide +kernel

private def box23072_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram12_run0 0 0 1 11 (157610525625455) true).map Grid.toRows)
private def box23072_2_gram12_right : Option (Grid 12) := box23072_2_gram12_rightRows.map Grid.ofRows
private theorem box23072_2_gram12_right_eq : splitChild? row23072Orientation.signs box23072_2_gram12_run0 0 0 1 11 (157610525625455) true = box23072_2_gram12_right := by decide +kernel

private def box23072_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram12_left.bind (run row23072Orientation.signs 18 0x61b5657276a2a287a86161b5657276a2a287a861a16461b5657254b161b0a16061b5b051))).map Grid.toRows)
private def box23072_2_gram13_run0 : Option (Grid 12) := box23072_2_gram13_run0Rows.map Grid.ofRows
private theorem box23072_2_gram13_run0_eq : (box23072_2_gram12_left.bind (run row23072Orientation.signs 18 0x61b5657276a2a287a86161b5657276a2a287a861a16461b5657254b161b0a16061b5b051)) = box23072_2_gram13_run0 := by decide +kernel

private theorem box23072_2_gram13_run : box23072_2_gram12_left.bind (run row23072Orientation.signs 18 0x61b5657276a2a287a86161b5657276a2a287a861a16461b5657254b161b0a16061b5b051) = box23072_2_gram13_run0 :=
  box23072_2_gram13_run0_eq

private def box23072_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram13_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box23072_2_gram13_left : Option (Grid 12) := box23072_2_gram13_leftRows.map Grid.ofRows
private theorem box23072_2_gram13_left_eq : splitChild? row23072Orientation.signs box23072_2_gram13_run0 0 0 0 5 (161737369898638) false = box23072_2_gram13_left := by decide +kernel

private def box23072_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_2_gram13_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box23072_2_gram13_right : Option (Grid 12) := box23072_2_gram13_rightRows.map Grid.ofRows
private theorem box23072_2_gram13_right_eq : splitChild? row23072Orientation.signs box23072_2_gram13_run0 0 0 0 5 (161737369898638) true = box23072_2_gram13_right := by decide +kernel

private def box23072_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram13_left.bind (run row23072Orientation.signs 26 0xa185a875a573a3727532a5b1a261a32161b0a3602130532063103210a2877385a164a0648253615260527532b051215065405310))).map Grid.toRows)
private def box23072_2_gram14_run0 : Option (Grid 12) := box23072_2_gram14_run0Rows.map Grid.ofRows
private theorem box23072_2_gram14_run0_eq : (box23072_2_gram13_left.bind (run row23072Orientation.signs 26 0xa185a875a573a3727532a5b1a261a32161b0a3602130532063103210a2877385a164a0648253615260527532b051215065405310)) = box23072_2_gram14_run0 := by decide +kernel

private theorem box23072_2_gram14_run : box23072_2_gram13_left.bind (run row23072Orientation.signs 26 0xa185a875a573a3727532a5b1a261a32161b0a3602130532063103210a2877385a164a0648253615260527532b051215065405310) = box23072_2_gram14_run0 :=
  box23072_2_gram14_run0_eq

def box23072_2_gram14 : Tree 12 := .close 26 0xa185a875a573a3727532a5b1a261a32161b0a3602130532063103210a2877385a164a0648253615260527532b051215065405310
private theorem box23072_2_gram14_checked : box23072_2_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_2_gram14_run (by decide +kernel)

private def box23072_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram13_right.bind (run row23072Orientation.signs 32 0xa875a581a871a1b571a4a164a5b1a8517460a587a1b561b576a27532a5b1a86165103210a587a28773857185a164706421537532a86161b02130321061b57385a1642153b05165105310))).map Grid.toRows)
private def box23072_2_gram15_run0 : Option (Grid 12) := box23072_2_gram15_run0Rows.map Grid.ofRows
private theorem box23072_2_gram15_run0_eq : (box23072_2_gram13_right.bind (run row23072Orientation.signs 32 0xa875a581a871a1b571a4a164a5b1a8517460a587a1b561b576a27532a5b1a86165103210a587a28773857185a164706421537532a86161b02130321061b57385a1642153b05165105310)) = box23072_2_gram15_run0 := by decide +kernel

private def box23072_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram15_run0.bind (run row23072Orientation.signs 5 0xa875a581a871a1b571a4))).map Grid.toRows)
private def box23072_2_gram15_run32 : Option (Grid 12) := box23072_2_gram15_run32Rows.map Grid.ofRows
private theorem box23072_2_gram15_run32_eq : (box23072_2_gram15_run0.bind (run row23072Orientation.signs 5 0xa875a581a871a1b571a4)) = box23072_2_gram15_run32 := by decide +kernel

private theorem box23072_2_gram15_run : box23072_2_gram13_right.bind (run row23072Orientation.signs 37 0xa875a581a871a1b571a4a164a5b1a8517460a587a1b561b576a27532a5b1a86165103210a587a28773857185a164706421537532a86161b02130321061b57385a1642153b05165105310) = box23072_2_gram15_run32 :=
  run_from_eq row23072Orientation.signs 32 5 0xa875a581a871a1b571a4a164a5b1a8517460a587a1b561b576a27532a5b1a86165103210a587a28773857185a164706421537532a86161b02130321061b57385a1642153b05165105310 box23072_2_gram15_run0_eq (box23072_2_gram15_run32_eq)

def box23072_2_gram15 : Tree 12 := .close 37 0xa875a581a871a1b571a4a164a5b1a8517460a587a1b561b576a27532a5b1a86165103210a587a28773857185a164706421537532a86161b02130321061b57385a1642153b05165105310
private theorem box23072_2_gram15_checked : box23072_2_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_2_gram15_run (by decide +kernel)

def box23072_2_gram13 : Tree 12 := .split 18 0x61b5657276a2a287a86161b5657276a2a287a861a16461b5657254b161b0a16061b5b051 0 5 (161737369898638) box23072_2_gram14 box23072_2_gram15
private theorem box23072_2_gram13_checked : box23072_2_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box23072_2_gram13_run box23072_2_gram13_left_eq box23072_2_gram13_right_eq box23072_2_gram14_checked box23072_2_gram15_checked

private def box23072_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_2_gram12_right.bind (run row23072Orientation.signs 8 0x64707460764074bab460b753b351b051))).map Grid.toRows)
private def box23072_2_gram16_run0 : Option (Grid 12) := box23072_2_gram16_run0Rows.map Grid.ofRows
private theorem box23072_2_gram16_run0_eq : (box23072_2_gram12_right.bind (run row23072Orientation.signs 8 0x64707460764074bab460b753b351b051)) = box23072_2_gram16_run0 := by decide +kernel

private theorem box23072_2_gram16_run : box23072_2_gram12_right.bind (run row23072Orientation.signs 8 0x64707460764074bab460b753b351b051) = box23072_2_gram16_run0 :=
  box23072_2_gram16_run0_eq

def box23072_2_gram16 : Tree 12 := .close 8 0x64707460764074bab460b753b351b051
private theorem box23072_2_gram16_checked : box23072_2_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box23072_2_gram16_run (by decide +kernel)

def box23072_2_gram12 : Tree 12 := .split 11 0x50212130753232108253215321303210215321303210 1 11 (157610525625455) box23072_2_gram13 box23072_2_gram16
private theorem box23072_2_gram12_checked : box23072_2_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_2_gram12_run box23072_2_gram12_left_eq box23072_2_gram12_right_eq box23072_2_gram13_checked box23072_2_gram16_checked

def box23072_2_gram0 : Tree 12 := .split 15 0x2153213032102153213032107183215373856194a06476a2a06264902130 1 11 (110324860391599) box23072_2_gram1 box23072_2_gram12
private theorem box23072_2_gram0_checked : box23072_2_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_2_start = true :=
  Tree.checkToFrom_split_eq box23072_2_gram0_run box23072_2_gram0_left_eq box23072_2_gram0_right_eq box23072_2_gram1_checked box23072_2_gram12_checked

def box23072_2 : CoherenceTree 12 := .box box23072_2_gram0

theorem box23072_2_checked : box23072_2.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23072_2_gram0)
    box23072_2_start_eq box23072_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
