module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box21997_9_start : Option (Grid 12) := box21997_9_startRows.map Grid.ofRows
private theorem box21997_9_start_eq : (some (angleStart row21997Pattern row21997Cuts (208590549928640, 208959985835573))) = box21997_9_start := by decide +kernel

private def box21997_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_start.bind (run row21997Orientation.signs 23 0xb132213032107185b2532153213071203210215321303210b295215321303210218595b385b3b093958392832130))).map Grid.toRows)
private def box21997_9_gram0_run0 : Option (Grid 12) := box21997_9_gram0_run0Rows.map Grid.ofRows
private theorem box21997_9_gram0_run0_eq : (box21997_9_start.bind (run row21997Orientation.signs 23 0xb132213032107185b2532153213071203210215321303210b295215321303210218595b385b3b093958392832130)) = box21997_9_gram0_run0 := by decide +kernel

private theorem box21997_9_gram0_run : box21997_9_start.bind (run row21997Orientation.signs 23 0xb132213032107185b2532153213071203210215321303210b295215321303210218595b385b3b093958392832130) = box21997_9_gram0_run0 :=
  box21997_9_gram0_run0_eq

private def box21997_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram0_run0 0 0 1 11 (109396113926857) false).map Grid.toRows)
private def box21997_9_gram0_left : Option (Grid 12) := box21997_9_gram0_leftRows.map Grid.ofRows
private theorem box21997_9_gram0_left_eq : splitChild? row21997Orientation.signs box21997_9_gram0_run0 0 0 1 11 (109396113926857) false = box21997_9_gram0_left := by decide +kernel

private def box21997_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram0_run0 0 0 1 11 (109396113926857) true).map Grid.toRows)
private def box21997_9_gram0_right : Option (Grid 12) := box21997_9_gram0_rightRows.map Grid.ofRows
private theorem box21997_9_gram0_right_eq : splitChild? row21997Orientation.signs box21997_9_gram0_run0 0 0 1 11 (109396113926857) true = box21997_9_gram0_right := by decide +kernel

private def box21997_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram0_left.bind (run row21997Orientation.signs 4 0x10b3b051b0315021))).map Grid.toRows)
private def box21997_9_gram1_run0 : Option (Grid 12) := box21997_9_gram1_run0Rows.map Grid.ofRows
private theorem box21997_9_gram1_run0_eq : (box21997_9_gram0_left.bind (run row21997Orientation.signs 4 0x10b3b051b0315021)) = box21997_9_gram1_run0 := by decide +kernel

private theorem box21997_9_gram1_run : box21997_9_gram0_left.bind (run row21997Orientation.signs 4 0x10b3b051b0315021) = box21997_9_gram1_run0 :=
  box21997_9_gram1_run0_eq

def box21997_9_gram1 : Tree 12 := .close 4 0x10b3b051b0315021
private theorem box21997_9_gram1_checked : box21997_9_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_9_gram1_run (by decide +kernel)

private def box21997_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5))).map Grid.toRows)
private def box21997_9_gram2_run0 : Option (Grid 12) := box21997_9_gram2_run0Rows.map Grid.ofRows
private theorem box21997_9_gram2_run0_eq : (box21997_9_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5)) = box21997_9_gram2_run0 := by decide +kernel

private theorem box21997_9_gram2_run : box21997_9_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5) = box21997_9_gram2_run0 :=
  box21997_9_gram2_run0_eq

private def box21997_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram2_run0 0 0 1 11 (135073477817710) false).map Grid.toRows)
private def box21997_9_gram2_left : Option (Grid 12) := box21997_9_gram2_leftRows.map Grid.ofRows
private theorem box21997_9_gram2_left_eq : splitChild? row21997Orientation.signs box21997_9_gram2_run0 0 0 1 11 (135073477817710) false = box21997_9_gram2_left := by decide +kernel

private def box21997_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram2_run0 0 0 1 11 (135073477817710) true).map Grid.toRows)
private def box21997_9_gram2_right : Option (Grid 12) := box21997_9_gram2_rightRows.map Grid.ofRows
private theorem box21997_9_gram2_right_eq : splitChild? row21997Orientation.signs box21997_9_gram2_run0 0 0 1 11 (135073477817710) true = box21997_9_gram2_right := by decide +kernel

private def box21997_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram2_left.bind (run row21997Orientation.signs 13 0x21303210a09721b5b2537091719032109083709121b580b3b051))).map Grid.toRows)
private def box21997_9_gram3_run0 : Option (Grid 12) := box21997_9_gram3_run0Rows.map Grid.ofRows
private theorem box21997_9_gram3_run0_eq : (box21997_9_gram2_left.bind (run row21997Orientation.signs 13 0x21303210a09721b5b2537091719032109083709121b580b3b051)) = box21997_9_gram3_run0 := by decide +kernel

private theorem box21997_9_gram3_run : box21997_9_gram2_left.bind (run row21997Orientation.signs 13 0x21303210a09721b5b2537091719032109083709121b580b3b051) = box21997_9_gram3_run0 :=
  box21997_9_gram3_run0_eq

private def box21997_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram3_run0 0 0 1 11 (122234795872283) false).map Grid.toRows)
private def box21997_9_gram3_left : Option (Grid 12) := box21997_9_gram3_leftRows.map Grid.ofRows
private theorem box21997_9_gram3_left_eq : splitChild? row21997Orientation.signs box21997_9_gram3_run0 0 0 1 11 (122234795872283) false = box21997_9_gram3_left := by decide +kernel

private def box21997_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram3_run0 0 0 1 11 (122234795872283) true).map Grid.toRows)
private def box21997_9_gram3_right : Option (Grid 12) := box21997_9_gram3_rightRows.map Grid.ofRows
private theorem box21997_9_gram3_right_eq : splitChild? row21997Orientation.signs box21997_9_gram3_run0 0 0 1 11 (122234795872283) true = box21997_9_gram3_right := by decide +kernel

private def box21997_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram3_left.bind (run row21997Orientation.signs 32 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a1908230913081302130321097b873b8a09721b582b390b380b370b360b2b732a091b251b231b031b690b46021303210a19791b521b5738595b385b3b25353b1b05121303210))).map Grid.toRows)
private def box21997_9_gram4_run0 : Option (Grid 12) := box21997_9_gram4_run0Rows.map Grid.ofRows
private theorem box21997_9_gram4_run0_eq : (box21997_9_gram3_left.bind (run row21997Orientation.signs 32 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a1908230913081302130321097b873b8a09721b582b390b380b370b360b2b732a091b251b231b031b690b46021303210a19791b521b5738595b385b3b25353b1b05121303210)) = box21997_9_gram4_run0 := by decide +kernel

private def box21997_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram4_run0.bind (run row21997Orientation.signs 32 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a19082309130))).map Grid.toRows)
private def box21997_9_gram4_run32 : Option (Grid 12) := box21997_9_gram4_run32Rows.map Grid.ofRows
private theorem box21997_9_gram4_run32_eq : (box21997_9_gram4_run0.bind (run row21997Orientation.signs 32 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a19082309130)) = box21997_9_gram4_run32 := by decide +kernel

private def box21997_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram4_run32.bind (run row21997Orientation.signs 19 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690))).map Grid.toRows)
private def box21997_9_gram4_run64 : Option (Grid 12) := box21997_9_gram4_run64Rows.map Grid.ofRows
private theorem box21997_9_gram4_run64_eq : (box21997_9_gram4_run32.bind (run row21997Orientation.signs 19 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690)) = box21997_9_gram4_run64 := by decide +kernel

private theorem box21997_9_gram4_run : box21997_9_gram3_left.bind (run row21997Orientation.signs 83 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a1908230913081302130321097b873b8a09721b582b390b380b370b360b2b732a091b251b231b031b690b46021303210a19791b521b5738595b385b3b25353b1b05121303210) = box21997_9_gram4_run64 :=
  run_from_eq row21997Orientation.signs 32 51 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a1908230913081302130321097b873b8a09721b582b390b380b370b360b2b732a091b251b231b031b690b46021303210a19791b521b5738595b385b3b25353b1b05121303210 box21997_9_gram4_run0_eq (run_from_eq row21997Orientation.signs 32 19 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a19082309130 box21997_9_gram4_run32_eq (box21997_9_gram4_run64_eq))

def box21997_9_gram4 : Tree 12 := .close 83 0x71baa197a1b4b7a49183b462b642b732b132713242b1b4917491b251b231a9b094b0b4a0b690946021307120321097b873b8a097429621b57385718585b392b391b381b370b3908360b27382b732a091b251b2314031532194b043b0b4a0b690a1908230913081302130321097b873b8a09721b582b390b380b370b360b2b732a091b251b231b031b690b46021303210a19791b521b5738595b385b3b25353b1b05121303210
private theorem box21997_9_gram4_checked : box21997_9_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_9_gram4_run (by decide +kernel)

private def box21997_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram3_right.bind (run row21997Orientation.signs 1 0x8410))).map Grid.toRows)
private def box21997_9_gram5_run0 : Option (Grid 12) := box21997_9_gram5_run0Rows.map Grid.ofRows
private theorem box21997_9_gram5_run0_eq : (box21997_9_gram3_right.bind (run row21997Orientation.signs 1 0x8410)) = box21997_9_gram5_run0 := by decide +kernel

private theorem box21997_9_gram5_run : box21997_9_gram3_right.bind (run row21997Orientation.signs 1 0x8410) = box21997_9_gram5_run0 :=
  box21997_9_gram5_run0_eq

private def box21997_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram5_run0 0 0 1 11 (128654136844996) false).map Grid.toRows)
private def box21997_9_gram5_left : Option (Grid 12) := box21997_9_gram5_leftRows.map Grid.ofRows
private theorem box21997_9_gram5_left_eq : splitChild? row21997Orientation.signs box21997_9_gram5_run0 0 0 1 11 (128654136844996) false = box21997_9_gram5_left := by decide +kernel

private def box21997_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram5_run0 0 0 1 11 (128654136844996) true).map Grid.toRows)
private def box21997_9_gram5_right : Option (Grid 12) := box21997_9_gram5_rightRows.map Grid.ofRows
private theorem box21997_9_gram5_right_eq : splitChild? row21997Orientation.signs box21997_9_gram5_run0 0 0 1 11 (128654136844996) true = box21997_9_gram5_right := by decide +kernel

private def box21997_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram5_left.bind (run row21997Orientation.signs 20 0x3210b2532130321021b5b2532130321021b5b253b6902130321021b5908380b3b25353b1b051b031))).map Grid.toRows)
private def box21997_9_gram6_run0 : Option (Grid 12) := box21997_9_gram6_run0Rows.map Grid.ofRows
private theorem box21997_9_gram6_run0_eq : (box21997_9_gram5_left.bind (run row21997Orientation.signs 20 0x3210b2532130321021b5b2532130321021b5b253b6902130321021b5908380b3b25353b1b051b031)) = box21997_9_gram6_run0 := by decide +kernel

private theorem box21997_9_gram6_run : box21997_9_gram5_left.bind (run row21997Orientation.signs 20 0x3210b2532130321021b5b2532130321021b5b253b6902130321021b5908380b3b25353b1b051b031) = box21997_9_gram6_run0 :=
  box21997_9_gram6_run0_eq

private def box21997_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram6_run0 0 0 1 11 (125444466358639) false).map Grid.toRows)
private def box21997_9_gram6_left : Option (Grid 12) := box21997_9_gram6_leftRows.map Grid.ofRows
private theorem box21997_9_gram6_left_eq : splitChild? row21997Orientation.signs box21997_9_gram6_run0 0 0 1 11 (125444466358639) false = box21997_9_gram6_left := by decide +kernel

private def box21997_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_9_gram6_run0 0 0 1 11 (125444466358639) true).map Grid.toRows)
private def box21997_9_gram6_right : Option (Grid 12) := box21997_9_gram6_rightRows.map Grid.ofRows
private theorem box21997_9_gram6_right_eq : splitChild? row21997Orientation.signs box21997_9_gram6_run0 0 0 1 11 (125444466358639) true = box21997_9_gram6_right := by decide +kernel

private def box21997_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram6_left.bind (run row21997Orientation.signs 32 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b69094602130321081b997b8a09721b5738591b390b39083b25360b2b73275327132b691a0917091b031619021303210a19791b521b5738595b385b381b380b3b25353b1b051b031))).map Grid.toRows)
private def box21997_9_gram7_run0 : Option (Grid 12) := box21997_9_gram7_run0Rows.map Grid.ofRows
private theorem box21997_9_gram7_run0_eq : (box21997_9_gram6_left.bind (run row21997Orientation.signs 32 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b69094602130321081b997b8a09721b5738591b390b39083b25360b2b73275327132b691a0917091b031619021303210a19791b521b5738595b385b381b380b3b25353b1b051b031)) = box21997_9_gram7_run0 := by decide +kernel

private def box21997_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram7_run0.bind (run row21997Orientation.signs 32 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b690946021303210))).map Grid.toRows)
private def box21997_9_gram7_run32 : Option (Grid 12) := box21997_9_gram7_run32Rows.map Grid.ofRows
private theorem box21997_9_gram7_run32_eq : (box21997_9_gram7_run0.bind (run row21997Orientation.signs 32 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b690946021303210)) = box21997_9_gram7_run32 := by decide +kernel

private def box21997_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram7_run32.bind (run row21997Orientation.signs 16 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b491))).map Grid.toRows)
private def box21997_9_gram7_run64 : Option (Grid 12) := box21997_9_gram7_run64Rows.map Grid.ofRows
private theorem box21997_9_gram7_run64_eq : (box21997_9_gram7_run32.bind (run row21997Orientation.signs 16 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b491)) = box21997_9_gram7_run64 := by decide +kernel

private theorem box21997_9_gram7_run : box21997_9_gram6_left.bind (run row21997Orientation.signs 80 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b69094602130321081b997b8a09721b5738591b390b39083b25360b2b73275327132b691a0917091b031619021303210a19791b521b5738595b385b381b380b3b25353b1b051b031) = box21997_9_gram7_run64 :=
  run_from_eq row21997Orientation.signs 32 48 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b69094602130321081b997b8a09721b5738591b390b39083b25360b2b73275327132b691a0917091b031619021303210a19791b521b5738595b385b381b380b3b25353b1b051b031 box21997_9_gram7_run0_eq (run_from_eq row21997Orientation.signs 32 16 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b690946021303210 box21997_9_gram7_run32_eq (box21997_9_gram7_run64_eq))

def box21997_9_gram7 : Tree 12 := .close 80 0xa287a875a8b4a5b4a294a86492648472b4629462b64294b154b142b18691b49184917491a9b0a6b0b4a0b6909460a6402130321074baa09742966194a06492b382b3b25360b2b7327532713294b1b4917091a9b0a6b0b4a0b69094602130321081b997b8a09721b5738591b390b39083b25360b2b73275327132b691a0917091b031619021303210a19791b521b5738595b385b381b380b3b25353b1b051b031
private theorem box21997_9_gram7_checked : box21997_9_gram7.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box21997_9_gram7_run (by decide +kernel)

private def box21997_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram6_right.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b170914091b4a0b690946021303210a097b7839083b25360b2a0b1a0917091b69021303210a19721b57385718585b391b381b390b380b3b25360b253b1b051b031))).map Grid.toRows)
private def box21997_9_gram8_run0 : Option (Grid 12) := box21997_9_gram8_run0Rows.map Grid.ofRows
private theorem box21997_9_gram8_run0_eq : (box21997_9_gram6_right.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b170914091b4a0b690946021303210a097b7839083b25360b2a0b1a0917091b69021303210a19721b57385718585b391b381b390b380b3b25360b253b1b051b031)) = box21997_9_gram8_run0 := by decide +kernel

private def box21997_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram8_run0.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b1))).map Grid.toRows)
private def box21997_9_gram8_run32 : Option (Grid 12) := box21997_9_gram8_run32Rows.map Grid.ofRows
private theorem box21997_9_gram8_run32_eq : (box21997_9_gram8_run0.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b1)) = box21997_9_gram8_run32 := by decide +kernel

private def box21997_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram8_run32.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba))).map Grid.toRows)
private def box21997_9_gram8_run64 : Option (Grid 12) := box21997_9_gram8_run64Rows.map Grid.ofRows
private theorem box21997_9_gram8_run64_eq : (box21997_9_gram8_run32.bind (run row21997Orientation.signs 32 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba)) = box21997_9_gram8_run64 := by decide +kernel

private def box21997_9_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram8_run64.bind (run row21997Orientation.signs 9 0x765465727562765275b165b154b1b7a17691))).map Grid.toRows)
private def box21997_9_gram8_run96 : Option (Grid 12) := box21997_9_gram8_run96Rows.map Grid.ofRows
private theorem box21997_9_gram8_run96_eq : (box21997_9_gram8_run64.bind (run row21997Orientation.signs 9 0x765465727562765275b165b154b1b7a17691)) = box21997_9_gram8_run96 := by decide +kernel

private theorem box21997_9_gram8_run : box21997_9_gram6_right.bind (run row21997Orientation.signs 105 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b170914091b4a0b690946021303210a097b7839083b25360b2a0b1a0917091b69021303210a19721b57385718585b391b381b390b380b3b25360b253b1b051b031) = box21997_9_gram8_run96 :=
  run_from_eq row21997Orientation.signs 32 73 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b170914091b4a0b690946021303210a097b7839083b25360b2a0b1a0917091b69021303210a19721b57385718585b391b381b390b380b3b25360b253b1b051b031 box21997_9_gram8_run0_eq (run_from_eq row21997Orientation.signs 32 41 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b1 box21997_9_gram8_run32_eq (run_from_eq row21997Orientation.signs 32 9 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba box21997_9_gram8_run64_eq (box21997_9_gram8_run96_eq)))

def box21997_9_gram8 : Tree 12 := .close 105 0x765465727562765275b165b154b1b7a176917491b7819781b751b6a0b4a0b690a19071906190a960b460a64071a970a9a09761a4a194a09460b24091978194a0b690a690a1907190a9609460b640a64074ba71ba70a9a094a164a06460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a064b25360b24091a6b0b4a0b690b4609460b6403210a097b25360b240b170914091b4a0b690946021303210a097b7839083b25360b2a0b1a0917091b69021303210a19721b57385718585b391b381b390b380b3b25360b253b1b051b031
private theorem box21997_9_gram8_checked : box21997_9_gram8.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box21997_9_gram8_run (by decide +kernel)

def box21997_9_gram6 : Tree 12 := .split 20 0x3210b2532130321021b5b2532130321021b5b253b6902130321021b5908380b3b25353b1b051b031 1 11 (125444466358639) box21997_9_gram7 box21997_9_gram8
private theorem box21997_9_gram6_checked : box21997_9_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box21997_9_gram6_run box21997_9_gram6_left_eq box21997_9_gram6_right_eq box21997_9_gram7_checked box21997_9_gram8_checked

private def box21997_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram5_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_9_gram9_run0 : Option (Grid 12) := box21997_9_gram9_run0Rows.map Grid.ofRows
private theorem box21997_9_gram9_run0_eq : (box21997_9_gram5_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_9_gram9_run0 := by decide +kernel

private theorem box21997_9_gram9_run : box21997_9_gram5_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_9_gram9_run0 :=
  box21997_9_gram9_run0_eq

def box21997_9_gram9 : Tree 12 := .close 1 0xb031
private theorem box21997_9_gram9_checked : box21997_9_gram9.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21997_9_gram9_run (by decide +kernel)

def box21997_9_gram5 : Tree 12 := .split 1 0x8410 1 11 (128654136844996) box21997_9_gram6 box21997_9_gram9
private theorem box21997_9_gram5_checked : box21997_9_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box21997_9_gram5_run box21997_9_gram5_left_eq box21997_9_gram5_right_eq box21997_9_gram6_checked box21997_9_gram9_checked

def box21997_9_gram3 : Tree 12 := .split 13 0x21303210a09721b5b2537091719032109083709121b580b3b051 1 11 (122234795872283) box21997_9_gram4 box21997_9_gram5
private theorem box21997_9_gram3_checked : box21997_9_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_9_gram3_run box21997_9_gram3_left_eq box21997_9_gram3_right_eq box21997_9_gram4_checked box21997_9_gram5_checked

private def box21997_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_9_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_9_gram10_run0 : Option (Grid 12) := box21997_9_gram10_run0Rows.map Grid.ofRows
private theorem box21997_9_gram10_run0_eq : (box21997_9_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_9_gram10_run0 := by decide +kernel

private theorem box21997_9_gram10_run : box21997_9_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_9_gram10_run0 :=
  box21997_9_gram10_run0_eq

def box21997_9_gram10 : Tree 12 := .close 1 0xb031
private theorem box21997_9_gram10_checked : box21997_9_gram10.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_9_gram10_run (by decide +kernel)

def box21997_9_gram2 : Tree 12 := .split 4 0xb0838091502191b5 1 11 (135073477817710) box21997_9_gram3 box21997_9_gram10
private theorem box21997_9_gram2_checked : box21997_9_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_9_gram2_run box21997_9_gram2_left_eq box21997_9_gram2_right_eq box21997_9_gram3_checked box21997_9_gram10_checked

def box21997_9_gram0 : Tree 12 := .split 23 0xb132213032107185b2532153213071203210215321303210b295215321303210218595b385b3b093958392832130 1 11 (109396113926857) box21997_9_gram1 box21997_9_gram2
private theorem box21997_9_gram0_checked : box21997_9_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_9_start = true :=
  Tree.checkToFrom_split_eq box21997_9_gram0_run box21997_9_gram0_left_eq box21997_9_gram0_right_eq box21997_9_gram1_checked box21997_9_gram2_checked

def box21997_9 : CoherenceTree 12 := .box box21997_9_gram0

theorem box21997_9_checked : box21997_9.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21997_9_gram0)
    box21997_9_start_eq box21997_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
