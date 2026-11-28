module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21997_7_start : Option (Grid 12) := box21997_7_startRows.map Grid.ofRows
private theorem box21997_7_start_eq : (some (angleStart row21997Pattern row21997Cuts (207851678114774, 208221114021707))) = box21997_7_start := by decide +kernel

private def box21997_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_start.bind (run row21997Orientation.signs 12 0x2153715221303210b295718595b3b0939583215321303210))).map Grid.toRows)
private def box21997_7_gram0_run0 : Option (Grid 12) := box21997_7_gram0_run0Rows.map Grid.ofRows
private theorem box21997_7_gram0_run0_eq : (box21997_7_start.bind (run row21997Orientation.signs 12 0x2153715221303210b295718595b3b0939583215321303210)) = box21997_7_gram0_run0 := by decide +kernel

private theorem box21997_7_gram0_run : box21997_7_start.bind (run row21997Orientation.signs 12 0x2153715221303210b295718595b3b0939583215321303210) = box21997_7_gram0_run0 :=
  box21997_7_gram0_run0_eq

private def box21997_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram0_run0 0 0 1 11 (113958498727588) false).map Grid.toRows)
private def box21997_7_gram0_left : Option (Grid 12) := box21997_7_gram0_leftRows.map Grid.ofRows
private theorem box21997_7_gram0_left_eq : splitChild? row21997Orientation.signs box21997_7_gram0_run0 0 0 1 11 (113958498727588) false = box21997_7_gram0_left := by decide +kernel

private def box21997_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram0_run0 0 0 1 11 (113958498727588) true).map Grid.toRows)
private def box21997_7_gram0_right : Option (Grid 12) := box21997_7_gram0_rightRows.map Grid.ofRows
private theorem box21997_7_gram0_right_eq : splitChild? row21997Orientation.signs box21997_7_gram0_run0 0 0 1 11 (113958498727588) true = box21997_7_gram0_right := by decide +kernel

private def box21997_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210))).map Grid.toRows)
private def box21997_7_gram1_run0 : Option (Grid 12) := box21997_7_gram1_run0Rows.map Grid.ofRows
private theorem box21997_7_gram1_run0_eq : (box21997_7_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210)) = box21997_7_gram1_run0 := by decide +kernel

private theorem box21997_7_gram1_run : box21997_7_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210) = box21997_7_gram1_run0 :=
  box21997_7_gram1_run0_eq

def box21997_7_gram1 : Tree 12 := .close 7 0xb2312130321021b5b25321303210
private theorem box21997_7_gram1_checked : box21997_7_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_7_gram1_run (by decide +kernel)

private def box21997_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram0_right.bind (run row21997Orientation.signs 3 0xb083809191b5))).map Grid.toRows)
private def box21997_7_gram2_run0 : Option (Grid 12) := box21997_7_gram2_run0Rows.map Grid.ofRows
private theorem box21997_7_gram2_run0_eq : (box21997_7_gram0_right.bind (run row21997Orientation.signs 3 0xb083809191b5)) = box21997_7_gram2_run0 := by decide +kernel

private theorem box21997_7_gram2_run : box21997_7_gram0_right.bind (run row21997Orientation.signs 3 0xb083809191b5) = box21997_7_gram2_run0 :=
  box21997_7_gram2_run0_eq

private def box21997_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram2_run0 0 0 1 11 (138741188247922) false).map Grid.toRows)
private def box21997_7_gram2_left : Option (Grid 12) := box21997_7_gram2_leftRows.map Grid.ofRows
private theorem box21997_7_gram2_left_eq : splitChild? row21997Orientation.signs box21997_7_gram2_run0 0 0 1 11 (138741188247922) false = box21997_7_gram2_left := by decide +kernel

private def box21997_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram2_run0 0 0 1 11 (138741188247922) true).map Grid.toRows)
private def box21997_7_gram2_right : Option (Grid 12) := box21997_7_gram2_rightRows.map Grid.ofRows
private theorem box21997_7_gram2_right_eq : splitChild? row21997Orientation.signs box21997_7_gram2_run0 0 0 1 11 (138741188247922) true = box21997_7_gram2_right := by decide +kernel

private def box21997_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram2_left.bind (run row21997Orientation.signs 12 0x21b5b2532130321021b5a097b25370917190213032107091))).map Grid.toRows)
private def box21997_7_gram3_run0 : Option (Grid 12) := box21997_7_gram3_run0Rows.map Grid.ofRows
private theorem box21997_7_gram3_run0_eq : (box21997_7_gram2_left.bind (run row21997Orientation.signs 12 0x21b5b2532130321021b5a097b25370917190213032107091)) = box21997_7_gram3_run0 := by decide +kernel

private theorem box21997_7_gram3_run : box21997_7_gram2_left.bind (run row21997Orientation.signs 12 0x21b5b2532130321021b5a097b25370917190213032107091) = box21997_7_gram3_run0 :=
  box21997_7_gram3_run0_eq

private def box21997_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram3_run0 0 0 1 11 (126349843487755) false).map Grid.toRows)
private def box21997_7_gram3_left : Option (Grid 12) := box21997_7_gram3_leftRows.map Grid.ofRows
private theorem box21997_7_gram3_left_eq : splitChild? row21997Orientation.signs box21997_7_gram3_run0 0 0 1 11 (126349843487755) false = box21997_7_gram3_left := by decide +kernel

private def box21997_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram3_run0 0 0 1 11 (126349843487755) true).map Grid.toRows)
private def box21997_7_gram3_right : Option (Grid 12) := box21997_7_gram3_rightRows.map Grid.ofRows
private theorem box21997_7_gram3_right_eq : splitChild? row21997Orientation.signs box21997_7_gram3_run0 0 0 1 11 (126349843487755) true = box21997_7_gram3_right := by decide +kernel

private def box21997_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram3_left.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0b4a0b690b490a1907190913081302130321073b8a09721b590b380b3b253b732a091b03121303210a19791b521b5738595b385b3b25353b1b051502121303210))).map Grid.toRows)
private def box21997_7_gram4_run0 : Option (Grid 12) := box21997_7_gram4_run0Rows.map Grid.ofRows
private theorem box21997_7_gram4_run0_eq : (box21997_7_gram3_left.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0b4a0b690b490a1907190913081302130321073b8a09721b590b380b3b253b732a091b03121303210a19791b521b5738595b385b3b25353b1b051502121303210)) = box21997_7_gram4_run0 := by decide +kernel

private def box21997_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram4_run0.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0))).map Grid.toRows)
private def box21997_7_gram4_run32 : Option (Grid 12) := box21997_7_gram4_run32Rows.map Grid.ofRows
private theorem box21997_7_gram4_run32_eq : (box21997_7_gram4_run0.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0)) = box21997_7_gram4_run32 := by decide +kernel

private def box21997_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram4_run32.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b491))).map Grid.toRows)
private def box21997_7_gram4_run64 : Option (Grid 12) := box21997_7_gram4_run64Rows.map Grid.ofRows
private theorem box21997_7_gram4_run64_eq : (box21997_7_gram4_run32.bind (run row21997Orientation.signs 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b491)) = box21997_7_gram4_run64 := by decide +kernel

private theorem box21997_7_gram4_run : box21997_7_gram3_left.bind (run row21997Orientation.signs 96 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0b4a0b690b490a1907190913081302130321073b8a09721b590b380b3b253b732a091b03121303210a19791b521b5738595b385b3b25353b1b051502121303210) = box21997_7_gram4_run64 :=
  run_from_eq row21997Orientation.signs 32 64 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0b4a0b690b490a1907190913081302130321073b8a09721b590b380b3b253b732a091b03121303210a19791b521b5738595b385b3b25353b1b051502121303210 box21997_7_gram4_run0_eq (run_from_eq row21997Orientation.signs 32 32 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0 box21997_7_gram4_run32_eq (box21997_7_gram4_run64_eq))

def box21997_7_gram4 : Tree 12 := .close 96 0xb06460727642704242b176919781b4a0b69071906190b4602130321074ba71baa197a097429621b5a1b4a0b461a4a164a06492b39183b25361b260b2b732b49170919781b2514031a9b0a6b094b043b0b4a0b69071909460b6402130321097b873b8a197a09721b5718591b381b390837083b25360b2b732a091b251403143b0b4a0b690b490a1907190913081302130321073b8a09721b590b380b3b253b732a091b03121303210a19791b521b5738595b385b3b25353b1b051502121303210
private theorem box21997_7_gram4_checked : box21997_7_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_7_gram4_run (by decide +kernel)

private def box21997_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram3_right.bind (run row21997Orientation.signs 19 0x3210a097a09170912130321090838410a19791b521b580b3b25353b1b051b031502121303210))).map Grid.toRows)
private def box21997_7_gram5_run0 : Option (Grid 12) := box21997_7_gram5_run0Rows.map Grid.ofRows
private theorem box21997_7_gram5_run0_eq : (box21997_7_gram3_right.bind (run row21997Orientation.signs 19 0x3210a097a09170912130321090838410a19791b521b580b3b25353b1b051b031502121303210)) = box21997_7_gram5_run0 := by decide +kernel

private theorem box21997_7_gram5_run : box21997_7_gram3_right.bind (run row21997Orientation.signs 19 0x3210a097a09170912130321090838410a19791b521b580b3b25353b1b051b031502121303210) = box21997_7_gram5_run0 :=
  box21997_7_gram5_run0_eq

private def box21997_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram5_run0 0 0 1 11 (132545515867838) false).map Grid.toRows)
private def box21997_7_gram5_left : Option (Grid 12) := box21997_7_gram5_leftRows.map Grid.ofRows
private theorem box21997_7_gram5_left_eq : splitChild? row21997Orientation.signs box21997_7_gram5_run0 0 0 1 11 (132545515867838) false = box21997_7_gram5_left := by decide +kernel

private def box21997_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_7_gram5_run0 0 0 1 11 (132545515867838) true).map Grid.toRows)
private def box21997_7_gram5_right : Option (Grid 12) := box21997_7_gram5_rightRows.map Grid.ofRows
private theorem box21997_7_gram5_right_eq : splitChild? row21997Orientation.signs box21997_7_gram5_run0 0 0 1 11 (132545515867838) true = box21997_7_gram5_right := by decide +kernel

private def box21997_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram5_left.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091b4a0b690b64021303210a09721b59083b25360b240b1a0917091b4a0b690a1902130321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690))).map Grid.toRows)
private def box21997_7_gram6_run0 : Option (Grid 12) := box21997_7_gram6_run0Rows.map Grid.ofRows
private theorem box21997_7_gram6_run0_eq : (box21997_7_gram5_left.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091b4a0b690b64021303210a09721b59083b25360b240b1a0917091b4a0b690a1902130321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690)) = box21997_7_gram6_run0 := by decide +kernel

private def box21997_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram6_run0.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091))).map Grid.toRows)
private def box21997_7_gram6_run32 : Option (Grid 12) := box21997_7_gram6_run32Rows.map Grid.ofRows
private theorem box21997_7_gram6_run32_eq : (box21997_7_gram6_run0.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091)) = box21997_7_gram6_run32 := by decide +kernel

private def box21997_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram6_run32.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0))).map Grid.toRows)
private def box21997_7_gram6_run64 : Option (Grid 12) := box21997_7_gram6_run64Rows.map Grid.ofRows
private theorem box21997_7_gram6_run64_eq : (box21997_7_gram6_run32.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0)) = box21997_7_gram6_run64 := by decide +kernel

private def box21997_7_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram6_run64.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a097))).map Grid.toRows)
private def box21997_7_gram6_run96 : Option (Grid 12) := box21997_7_gram6_run96Rows.map Grid.ofRows
private theorem box21997_7_gram6_run96_eq : (box21997_7_gram6_run64.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a097)) = box21997_7_gram6_run96 := by decide +kernel

private def box21997_7_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram6_run96.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b460))).map Grid.toRows)
private def box21997_7_gram6_run128 : Option (Grid 12) := box21997_7_gram6_run128Rows.map Grid.ofRows
private theorem box21997_7_gram6_run128_eq : (box21997_7_gram6_run96.bind (run row21997Orientation.signs 32 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b460)) = box21997_7_gram6_run128 := by decide +kernel

private def box21997_7_gram6_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram6_run128.bind (run row21997Orientation.signs 19 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190))).map Grid.toRows)
private def box21997_7_gram6_run160 : Option (Grid 12) := box21997_7_gram6_run160Rows.map Grid.ofRows
private theorem box21997_7_gram6_run160_eq : (box21997_7_gram6_run128.bind (run row21997Orientation.signs 19 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190)) = box21997_7_gram6_run160 := by decide +kernel

private theorem box21997_7_gram6_run : box21997_7_gram5_left.bind (run row21997Orientation.signs 179 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091b4a0b690b64021303210a09721b59083b25360b240b1a0917091b4a0b690a1902130321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690) = box21997_7_gram6_run160 :=
  run_from_eq row21997Orientation.signs 32 147 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091b4a0b690b64021303210a09721b59083b25360b240b1a0917091b4a0b690a1902130321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690 box21997_7_gram6_run0_eq (run_from_eq row21997Orientation.signs 32 115 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091 box21997_7_gram6_run32_eq (run_from_eq row21997Orientation.signs 32 83 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0 box21997_7_gram6_run64_eq (run_from_eq row21997Orientation.signs 32 51 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a097 box21997_7_gram6_run96_eq (run_from_eq row21997Orientation.signs 32 19 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b460 box21997_7_gram6_run128_eq (box21997_7_gram6_run160_eq)))))

def box21997_7_gram6 : Tree 12 := .close 179 0x84a774a57485a8758475a8b37562a532a5b154b1a3b1a2b1769184919781a3b0b4a0a1907190a960b4609460a640321074ba71a970a9a097a287219661a4a1946584a164a06492b382b360b254b18691849140919781b4a0b690a690a19071906190a960b4609460a64071baa8b970a9a0978475b7a461a4a094a164a854a5b360b2a5b154b184914091a3b0b4a094a0b690a690a1906190a960b4609460a64074ba70a9a09774858475a094a164a064b25360b2b73254b140b184914091b4a094a0b690a6906190b4609460b640321074ba70a9a097a064b25360b2b73240b14091a6b0b4a0b690b4609460b6402130321070a9a064b25360b2a6b0b690b64021303210b25360b240b1b4a0b690b64021303210a09721b5b25360b2a3b1a0b140b1a0917091b4a0b690b64021303210a09721b59083b25360b240b1a0917091b4a0b690a1902130321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690
private theorem box21997_7_gram6_checked : box21997_7_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21997_7_gram6_run (by decide +kernel)

private def box21997_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram5_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_7_gram7_run0 : Option (Grid 12) := box21997_7_gram7_run0Rows.map Grid.ofRows
private theorem box21997_7_gram7_run0_eq : (box21997_7_gram5_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_7_gram7_run0 := by decide +kernel

private theorem box21997_7_gram7_run : box21997_7_gram5_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_7_gram7_run0 :=
  box21997_7_gram7_run0_eq

def box21997_7_gram7 : Tree 12 := .close 1 0xb031
private theorem box21997_7_gram7_checked : box21997_7_gram7.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21997_7_gram7_run (by decide +kernel)

def box21997_7_gram5 : Tree 12 := .split 19 0x3210a097a09170912130321090838410a19791b521b580b3b25353b1b051b031502121303210 1 11 (132545515867838) box21997_7_gram6 box21997_7_gram7
private theorem box21997_7_gram5_checked : box21997_7_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box21997_7_gram5_run box21997_7_gram5_left_eq box21997_7_gram5_right_eq box21997_7_gram6_checked box21997_7_gram7_checked

def box21997_7_gram3 : Tree 12 := .split 12 0x21b5b2532130321021b5a097b25370917190213032107091 1 11 (126349843487755) box21997_7_gram4 box21997_7_gram5
private theorem box21997_7_gram3_checked : box21997_7_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_7_gram3_run box21997_7_gram3_left_eq box21997_7_gram3_right_eq box21997_7_gram4_checked box21997_7_gram5_checked

private def box21997_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_7_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_7_gram8_run0 : Option (Grid 12) := box21997_7_gram8_run0Rows.map Grid.ofRows
private theorem box21997_7_gram8_run0_eq : (box21997_7_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_7_gram8_run0 := by decide +kernel

private theorem box21997_7_gram8_run : box21997_7_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_7_gram8_run0 :=
  box21997_7_gram8_run0_eq

def box21997_7_gram8 : Tree 12 := .close 1 0xb031
private theorem box21997_7_gram8_checked : box21997_7_gram8.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_7_gram8_run (by decide +kernel)

def box21997_7_gram2 : Tree 12 := .split 3 0xb083809191b5 1 11 (138741188247922) box21997_7_gram3 box21997_7_gram8
private theorem box21997_7_gram2_checked : box21997_7_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_7_gram2_run box21997_7_gram2_left_eq box21997_7_gram2_right_eq box21997_7_gram3_checked box21997_7_gram8_checked

def box21997_7_gram0 : Tree 12 := .split 12 0x2153715221303210b295718595b3b0939583215321303210 1 11 (113958498727588) box21997_7_gram1 box21997_7_gram2
private theorem box21997_7_gram0_checked : box21997_7_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_7_start = true :=
  Tree.checkToFrom_split_eq box21997_7_gram0_run box21997_7_gram0_left_eq box21997_7_gram0_right_eq box21997_7_gram1_checked box21997_7_gram2_checked

def box21997_7 : CoherenceTree 12 := .box box21997_7_gram0

theorem box21997_7_checked : box21997_7.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21997_7_gram0)
    box21997_7_start_eq box21997_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
