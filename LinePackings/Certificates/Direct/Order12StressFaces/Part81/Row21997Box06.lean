module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box21997_6_start : Option (Grid 12) := box21997_6_startRows.map Grid.ofRows
private theorem box21997_6_start_eq : (some (angleStart row21997Pattern row21997Cuts (207482242207841, 207851678114774))) = box21997_6_start := by decide +kernel

private def box21997_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210215321303210b1987185b27585b3b0939583b7532153))).map Grid.toRows)
private def box21997_6_gram0_run0 : Option (Grid 12) := box21997_6_gram0_run0Rows.map Grid.ofRows
private theorem box21997_6_gram0_run0_eq : (box21997_6_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210215321303210b1987185b27585b3b0939583b7532153)) = box21997_6_gram0_run0 := by decide +kernel

private theorem box21997_6_gram0_run : box21997_6_start.bind (run row21997Orientation.signs 17 0x215371528051502121303210215321303210b1987185b27585b3b0939583b7532153) = box21997_6_gram0_run0 :=
  box21997_6_gram0_run0_eq

private def box21997_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram0_run0 0 0 1 11 (116174687872762) false).map Grid.toRows)
private def box21997_6_gram0_left : Option (Grid 12) := box21997_6_gram0_leftRows.map Grid.ofRows
private theorem box21997_6_gram0_left_eq : splitChild? row21997Orientation.signs box21997_6_gram0_run0 0 0 1 11 (116174687872762) false = box21997_6_gram0_left := by decide +kernel

private def box21997_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram0_run0 0 0 1 11 (116174687872762) true).map Grid.toRows)
private def box21997_6_gram0_right : Option (Grid 12) := box21997_6_gram0_rightRows.map Grid.ofRows
private theorem box21997_6_gram0_right_eq : splitChild? row21997Orientation.signs box21997_6_gram0_run0 0 0 1 11 (116174687872762) true = box21997_6_gram0_right := by decide +kernel

private def box21997_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram0_left.bind (run row21997Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210))).map Grid.toRows)
private def box21997_6_gram1_run0 : Option (Grid 12) := box21997_6_gram1_run0Rows.map Grid.ofRows
private theorem box21997_6_gram1_run0_eq : (box21997_6_gram0_left.bind (run row21997Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210)) = box21997_6_gram1_run0 := by decide +kernel

private theorem box21997_6_gram1_run : box21997_6_gram0_left.bind (run row21997Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210) = box21997_6_gram1_run0 :=
  box21997_6_gram1_run0_eq

def box21997_6_gram1 : Tree 12 := .close 9 0xb53232b1b2312130321021b5b25321303210
private theorem box21997_6_gram1_checked : box21997_6_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_6_gram1_run (by decide +kernel)

private def box21997_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram0_right.bind (run row21997Orientation.signs 4 0xb08391b380b3b051))).map Grid.toRows)
private def box21997_6_gram2_run0 : Option (Grid 12) := box21997_6_gram2_run0Rows.map Grid.ofRows
private theorem box21997_6_gram2_run0_eq : (box21997_6_gram0_right.bind (run row21997Orientation.signs 4 0xb08391b380b3b051)) = box21997_6_gram2_run0 := by decide +kernel

private theorem box21997_6_gram2_run : box21997_6_gram0_right.bind (run row21997Orientation.signs 4 0xb08391b380b3b051) = box21997_6_gram2_run0 :=
  box21997_6_gram2_run0_eq

private def box21997_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram2_run0 0 0 1 11 (140536772037064) false).map Grid.toRows)
private def box21997_6_gram2_left : Option (Grid 12) := box21997_6_gram2_leftRows.map Grid.ofRows
private theorem box21997_6_gram2_left_eq : splitChild? row21997Orientation.signs box21997_6_gram2_run0 0 0 1 11 (140536772037064) false = box21997_6_gram2_left := by decide +kernel

private def box21997_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram2_run0 0 0 1 11 (140536772037064) true).map Grid.toRows)
private def box21997_6_gram2_right : Option (Grid 12) := box21997_6_gram2_rightRows.map Grid.ofRows
private theorem box21997_6_gram2_right_eq : splitChild? row21997Orientation.signs box21997_6_gram2_run0 0 0 1 11 (140536772037064) true = box21997_6_gram2_right := by decide +kernel

private def box21997_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram2_left.bind (run row21997Orientation.signs 21 0x2130321021b5b25321303210a09721b5b253709171902130321021b59083b25370918410321080b3b051))).map Grid.toRows)
private def box21997_6_gram3_run0 : Option (Grid 12) := box21997_6_gram3_run0Rows.map Grid.ofRows
private theorem box21997_6_gram3_run0_eq : (box21997_6_gram2_left.bind (run row21997Orientation.signs 21 0x2130321021b5b25321303210a09721b5b253709171902130321021b59083b25370918410321080b3b051)) = box21997_6_gram3_run0 := by decide +kernel

private theorem box21997_6_gram3_run : box21997_6_gram2_left.bind (run row21997Orientation.signs 21 0x2130321021b5b25321303210a09721b5b253709171902130321021b59083b25370918410321080b3b051) = box21997_6_gram3_run0 :=
  box21997_6_gram3_run0_eq

private def box21997_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram3_run0 0 0 1 11 (128355729954913) false).map Grid.toRows)
private def box21997_6_gram3_left : Option (Grid 12) := box21997_6_gram3_leftRows.map Grid.ofRows
private theorem box21997_6_gram3_left_eq : splitChild? row21997Orientation.signs box21997_6_gram3_run0 0 0 1 11 (128355729954913) false = box21997_6_gram3_left := by decide +kernel

private def box21997_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_6_gram3_run0 0 0 1 11 (128355729954913) true).map Grid.toRows)
private def box21997_6_gram3_right : Option (Grid 12) := box21997_6_gram3_rightRows.map Grid.ofRows
private theorem box21997_6_gram3_right_eq : splitChild? row21997Orientation.signs box21997_6_gram3_run0 0 0 1 11 (128355729954913) true = box21997_6_gram3_right := by decide +kernel

private def box21997_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram3_left.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b49094609130813021307120321071ba73b8a09721b590b380b3b25360b2b732a0917091b031b69021303210a19791b521b57385718595b385b3b25353b1b05121303210))).map Grid.toRows)
private def box21997_6_gram4_run0 : Option (Grid 12) := box21997_6_gram4_run0Rows.map Grid.ofRows
private theorem box21997_6_gram4_run0_eq : (box21997_6_gram3_left.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b49094609130813021307120321071ba73b8a09721b590b380b3b25360b2b732a0917091b031b69021303210a19791b521b57385718595b385b3b25353b1b05121303210)) = box21997_6_gram4_run0 := by decide +kernel

private def box21997_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram4_run0.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b4909460))).map Grid.toRows)
private def box21997_6_gram4_run32 : Option (Grid 12) := box21997_6_gram4_run32Rows.map Grid.ofRows
private theorem box21997_6_gram4_run32_eq : (box21997_6_gram4_run0.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b4909460)) = box21997_6_gram4_run32 := by decide +kernel

private def box21997_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram4_run32.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190))).map Grid.toRows)
private def box21997_6_gram4_run64 : Option (Grid 12) := box21997_6_gram4_run64Rows.map Grid.ofRows
private theorem box21997_6_gram4_run64_eq : (box21997_6_gram4_run32.bind (run row21997Orientation.signs 32 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190)) = box21997_6_gram4_run64 := by decide +kernel

private def box21997_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram4_run64.bind (run row21997Orientation.signs 3 0x842121303210))).map Grid.toRows)
private def box21997_6_gram4_run96 : Option (Grid 12) := box21997_6_gram4_run96Rows.map Grid.ofRows
private theorem box21997_6_gram4_run96_eq : (box21997_6_gram4_run64.bind (run row21997Orientation.signs 3 0x842121303210)) = box21997_6_gram4_run96 := by decide +kernel

private theorem box21997_6_gram4_run : box21997_6_gram3_left.bind (run row21997Orientation.signs 99 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b49094609130813021307120321071ba73b8a09721b590b380b3b25360b2b732a0917091b031b69021303210a19791b521b57385718595b385b3b25353b1b05121303210) = box21997_6_gram4_run96 :=
  run_from_eq row21997Orientation.signs 32 67 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b49094609130813021307120321071ba73b8a09721b590b380b3b25360b2b732a0917091b031b69021303210a19791b521b57385718595b385b3b25353b1b05121303210 box21997_6_gram4_run0_eq (run_from_eq row21997Orientation.signs 32 35 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b4909460 box21997_6_gram4_run32_eq (run_from_eq row21997Orientation.signs 32 3 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190 box21997_6_gram4_run64_eq (box21997_6_gram4_run96_eq)))

def box21997_6_gram4 : Tree 12 := .close 99 0x84212130321021ba82a7a197a28784b6429671a4a194a864b264a264a164a8b392b382b391b3b25384b142b18691849174919781a341a9b0a6b094b0a3b0b4a0b690b490a190719061909460b640a64091302130321074ba70a997b8a09721b5718561b461a4a06481b39083b25360b2b7327091a3414031a6b094b043b0b4a0b690b49094609130813021307120321071ba73b8a09721b590b380b3b25360b2b732a0917091b031b69021303210a19791b521b57385718595b385b3b25353b1b05121303210
private theorem box21997_6_gram4_checked : box21997_6_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_6_gram4_run (by decide +kernel)

private def box21997_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram3_right.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b032b0b4a0b69094602130a06460b2a6b0b690b64060b2b4a0b690a0979083b25360b2a091709132b0b690a19791b5718595b385b381b380b3b25353b1b051b031))).map Grid.toRows)
private def box21997_6_gram5_run0 : Option (Grid 12) := box21997_6_gram5_run0Rows.map Grid.ofRows
private theorem box21997_6_gram5_run0_eq : (box21997_6_gram3_right.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b032b0b4a0b69094602130a06460b2a6b0b690b64060b2b4a0b690a0979083b25360b2a091709132b0b690a19791b5718595b385b381b380b3b25353b1b051b031)) = box21997_6_gram5_run0 := by decide +kernel

private def box21997_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram5_run0.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b0))).map Grid.toRows)
private def box21997_6_gram5_run32 : Option (Grid 12) := box21997_6_gram5_run32Rows.map Grid.ofRows
private theorem box21997_6_gram5_run32_eq : (box21997_6_gram5_run0.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b0)) = box21997_6_gram5_run32 := by decide +kernel

private def box21997_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram5_run32.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a0))).map Grid.toRows)
private def box21997_6_gram5_run64 : Option (Grid 12) := box21997_6_gram5_run64Rows.map Grid.ofRows
private theorem box21997_6_gram5_run64_eq : (box21997_6_gram5_run32.bind (run row21997Orientation.signs 32 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a0)) = box21997_6_gram5_run64 := by decide +kernel

private def box21997_6_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram5_run64.bind (run row21997Orientation.signs 9 0x807686a576a5a685a8756584a8b384b26582))).map Grid.toRows)
private def box21997_6_gram5_run96 : Option (Grid 12) := box21997_6_gram5_run96Rows.map Grid.ofRows
private theorem box21997_6_gram5_run96_eq : (box21997_6_gram5_run64.bind (run row21997Orientation.signs 9 0x807686a576a5a685a8756584a8b384b26582)) = box21997_6_gram5_run96 := by decide +kernel

private theorem box21997_6_gram5_run : box21997_6_gram3_right.bind (run row21997Orientation.signs 105 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b032b0b4a0b69094602130a06460b2a6b0b690b64060b2b4a0b690a0979083b25360b2a091709132b0b690a19791b5718595b385b381b380b3b25353b1b051b031) = box21997_6_gram5_run96 :=
  run_from_eq row21997Orientation.signs 32 73 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b032b0b4a0b69094602130a06460b2a6b0b690b64060b2b4a0b690a0979083b25360b2a091709132b0b690a19791b5718595b385b381b380b3b25353b1b051b031 box21997_6_gram5_run0_eq (run_from_eq row21997Orientation.signs 32 41 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b0 box21997_6_gram5_run32_eq (run_from_eq row21997Orientation.signs 32 9 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a0 box21997_6_gram5_run64_eq (box21997_6_gram5_run96_eq)))

def box21997_6_gram5 : Tree 12 := .close 105 0x807686a576a5a685a8756584a8b384b265827562a532a5b154b1a3b1a2b1869176919781758165818271a3b0a1907190a6402130321086b9a3b971a970a9a097a2874296219661a4a194a864a164a064b4a094a0a690a1906190a960b4609460b640a64086b970a9a097a094a06492b382b360b284b140b18491409194a0b690a6909460b64070a9a064b25360b24091a6b032b0b4a0b69094602130a06460b2a6b0b690b64060b2b4a0b690a0979083b25360b2a091709132b0b690a19791b5718595b385b381b380b3b25353b1b051b031
private theorem box21997_6_gram5_checked : box21997_6_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box21997_6_gram5_run (by decide +kernel)

def box21997_6_gram3 : Tree 12 := .split 21 0x2130321021b5b25321303210a09721b5b253709171902130321021b59083b25370918410321080b3b051 1 11 (128355729954913) box21997_6_gram4 box21997_6_gram5
private theorem box21997_6_gram3_checked : box21997_6_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_6_gram3_run box21997_6_gram3_left_eq box21997_6_gram3_right_eq box21997_6_gram4_checked box21997_6_gram5_checked

private def box21997_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_6_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_6_gram6_run0 : Option (Grid 12) := box21997_6_gram6_run0Rows.map Grid.ofRows
private theorem box21997_6_gram6_run0_eq : (box21997_6_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_6_gram6_run0 := by decide +kernel

private theorem box21997_6_gram6_run : box21997_6_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_6_gram6_run0 :=
  box21997_6_gram6_run0_eq

def box21997_6_gram6 : Tree 12 := .close 1 0xb031
private theorem box21997_6_gram6_checked : box21997_6_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_6_gram6_run (by decide +kernel)

def box21997_6_gram2 : Tree 12 := .split 4 0xb08391b380b3b051 1 11 (140536772037064) box21997_6_gram3 box21997_6_gram6
private theorem box21997_6_gram2_checked : box21997_6_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_6_gram2_run box21997_6_gram2_left_eq box21997_6_gram2_right_eq box21997_6_gram3_checked box21997_6_gram6_checked

def box21997_6_gram0 : Tree 12 := .split 17 0x215371528051502121303210215321303210b1987185b27585b3b0939583b7532153 1 11 (116174687872762) box21997_6_gram1 box21997_6_gram2
private theorem box21997_6_gram0_checked : box21997_6_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_6_start = true :=
  Tree.checkToFrom_split_eq box21997_6_gram0_run box21997_6_gram0_left_eq box21997_6_gram0_right_eq box21997_6_gram1_checked box21997_6_gram2_checked

def box21997_6 : CoherenceTree 12 := .box box21997_6_gram0

theorem box21997_6_checked : box21997_6.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21997_6_gram0)
    box21997_6_start_eq box21997_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
