module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.Bounds

/-! # Gram checks for row 21891 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram0_left.bind (run row21891Orientation.signs 23 0x213032102153a240213032102153a14221303210215321303210b6a92153a051a341a960213032102153a142a042))).map Grid.toRows)
private def box21891_14_gram1_run0 : Option (Grid 12) := box21891_14_gram1_run0Rows.map Grid.ofRows
private theorem box21891_14_gram1_run0_eq : (box21891_14_gram0_left.bind (run row21891Orientation.signs 23 0x213032102153a240213032102153a14221303210215321303210b6a92153a051a341a960213032102153a142a042)) = box21891_14_gram1_run0 := by decide +kernel

private theorem box21891_14_gram1_run : box21891_14_gram0_left.bind (run row21891Orientation.signs 23 0x213032102153a240213032102153a14221303210215321303210b6a92153a051a341a960213032102153a142a042) = box21891_14_gram1_run0 :=
  box21891_14_gram1_run0_eq

private def box21891_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram1_run0 0 0 1 2 (87770709322683) false).map Grid.toRows)
private def box21891_14_gram1_left : Option (Grid 12) := box21891_14_gram1_leftRows.map Grid.ofRows
private theorem box21891_14_gram1_left_eq : splitChild? row21891Orientation.signs box21891_14_gram1_run0 0 0 1 2 (87770709322683) false = box21891_14_gram1_left := by decide +kernel

private def box21891_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram1_run0 0 0 1 2 (87770709322683) true).map Grid.toRows)
private def box21891_14_gram1_right : Option (Grid 12) := box21891_14_gram1_rightRows.map Grid.ofRows
private theorem box21891_14_gram1_right_eq : splitChild? row21891Orientation.signs box21891_14_gram1_run0 0 0 1 2 (87770709322683) true = box21891_14_gram1_right := by decide +kernel

private def box21891_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram1_left.bind (run row21891Orientation.signs 8 0xa05150212153a1423210215353213210))).map Grid.toRows)
private def box21891_14_gram2_run0 : Option (Grid 12) := box21891_14_gram2_run0Rows.map Grid.ofRows
private theorem box21891_14_gram2_run0_eq : (box21891_14_gram1_left.bind (run row21891Orientation.signs 8 0xa05150212153a1423210215353213210)) = box21891_14_gram2_run0 := by decide +kernel

private theorem box21891_14_gram2_run : box21891_14_gram1_left.bind (run row21891Orientation.signs 8 0xa05150212153a1423210215353213210) = box21891_14_gram2_run0 :=
  box21891_14_gram2_run0_eq

private def box21891_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram2_run0 0 0 2 4 (-128751366369724) false).map Grid.toRows)
private def box21891_14_gram2_left : Option (Grid 12) := box21891_14_gram2_leftRows.map Grid.ofRows
private theorem box21891_14_gram2_left_eq : splitChild? row21891Orientation.signs box21891_14_gram2_run0 0 0 2 4 (-128751366369724) false = box21891_14_gram2_left := by decide +kernel

private def box21891_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram2_run0 0 0 2 4 (-128751366369724) true).map Grid.toRows)
private def box21891_14_gram2_right : Option (Grid 12) := box21891_14_gram2_rightRows.map Grid.ofRows
private theorem box21891_14_gram2_right_eq : splitChild? row21891Orientation.signs box21891_14_gram2_run0 0 0 2 4 (-128751366369724) true = box21891_14_gram2_right := by decide +kernel

private def box21891_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042))).map Grid.toRows)
private def box21891_14_gram3_run0 : Option (Grid 12) := box21891_14_gram3_run0Rows.map Grid.ofRows
private theorem box21891_14_gram3_run0_eq : (box21891_14_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042)) = box21891_14_gram3_run0 := by decide +kernel

private theorem box21891_14_gram3_run : box21891_14_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042) = box21891_14_gram3_run0 :=
  box21891_14_gram3_run0_eq

def box21891_14_gram3 : Tree 12 := .close 3 0xa510a142a042
private theorem box21891_14_gram3_checked : box21891_14_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram3_run (by decide +kernel)

private def box21891_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_14_gram4_run0 : Option (Grid 12) := box21891_14_gram4_run0Rows.map Grid.ofRows
private theorem box21891_14_gram4_run0_eq : (box21891_14_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_14_gram4_run0 := by decide +kernel

private theorem box21891_14_gram4_run : box21891_14_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_14_gram4_run0 :=
  box21891_14_gram4_run0_eq

private def box21891_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram4_run0 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21891_14_gram4_left : Option (Grid 12) := box21891_14_gram4_leftRows.map Grid.ofRows
private theorem box21891_14_gram4_left_eq : splitChild? row21891Orientation.signs box21891_14_gram4_run0 0 0 1 2 (72571688768672) false = box21891_14_gram4_left := by decide +kernel

private def box21891_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_14_gram4_run0 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21891_14_gram4_right : Option (Grid 12) := box21891_14_gram4_rightRows.map Grid.ofRows
private theorem box21891_14_gram4_right_eq : splitChild? row21891Orientation.signs box21891_14_gram4_run0 0 0 1 2 (72571688768672) true = box21891_14_gram4_right := by decide +kernel

private def box21891_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram4_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_14_gram5_run0 : Option (Grid 12) := box21891_14_gram5_run0Rows.map Grid.ofRows
private theorem box21891_14_gram5_run0_eq : (box21891_14_gram4_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_14_gram5_run0 := by decide +kernel

private theorem box21891_14_gram5_run : box21891_14_gram4_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_14_gram5_run0 :=
  box21891_14_gram5_run0_eq

def box21891_14_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21891_14_gram5_checked : box21891_14_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_14_gram5_run (by decide +kernel)

private def box21891_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram4_right.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9b2a671a4a960b6a9a674a2536072a7328032a3217021a96071a4a6747064a253a732a051a321a2536072a342a142753270328271a32173215321432170213210))).map Grid.toRows)
private def box21891_14_gram6_run0 : Option (Grid 12) := box21891_14_gram6_run0Rows.map Grid.ofRows
private theorem box21891_14_gram6_run0_eq : (box21891_14_gram4_right.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9b2a671a4a960b6a9a674a2536072a7328032a3217021a96071a4a6747064a253a732a051a321a2536072a342a142753270328271a32173215321432170213210)) = box21891_14_gram6_run0 := by decide +kernel

private def box21891_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram6_run0.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9))).map Grid.toRows)
private def box21891_14_gram6_run32 : Option (Grid 12) := box21891_14_gram6_run32Rows.map Grid.ofRows
private theorem box21891_14_gram6_run32_eq : (box21891_14_gram6_run0.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9)) = box21891_14_gram6_run32 := by decide +kernel

private def box21891_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram6_run32.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a2))).map Grid.toRows)
private def box21891_14_gram6_run64 : Option (Grid 12) := box21891_14_gram6_run64Rows.map Grid.ofRows
private theorem box21891_14_gram6_run64_eq : (box21891_14_gram6_run32.bind (run row21891Orientation.signs 32 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a2)) = box21891_14_gram6_run64 := by decide +kernel

private def box21891_14_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram6_run64.bind (run row21891Orientation.signs 11 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8))).map Grid.toRows)
private def box21891_14_gram6_run96 : Option (Grid 12) := box21891_14_gram6_run96Rows.map Grid.ofRows
private theorem box21891_14_gram6_run96_eq : (box21891_14_gram6_run64.bind (run row21891Orientation.signs 11 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8)) = box21891_14_gram6_run96 := by decide +kernel

private theorem box21891_14_gram6_run : box21891_14_gram4_right.bind (run row21891Orientation.signs 107 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9b2a671a4a960b6a9a674a2536072a7328032a3217021a96071a4a6747064a253a732a051a321a2536072a342a142753270328271a32173215321432170213210) = box21891_14_gram6_run96 :=
  run_from_eq row21891Orientation.signs 32 75 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9b2a671a4a960b6a9a674a2536072a7328032a3217021a96071a4a6747064a253a732a051a321a2536072a342a142753270328271a32173215321432170213210 box21891_14_gram6_run0_eq (run_from_eq row21891Orientation.signs 32 43 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9 box21891_14_gram6_run32_eq (run_from_eq row21891Orientation.signs 32 11 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a2 box21891_14_gram6_run64_eq (box21891_14_gram6_run96_eq)))

def box21891_14_gram6 : Tree 12 := .close 107 0x30a8a8b680a6a086a3858675b690a86086ba85ba65a8a8b6b5a6b586b086867585a3b690a86086ba85baa8b6b5a6b0a6b586b0868671a821b69086bab0a6b0868271a821b69086bab0a671a4a674b08365a2b3a261a261726072a732867185718271a8217021b690b2a6b0a671a4a674b083a253b3a261a2867261726072a732a3217021b690b2a6b0a6b083a253b3a28271a321b6a9b2a671a4a960b6a9a674a2536072a7328032a3217021a96071a4a6747064a253a732a051a321a2536072a342a142753270328271a32173215321432170213210
private theorem box21891_14_gram6_checked : box21891_14_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram6_run (by decide +kernel)

def box21891_14_gram4 : Tree 12 := .split 1 0x7642 1 2 (72571688768672) box21891_14_gram5 box21891_14_gram6
private theorem box21891_14_gram4_checked : box21891_14_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram4_run box21891_14_gram4_left_eq box21891_14_gram4_right_eq box21891_14_gram5_checked box21891_14_gram6_checked

def box21891_14_gram2 : Tree 12 := .split 8 0xa05150212153a1423210215353213210 2 4 (-128751366369724) box21891_14_gram3 box21891_14_gram4
private theorem box21891_14_gram2_checked : box21891_14_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram2_run box21891_14_gram2_left_eq box21891_14_gram2_right_eq box21891_14_gram3_checked box21891_14_gram4_checked

private def box21891_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram1_right.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341823142314031a821a321732143215021946021303210b5a6b2a671a4a674a25343727642a342a142a73281328271a341a24182314231a3217321432121303210))).map Grid.toRows)
private def box21891_14_gram7_run0 : Option (Grid 12) := box21891_14_gram7_run0Rows.map Grid.ofRows
private theorem box21891_14_gram7_run0_eq : (box21891_14_gram1_right.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341823142314031a821a321732143215021946021303210b5a6b2a671a4a674a25343727642a342a142a73281328271a341a24182314231a3217321432121303210)) = box21891_14_gram7_run0 := by decide +kernel

private def box21891_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram7_run0.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341))).map Grid.toRows)
private def box21891_14_gram7_run32 : Option (Grid 12) := box21891_14_gram7_run32Rows.map Grid.ofRows
private theorem box21891_14_gram7_run32_eq : (box21891_14_gram7_run0.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341)) = box21891_14_gram7_run32 := by decide +kernel

private def box21891_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram7_run32.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a3418231))).map Grid.toRows)
private def box21891_14_gram7_run64 : Option (Grid 12) := box21891_14_gram7_run64Rows.map Grid.ofRows
private theorem box21891_14_gram7_run64_eq : (box21891_14_gram7_run32.bind (run row21891Orientation.signs 32 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a3418231)) = box21891_14_gram7_run64 := by decide +kernel

private def box21891_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_14_gram7_run64.bind (run row21891Orientation.signs 10 0xb096b67490836072b762b781b2819871b4a0b690))).map Grid.toRows)
private def box21891_14_gram7_run96 : Option (Grid 12) := box21891_14_gram7_run96Rows.map Grid.ofRows
private theorem box21891_14_gram7_run96_eq : (box21891_14_gram7_run64.bind (run row21891Orientation.signs 10 0xb096b67490836072b762b781b2819871b4a0b690)) = box21891_14_gram7_run96 := by decide +kernel

private theorem box21891_14_gram7_run : box21891_14_gram1_right.bind (run row21891Orientation.signs 106 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341823142314031a821a321732143215021946021303210b5a6b2a671a4a674a25343727642a342a142a73281328271a341a24182314231a3217321432121303210) = box21891_14_gram7_run96 :=
  run_from_eq row21891Orientation.signs 32 74 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341823142314031a821a321732143215021946021303210b5a6b2a671a4a674a25343727642a342a142a73281328271a341a24182314231a3217321432121303210 box21891_14_gram7_run0_eq (run_from_eq row21891Orientation.signs 32 42 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341 box21891_14_gram7_run32_eq (run_from_eq row21891Orientation.signs 32 10 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a3418231 box21891_14_gram7_run64_eq (box21891_14_gram7_run96_eq)))

def box21891_14_gram7 : Tree 12 := .close 106 0xb096b67490836072b762b781b2819871b4a0b690b4909760946098ba97bab7a8a8b6b2a6b1a6b0a6b08671a470a4a6746174706486939163867263726072764261427042a832a7328032987182719761a34182314231b690a96021303210b0a6b1a571a461a470a4a6749764b0839163a253b3a261a263724372607276426142a0427042a73281328032703253718271a051a341823142314031a821a321732143215021946021303210b5a6b2a671a4a674a25343727642a342a142a73281328271a341a24182314231a3217321432121303210
private theorem box21891_14_gram7_checked : box21891_14_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_14_gram7_run (by decide +kernel)

def box21891_14_gram1 : Tree 12 := .split 23 0x213032102153a240213032102153a14221303210215321303210b6a92153a051a341a960213032102153a142a042 1 2 (87770709322683) box21891_14_gram2 box21891_14_gram7
theorem box21891_14_gram1_checked : box21891_14_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram1_run box21891_14_gram1_left_eq box21891_14_gram1_right_eq box21891_14_gram2_checked box21891_14_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
