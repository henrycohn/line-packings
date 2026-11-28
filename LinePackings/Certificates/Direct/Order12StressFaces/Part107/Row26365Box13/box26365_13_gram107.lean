module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_13_gram107_run0 : Option (Grid 12) := box26365_13_gram107_run0Rows.map Grid.ofRows
private theorem box26365_13_gram107_run0_eq : (box26365_13_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_13_gram107_run0 := by decide +kernel

private theorem box26365_13_gram107_run : box26365_13_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_13_gram107_run0 :=
  box26365_13_gram107_run0_eq

private def box26365_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_run0 0 0 2 9 (-163640562402262) false).map Grid.toRows)
private def box26365_13_gram107_left : Option (Grid 12) := box26365_13_gram107_leftRows.map Grid.ofRows
private theorem box26365_13_gram107_left_eq : splitChild? row26365Orientation.signs box26365_13_gram107_run0 0 0 2 9 (-163640562402262) false = box26365_13_gram107_left := by decide +kernel

private def box26365_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_run0 0 0 2 9 (-163640562402262) true).map Grid.toRows)
private def box26365_13_gram107_right : Option (Grid 12) := box26365_13_gram107_rightRows.map Grid.ofRows
private theorem box26365_13_gram107_right_eq : splitChild? row26365Orientation.signs box26365_13_gram107_run0 0 0 2 9 (-163640562402262) true = box26365_13_gram107_right := by decide +kernel

private theorem box26365_13_gram108_run : box26365_13_gram107_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram107_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram107_left

private def box26365_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_left 0 0 2 4 (-69360922684841) false).map Grid.toRows)
private def box26365_13_gram108_left : Option (Grid 12) := box26365_13_gram108_leftRows.map Grid.ofRows
private theorem box26365_13_gram108_left_eq : splitChild? row26365Orientation.signs box26365_13_gram107_left 0 0 2 4 (-69360922684841) false = box26365_13_gram108_left := by decide +kernel

private def box26365_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_left 0 0 2 4 (-69360922684841) true).map Grid.toRows)
private def box26365_13_gram108_right : Option (Grid 12) := box26365_13_gram108_rightRows.map Grid.ofRows
private theorem box26365_13_gram108_right_eq : splitChild? row26365Orientation.signs box26365_13_gram107_left 0 0 2 4 (-69360922684841) true = box26365_13_gram108_right := by decide +kernel

private theorem box26365_13_gram109_run : box26365_13_gram108_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram108_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram108_left

private def box26365_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram108_left 0 0 2 9 (-186300274118918) false).map Grid.toRows)
private def box26365_13_gram109_left : Option (Grid 12) := box26365_13_gram109_leftRows.map Grid.ofRows
private theorem box26365_13_gram109_left_eq : splitChild? row26365Orientation.signs box26365_13_gram108_left 0 0 2 9 (-186300274118918) false = box26365_13_gram109_left := by decide +kernel

private def box26365_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram108_left 0 0 2 9 (-186300274118918) true).map Grid.toRows)
private def box26365_13_gram109_right : Option (Grid 12) := box26365_13_gram109_rightRows.map Grid.ofRows
private theorem box26365_13_gram109_right_eq : splitChild? row26365Orientation.signs box26365_13_gram108_left 0 0 2 9 (-186300274118918) true = box26365_13_gram109_right := by decide +kernel

private theorem box26365_13_gram110_run : box26365_13_gram109_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram109_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram109_left

private def box26365_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram109_left 0 0 2 4 (-88199502956227) false).map Grid.toRows)
private def box26365_13_gram110_left : Option (Grid 12) := box26365_13_gram110_leftRows.map Grid.ofRows
private theorem box26365_13_gram110_left_eq : splitChild? row26365Orientation.signs box26365_13_gram109_left 0 0 2 4 (-88199502956227) false = box26365_13_gram110_left := by decide +kernel

private def box26365_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram109_left 0 0 2 4 (-88199502956227) true).map Grid.toRows)
private def box26365_13_gram110_right : Option (Grid 12) := box26365_13_gram110_rightRows.map Grid.ofRows
private theorem box26365_13_gram110_right_eq : splitChild? row26365Orientation.signs box26365_13_gram109_left 0 0 2 4 (-88199502956227) true = box26365_13_gram110_right := by decide +kernel

private def box26365_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram110_left.bind (run row26365Orientation.signs 3 0xa26452933240))).map Grid.toRows)
private def box26365_13_gram111_run0 : Option (Grid 12) := box26365_13_gram111_run0Rows.map Grid.ofRows
private theorem box26365_13_gram111_run0_eq : (box26365_13_gram110_left.bind (run row26365Orientation.signs 3 0xa26452933240)) = box26365_13_gram111_run0 := by decide +kernel

private theorem box26365_13_gram111_run : box26365_13_gram110_left.bind (run row26365Orientation.signs 3 0xa26452933240) = box26365_13_gram111_run0 :=
  box26365_13_gram111_run0_eq

private def box26365_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram111_run0 0 0 2 9 (-197630129977246) false).map Grid.toRows)
private def box26365_13_gram111_left : Option (Grid 12) := box26365_13_gram111_leftRows.map Grid.ofRows
private theorem box26365_13_gram111_left_eq : splitChild? row26365Orientation.signs box26365_13_gram111_run0 0 0 2 9 (-197630129977246) false = box26365_13_gram111_left := by decide +kernel

private def box26365_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram111_run0 0 0 2 9 (-197630129977246) true).map Grid.toRows)
private def box26365_13_gram111_right : Option (Grid 12) := box26365_13_gram111_rightRows.map Grid.ofRows
private theorem box26365_13_gram111_right_eq : splitChild? row26365Orientation.signs box26365_13_gram111_run0 0 0 2 9 (-197630129977246) true = box26365_13_gram111_right := by decide +kernel

private def box26365_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram111_left.bind (run row26365Orientation.signs 32 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a04280428261526180613241a82187215321846087406340214021946174a064804360428460914071407120219460947142904270429041a1659165a29465935293769274929642))).map Grid.toRows)
private def box26365_13_gram112_run0 : Option (Grid 12) := box26365_13_gram112_run0Rows.map Grid.ofRows
private theorem box26365_13_gram112_run0_eq : (box26365_13_gram111_left.bind (run row26365Orientation.signs 32 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a04280428261526180613241a82187215321846087406340214021946174a064804360428460914071407120219460947142904270429041a1659165a29465935293769274929642)) = box26365_13_gram112_run0 := by decide +kernel

private def box26365_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram112_run0.bind (run row26365Orientation.signs 32 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a042804282615261))).map Grid.toRows)
private def box26365_13_gram112_run32 : Option (Grid 12) := box26365_13_gram112_run32Rows.map Grid.ofRows
private theorem box26365_13_gram112_run32_eq : (box26365_13_gram112_run0.bind (run row26365Orientation.signs 32 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a042804282615261)) = box26365_13_gram112_run32 := by decide +kernel

private theorem box26365_13_gram112_run : box26365_13_gram111_left.bind (run row26365Orientation.signs 64 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a04280428261526180613241a82187215321846087406340214021946174a064804360428460914071407120219460947142904270429041a1659165a29465935293769274929642) = box26365_13_gram112_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a04280428261526180613241a82187215321846087406340214021946174a064804360428460914071407120219460947142904270429041a1659165a29465935293769274929642 box26365_13_gram112_run0_eq (box26365_13_gram112_run32_eq)

def box26365_13_gram112 : Tree 12 := .close 64 0xb482b472b2812130b297b1a6b1a5b972b5325321b980b48098408240324084203210b287a186a165b0a465935293b4838143b382b0826142a04280428261526180613241a82187215321846087406340214021946174a064804360428460914071407120219460947142904270429041a1659165a29465935293769274929642
private theorem box26365_13_gram112_checked : box26365_13_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram112_run (by decide +kernel)

private def box26365_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram111_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293b4838143b0829082b97280423241a8215421532182402140b28721949864804384608740634091408720904260428061a1659165609465939072704274929642))).map Grid.toRows)
private def box26365_13_gram113_run0 : Option (Grid 12) := box26365_13_gram113_run0Rows.map Grid.ofRows
private theorem box26365_13_gram113_run0_eq : (box26365_13_gram111_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293b4838143b0829082b97280423241a8215421532182402140b28721949864804384608740634091408720904260428061a1659165609465939072704274929642)) = box26365_13_gram113_run0 := by decide +kernel

private def box26365_13_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram113_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293))).map Grid.toRows)
private def box26365_13_gram113_run32 : Option (Grid 12) := box26365_13_gram113_run32Rows.map Grid.ofRows
private theorem box26365_13_gram113_run32_eq : (box26365_13_gram113_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293)) = box26365_13_gram113_run32 := by decide +kernel

private theorem box26365_13_gram113_run : box26365_13_gram111_right.bind (run row26365Orientation.signs 46 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293b4838143b0829082b97280423241a8215421532182402140b28721949864804384608740634091408720904260428061a1659165609465939072704274929642) = box26365_13_gram113_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293b4838143b0829082b97280423241a8215421532182402140b28721949864804384608740634091408720904260428061a1659165609465939072704274929642 box26365_13_gram113_run0_eq (box26365_13_gram113_run32_eq)

def box26365_13_gram113 : Tree 12 := .close 46 0x21b8b297b1a5a165b5428132b980b48098403240a186619465935293b4838143b0829082b97280423241a8215421532182402140b28721949864804384608740634091408720904260428061a1659165609465939072704274929642
private theorem box26365_13_gram113_checked : box26365_13_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram113_run (by decide +kernel)

def box26365_13_gram111 : Tree 12 := .split 3 0xa26452933240 2 9 (-197630129977246) box26365_13_gram112 box26365_13_gram113
private theorem box26365_13_gram111_checked : box26365_13_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram111_run box26365_13_gram111_left_eq box26365_13_gram111_right_eq box26365_13_gram112_checked box26365_13_gram113_checked

private def box26365_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram110_right.bind (run row26365Orientation.signs 14 0x80428032824132412140843021948042328091656593804384629642))).map Grid.toRows)
private def box26365_13_gram114_run0 : Option (Grid 12) := box26365_13_gram114_run0Rows.map Grid.ofRows
private theorem box26365_13_gram114_run0_eq : (box26365_13_gram110_right.bind (run row26365Orientation.signs 14 0x80428032824132412140843021948042328091656593804384629642)) = box26365_13_gram114_run0 := by decide +kernel

private theorem box26365_13_gram114_run : box26365_13_gram110_right.bind (run row26365Orientation.signs 14 0x80428032824132412140843021948042328091656593804384629642) = box26365_13_gram114_run0 :=
  box26365_13_gram114_run0_eq

def box26365_13_gram114 : Tree 12 := .close 14 0x80428032824132412140843021948042328091656593804384629642
private theorem box26365_13_gram114_checked : box26365_13_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram114_run (by decide +kernel)

def box26365_13_gram110 : Tree 12 := .split 0 0x0 2 4 (-88199502956227) box26365_13_gram111 box26365_13_gram114
private theorem box26365_13_gram110_checked : box26365_13_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram110_run box26365_13_gram110_left_eq box26365_13_gram110_right_eq box26365_13_gram111_checked box26365_13_gram114_checked

private def box26365_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram109_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_13_gram115_run0 : Option (Grid 12) := box26365_13_gram115_run0Rows.map Grid.ofRows
private theorem box26365_13_gram115_run0_eq : (box26365_13_gram109_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_13_gram115_run0 := by decide +kernel

private theorem box26365_13_gram115_run : box26365_13_gram109_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_13_gram115_run0 :=
  box26365_13_gram115_run0_eq

private def box26365_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram115_run0 0 0 2 4 (-88199502956227) false).map Grid.toRows)
private def box26365_13_gram115_left : Option (Grid 12) := box26365_13_gram115_leftRows.map Grid.ofRows
private theorem box26365_13_gram115_left_eq : splitChild? row26365Orientation.signs box26365_13_gram115_run0 0 0 2 4 (-88199502956227) false = box26365_13_gram115_left := by decide +kernel

private def box26365_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram115_run0 0 0 2 4 (-88199502956227) true).map Grid.toRows)
private def box26365_13_gram115_right : Option (Grid 12) := box26365_13_gram115_rightRows.map Grid.ofRows
private theorem box26365_13_gram115_right_eq : splitChild? row26365Orientation.signs box26365_13_gram115_run0 0 0 2 4 (-88199502956227) true = box26365_13_gram115_right := by decide +kernel

private def box26365_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram115_left.bind (run row26365Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26365_13_gram116_run0 : Option (Grid 12) := box26365_13_gram116_run0Rows.map Grid.ofRows
private theorem box26365_13_gram116_run0_eq : (box26365_13_gram115_left.bind (run row26365Orientation.signs 1 0x2140)) = box26365_13_gram116_run0 := by decide +kernel

private theorem box26365_13_gram116_run : box26365_13_gram115_left.bind (run row26365Orientation.signs 1 0x2140) = box26365_13_gram116_run0 :=
  box26365_13_gram116_run0_eq

private def box26365_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram116_run0 0 0 2 9 (-174970418260590) false).map Grid.toRows)
private def box26365_13_gram116_left : Option (Grid 12) := box26365_13_gram116_leftRows.map Grid.ofRows
private theorem box26365_13_gram116_left_eq : splitChild? row26365Orientation.signs box26365_13_gram116_run0 0 0 2 9 (-174970418260590) false = box26365_13_gram116_left := by decide +kernel

private def box26365_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram116_run0 0 0 2 9 (-174970418260590) true).map Grid.toRows)
private def box26365_13_gram116_right : Option (Grid 12) := box26365_13_gram116_rightRows.map Grid.ofRows
private theorem box26365_13_gram116_right_eq : splitChild? row26365Orientation.signs box26365_13_gram116_run0 0 0 2 9 (-174970418260590) true = box26365_13_gram116_right := by decide +kernel

private def box26365_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram116_left.bind (run row26365Orientation.signs 32 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b082908280428261526180615061324187218460874093402140b287619421949864876465935093b4838043904260426381876176218460634091407140913071206194609490727142704291656593769274929642))).map Grid.toRows)
private def box26365_13_gram117_run0 : Option (Grid 12) := box26365_13_gram117_run0Rows.map Grid.ofRows
private theorem box26365_13_gram117_run0_eq : (box26365_13_gram116_left.bind (run row26365Orientation.signs 32 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b082908280428261526180615061324187218460874093402140b287619421949864876465935093b4838043904260426381876176218460634091407140913071206194609490727142704291656593769274929642)) = box26365_13_gram117_run0 := by decide +kernel

private def box26365_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram117_run0.bind (run row26365Orientation.signs 32 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b0829082804282615261806150613241872184608740))).map Grid.toRows)
private def box26365_13_gram117_run32 : Option (Grid 12) := box26365_13_gram117_run32Rows.map Grid.ofRows
private theorem box26365_13_gram117_run32_eq : (box26365_13_gram117_run0.bind (run row26365Orientation.signs 32 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b0829082804282615261806150613241872184608740)) = box26365_13_gram117_run32 := by decide +kernel

private def box26365_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram117_run32.bind (run row26365Orientation.signs 4 0x618585b2b5828132))).map Grid.toRows)
private def box26365_13_gram117_run64 : Option (Grid 12) := box26365_13_gram117_run64Rows.map Grid.ofRows
private theorem box26365_13_gram117_run64_eq : (box26365_13_gram117_run32.bind (run row26365Orientation.signs 4 0x618585b2b5828132)) = box26365_13_gram117_run64 := by decide +kernel

private theorem box26365_13_gram117_run : box26365_13_gram116_left.bind (run row26365Orientation.signs 68 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b082908280428261526180615061324187218460874093402140b287619421949864876465935093b4838043904260426381876176218460634091407140913071206194609490727142704291656593769274929642) = box26365_13_gram117_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b082908280428261526180615061324187218460874093402140b287619421949864876465935093b4838043904260426381876176218460634091407140913071206194609490727142704291656593769274929642 box26365_13_gram117_run0_eq (run_from_eq row26365Orientation.signs 32 4 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b0829082804282615261806150613241872184608740 box26365_13_gram117_run32_eq (box26365_13_gram117_run64_eq))

def box26365_13_gram117 : Tree 12 := .close 68 0x618585b2b58281328521b5402130b29785a6b0745293b482b082b97254215321b980b48098408240324084203210b2875293b082908280428261526180615061324187218460874093402140b287619421949864876465935093b4838043904260426381876176218460634091407140913071206194609490727142704291656593769274929642
private theorem box26365_13_gram117_checked : box26365_13_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram117_run (by decide +kernel)

private def box26365_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram116_right.bind (run row26365Orientation.signs 32 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143b682b082804282618061a8218721846093402140b287a186a165619421949042604287617621914071409130712090726072a842764271427042a29774929642))).map Grid.toRows)
private def box26365_13_gram118_run0 : Option (Grid 12) := box26365_13_gram118_run0Rows.map Grid.ofRows
private theorem box26365_13_gram118_run0_eq : (box26365_13_gram116_right.bind (run row26365Orientation.signs 32 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143b682b082804282618061a8218721846093402140b287a186a165619421949042604287617621914071409130712090726072a842764271427042a29774929642)) = box26365_13_gram118_run0 := by decide +kernel

private def box26365_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram118_run0.bind (run row26365Orientation.signs 18 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143))).map Grid.toRows)
private def box26365_13_gram118_run32 : Option (Grid 12) := box26365_13_gram118_run32Rows.map Grid.ofRows
private theorem box26365_13_gram118_run32_eq : (box26365_13_gram118_run0.bind (run row26365Orientation.signs 18 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143)) = box26365_13_gram118_run32 := by decide +kernel

private theorem box26365_13_gram118_run : box26365_13_gram116_right.bind (run row26365Orientation.signs 50 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143b682b082804282618061a8218721846093402140b287a186a165619421949042604287617621914071409130712090726072a842764271427042a29774929642) = box26365_13_gram118_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143b682b082804282618061a8218721846093402140b287a186a165619421949042604287617621914071409130712090726072a842764271427042a29774929642 box26365_13_gram118_run0_eq (box26365_13_gram118_run32_eq)

def box26365_13_gram118 : Tree 12 := .close 50 0xb182b152b5212130b2975293b1828132b98098408240324084203210b287b1a6a1868143b682b082804282618061a8218721846093402140b287a186a165619421949042604287617621914071409130712090726072a842764271427042a29774929642
private theorem box26365_13_gram118_checked : box26365_13_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram118_run (by decide +kernel)

def box26365_13_gram116 : Tree 12 := .split 1 0x2140 2 9 (-174970418260590) box26365_13_gram117 box26365_13_gram118
private theorem box26365_13_gram116_checked : box26365_13_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram116_run box26365_13_gram116_left_eq box26365_13_gram116_right_eq box26365_13_gram117_checked box26365_13_gram118_checked

private def box26365_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram115_right.bind (run row26365Orientation.signs 14 0x10868064804260428470874087208043749260728462764280427042))).map Grid.toRows)
private def box26365_13_gram119_run0 : Option (Grid 12) := box26365_13_gram119_run0Rows.map Grid.ofRows
private theorem box26365_13_gram119_run0_eq : (box26365_13_gram115_right.bind (run row26365Orientation.signs 14 0x10868064804260428470874087208043749260728462764280427042)) = box26365_13_gram119_run0 := by decide +kernel

private theorem box26365_13_gram119_run : box26365_13_gram115_right.bind (run row26365Orientation.signs 14 0x10868064804260428470874087208043749260728462764280427042) = box26365_13_gram119_run0 :=
  box26365_13_gram119_run0_eq

def box26365_13_gram119 : Tree 12 := .close 14 0x10868064804260428470874087208043749260728462764280427042
private theorem box26365_13_gram119_checked : box26365_13_gram119.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram119_run (by decide +kernel)

def box26365_13_gram115 : Tree 12 := .split 1 0x7492 2 4 (-88199502956227) box26365_13_gram116 box26365_13_gram119
private theorem box26365_13_gram115_checked : box26365_13_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram115_run box26365_13_gram115_left_eq box26365_13_gram115_right_eq box26365_13_gram116_checked box26365_13_gram119_checked

def box26365_13_gram109 : Tree 12 := .split 0 0x0 2 9 (-186300274118918) box26365_13_gram110 box26365_13_gram115
private theorem box26365_13_gram109_checked : box26365_13_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram109_run box26365_13_gram109_left_eq box26365_13_gram109_right_eq box26365_13_gram110_checked box26365_13_gram115_checked

private def box26365_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram108_right.bind (run row26365Orientation.signs 10 0x82408430842082a6a294a26480438462a8428042))).map Grid.toRows)
private def box26365_13_gram120_run0 : Option (Grid 12) := box26365_13_gram120_run0Rows.map Grid.ofRows
private theorem box26365_13_gram120_run0_eq : (box26365_13_gram108_right.bind (run row26365Orientation.signs 10 0x82408430842082a6a294a26480438462a8428042)) = box26365_13_gram120_run0 := by decide +kernel

private theorem box26365_13_gram120_run : box26365_13_gram108_right.bind (run row26365Orientation.signs 10 0x82408430842082a6a294a26480438462a8428042) = box26365_13_gram120_run0 :=
  box26365_13_gram120_run0_eq

def box26365_13_gram120 : Tree 12 := .close 10 0x82408430842082a6a294a26480438462a8428042
private theorem box26365_13_gram120_checked : box26365_13_gram120.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram108_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram120_run (by decide +kernel)

def box26365_13_gram108 : Tree 12 := .split 0 0x0 2 4 (-69360922684841) box26365_13_gram109 box26365_13_gram120
private theorem box26365_13_gram108_checked : box26365_13_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram108_run box26365_13_gram108_left_eq box26365_13_gram108_right_eq box26365_13_gram109_checked box26365_13_gram120_checked

private theorem box26365_13_gram121_run : box26365_13_gram107_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram107_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram107_right

private def box26365_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_right 0 0 2 4 (-69360922684841) false).map Grid.toRows)
private def box26365_13_gram121_left : Option (Grid 12) := box26365_13_gram121_leftRows.map Grid.ofRows
private theorem box26365_13_gram121_left_eq : splitChild? row26365Orientation.signs box26365_13_gram107_right 0 0 2 4 (-69360922684841) false = box26365_13_gram121_left := by decide +kernel

private def box26365_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram107_right 0 0 2 4 (-69360922684841) true).map Grid.toRows)
private def box26365_13_gram121_right : Option (Grid 12) := box26365_13_gram121_rightRows.map Grid.ofRows
private theorem box26365_13_gram121_right_eq : splitChild? row26365Orientation.signs box26365_13_gram107_right 0 0 2 4 (-69360922684841) true = box26365_13_gram121_right := by decide +kernel

private theorem box26365_13_gram122_run : box26365_13_gram121_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram121_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram121_left

private def box26365_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram121_left 0 0 2 9 (-140980850685607) false).map Grid.toRows)
private def box26365_13_gram122_left : Option (Grid 12) := box26365_13_gram122_leftRows.map Grid.ofRows
private theorem box26365_13_gram122_left_eq : splitChild? row26365Orientation.signs box26365_13_gram121_left 0 0 2 9 (-140980850685607) false = box26365_13_gram122_left := by decide +kernel

private def box26365_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram121_left 0 0 2 9 (-140980850685607) true).map Grid.toRows)
private def box26365_13_gram122_right : Option (Grid 12) := box26365_13_gram122_rightRows.map Grid.ofRows
private theorem box26365_13_gram122_right_eq : splitChild? row26365Orientation.signs box26365_13_gram121_left 0 0 2 9 (-140980850685607) true = box26365_13_gram122_right := by decide +kernel

private theorem box26365_13_gram123_run : box26365_13_gram122_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram122_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram122_left

private def box26365_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram122_left 0 0 2 4 (-88199502956227) false).map Grid.toRows)
private def box26365_13_gram123_left : Option (Grid 12) := box26365_13_gram123_leftRows.map Grid.ofRows
private theorem box26365_13_gram123_left_eq : splitChild? row26365Orientation.signs box26365_13_gram122_left 0 0 2 4 (-88199502956227) false = box26365_13_gram123_left := by decide +kernel

private def box26365_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram122_left 0 0 2 4 (-88199502956227) true).map Grid.toRows)
private def box26365_13_gram123_right : Option (Grid 12) := box26365_13_gram123_rightRows.map Grid.ofRows
private theorem box26365_13_gram123_right_eq : splitChild? row26365Orientation.signs box26365_13_gram122_left 0 0 2 4 (-88199502956227) true = box26365_13_gram123_right := by decide +kernel

private theorem box26365_13_gram124_run : box26365_13_gram123_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram123_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram123_left

private def box26365_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram123_left 0 0 2 9 (-152310706543935) false).map Grid.toRows)
private def box26365_13_gram124_left : Option (Grid 12) := box26365_13_gram124_leftRows.map Grid.ofRows
private theorem box26365_13_gram124_left_eq : splitChild? row26365Orientation.signs box26365_13_gram123_left 0 0 2 9 (-152310706543935) false = box26365_13_gram124_left := by decide +kernel

private def box26365_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram123_left 0 0 2 9 (-152310706543935) true).map Grid.toRows)
private def box26365_13_gram124_right : Option (Grid 12) := box26365_13_gram124_rightRows.map Grid.ofRows
private theorem box26365_13_gram124_right_eq : splitChild? row26365Orientation.signs box26365_13_gram123_left 0 0 2 9 (-152310706543935) true = box26365_13_gram124_right := by decide +kernel

private def box26365_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram124_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_13_gram125_run0 : Option (Grid 12) := box26365_13_gram125_run0Rows.map Grid.ofRows
private theorem box26365_13_gram125_run0_eq : (box26365_13_gram124_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_13_gram125_run0 := by decide +kernel

private theorem box26365_13_gram125_run : box26365_13_gram124_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_13_gram125_run0 :=
  box26365_13_gram125_run0_eq

private def box26365_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram125_run0 0 0 2 4 (-97618793091920) false).map Grid.toRows)
private def box26365_13_gram125_left : Option (Grid 12) := box26365_13_gram125_leftRows.map Grid.ofRows
private theorem box26365_13_gram125_left_eq : splitChild? row26365Orientation.signs box26365_13_gram125_run0 0 0 2 4 (-97618793091920) false = box26365_13_gram125_left := by decide +kernel

private def box26365_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram125_run0 0 0 2 4 (-97618793091920) true).map Grid.toRows)
private def box26365_13_gram125_right : Option (Grid 12) := box26365_13_gram125_rightRows.map Grid.ofRows
private theorem box26365_13_gram125_right_eq : splitChild? row26365Orientation.signs box26365_13_gram125_run0 0 0 2 4 (-97618793091920) true = box26365_13_gram125_right := by decide +kernel

private def box26365_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram125_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a25132402140b1a6a186a165329461942194986465935293a84284609340634091409130a297b28790726072a7429642764270423240))).map Grid.toRows)
private def box26365_13_gram126_run0 : Option (Grid 12) := box26365_13_gram126_run0Rows.map Grid.ofRows
private theorem box26365_13_gram126_run0_eq : (box26365_13_gram125_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a25132402140b1a6a186a165329461942194986465935293a84284609340634091409130a297b28790726072a7429642764270423240)) = box26365_13_gram126_run0 := by decide +kernel

private def box26365_13_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram126_run0.bind (run row26365Orientation.signs 7 0x21b8b297b1a5a165b983b5a2b382))).map Grid.toRows)
private def box26365_13_gram126_run32 : Option (Grid 12) := box26365_13_gram126_run32Rows.map Grid.ofRows
private theorem box26365_13_gram126_run32_eq : (box26365_13_gram126_run0.bind (run row26365Orientation.signs 7 0x21b8b297b1a5a165b983b5a2b382)) = box26365_13_gram126_run32 := by decide +kernel

private theorem box26365_13_gram126_run : box26365_13_gram125_left.bind (run row26365Orientation.signs 39 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a25132402140b1a6a186a165329461942194986465935293a84284609340634091409130a297b28790726072a7429642764270423240) = box26365_13_gram126_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a25132402140b1a6a186a165329461942194986465935293a84284609340634091409130a297b28790726072a7429642764270423240 box26365_13_gram126_run0_eq (box26365_13_gram126_run32_eq)

def box26365_13_gram126 : Tree 12 := .close 39 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a25132402140b1a6a186a165329461942194986465935293a84284609340634091409130a297b28790726072a7429642764270423240
private theorem box26365_13_gram126_checked : box26365_13_gram126.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram126_run (by decide +kernel)

private def box26365_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram125_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_13_gram127_run0 : Option (Grid 12) := box26365_13_gram127_run0Rows.map Grid.ofRows
private theorem box26365_13_gram127_run0_eq : (box26365_13_gram125_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_13_gram127_run0 := by decide +kernel

private theorem box26365_13_gram127_run : box26365_13_gram125_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_13_gram127_run0 :=
  box26365_13_gram127_run0_eq

def box26365_13_gram127 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_13_gram127_checked : box26365_13_gram127.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram127_run (by decide +kernel)

def box26365_13_gram125 : Tree 12 := .split 3 0x907270427492 2 4 (-97618793091920) box26365_13_gram126 box26365_13_gram127
private theorem box26365_13_gram125_checked : box26365_13_gram125.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram125_run box26365_13_gram125_left_eq box26365_13_gram125_right_eq box26365_13_gram126_checked box26365_13_gram127_checked

private def box26365_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram124_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_13_gram128_run0 : Option (Grid 12) := box26365_13_gram128_run0Rows.map Grid.ofRows
private theorem box26365_13_gram128_run0_eq : (box26365_13_gram124_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_13_gram128_run0 := by decide +kernel

private theorem box26365_13_gram128_run : box26365_13_gram124_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_13_gram128_run0 :=
  box26365_13_gram128_run0_eq

private def box26365_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram128_run0 0 0 2 4 (-97618793091920) false).map Grid.toRows)
private def box26365_13_gram128_left : Option (Grid 12) := box26365_13_gram128_leftRows.map Grid.ofRows
private theorem box26365_13_gram128_left_eq : splitChild? row26365Orientation.signs box26365_13_gram128_run0 0 0 2 4 (-97618793091920) false = box26365_13_gram128_left := by decide +kernel

private def box26365_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram128_run0 0 0 2 4 (-97618793091920) true).map Grid.toRows)
private def box26365_13_gram128_right : Option (Grid 12) := box26365_13_gram128_rightRows.map Grid.ofRows
private theorem box26365_13_gram128_right_eq : splitChild? row26365Orientation.signs box26365_13_gram128_run0 0 0 2 4 (-97618793091920) true = box26365_13_gram128_right := by decide +kernel

private def box26365_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram128_left.bind (run row26365Orientation.signs 3 0x942090727042))).map Grid.toRows)
private def box26365_13_gram129_run0 : Option (Grid 12) := box26365_13_gram129_run0Rows.map Grid.ofRows
private theorem box26365_13_gram129_run0_eq : (box26365_13_gram128_left.bind (run row26365Orientation.signs 3 0x942090727042)) = box26365_13_gram129_run0 := by decide +kernel

private theorem box26365_13_gram129_run : box26365_13_gram128_left.bind (run row26365Orientation.signs 3 0x942090727042) = box26365_13_gram129_run0 :=
  box26365_13_gram129_run0_eq

def box26365_13_gram129 : Tree 12 := .close 3 0x942090727042
private theorem box26365_13_gram129_checked : box26365_13_gram129.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram129_run (by decide +kernel)

private def box26365_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram128_right.bind (run row26365Orientation.signs 3 0x942090727042))).map Grid.toRows)
private def box26365_13_gram130_run0 : Option (Grid 12) := box26365_13_gram130_run0Rows.map Grid.ofRows
private theorem box26365_13_gram130_run0_eq : (box26365_13_gram128_right.bind (run row26365Orientation.signs 3 0x942090727042)) = box26365_13_gram130_run0 := by decide +kernel

private theorem box26365_13_gram130_run : box26365_13_gram128_right.bind (run row26365Orientation.signs 3 0x942090727042) = box26365_13_gram130_run0 :=
  box26365_13_gram130_run0_eq

def box26365_13_gram130 : Tree 12 := .close 3 0x942090727042
private theorem box26365_13_gram130_checked : box26365_13_gram130.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram130_run (by decide +kernel)

def box26365_13_gram128 : Tree 12 := .split 1 0x7492 2 4 (-97618793091920) box26365_13_gram129 box26365_13_gram130
private theorem box26365_13_gram128_checked : box26365_13_gram128.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram128_run box26365_13_gram128_left_eq box26365_13_gram128_right_eq box26365_13_gram129_checked box26365_13_gram130_checked

def box26365_13_gram124 : Tree 12 := .split 0 0x0 2 9 (-152310706543935) box26365_13_gram125 box26365_13_gram128
private theorem box26365_13_gram124_checked : box26365_13_gram124.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram124_run box26365_13_gram124_left_eq box26365_13_gram124_right_eq box26365_13_gram125_checked box26365_13_gram128_checked

private def box26365_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram123_right.bind (run row26365Orientation.signs 16 0x8042806184708270874084308720609470829072804270428043749284629642))).map Grid.toRows)
private def box26365_13_gram131_run0 : Option (Grid 12) := box26365_13_gram131_run0Rows.map Grid.ofRows
private theorem box26365_13_gram131_run0_eq : (box26365_13_gram123_right.bind (run row26365Orientation.signs 16 0x8042806184708270874084308720609470829072804270428043749284629642)) = box26365_13_gram131_run0 := by decide +kernel

private theorem box26365_13_gram131_run : box26365_13_gram123_right.bind (run row26365Orientation.signs 16 0x8042806184708270874084308720609470829072804270428043749284629642) = box26365_13_gram131_run0 :=
  box26365_13_gram131_run0_eq

def box26365_13_gram131 : Tree 12 := .close 16 0x8042806184708270874084308720609470829072804270428043749284629642
private theorem box26365_13_gram131_checked : box26365_13_gram131.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram131_run (by decide +kernel)

def box26365_13_gram123 : Tree 12 := .split 0 0x0 2 4 (-88199502956227) box26365_13_gram124 box26365_13_gram131
private theorem box26365_13_gram123_checked : box26365_13_gram123.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram123_run box26365_13_gram123_left_eq box26365_13_gram123_right_eq box26365_13_gram124_checked box26365_13_gram131_checked

private theorem box26365_13_gram132_run : box26365_13_gram122_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram122_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram122_right

private def box26365_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram122_right 0 0 2 4 (-88199502956227) false).map Grid.toRows)
private def box26365_13_gram132_left : Option (Grid 12) := box26365_13_gram132_leftRows.map Grid.ofRows
private theorem box26365_13_gram132_left_eq : splitChild? row26365Orientation.signs box26365_13_gram122_right 0 0 2 4 (-88199502956227) false = box26365_13_gram132_left := by decide +kernel

private def box26365_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram122_right 0 0 2 4 (-88199502956227) true).map Grid.toRows)
private def box26365_13_gram132_right : Option (Grid 12) := box26365_13_gram132_rightRows.map Grid.ofRows
private theorem box26365_13_gram132_right_eq : splitChild? row26365Orientation.signs box26365_13_gram122_right 0 0 2 4 (-88199502956227) true = box26365_13_gram132_right := by decide +kernel

private theorem box26365_13_gram133_run : box26365_13_gram132_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram132_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram132_left

private def box26365_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram132_left 0 0 2 9 (-129650994827279) false).map Grid.toRows)
private def box26365_13_gram133_left : Option (Grid 12) := box26365_13_gram133_leftRows.map Grid.ofRows
private theorem box26365_13_gram133_left_eq : splitChild? row26365Orientation.signs box26365_13_gram132_left 0 0 2 9 (-129650994827279) false = box26365_13_gram133_left := by decide +kernel

private def box26365_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram132_left 0 0 2 9 (-129650994827279) true).map Grid.toRows)
private def box26365_13_gram133_right : Option (Grid 12) := box26365_13_gram133_rightRows.map Grid.ofRows
private theorem box26365_13_gram133_right_eq : splitChild? row26365Orientation.signs box26365_13_gram132_left 0 0 2 9 (-129650994827279) true = box26365_13_gram133_right := by decide +kernel

private def box26365_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram133_left.bind (run row26365Orientation.signs 5 0x90727062769260929642))).map Grid.toRows)
private def box26365_13_gram134_run0 : Option (Grid 12) := box26365_13_gram134_run0Rows.map Grid.ofRows
private theorem box26365_13_gram134_run0_eq : (box26365_13_gram133_left.bind (run row26365Orientation.signs 5 0x90727062769260929642)) = box26365_13_gram134_run0 := by decide +kernel

private theorem box26365_13_gram134_run : box26365_13_gram133_left.bind (run row26365Orientation.signs 5 0x90727062769260929642) = box26365_13_gram134_run0 :=
  box26365_13_gram134_run0_eq

private def box26365_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram134_run0 0 0 2 4 (-97618793091920) false).map Grid.toRows)
private def box26365_13_gram134_left : Option (Grid 12) := box26365_13_gram134_leftRows.map Grid.ofRows
private theorem box26365_13_gram134_left_eq : splitChild? row26365Orientation.signs box26365_13_gram134_run0 0 0 2 4 (-97618793091920) false = box26365_13_gram134_left := by decide +kernel

private def box26365_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram134_run0 0 0 2 4 (-97618793091920) true).map Grid.toRows)
private def box26365_13_gram134_right : Option (Grid 12) := box26365_13_gram134_rightRows.map Grid.ofRows
private theorem box26365_13_gram134_right_eq : splitChild? row26365Orientation.signs box26365_13_gram134_run0 0 0 2 4 (-97618793091920) true = box26365_13_gram134_right := by decide +kernel

private def box26365_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram134_left.bind (run row26365Orientation.signs 3 0x209770929042))).map Grid.toRows)
private def box26365_13_gram135_run0 : Option (Grid 12) := box26365_13_gram135_run0Rows.map Grid.ofRows
private theorem box26365_13_gram135_run0_eq : (box26365_13_gram134_left.bind (run row26365Orientation.signs 3 0x209770929042)) = box26365_13_gram135_run0 := by decide +kernel

private theorem box26365_13_gram135_run : box26365_13_gram134_left.bind (run row26365Orientation.signs 3 0x209770929042) = box26365_13_gram135_run0 :=
  box26365_13_gram135_run0_eq

def box26365_13_gram135 : Tree 12 := .close 3 0x209770929042
private theorem box26365_13_gram135_checked : box26365_13_gram135.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram135_run (by decide +kernel)

private def box26365_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram134_right.bind (run row26365Orientation.signs 2 0x90429240))).map Grid.toRows)
private def box26365_13_gram136_run0 : Option (Grid 12) := box26365_13_gram136_run0Rows.map Grid.ofRows
private theorem box26365_13_gram136_run0_eq : (box26365_13_gram134_right.bind (run row26365Orientation.signs 2 0x90429240)) = box26365_13_gram136_run0 := by decide +kernel

private theorem box26365_13_gram136_run : box26365_13_gram134_right.bind (run row26365Orientation.signs 2 0x90429240) = box26365_13_gram136_run0 :=
  box26365_13_gram136_run0_eq

def box26365_13_gram136 : Tree 12 := .close 2 0x90429240
private theorem box26365_13_gram136_checked : box26365_13_gram136.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram136_run (by decide +kernel)

def box26365_13_gram134 : Tree 12 := .split 5 0x90727062769260929642 2 4 (-97618793091920) box26365_13_gram135 box26365_13_gram136
private theorem box26365_13_gram134_checked : box26365_13_gram134.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram134_run box26365_13_gram134_left_eq box26365_13_gram134_right_eq box26365_13_gram135_checked box26365_13_gram136_checked

private def box26365_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram133_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042))).map Grid.toRows)
private def box26365_13_gram137_run0 : Option (Grid 12) := box26365_13_gram137_run0Rows.map Grid.ofRows
private theorem box26365_13_gram137_run0_eq : (box26365_13_gram133_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042)) = box26365_13_gram137_run0 := by decide +kernel

private theorem box26365_13_gram137_run : box26365_13_gram133_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042) = box26365_13_gram137_run0 :=
  box26365_13_gram137_run0_eq

def box26365_13_gram137 : Tree 12 := .close 8 0x72407420706476927492609296429042
private theorem box26365_13_gram137_checked : box26365_13_gram137.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram137_run (by decide +kernel)

def box26365_13_gram133 : Tree 12 := .split 0 0x0 2 9 (-129650994827279) box26365_13_gram134 box26365_13_gram137
private theorem box26365_13_gram133_checked : box26365_13_gram133.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram133_run box26365_13_gram133_left_eq box26365_13_gram133_right_eq box26365_13_gram134_checked box26365_13_gram137_checked

private def box26365_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram132_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042))).map Grid.toRows)
private def box26365_13_gram138_run0 : Option (Grid 12) := box26365_13_gram138_run0Rows.map Grid.ofRows
private theorem box26365_13_gram138_run0_eq : (box26365_13_gram132_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042)) = box26365_13_gram138_run0 := by decide +kernel

private theorem box26365_13_gram138_run : box26365_13_gram132_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042) = box26365_13_gram138_run0 :=
  box26365_13_gram138_run0_eq

def box26365_13_gram138 : Tree 12 := .close 7 0x7420706476927492609296429042
private theorem box26365_13_gram138_checked : box26365_13_gram138.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram138_run (by decide +kernel)

def box26365_13_gram132 : Tree 12 := .split 0 0x0 2 4 (-88199502956227) box26365_13_gram133 box26365_13_gram138
private theorem box26365_13_gram132_checked : box26365_13_gram132.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram132_run box26365_13_gram132_left_eq box26365_13_gram132_right_eq box26365_13_gram133_checked box26365_13_gram138_checked

def box26365_13_gram122 : Tree 12 := .split 0 0x0 2 9 (-140980850685607) box26365_13_gram123 box26365_13_gram132
private theorem box26365_13_gram122_checked : box26365_13_gram122.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram122_run box26365_13_gram122_left_eq box26365_13_gram122_right_eq box26365_13_gram123_checked box26365_13_gram132_checked

private def box26365_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram121_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042))).map Grid.toRows)
private def box26365_13_gram139_run0 : Option (Grid 12) := box26365_13_gram139_run0Rows.map Grid.ofRows
private theorem box26365_13_gram139_run0_eq : (box26365_13_gram121_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042)) = box26365_13_gram139_run0 := by decide +kernel

private theorem box26365_13_gram139_run : box26365_13_gram121_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042) = box26365_13_gram139_run0 :=
  box26365_13_gram139_run0_eq

def box26365_13_gram139 : Tree 12 := .close 7 0x4280824084308420804384628042
private theorem box26365_13_gram139_checked : box26365_13_gram139.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram139_run (by decide +kernel)

def box26365_13_gram121 : Tree 12 := .split 0 0x0 2 4 (-69360922684841) box26365_13_gram122 box26365_13_gram139
private theorem box26365_13_gram121_checked : box26365_13_gram121.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram107_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram121_run box26365_13_gram121_left_eq box26365_13_gram121_right_eq box26365_13_gram122_checked box26365_13_gram139_checked

def box26365_13_gram107 : Tree 12 := .split 1 0x8462 2 9 (-163640562402262) box26365_13_gram108 box26365_13_gram121
theorem box26365_13_gram107_checked : box26365_13_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram107_run box26365_13_gram107_left_eq box26365_13_gram107_right_eq box26365_13_gram108_checked box26365_13_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
