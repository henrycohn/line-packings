module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram1_right.bind (run row26365Orientation.signs 2 0xa2648462))).map Grid.toRows)
private def box26365_10_gram75_run0 : Option (Grid 12) := box26365_10_gram75_run0Rows.map Grid.ofRows
private theorem box26365_10_gram75_run0_eq : (box26365_10_gram1_right.bind (run row26365Orientation.signs 2 0xa2648462)) = box26365_10_gram75_run0 := by decide +kernel

private theorem box26365_10_gram75_run : box26365_10_gram1_right.bind (run row26365Orientation.signs 2 0xa2648462) = box26365_10_gram75_run0 :=
  box26365_10_gram75_run0_eq

private def box26365_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_run0 0 0 2 9 (-161990188302143) false).map Grid.toRows)
private def box26365_10_gram75_left : Option (Grid 12) := box26365_10_gram75_leftRows.map Grid.ofRows
private theorem box26365_10_gram75_left_eq : splitChild? row26365Orientation.signs box26365_10_gram75_run0 0 0 2 9 (-161990188302143) false = box26365_10_gram75_left := by decide +kernel

private def box26365_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_run0 0 0 2 9 (-161990188302143) true).map Grid.toRows)
private def box26365_10_gram75_right : Option (Grid 12) := box26365_10_gram75_rightRows.map Grid.ofRows
private theorem box26365_10_gram75_right_eq : splitChild? row26365Orientation.signs box26365_10_gram75_run0 0 0 2 9 (-161990188302143) true = box26365_10_gram75_right := by decide +kernel

private theorem box26365_10_gram76_run : box26365_10_gram75_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram75_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram75_left

private def box26365_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_left 0 0 2 4 (-68389163570705) false).map Grid.toRows)
private def box26365_10_gram76_left : Option (Grid 12) := box26365_10_gram76_leftRows.map Grid.ofRows
private theorem box26365_10_gram76_left_eq : splitChild? row26365Orientation.signs box26365_10_gram75_left 0 0 2 4 (-68389163570705) false = box26365_10_gram76_left := by decide +kernel

private def box26365_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_left 0 0 2 4 (-68389163570705) true).map Grid.toRows)
private def box26365_10_gram76_right : Option (Grid 12) := box26365_10_gram76_rightRows.map Grid.ofRows
private theorem box26365_10_gram76_right_eq : splitChild? row26365Orientation.signs box26365_10_gram75_left 0 0 2 4 (-68389163570705) true = box26365_10_gram76_right := by decide +kernel

private theorem box26365_10_gram77_run : box26365_10_gram76_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram76_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram76_left

private def box26365_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram76_left 0 0 2 9 (-184920933208459) false).map Grid.toRows)
private def box26365_10_gram77_left : Option (Grid 12) := box26365_10_gram77_leftRows.map Grid.ofRows
private theorem box26365_10_gram77_left_eq : splitChild? row26365Orientation.signs box26365_10_gram76_left 0 0 2 9 (-184920933208459) false = box26365_10_gram77_left := by decide +kernel

private def box26365_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram76_left 0 0 2 9 (-184920933208459) true).map Grid.toRows)
private def box26365_10_gram77_right : Option (Grid 12) := box26365_10_gram77_rightRows.map Grid.ofRows
private theorem box26365_10_gram77_right_eq : splitChild? row26365Orientation.signs box26365_10_gram76_left 0 0 2 9 (-184920933208459) true = box26365_10_gram77_right := by decide +kernel

private def box26365_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram77_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_10_gram78_run0 : Option (Grid 12) := box26365_10_gram78_run0Rows.map Grid.ofRows
private theorem box26365_10_gram78_run0_eq : (box26365_10_gram77_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_10_gram78_run0 := by decide +kernel

private theorem box26365_10_gram78_run : box26365_10_gram77_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_10_gram78_run0 :=
  box26365_10_gram78_run0_eq

private def box26365_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram78_run0 0 0 2 4 (-88284655155887) false).map Grid.toRows)
private def box26365_10_gram78_left : Option (Grid 12) := box26365_10_gram78_leftRows.map Grid.ofRows
private theorem box26365_10_gram78_left_eq : splitChild? row26365Orientation.signs box26365_10_gram78_run0 0 0 2 4 (-88284655155887) false = box26365_10_gram78_left := by decide +kernel

private def box26365_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram78_run0 0 0 2 4 (-88284655155887) true).map Grid.toRows)
private def box26365_10_gram78_right : Option (Grid 12) := box26365_10_gram78_rightRows.map Grid.ofRows
private theorem box26365_10_gram78_right_eq : splitChild? row26365Orientation.signs box26365_10_gram78_run0 0 0 2 4 (-88284655155887) true = box26365_10_gram78_right := by decide +kernel

private def box26365_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram78_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_10_gram79_run0 : Option (Grid 12) := box26365_10_gram79_run0Rows.map Grid.ofRows
private theorem box26365_10_gram79_run0_eq : (box26365_10_gram78_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_10_gram79_run0 := by decide +kernel

private theorem box26365_10_gram79_run : box26365_10_gram78_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_10_gram79_run0 :=
  box26365_10_gram79_run0_eq

private def box26365_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram79_run0 0 0 2 9 (-196386305661617) false).map Grid.toRows)
private def box26365_10_gram79_left : Option (Grid 12) := box26365_10_gram79_leftRows.map Grid.ofRows
private theorem box26365_10_gram79_left_eq : splitChild? row26365Orientation.signs box26365_10_gram79_run0 0 0 2 9 (-196386305661617) false = box26365_10_gram79_left := by decide +kernel

private def box26365_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram79_run0 0 0 2 9 (-196386305661617) true).map Grid.toRows)
private def box26365_10_gram79_right : Option (Grid 12) := box26365_10_gram79_rightRows.map Grid.ofRows
private theorem box26365_10_gram79_right_eq : splitChild? row26365Orientation.signs box26365_10_gram79_run0 0 0 2 9 (-196386305661617) true = box26365_10_gram79_right := by decide +kernel

private def box26365_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram79_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241a82187215421846098408740634021406120b287a165217498649042604287618061762184607140713073206074736465939072714270425293769274929642))).map Grid.toRows)
private def box26365_10_gram80_run0 : Option (Grid 12) := box26365_10_gram80_run0Rows.map Grid.ofRows
private theorem box26365_10_gram80_run0_eq : (box26365_10_gram79_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241a82187215421846098408740634021406120b287a165217498649042604287618061762184607140713073206074736465939072714270425293769274929642)) = box26365_10_gram80_run0 := by decide +kernel

private def box26365_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram80_run0.bind (run row26365Orientation.signs 27 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241))).map Grid.toRows)
private def box26365_10_gram80_run32 : Option (Grid 12) := box26365_10_gram80_run32Rows.map Grid.ofRows
private theorem box26365_10_gram80_run32_eq : (box26365_10_gram80_run0.bind (run row26365Orientation.signs 27 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241)) = box26365_10_gram80_run32 := by decide +kernel

private theorem box26365_10_gram80_run : box26365_10_gram79_left.bind (run row26365Orientation.signs 59 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241a82187215421846098408740634021406120b287a165217498649042604287618061762184607140713073206074736465939072714270425293769274929642) = box26365_10_gram80_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241a82187215421846098408740634021406120b287a165217498649042604287618061762184607140713073206074736465939072714270425293769274929642 box26365_10_gram80_run0_eq (box26365_10_gram80_run32_eq)

def box26365_10_gram80 : Tree 12 := .close 59 0x21b8b297b1a5b5428132b980b480984082403240b287b1a6a186a16565935293b4838143b382b0829082b97261428042826180613241a82187215421846098408740634021406120b287a165217498649042604287618061762184607140713073206074736465939072714270425293769274929642
private theorem box26365_10_gram80_checked : box26365_10_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram79_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram80_run (by decide +kernel)

private def box26365_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram79_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a1655293b4838143b382b0828042826180613241a821872184602140b287619421749042604287617140913071307320907260727142704273646593769274929642))).map Grid.toRows)
private def box26365_10_gram81_run0 : Option (Grid 12) := box26365_10_gram81_run0Rows.map Grid.ofRows
private theorem box26365_10_gram81_run0_eq : (box26365_10_gram79_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a1655293b4838143b382b0828042826180613241a821872184602140b287619421749042604287617140913071307320907260727142704273646593769274929642)) = box26365_10_gram81_run0 := by decide +kernel

private def box26365_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram81_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a165))).map Grid.toRows)
private def box26365_10_gram81_run32 : Option (Grid 12) := box26365_10_gram81_run32Rows.map Grid.ofRows
private theorem box26365_10_gram81_run32_eq : (box26365_10_gram81_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a165)) = box26365_10_gram81_run32 := by decide +kernel

private theorem box26365_10_gram81_run : box26365_10_gram79_right.bind (run row26365Orientation.signs 46 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a1655293b4838143b382b0828042826180613241a821872184602140b287619421749042604287617140913071307320907260727142704273646593769274929642) = box26365_10_gram81_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a1655293b4838143b382b0828042826180613241a821872184602140b287619421749042604287617140913071307320907260727142704273646593769274929642 box26365_10_gram81_run0_eq (box26365_10_gram81_run32_eq)

def box26365_10_gram81 : Tree 12 := .close 46 0x21b8b297b1a5b972b5425421b980b48098408240b287b1a6a186a1655293b4838143b382b0828042826180613241a821872184602140b287619421749042604287617140913071307320907260727142704273646593769274929642
private theorem box26365_10_gram81_checked : box26365_10_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram79_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram81_run (by decide +kernel)

def box26365_10_gram79 : Tree 12 := .split 1 0x3240 2 9 (-196386305661617) box26365_10_gram80 box26365_10_gram81
private theorem box26365_10_gram79_checked : box26365_10_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram78_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram79_run box26365_10_gram79_left_eq box26365_10_gram79_right_eq box26365_10_gram80_checked box26365_10_gram81_checked

private def box26365_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram78_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042))).map Grid.toRows)
private def box26365_10_gram82_run0 : Option (Grid 12) := box26365_10_gram82_run0Rows.map Grid.ofRows
private theorem box26365_10_gram82_run0_eq : (box26365_10_gram78_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042)) = box26365_10_gram82_run0 := by decide +kernel

private theorem box26365_10_gram82_run : box26365_10_gram78_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042) = box26365_10_gram82_run0 :=
  box26365_10_gram82_run0_eq

def box26365_10_gram82 : Tree 12 := .close 11 0x80728042847087408430872080437492846280427042
private theorem box26365_10_gram82_checked : box26365_10_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram82_run (by decide +kernel)

def box26365_10_gram78 : Tree 12 := .split 1 0x7492 2 4 (-88284655155887) box26365_10_gram79 box26365_10_gram82
private theorem box26365_10_gram78_checked : box26365_10_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram78_run box26365_10_gram78_left_eq box26365_10_gram78_right_eq box26365_10_gram79_checked box26365_10_gram82_checked

private def box26365_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram77_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_10_gram83_run0 : Option (Grid 12) := box26365_10_gram83_run0Rows.map Grid.ofRows
private theorem box26365_10_gram83_run0_eq : (box26365_10_gram77_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_10_gram83_run0 := by decide +kernel

private theorem box26365_10_gram83_run : box26365_10_gram77_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_10_gram83_run0 :=
  box26365_10_gram83_run0_eq

private def box26365_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram83_run0 0 0 2 4 (-88284655155887) false).map Grid.toRows)
private def box26365_10_gram83_left : Option (Grid 12) := box26365_10_gram83_leftRows.map Grid.ofRows
private theorem box26365_10_gram83_left_eq : splitChild? row26365Orientation.signs box26365_10_gram83_run0 0 0 2 4 (-88284655155887) false = box26365_10_gram83_left := by decide +kernel

private def box26365_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram83_run0 0 0 2 4 (-88284655155887) true).map Grid.toRows)
private def box26365_10_gram83_right : Option (Grid 12) := box26365_10_gram83_rightRows.map Grid.ofRows
private theorem box26365_10_gram83_right_eq : splitChild? row26365Orientation.signs box26365_10_gram83_run0 0 0 2 4 (-88284655155887) true = box26365_10_gram83_right := by decide +kernel

private theorem box26365_10_gram84_run : box26365_10_gram83_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram83_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram83_left

private def box26365_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram83_left 0 0 2 9 (-173455560755301) false).map Grid.toRows)
private def box26365_10_gram84_left : Option (Grid 12) := box26365_10_gram84_leftRows.map Grid.ofRows
private theorem box26365_10_gram84_left_eq : splitChild? row26365Orientation.signs box26365_10_gram83_left 0 0 2 9 (-173455560755301) false = box26365_10_gram84_left := by decide +kernel

private def box26365_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram83_left 0 0 2 9 (-173455560755301) true).map Grid.toRows)
private def box26365_10_gram84_right : Option (Grid 12) := box26365_10_gram84_rightRows.map Grid.ofRows
private theorem box26365_10_gram84_right_eq : splitChild? row26365Orientation.signs box26365_10_gram83_left 0 0 2 9 (-173455560755301) true = box26365_10_gram84_right := by decide +kernel

private def box26365_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram84_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b082804265a18261526180613241a8218721846087402140a18661942194a84290426042806190418460914091307120a297b28790726072a74287427042769274929642))).map Grid.toRows)
private def box26365_10_gram85_run0 : Option (Grid 12) := box26365_10_gram85_run0Rows.map Grid.ofRows
private theorem box26365_10_gram85_run0_eq : (box26365_10_gram84_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b082804265a18261526180613241a8218721846087402140a18661942194a84290426042806190418460914091307120a297b28790726072a74287427042769274929642)) = box26365_10_gram85_run0 := by decide +kernel

private def box26365_10_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram85_run0.bind (run row26365Orientation.signs 25 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b0828042))).map Grid.toRows)
private def box26365_10_gram85_run32 : Option (Grid 12) := box26365_10_gram85_run32Rows.map Grid.ofRows
private theorem box26365_10_gram85_run32_eq : (box26365_10_gram85_run0.bind (run row26365Orientation.signs 25 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b0828042)) = box26365_10_gram85_run32 := by decide +kernel

private theorem box26365_10_gram85_run : box26365_10_gram84_left.bind (run row26365Orientation.signs 57 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b082804265a18261526180613241a8218721846087402140a18661942194a84290426042806190418460914091307120a297b28790726072a74287427042769274929642) = box26365_10_gram85_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b082804265a18261526180613241a8218721846087402140a18661942194a84290426042806190418460914091307120a297b28790726072a74287427042769274929642 box26365_10_gram85_run0_eq (box26365_10_gram85_run32_eq)

def box26365_10_gram85 : Tree 12 := .close 57 0x21b8b297b1a5a165b972b54265a152a1a2615421b980b480984082408420b287b1a6a186a1655293b4838143b382b082804265a18261526180613241a8218721846087402140a18661942194a84290426042806190418460914091307120a297b28790726072a74287427042769274929642
private theorem box26365_10_gram85_checked : box26365_10_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram85_run (by decide +kernel)

private def box26365_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram84_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240a1655293b483b382b082804265a1826180613241846093402140b287a186a165619421946593904260429140913090726072a84287427042a297769274929642))).map Grid.toRows)
private def box26365_10_gram86_run0 : Option (Grid 12) := box26365_10_gram86_run0Rows.map Grid.ofRows
private theorem box26365_10_gram86_run0_eq : (box26365_10_gram84_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240a1655293b483b382b082804265a1826180613241846093402140b287a186a165619421946593904260429140913090726072a84287427042a297769274929642)) = box26365_10_gram86_run0 := by decide +kernel

private def box26365_10_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram86_run0.bind (run row26365Orientation.signs 13 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240))).map Grid.toRows)
private def box26365_10_gram86_run32 : Option (Grid 12) := box26365_10_gram86_run32Rows.map Grid.ofRows
private theorem box26365_10_gram86_run32_eq : (box26365_10_gram86_run0.bind (run row26365Orientation.signs 13 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240)) = box26365_10_gram86_run32 := by decide +kernel

private theorem box26365_10_gram86_run : box26365_10_gram84_right.bind (run row26365Orientation.signs 45 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240a1655293b483b382b082804265a1826180613241846093402140b287a186a165619421946593904260429140913090726072a84287427042a297769274929642) = box26365_10_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 13 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240a1655293b483b382b082804265a1826180613241846093402140b287a186a165619421946593904260429140913090726072a84287427042a297769274929642 box26365_10_gram86_run0_eq (box26365_10_gram86_run32_eq)

def box26365_10_gram86 : Tree 12 := .close 45 0x21b8b297b1a5b542813252a1a2615421b980b480984082403240a1655293b483b382b082804265a1826180613241846093402140b287a186a165619421946593904260429140913090726072a84287427042a297769274929642
private theorem box26365_10_gram86_checked : box26365_10_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram86_run (by decide +kernel)

def box26365_10_gram84 : Tree 12 := .split 0 0x0 2 9 (-173455560755301) box26365_10_gram85 box26365_10_gram86
private theorem box26365_10_gram84_checked : box26365_10_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram84_run box26365_10_gram84_left_eq box26365_10_gram84_right_eq box26365_10_gram85_checked box26365_10_gram86_checked

private def box26365_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram83_right.bind (run row26365Orientation.signs 12 0x807280428460874084306074804374928462764280427042))).map Grid.toRows)
private def box26365_10_gram87_run0 : Option (Grid 12) := box26365_10_gram87_run0Rows.map Grid.ofRows
private theorem box26365_10_gram87_run0_eq : (box26365_10_gram83_right.bind (run row26365Orientation.signs 12 0x807280428460874084306074804374928462764280427042)) = box26365_10_gram87_run0 := by decide +kernel

private theorem box26365_10_gram87_run : box26365_10_gram83_right.bind (run row26365Orientation.signs 12 0x807280428460874084306074804374928462764280427042) = box26365_10_gram87_run0 :=
  box26365_10_gram87_run0_eq

def box26365_10_gram87 : Tree 12 := .close 12 0x807280428460874084306074804374928462764280427042
private theorem box26365_10_gram87_checked : box26365_10_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram87_run (by decide +kernel)

def box26365_10_gram83 : Tree 12 := .split 1 0x7492 2 4 (-88284655155887) box26365_10_gram84 box26365_10_gram87
private theorem box26365_10_gram83_checked : box26365_10_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram77_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram83_run box26365_10_gram83_left_eq box26365_10_gram83_right_eq box26365_10_gram84_checked box26365_10_gram87_checked

def box26365_10_gram77 : Tree 12 := .split 0 0x0 2 9 (-184920933208459) box26365_10_gram78 box26365_10_gram83
private theorem box26365_10_gram77_checked : box26365_10_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram77_run box26365_10_gram77_left_eq box26365_10_gram77_right_eq box26365_10_gram78_checked box26365_10_gram83_checked

private def box26365_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram76_right.bind (run row26365Orientation.signs 9 0x8430842082a6a294a26480438462a8428042))).map Grid.toRows)
private def box26365_10_gram88_run0 : Option (Grid 12) := box26365_10_gram88_run0Rows.map Grid.ofRows
private theorem box26365_10_gram88_run0_eq : (box26365_10_gram76_right.bind (run row26365Orientation.signs 9 0x8430842082a6a294a26480438462a8428042)) = box26365_10_gram88_run0 := by decide +kernel

private theorem box26365_10_gram88_run : box26365_10_gram76_right.bind (run row26365Orientation.signs 9 0x8430842082a6a294a26480438462a8428042) = box26365_10_gram88_run0 :=
  box26365_10_gram88_run0_eq

def box26365_10_gram88 : Tree 12 := .close 9 0x8430842082a6a294a26480438462a8428042
private theorem box26365_10_gram88_checked : box26365_10_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram88_run (by decide +kernel)

def box26365_10_gram76 : Tree 12 := .split 0 0x0 2 4 (-68389163570705) box26365_10_gram77 box26365_10_gram88
private theorem box26365_10_gram76_checked : box26365_10_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram75_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram76_run box26365_10_gram76_left_eq box26365_10_gram76_right_eq box26365_10_gram77_checked box26365_10_gram88_checked

private theorem box26365_10_gram89_run : box26365_10_gram75_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram75_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram75_right

private def box26365_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_right 0 0 2 4 (-68389163570705) false).map Grid.toRows)
private def box26365_10_gram89_left : Option (Grid 12) := box26365_10_gram89_leftRows.map Grid.ofRows
private theorem box26365_10_gram89_left_eq : splitChild? row26365Orientation.signs box26365_10_gram75_right 0 0 2 4 (-68389163570705) false = box26365_10_gram89_left := by decide +kernel

private def box26365_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram75_right 0 0 2 4 (-68389163570705) true).map Grid.toRows)
private def box26365_10_gram89_right : Option (Grid 12) := box26365_10_gram89_rightRows.map Grid.ofRows
private theorem box26365_10_gram89_right_eq : splitChild? row26365Orientation.signs box26365_10_gram75_right 0 0 2 4 (-68389163570705) true = box26365_10_gram89_right := by decide +kernel

private theorem box26365_10_gram90_run : box26365_10_gram89_left.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram89_left :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram89_left

private def box26365_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram89_left 0 0 2 9 (-139059443395828) false).map Grid.toRows)
private def box26365_10_gram90_left : Option (Grid 12) := box26365_10_gram90_leftRows.map Grid.ofRows
private theorem box26365_10_gram90_left_eq : splitChild? row26365Orientation.signs box26365_10_gram89_left 0 0 2 9 (-139059443395828) false = box26365_10_gram90_left := by decide +kernel

private def box26365_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram89_left 0 0 2 9 (-139059443395828) true).map Grid.toRows)
private def box26365_10_gram90_right : Option (Grid 12) := box26365_10_gram90_rightRows.map Grid.ofRows
private theorem box26365_10_gram90_right_eq : splitChild? row26365Orientation.signs box26365_10_gram89_left 0 0 2 9 (-139059443395828) true = box26365_10_gram90_right := by decide +kernel

private def box26365_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram90_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_10_gram91_run0 : Option (Grid 12) := box26365_10_gram91_run0Rows.map Grid.ofRows
private theorem box26365_10_gram91_run0_eq : (box26365_10_gram90_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_10_gram91_run0 := by decide +kernel

private theorem box26365_10_gram91_run : box26365_10_gram90_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_10_gram91_run0 :=
  box26365_10_gram91_run0_eq

private def box26365_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram91_run0 0 0 2 4 (-88284655155887) false).map Grid.toRows)
private def box26365_10_gram91_left : Option (Grid 12) := box26365_10_gram91_leftRows.map Grid.ofRows
private theorem box26365_10_gram91_left_eq : splitChild? row26365Orientation.signs box26365_10_gram91_run0 0 0 2 4 (-88284655155887) false = box26365_10_gram91_left := by decide +kernel

private def box26365_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram91_run0 0 0 2 4 (-88284655155887) true).map Grid.toRows)
private def box26365_10_gram91_right : Option (Grid 12) := box26365_10_gram91_rightRows.map Grid.ofRows
private theorem box26365_10_gram91_right_eq : splitChild? row26365Orientation.signs box26365_10_gram91_run0 0 0 2 4 (-88284655155887) true = box26365_10_gram91_right := by decide +kernel

private def box26365_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram91_left.bind (run row26365Orientation.signs 3 0xa264a7423240))).map Grid.toRows)
private def box26365_10_gram92_run0 : Option (Grid 12) := box26365_10_gram92_run0Rows.map Grid.ofRows
private theorem box26365_10_gram92_run0_eq : (box26365_10_gram91_left.bind (run row26365Orientation.signs 3 0xa264a7423240)) = box26365_10_gram92_run0 := by decide +kernel

private theorem box26365_10_gram92_run : box26365_10_gram91_left.bind (run row26365Orientation.signs 3 0xa264a7423240) = box26365_10_gram92_run0 :=
  box26365_10_gram92_run0_eq

private def box26365_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram92_run0 0 0 2 9 (-150524815848986) false).map Grid.toRows)
private def box26365_10_gram92_left : Option (Grid 12) := box26365_10_gram92_leftRows.map Grid.ofRows
private theorem box26365_10_gram92_left_eq : splitChild? row26365Orientation.signs box26365_10_gram92_run0 0 0 2 9 (-150524815848986) false = box26365_10_gram92_left := by decide +kernel

private def box26365_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram92_run0 0 0 2 9 (-150524815848986) true).map Grid.toRows)
private def box26365_10_gram92_right : Option (Grid 12) := box26365_10_gram92_rightRows.map Grid.ofRows
private theorem box26365_10_gram92_right_eq : splitChild? row26365Orientation.signs box26365_10_gram92_run0 0 0 2 9 (-150524815848986) true = box26365_10_gram92_right := by decide +kernel

private def box26365_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram92_left.bind (run row26365Orientation.signs 32 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061a951a25132418460934091402140b287a186a165619421949864a06465935293904260428460934063409140913060949072a84287427042a297639474929642))).map Grid.toRows)
private def box26365_10_gram93_run0 : Option (Grid 12) := box26365_10_gram93_run0Rows.map Grid.ofRows
private theorem box26365_10_gram93_run0_eq : (box26365_10_gram92_left.bind (run row26365Orientation.signs 32 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061a951a25132418460934091402140b287a186a165619421949864a06465935293904260428460934063409140913060949072a84287427042a297639474929642)) = box26365_10_gram93_run0 := by decide +kernel

private def box26365_10_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram93_run0.bind (run row26365Orientation.signs 25 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061))).map Grid.toRows)
private def box26365_10_gram93_run32 : Option (Grid 12) := box26365_10_gram93_run32Rows.map Grid.ofRows
private theorem box26365_10_gram93_run32_eq : (box26365_10_gram93_run0.bind (run row26365Orientation.signs 25 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061)) = box26365_10_gram93_run32 := by decide +kernel

private theorem box26365_10_gram93_run : box26365_10_gram92_left.bind (run row26365Orientation.signs 57 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061a951a25132418460934091402140b287a186a165619421949864a06465935293904260428460934063409140913060949072a84287427042a297639474929642) = box26365_10_gram93_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061a951a25132418460934091402140b287a186a165619421949864a06465935293904260428460934063409140913060949072a84287427042a297639474929642 box26365_10_gram93_run0_eq (box26365_10_gram93_run32_eq)

def box26365_10_gram93 : Tree 12 := .close 57 0xb472b281b48082408420b1a9b0a9b9a7b297b1a5a195a094b983b483b5a2b382b082a74280429832813252a1a26182618061a951a25132418460934091402140b287a186a165619421949864a06465935293904260428460934063409140913060949072a84287427042a297639474929642
private theorem box26365_10_gram93_checked : box26365_10_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram93_run (by decide +kernel)

private def box26365_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram92_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_10_gram94_run0 : Option (Grid 12) := box26365_10_gram94_run0Rows.map Grid.ofRows
private theorem box26365_10_gram94_run0_eq : (box26365_10_gram92_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_10_gram94_run0 := by decide +kernel

private theorem box26365_10_gram94_run : box26365_10_gram92_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_10_gram94_run0 :=
  box26365_10_gram94_run0_eq

private def box26365_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram94_run0 0 0 2 4 (-98232400948478) false).map Grid.toRows)
private def box26365_10_gram94_left : Option (Grid 12) := box26365_10_gram94_leftRows.map Grid.ofRows
private theorem box26365_10_gram94_left_eq : splitChild? row26365Orientation.signs box26365_10_gram94_run0 0 0 2 4 (-98232400948478) false = box26365_10_gram94_left := by decide +kernel

private def box26365_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram94_run0 0 0 2 4 (-98232400948478) true).map Grid.toRows)
private def box26365_10_gram94_right : Option (Grid 12) := box26365_10_gram94_rightRows.map Grid.ofRows
private theorem box26365_10_gram94_right_eq : splitChild? row26365Orientation.signs box26365_10_gram94_run0 0 0 2 4 (-98232400948478) true = box26365_10_gram94_right := by decide +kernel

private def box26365_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram94_left.bind (run row26365Orientation.signs 3 0x942090727042))).map Grid.toRows)
private def box26365_10_gram95_run0 : Option (Grid 12) := box26365_10_gram95_run0Rows.map Grid.ofRows
private theorem box26365_10_gram95_run0_eq : (box26365_10_gram94_left.bind (run row26365Orientation.signs 3 0x942090727042)) = box26365_10_gram95_run0 := by decide +kernel

private theorem box26365_10_gram95_run : box26365_10_gram94_left.bind (run row26365Orientation.signs 3 0x942090727042) = box26365_10_gram95_run0 :=
  box26365_10_gram95_run0_eq

def box26365_10_gram95 : Tree 12 := .close 3 0x942090727042
private theorem box26365_10_gram95_checked : box26365_10_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram95_run (by decide +kernel)

private def box26365_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram94_right.bind (run row26365Orientation.signs 1 0x9042))).map Grid.toRows)
private def box26365_10_gram96_run0 : Option (Grid 12) := box26365_10_gram96_run0Rows.map Grid.ofRows
private theorem box26365_10_gram96_run0_eq : (box26365_10_gram94_right.bind (run row26365Orientation.signs 1 0x9042)) = box26365_10_gram96_run0 := by decide +kernel

private theorem box26365_10_gram96_run : box26365_10_gram94_right.bind (run row26365Orientation.signs 1 0x9042) = box26365_10_gram96_run0 :=
  box26365_10_gram96_run0_eq

def box26365_10_gram96 : Tree 12 := .close 1 0x9042
private theorem box26365_10_gram96_checked : box26365_10_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram94_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram96_run (by decide +kernel)

def box26365_10_gram94 : Tree 12 := .split 3 0x907270427492 2 4 (-98232400948478) box26365_10_gram95 box26365_10_gram96
private theorem box26365_10_gram94_checked : box26365_10_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram94_run box26365_10_gram94_left_eq box26365_10_gram94_right_eq box26365_10_gram95_checked box26365_10_gram96_checked

def box26365_10_gram92 : Tree 12 := .split 3 0xa264a7423240 2 9 (-150524815848986) box26365_10_gram93 box26365_10_gram94
private theorem box26365_10_gram92_checked : box26365_10_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram92_run box26365_10_gram92_left_eq box26365_10_gram92_right_eq box26365_10_gram93_checked box26365_10_gram94_checked

private def box26365_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram91_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042))).map Grid.toRows)
private def box26365_10_gram97_run0 : Option (Grid 12) := box26365_10_gram97_run0Rows.map Grid.ofRows
private theorem box26365_10_gram97_run0_eq : (box26365_10_gram91_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042)) = box26365_10_gram97_run0 := by decide +kernel

private theorem box26365_10_gram97_run : box26365_10_gram91_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042) = box26365_10_gram97_run0 :=
  box26365_10_gram97_run0_eq

def box26365_10_gram97 : Tree 12 := .close 11 0x80728042847087408430872080437492846280427042
private theorem box26365_10_gram97_checked : box26365_10_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram97_run (by decide +kernel)

def box26365_10_gram91 : Tree 12 := .split 1 0x7492 2 4 (-88284655155887) box26365_10_gram92 box26365_10_gram97
private theorem box26365_10_gram91_checked : box26365_10_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram91_run box26365_10_gram91_left_eq box26365_10_gram91_right_eq box26365_10_gram92_checked box26365_10_gram97_checked

private def box26365_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram90_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_10_gram98_run0 : Option (Grid 12) := box26365_10_gram98_run0Rows.map Grid.ofRows
private theorem box26365_10_gram98_run0_eq : (box26365_10_gram90_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_10_gram98_run0 := by decide +kernel

private theorem box26365_10_gram98_run : box26365_10_gram90_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_10_gram98_run0 :=
  box26365_10_gram98_run0_eq

private def box26365_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram98_run0 0 0 2 4 (-88284655155887) false).map Grid.toRows)
private def box26365_10_gram98_left : Option (Grid 12) := box26365_10_gram98_leftRows.map Grid.ofRows
private theorem box26365_10_gram98_left_eq : splitChild? row26365Orientation.signs box26365_10_gram98_run0 0 0 2 4 (-88284655155887) false = box26365_10_gram98_left := by decide +kernel

private def box26365_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram98_run0 0 0 2 4 (-88284655155887) true).map Grid.toRows)
private def box26365_10_gram98_right : Option (Grid 12) := box26365_10_gram98_rightRows.map Grid.ofRows
private theorem box26365_10_gram98_right_eq : splitChild? row26365Orientation.signs box26365_10_gram98_run0 0 0 2 4 (-88284655155887) true = box26365_10_gram98_right := by decide +kernel

private def box26365_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram98_left.bind (run row26365Orientation.signs 11 0x90749072742070967492609290727062964276429042))).map Grid.toRows)
private def box26365_10_gram99_run0 : Option (Grid 12) := box26365_10_gram99_run0Rows.map Grid.ofRows
private theorem box26365_10_gram99_run0_eq : (box26365_10_gram98_left.bind (run row26365Orientation.signs 11 0x90749072742070967492609290727062964276429042)) = box26365_10_gram99_run0 := by decide +kernel

private theorem box26365_10_gram99_run : box26365_10_gram98_left.bind (run row26365Orientation.signs 11 0x90749072742070967492609290727062964276429042) = box26365_10_gram99_run0 :=
  box26365_10_gram99_run0_eq

def box26365_10_gram99 : Tree 12 := .close 11 0x90749072742070967492609290727062964276429042
private theorem box26365_10_gram99_checked : box26365_10_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram99_run (by decide +kernel)

private def box26365_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram98_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042))).map Grid.toRows)
private def box26365_10_gram100_run0 : Option (Grid 12) := box26365_10_gram100_run0Rows.map Grid.ofRows
private theorem box26365_10_gram100_run0_eq : (box26365_10_gram98_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042)) = box26365_10_gram100_run0 := by decide +kernel

private theorem box26365_10_gram100_run : box26365_10_gram98_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042) = box26365_10_gram100_run0 :=
  box26365_10_gram100_run0_eq

def box26365_10_gram100 : Tree 12 := .close 6 0x742070646092964276429042
private theorem box26365_10_gram100_checked : box26365_10_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram100_run (by decide +kernel)

def box26365_10_gram98 : Tree 12 := .split 1 0x7492 2 4 (-88284655155887) box26365_10_gram99 box26365_10_gram100
private theorem box26365_10_gram98_checked : box26365_10_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram98_run box26365_10_gram98_left_eq box26365_10_gram98_right_eq box26365_10_gram99_checked box26365_10_gram100_checked

def box26365_10_gram90 : Tree 12 := .split 0 0x0 2 9 (-139059443395828) box26365_10_gram91 box26365_10_gram98
private theorem box26365_10_gram90_checked : box26365_10_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram90_run box26365_10_gram90_left_eq box26365_10_gram90_right_eq box26365_10_gram91_checked box26365_10_gram98_checked

private def box26365_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram89_right.bind (run row26365Orientation.signs 5 0x82408420804384628042))).map Grid.toRows)
private def box26365_10_gram101_run0 : Option (Grid 12) := box26365_10_gram101_run0Rows.map Grid.ofRows
private theorem box26365_10_gram101_run0_eq : (box26365_10_gram89_right.bind (run row26365Orientation.signs 5 0x82408420804384628042)) = box26365_10_gram101_run0 := by decide +kernel

private theorem box26365_10_gram101_run : box26365_10_gram89_right.bind (run row26365Orientation.signs 5 0x82408420804384628042) = box26365_10_gram101_run0 :=
  box26365_10_gram101_run0_eq

def box26365_10_gram101 : Tree 12 := .close 5 0x82408420804384628042
private theorem box26365_10_gram101_checked : box26365_10_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram101_run (by decide +kernel)

def box26365_10_gram89 : Tree 12 := .split 0 0x0 2 4 (-68389163570705) box26365_10_gram90 box26365_10_gram101
private theorem box26365_10_gram89_checked : box26365_10_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram75_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram89_run box26365_10_gram89_left_eq box26365_10_gram89_right_eq box26365_10_gram90_checked box26365_10_gram101_checked

def box26365_10_gram75 : Tree 12 := .split 2 0xa2648462 2 9 (-161990188302143) box26365_10_gram76 box26365_10_gram89
theorem box26365_10_gram75_checked : box26365_10_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram75_run box26365_10_gram75_left_eq box26365_10_gram75_right_eq box26365_10_gram76_checked box26365_10_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
