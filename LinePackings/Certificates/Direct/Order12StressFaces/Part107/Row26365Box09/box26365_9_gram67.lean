module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_9_gram67_run0 : Option (Grid 12) := box26365_9_gram67_run0Rows.map Grid.ofRows
private theorem box26365_9_gram67_run0_eq : (box26365_9_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_9_gram67_run0 := by decide +kernel

private theorem box26365_9_gram67_run : box26365_9_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_9_gram67_run0 :=
  box26365_9_gram67_run0_eq

private def box26365_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_run0 0 0 2 9 (-161441033371360) false).map Grid.toRows)
private def box26365_9_gram67_left : Option (Grid 12) := box26365_9_gram67_leftRows.map Grid.ofRows
private theorem box26365_9_gram67_left_eq : splitChild? row26365Orientation.signs box26365_9_gram67_run0 0 0 2 9 (-161441033371360) false = box26365_9_gram67_left := by decide +kernel

private def box26365_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_run0 0 0 2 9 (-161441033371360) true).map Grid.toRows)
private def box26365_9_gram67_right : Option (Grid 12) := box26365_9_gram67_rightRows.map Grid.ofRows
private theorem box26365_9_gram67_right_eq : splitChild? row26365Orientation.signs box26365_9_gram67_run0 0 0 2 9 (-161441033371360) true = box26365_9_gram67_right := by decide +kernel

private theorem box26365_9_gram68_run : box26365_9_gram67_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram67_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram67_left

private def box26365_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_left 0 0 2 4 (-68060644510635) false).map Grid.toRows)
private def box26365_9_gram68_left : Option (Grid 12) := box26365_9_gram68_leftRows.map Grid.ofRows
private theorem box26365_9_gram68_left_eq : splitChild? row26365Orientation.signs box26365_9_gram67_left 0 0 2 4 (-68060644510635) false = box26365_9_gram68_left := by decide +kernel

private def box26365_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_left 0 0 2 4 (-68060644510635) true).map Grid.toRows)
private def box26365_9_gram68_right : Option (Grid 12) := box26365_9_gram68_rightRows.map Grid.ofRows
private theorem box26365_9_gram68_right_eq : splitChild? row26365Orientation.signs box26365_9_gram67_left 0 0 2 4 (-68060644510635) true = box26365_9_gram68_right := by decide +kernel

private theorem box26365_9_gram69_run : box26365_9_gram68_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram68_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram68_left

private def box26365_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram68_left 0 0 2 9 (-184461637789601) false).map Grid.toRows)
private def box26365_9_gram69_left : Option (Grid 12) := box26365_9_gram69_leftRows.map Grid.ofRows
private theorem box26365_9_gram69_left_eq : splitChild? row26365Orientation.signs box26365_9_gram68_left 0 0 2 9 (-184461637789601) false = box26365_9_gram69_left := by decide +kernel

private def box26365_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram68_left 0 0 2 9 (-184461637789601) true).map Grid.toRows)
private def box26365_9_gram69_right : Option (Grid 12) := box26365_9_gram69_rightRows.map Grid.ofRows
private theorem box26365_9_gram69_right_eq : splitChild? row26365Orientation.signs box26365_9_gram68_left 0 0 2 9 (-184461637789601) true = box26365_9_gram69_right := by decide +kernel

private def box26365_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram69_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_9_gram70_run0 : Option (Grid 12) := box26365_9_gram70_run0Rows.map Grid.ofRows
private theorem box26365_9_gram70_run0_eq : (box26365_9_gram69_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_9_gram70_run0 := by decide +kernel

private theorem box26365_9_gram70_run : box26365_9_gram69_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_9_gram70_run0 :=
  box26365_9_gram70_run0_eq

private def box26365_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram70_run0 0 0 2 4 (-88303518789904) false).map Grid.toRows)
private def box26365_9_gram70_left : Option (Grid 12) := box26365_9_gram70_leftRows.map Grid.ofRows
private theorem box26365_9_gram70_left_eq : splitChild? row26365Orientation.signs box26365_9_gram70_run0 0 0 2 4 (-88303518789904) false = box26365_9_gram70_left := by decide +kernel

private def box26365_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram70_run0 0 0 2 4 (-88303518789904) true).map Grid.toRows)
private def box26365_9_gram70_right : Option (Grid 12) := box26365_9_gram70_rightRows.map Grid.ofRows
private theorem box26365_9_gram70_right_eq : splitChild? row26365Orientation.signs box26365_9_gram70_run0 0 0 2 4 (-88303518789904) true = box26365_9_gram70_right := by decide +kernel

private def box26365_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram70_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_9_gram71_run0 : Option (Grid 12) := box26365_9_gram71_run0Rows.map Grid.ofRows
private theorem box26365_9_gram71_run0_eq : (box26365_9_gram70_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_9_gram71_run0 := by decide +kernel

private theorem box26365_9_gram71_run : box26365_9_gram70_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_9_gram71_run0 :=
  box26365_9_gram71_run0_eq

private def box26365_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram71_run0 0 0 2 9 (-195971939998721) false).map Grid.toRows)
private def box26365_9_gram71_left : Option (Grid 12) := box26365_9_gram71_leftRows.map Grid.ofRows
private theorem box26365_9_gram71_left_eq : splitChild? row26365Orientation.signs box26365_9_gram71_run0 0 0 2 9 (-195971939998721) false = box26365_9_gram71_left := by decide +kernel

private def box26365_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram71_run0 0 0 2 9 (-195971939998721) true).map Grid.toRows)
private def box26365_9_gram71_right : Option (Grid 12) := box26365_9_gram71_rightRows.map Grid.ofRows
private theorem box26365_9_gram71_right_eq : splitChild? row26365Orientation.signs box26365_9_gram71_run0 0 0 2 9 (-195971939998721) true = box26365_9_gram71_right := by decide +kernel

private def box26365_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram71_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b08290626142804282615261806132418721532160218460874021406120b28721749042604287618061714071307320607473649072a84276427142704252937492))).map Grid.toRows)
private def box26365_9_gram72_run0 : Option (Grid 12) := box26365_9_gram72_run0Rows.map Grid.ofRows
private theorem box26365_9_gram72_run0_eq : (box26365_9_gram71_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b08290626142804282615261806132418721532160218460874021406120b28721749042604287618061714071307320607473649072a84276427142704252937492)) = box26365_9_gram72_run0 := by decide +kernel

private def box26365_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram72_run0.bind (run row26365Orientation.signs 23 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b082))).map Grid.toRows)
private def box26365_9_gram72_run32 : Option (Grid 12) := box26365_9_gram72_run32Rows.map Grid.ofRows
private theorem box26365_9_gram72_run32_eq : (box26365_9_gram72_run0.bind (run row26365Orientation.signs 23 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b082)) = box26365_9_gram72_run32 := by decide +kernel

private theorem box26365_9_gram72_run : box26365_9_gram71_left.bind (run row26365Orientation.signs 55 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b08290626142804282615261806132418721532160218460874021406120b28721749042604287618061714071307320607473649072a84276427142704252937492) = box26365_9_gram72_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b08290626142804282615261806132418721532160218460874021406120b28721749042604287618061714071307320607473649072a84276427142704252937492 box26365_9_gram72_run0_eq (box26365_9_gram72_run32_eq)

def box26365_9_gram72 : Tree 12 := .close 55 0x21b8b297b1a5a165b1a46593b972b54263815421b980b4809840634082408420b287a1865293b4838143b382b08290626142804282615261806132418721532160218460874021406120b28721749042604287618061714071307320607473649072a84276427142704252937492
private theorem box26365_9_gram72_checked : box26365_9_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram72_run (by decide +kernel)

private def box26365_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram71_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5425421b980b480984082408420b1a6a1865293b08280428261526180613241a8212140b287a1656194217487646593b48390426042846071409130713073206074736490727042769274929642))).map Grid.toRows)
private def box26365_9_gram73_run0 : Option (Grid 12) := box26365_9_gram73_run0Rows.map Grid.ofRows
private theorem box26365_9_gram73_run0_eq : (box26365_9_gram71_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5425421b980b480984082408420b1a6a1865293b08280428261526180613241a8212140b287a1656194217487646593b48390426042846071409130713073206074736490727042769274929642)) = box26365_9_gram73_run0 := by decide +kernel

private def box26365_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram73_run0.bind (run row26365Orientation.signs 10 0x21b8b297b1a5b5425421b980b480984082408420))).map Grid.toRows)
private def box26365_9_gram73_run32 : Option (Grid 12) := box26365_9_gram73_run32Rows.map Grid.ofRows
private theorem box26365_9_gram73_run32_eq : (box26365_9_gram73_run0.bind (run row26365Orientation.signs 10 0x21b8b297b1a5b5425421b980b480984082408420)) = box26365_9_gram73_run32 := by decide +kernel

private theorem box26365_9_gram73_run : box26365_9_gram71_right.bind (run row26365Orientation.signs 42 0x21b8b297b1a5b5425421b980b480984082408420b1a6a1865293b08280428261526180613241a8212140b287a1656194217487646593b48390426042846071409130713073206074736490727042769274929642) = box26365_9_gram73_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0x21b8b297b1a5b5425421b980b480984082408420b1a6a1865293b08280428261526180613241a8212140b287a1656194217487646593b48390426042846071409130713073206074736490727042769274929642 box26365_9_gram73_run0_eq (box26365_9_gram73_run32_eq)

def box26365_9_gram73 : Tree 12 := .close 42 0x21b8b297b1a5b5425421b980b480984082408420b1a6a1865293b08280428261526180613241a8212140b287a1656194217487646593b48390426042846071409130713073206074736490727042769274929642
private theorem box26365_9_gram73_checked : box26365_9_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram73_run (by decide +kernel)

def box26365_9_gram71 : Tree 12 := .split 1 0x3240 2 9 (-195971939998721) box26365_9_gram72 box26365_9_gram73
private theorem box26365_9_gram71_checked : box26365_9_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram71_run box26365_9_gram71_left_eq box26365_9_gram71_right_eq box26365_9_gram72_checked box26365_9_gram73_checked

private def box26365_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram70_right.bind (run row26365Orientation.signs 11 0x80728042847087408240843087208043846280427042))).map Grid.toRows)
private def box26365_9_gram74_run0 : Option (Grid 12) := box26365_9_gram74_run0Rows.map Grid.ofRows
private theorem box26365_9_gram74_run0_eq : (box26365_9_gram70_right.bind (run row26365Orientation.signs 11 0x80728042847087408240843087208043846280427042)) = box26365_9_gram74_run0 := by decide +kernel

private theorem box26365_9_gram74_run : box26365_9_gram70_right.bind (run row26365Orientation.signs 11 0x80728042847087408240843087208043846280427042) = box26365_9_gram74_run0 :=
  box26365_9_gram74_run0_eq

def box26365_9_gram74 : Tree 12 := .close 11 0x80728042847087408240843087208043846280427042
private theorem box26365_9_gram74_checked : box26365_9_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram74_run (by decide +kernel)

def box26365_9_gram70 : Tree 12 := .split 1 0x7492 2 4 (-88303518789904) box26365_9_gram71 box26365_9_gram74
private theorem box26365_9_gram70_checked : box26365_9_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram70_run box26365_9_gram70_left_eq box26365_9_gram70_right_eq box26365_9_gram71_checked box26365_9_gram74_checked

private def box26365_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram69_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_9_gram75_run0 : Option (Grid 12) := box26365_9_gram75_run0Rows.map Grid.ofRows
private theorem box26365_9_gram75_run0_eq : (box26365_9_gram69_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_9_gram75_run0 := by decide +kernel

private theorem box26365_9_gram75_run : box26365_9_gram69_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_9_gram75_run0 :=
  box26365_9_gram75_run0_eq

private def box26365_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram75_run0 0 0 2 4 (-88303518789904) false).map Grid.toRows)
private def box26365_9_gram75_left : Option (Grid 12) := box26365_9_gram75_leftRows.map Grid.ofRows
private theorem box26365_9_gram75_left_eq : splitChild? row26365Orientation.signs box26365_9_gram75_run0 0 0 2 4 (-88303518789904) false = box26365_9_gram75_left := by decide +kernel

private def box26365_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram75_run0 0 0 2 4 (-88303518789904) true).map Grid.toRows)
private def box26365_9_gram75_right : Option (Grid 12) := box26365_9_gram75_rightRows.map Grid.ofRows
private theorem box26365_9_gram75_right_eq : splitChild? row26365Orientation.signs box26365_9_gram75_run0 0 0 2 4 (-88303518789904) true = box26365_9_gram75_right := by decide +kernel

private theorem box26365_9_gram76_run : box26365_9_gram75_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram75_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram75_left

private def box26365_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram75_left 0 0 2 9 (-172951335580481) false).map Grid.toRows)
private def box26365_9_gram76_left : Option (Grid 12) := box26365_9_gram76_leftRows.map Grid.ofRows
private theorem box26365_9_gram76_left_eq : splitChild? row26365Orientation.signs box26365_9_gram75_left 0 0 2 9 (-172951335580481) false = box26365_9_gram76_left := by decide +kernel

private def box26365_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram75_left 0 0 2 9 (-172951335580481) true).map Grid.toRows)
private def box26365_9_gram76_right : Option (Grid 12) := box26365_9_gram76_rightRows.map Grid.ofRows
private theorem box26365_9_gram76_right_eq : splitChild? row26365Orientation.signs box26365_9_gram75_left 0 0 2 9 (-172951335580481) true = box26365_9_gram76_right := by decide +kernel

private def box26365_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram76_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6a18698645293b483b382b082804281328261526180613241a82184602140b287a186a16561942194659360429140913090726072a84287427042769274929642))).map Grid.toRows)
private def box26365_9_gram77_run0 : Option (Grid 12) := box26365_9_gram77_run0Rows.map Grid.ofRows
private theorem box26365_9_gram77_run0_eq : (box26365_9_gram76_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6a18698645293b483b382b082804281328261526180613241a82184602140b287a186a16561942194659360429140913090726072a84287427042769274929642)) = box26365_9_gram77_run0 := by decide +kernel

private def box26365_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram77_run0.bind (run row26365Orientation.signs 12 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6))).map Grid.toRows)
private def box26365_9_gram77_run32 : Option (Grid 12) := box26365_9_gram77_run32Rows.map Grid.ofRows
private theorem box26365_9_gram77_run32_eq : (box26365_9_gram77_run0.bind (run row26365Orientation.signs 12 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6)) = box26365_9_gram77_run32 := by decide +kernel

private theorem box26365_9_gram77_run : box26365_9_gram76_left.bind (run row26365Orientation.signs 44 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6a18698645293b483b382b082804281328261526180613241a82184602140b287a186a16561942194659360429140913090726072a84287427042769274929642) = box26365_9_gram77_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6a18698645293b483b382b082804281328261526180613241a82184602140b287a186a16561942194659360429140913090726072a84287427042769274929642 box26365_9_gram77_run0_eq (box26365_9_gram77_run32_eq)

def box26365_9_gram77 : Tree 12 := .close 44 0x21b8b297b1a5a165b54265a152a1a2615421b980b480b1a6a18698645293b483b382b082804281328261526180613241a82184602140b287a186a16561942194659360429140913090726072a84287427042769274929642
private theorem box26365_9_gram77_checked : box26365_9_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram77_run (by decide +kernel)

private def box26365_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram76_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b082804265a152a1a261826180618460874021408720b287b1a6a186a16561942194609465939042806163409140913090726072a84287427042a2975293769274929642))).map Grid.toRows)
private def box26365_9_gram78_run0 : Option (Grid 12) := box26365_9_gram78_run0Rows.map Grid.ofRows
private theorem box26365_9_gram78_run0_eq : (box26365_9_gram76_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b082804265a152a1a261826180618460874021408720b287b1a6a186a16561942194609465939042806163409140913090726072a84287427042a2975293769274929642)) = box26365_9_gram78_run0 := by decide +kernel

private def box26365_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram78_run0.bind (run row26365Orientation.signs 17 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b0828042))).map Grid.toRows)
private def box26365_9_gram78_run32 : Option (Grid 12) := box26365_9_gram78_run32Rows.map Grid.ofRows
private theorem box26365_9_gram78_run32_eq : (box26365_9_gram78_run0.bind (run row26365Orientation.signs 17 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b0828042)) = box26365_9_gram78_run32 := by decide +kernel

private theorem box26365_9_gram78_run : box26365_9_gram76_right.bind (run row26365Orientation.signs 49 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b082804265a152a1a261826180618460874021408720b287b1a6a186a16561942194609465939042806163409140913090726072a84287427042a2975293769274929642) = box26365_9_gram78_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b082804265a152a1a261826180618460874021408720b287b1a6a186a16561942194609465939042806163409140913090726072a84287427042a2975293769274929642 box26365_9_gram78_run0_eq (box26365_9_gram78_run32_eq)

def box26365_9_gram78 : Tree 12 := .close 49 0x21b8b297b1a5b54252a1a2615421b980b480984082408420b287a165b483b082804265a152a1a261826180618460874021408720b287b1a6a186a16561942194609465939042806163409140913090726072a84287427042a2975293769274929642
private theorem box26365_9_gram78_checked : box26365_9_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram78_run (by decide +kernel)

def box26365_9_gram76 : Tree 12 := .split 0 0x0 2 9 (-172951335580481) box26365_9_gram77 box26365_9_gram78
private theorem box26365_9_gram76_checked : box26365_9_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram76_run box26365_9_gram76_left_eq box26365_9_gram76_right_eq box26365_9_gram77_checked box26365_9_gram78_checked

private def box26365_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram75_right.bind (run row26365Orientation.signs 9 0x807280428740843080437492846280427042))).map Grid.toRows)
private def box26365_9_gram79_run0 : Option (Grid 12) := box26365_9_gram79_run0Rows.map Grid.ofRows
private theorem box26365_9_gram79_run0_eq : (box26365_9_gram75_right.bind (run row26365Orientation.signs 9 0x807280428740843080437492846280427042)) = box26365_9_gram79_run0 := by decide +kernel

private theorem box26365_9_gram79_run : box26365_9_gram75_right.bind (run row26365Orientation.signs 9 0x807280428740843080437492846280427042) = box26365_9_gram79_run0 :=
  box26365_9_gram79_run0_eq

def box26365_9_gram79 : Tree 12 := .close 9 0x807280428740843080437492846280427042
private theorem box26365_9_gram79_checked : box26365_9_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram79_run (by decide +kernel)

def box26365_9_gram75 : Tree 12 := .split 1 0x7492 2 4 (-88303518789904) box26365_9_gram76 box26365_9_gram79
private theorem box26365_9_gram75_checked : box26365_9_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram75_run box26365_9_gram75_left_eq box26365_9_gram75_right_eq box26365_9_gram76_checked box26365_9_gram79_checked

def box26365_9_gram69 : Tree 12 := .split 0 0x0 2 9 (-184461637789601) box26365_9_gram70 box26365_9_gram75
private theorem box26365_9_gram69_checked : box26365_9_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram69_run box26365_9_gram69_left_eq box26365_9_gram69_right_eq box26365_9_gram70_checked box26365_9_gram75_checked

private def box26365_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram68_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_9_gram80_run0 : Option (Grid 12) := box26365_9_gram80_run0Rows.map Grid.ofRows
private theorem box26365_9_gram80_run0_eq : (box26365_9_gram68_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_9_gram80_run0 := by decide +kernel

private theorem box26365_9_gram80_run : box26365_9_gram68_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_9_gram80_run0 :=
  box26365_9_gram80_run0_eq

def box26365_9_gram80 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_9_gram80_checked : box26365_9_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram80_run (by decide +kernel)

def box26365_9_gram68 : Tree 12 := .split 0 0x0 2 4 (-68060644510635) box26365_9_gram69 box26365_9_gram80
private theorem box26365_9_gram68_checked : box26365_9_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram68_run box26365_9_gram68_left_eq box26365_9_gram68_right_eq box26365_9_gram69_checked box26365_9_gram80_checked

private theorem box26365_9_gram81_run : box26365_9_gram67_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram67_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram67_right

private def box26365_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_right 0 0 2 4 (-68060644510635) false).map Grid.toRows)
private def box26365_9_gram81_left : Option (Grid 12) := box26365_9_gram81_leftRows.map Grid.ofRows
private theorem box26365_9_gram81_left_eq : splitChild? row26365Orientation.signs box26365_9_gram67_right 0 0 2 4 (-68060644510635) false = box26365_9_gram81_left := by decide +kernel

private def box26365_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram67_right 0 0 2 4 (-68060644510635) true).map Grid.toRows)
private def box26365_9_gram81_right : Option (Grid 12) := box26365_9_gram81_rightRows.map Grid.ofRows
private theorem box26365_9_gram81_right_eq : splitChild? row26365Orientation.signs box26365_9_gram67_right 0 0 2 4 (-68060644510635) true = box26365_9_gram81_right := by decide +kernel

private theorem box26365_9_gram82_run : box26365_9_gram81_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram81_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram81_left

private def box26365_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram81_left 0 0 2 9 (-138420428953119) false).map Grid.toRows)
private def box26365_9_gram82_left : Option (Grid 12) := box26365_9_gram82_leftRows.map Grid.ofRows
private theorem box26365_9_gram82_left_eq : splitChild? row26365Orientation.signs box26365_9_gram81_left 0 0 2 9 (-138420428953119) false = box26365_9_gram82_left := by decide +kernel

private def box26365_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram81_left 0 0 2 9 (-138420428953119) true).map Grid.toRows)
private def box26365_9_gram82_right : Option (Grid 12) := box26365_9_gram82_rightRows.map Grid.ofRows
private theorem box26365_9_gram82_right_eq : splitChild? row26365Orientation.signs box26365_9_gram81_left 0 0 2 9 (-138420428953119) true = box26365_9_gram82_right := by decide +kernel

private def box26365_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram82_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_9_gram83_run0 : Option (Grid 12) := box26365_9_gram83_run0Rows.map Grid.ofRows
private theorem box26365_9_gram83_run0_eq : (box26365_9_gram82_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_9_gram83_run0 := by decide +kernel

private theorem box26365_9_gram83_run : box26365_9_gram82_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_9_gram83_run0 :=
  box26365_9_gram83_run0_eq

private def box26365_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram83_run0 0 0 2 4 (-88303518789904) false).map Grid.toRows)
private def box26365_9_gram83_left : Option (Grid 12) := box26365_9_gram83_leftRows.map Grid.ofRows
private theorem box26365_9_gram83_left_eq : splitChild? row26365Orientation.signs box26365_9_gram83_run0 0 0 2 4 (-88303518789904) false = box26365_9_gram83_left := by decide +kernel

private def box26365_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram83_run0 0 0 2 4 (-88303518789904) true).map Grid.toRows)
private def box26365_9_gram83_right : Option (Grid 12) := box26365_9_gram83_rightRows.map Grid.ofRows
private theorem box26365_9_gram83_right_eq : splitChild? row26365Orientation.signs box26365_9_gram83_run0 0 0 2 4 (-88303518789904) true = box26365_9_gram83_right := by decide +kernel

private def box26365_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram83_left.bind (run row26365Orientation.signs 4 0xa742a26432402140))).map Grid.toRows)
private def box26365_9_gram84_run0 : Option (Grid 12) := box26365_9_gram84_run0Rows.map Grid.ofRows
private theorem box26365_9_gram84_run0_eq : (box26365_9_gram83_left.bind (run row26365Orientation.signs 4 0xa742a26432402140)) = box26365_9_gram84_run0 := by decide +kernel

private theorem box26365_9_gram84_run : box26365_9_gram83_left.bind (run row26365Orientation.signs 4 0xa742a26432402140) = box26365_9_gram84_run0 :=
  box26365_9_gram84_run0_eq

private def box26365_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram84_run0 0 0 2 9 (-149930731162240) false).map Grid.toRows)
private def box26365_9_gram84_left : Option (Grid 12) := box26365_9_gram84_leftRows.map Grid.ofRows
private theorem box26365_9_gram84_left_eq : splitChild? row26365Orientation.signs box26365_9_gram84_run0 0 0 2 9 (-149930731162240) false = box26365_9_gram84_left := by decide +kernel

private def box26365_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram84_run0 0 0 2 9 (-149930731162240) true).map Grid.toRows)
private def box26365_9_gram84_right : Option (Grid 12) := box26365_9_gram84_rightRows.map Grid.ofRows
private theorem box26365_9_gram84_right_eq : splitChild? row26365Orientation.signs box26365_9_gram84_run0 0 0 2 9 (-149930731162240) true = box26365_9_gram84_right := by decide +kernel

private def box26365_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram84_left.bind (run row26365Orientation.signs 32 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a8215421329084609340914021409620b287a186a165619421946593529390426042549187619041762193406340914071409130712060949072a84271427042a297769274929642))).map Grid.toRows)
private def box26365_9_gram85_run0 : Option (Grid 12) := box26365_9_gram85_run0Rows.map Grid.ofRows
private theorem box26365_9_gram85_run0_eq : (box26365_9_gram84_left.bind (run row26365Orientation.signs 32 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a8215421329084609340914021409620b287a186a165619421946593529390426042549187619041762193406340914071409130712060949072a84271427042a297769274929642)) = box26365_9_gram85_run0 := by decide +kernel

private def box26365_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram85_run0.bind (run row26365Orientation.signs 30 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a821542132908460))).map Grid.toRows)
private def box26365_9_gram85_run32 : Option (Grid 12) := box26365_9_gram85_run32Rows.map Grid.ofRows
private theorem box26365_9_gram85_run32_eq : (box26365_9_gram85_run0.bind (run row26365Orientation.signs 30 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a821542132908460)) = box26365_9_gram85_run32 := by decide +kernel

private theorem box26365_9_gram85_run : box26365_9_gram84_left.bind (run row26365Orientation.signs 62 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a8215421329084609340914021409620b287a186a165619421946593529390426042549187619041762193406340914071409130712060949072a84271427042a297769274929642) = box26365_9_gram85_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a8215421329084609340914021409620b287a186a165619421946593529390426042549187619041762193406340914071409130712060949072a84271427042a297769274929642 box26365_9_gram85_run0_eq (box26365_9_gram85_run32_eq)

def box26365_9_gram85 : Tree 12 := .close 62 0xa052a04252815081a261a061a25185baa186a19561945293b5a28042813252a1a861a26182618061a951a2515341524132415041a8215421329084609340914021409620b287a186a165619421946593529390426042549187619041762193406340914071409130712060949072a84271427042a297769274929642
private theorem box26365_9_gram85_checked : box26365_9_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram85_run (by decide +kernel)

private def box26365_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram84_right.bind (run row26365Orientation.signs 9 0x209770929072706270427692749260929642))).map Grid.toRows)
private def box26365_9_gram86_run0 : Option (Grid 12) := box26365_9_gram86_run0Rows.map Grid.ofRows
private theorem box26365_9_gram86_run0_eq : (box26365_9_gram84_right.bind (run row26365Orientation.signs 9 0x209770929072706270427692749260929642)) = box26365_9_gram86_run0 := by decide +kernel

private theorem box26365_9_gram86_run : box26365_9_gram84_right.bind (run row26365Orientation.signs 9 0x209770929072706270427692749260929642) = box26365_9_gram86_run0 :=
  box26365_9_gram86_run0_eq

def box26365_9_gram86 : Tree 12 := .close 9 0x209770929072706270427692749260929642
private theorem box26365_9_gram86_checked : box26365_9_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram86_run (by decide +kernel)

def box26365_9_gram84 : Tree 12 := .split 4 0xa742a26432402140 2 9 (-149930731162240) box26365_9_gram85 box26365_9_gram86
private theorem box26365_9_gram84_checked : box26365_9_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram84_run box26365_9_gram84_left_eq box26365_9_gram84_right_eq box26365_9_gram85_checked box26365_9_gram86_checked

private def box26365_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram83_right.bind (run row26365Orientation.signs 10 0x8072804287408240843080437492846280427042))).map Grid.toRows)
private def box26365_9_gram87_run0 : Option (Grid 12) := box26365_9_gram87_run0Rows.map Grid.ofRows
private theorem box26365_9_gram87_run0_eq : (box26365_9_gram83_right.bind (run row26365Orientation.signs 10 0x8072804287408240843080437492846280427042)) = box26365_9_gram87_run0 := by decide +kernel

private theorem box26365_9_gram87_run : box26365_9_gram83_right.bind (run row26365Orientation.signs 10 0x8072804287408240843080437492846280427042) = box26365_9_gram87_run0 :=
  box26365_9_gram87_run0_eq

def box26365_9_gram87 : Tree 12 := .close 10 0x8072804287408240843080437492846280427042
private theorem box26365_9_gram87_checked : box26365_9_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram87_run (by decide +kernel)

def box26365_9_gram83 : Tree 12 := .split 1 0x7492 2 4 (-88303518789904) box26365_9_gram84 box26365_9_gram87
private theorem box26365_9_gram83_checked : box26365_9_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram83_run box26365_9_gram83_left_eq box26365_9_gram83_right_eq box26365_9_gram84_checked box26365_9_gram87_checked

private theorem box26365_9_gram88_run : box26365_9_gram82_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram82_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram82_right

private def box26365_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram82_right 0 0 2 4 (-88303518789904) false).map Grid.toRows)
private def box26365_9_gram88_left : Option (Grid 12) := box26365_9_gram88_leftRows.map Grid.ofRows
private theorem box26365_9_gram88_left_eq : splitChild? row26365Orientation.signs box26365_9_gram82_right 0 0 2 4 (-88303518789904) false = box26365_9_gram88_left := by decide +kernel

private def box26365_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram82_right 0 0 2 4 (-88303518789904) true).map Grid.toRows)
private def box26365_9_gram88_right : Option (Grid 12) := box26365_9_gram88_rightRows.map Grid.ofRows
private theorem box26365_9_gram88_right_eq : splitChild? row26365Orientation.signs box26365_9_gram82_right 0 0 2 4 (-88303518789904) true = box26365_9_gram88_right := by decide +kernel

private def box26365_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram88_left.bind (run row26365Orientation.signs 8 0x94727420709676927492609296429042))).map Grid.toRows)
private def box26365_9_gram89_run0 : Option (Grid 12) := box26365_9_gram89_run0Rows.map Grid.ofRows
private theorem box26365_9_gram89_run0_eq : (box26365_9_gram88_left.bind (run row26365Orientation.signs 8 0x94727420709676927492609296429042)) = box26365_9_gram89_run0 := by decide +kernel

private theorem box26365_9_gram89_run : box26365_9_gram88_left.bind (run row26365Orientation.signs 8 0x94727420709676927492609296429042) = box26365_9_gram89_run0 :=
  box26365_9_gram89_run0_eq

def box26365_9_gram89 : Tree 12 := .close 8 0x94727420709676927492609296429042
private theorem box26365_9_gram89_checked : box26365_9_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram89_run (by decide +kernel)

private def box26365_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram88_right.bind (run row26365Orientation.signs 7 0x7064769274927092609296429042))).map Grid.toRows)
private def box26365_9_gram90_run0 : Option (Grid 12) := box26365_9_gram90_run0Rows.map Grid.ofRows
private theorem box26365_9_gram90_run0_eq : (box26365_9_gram88_right.bind (run row26365Orientation.signs 7 0x7064769274927092609296429042)) = box26365_9_gram90_run0 := by decide +kernel

private theorem box26365_9_gram90_run : box26365_9_gram88_right.bind (run row26365Orientation.signs 7 0x7064769274927092609296429042) = box26365_9_gram90_run0 :=
  box26365_9_gram90_run0_eq

def box26365_9_gram90 : Tree 12 := .close 7 0x7064769274927092609296429042
private theorem box26365_9_gram90_checked : box26365_9_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram90_run (by decide +kernel)

def box26365_9_gram88 : Tree 12 := .split 0 0x0 2 4 (-88303518789904) box26365_9_gram89 box26365_9_gram90
private theorem box26365_9_gram88_checked : box26365_9_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram88_run box26365_9_gram88_left_eq box26365_9_gram88_right_eq box26365_9_gram89_checked box26365_9_gram90_checked

def box26365_9_gram82 : Tree 12 := .split 0 0x0 2 9 (-138420428953119) box26365_9_gram83 box26365_9_gram88
private theorem box26365_9_gram82_checked : box26365_9_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram82_run box26365_9_gram82_left_eq box26365_9_gram82_right_eq box26365_9_gram83_checked box26365_9_gram88_checked

private def box26365_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram81_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_9_gram91_run0 : Option (Grid 12) := box26365_9_gram91_run0Rows.map Grid.ofRows
private theorem box26365_9_gram91_run0_eq : (box26365_9_gram81_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_9_gram91_run0 := by decide +kernel

private theorem box26365_9_gram91_run : box26365_9_gram81_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_9_gram91_run0 :=
  box26365_9_gram91_run0_eq

def box26365_9_gram91 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_9_gram91_checked : box26365_9_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram91_run (by decide +kernel)

def box26365_9_gram81 : Tree 12 := .split 0 0x0 2 4 (-68060644510635) box26365_9_gram82 box26365_9_gram91
private theorem box26365_9_gram81_checked : box26365_9_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram81_run box26365_9_gram81_left_eq box26365_9_gram81_right_eq box26365_9_gram82_checked box26365_9_gram91_checked

def box26365_9_gram67 : Tree 12 := .split 1 0x8462 2 9 (-161441033371360) box26365_9_gram68 box26365_9_gram81
theorem box26365_9_gram67_checked : box26365_9_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram67_run box26365_9_gram67_left_eq box26365_9_gram67_right_eq box26365_9_gram68_checked box26365_9_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
