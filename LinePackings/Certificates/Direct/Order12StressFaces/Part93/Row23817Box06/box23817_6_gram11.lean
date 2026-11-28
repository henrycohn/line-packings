module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06.Bounds

/-! # Gram checks for row 23817 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_6_gram11_run : box23817_6_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram10_left

private def box23817_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_left 0 0 1 2 (82171175363008) false).map Grid.toRows)
private def box23817_6_gram11_left : Option (Grid 12) := box23817_6_gram11_leftRows.map Grid.ofRows
private theorem box23817_6_gram11_left_eq : splitChild? row23817Orientation.signs box23817_6_gram10_left 0 0 1 2 (82171175363008) false = box23817_6_gram11_left := by decide +kernel

private def box23817_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_left 0 0 1 2 (82171175363008) true).map Grid.toRows)
private def box23817_6_gram11_right : Option (Grid 12) := box23817_6_gram11_rightRows.map Grid.ofRows
private theorem box23817_6_gram11_right_eq : splitChild? row23817Orientation.signs box23817_6_gram10_left 0 0 1 2 (82171175363008) true = box23817_6_gram11_right := by decide +kernel

private def box23817_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram11_left.bind (run row23817Orientation.signs 3 0x216060525021))).map Grid.toRows)
private def box23817_6_gram12_run0 : Option (Grid 12) := box23817_6_gram12_run0Rows.map Grid.ofRows
private theorem box23817_6_gram12_run0_eq : (box23817_6_gram11_left.bind (run row23817Orientation.signs 3 0x216060525021)) = box23817_6_gram12_run0 := by decide +kernel

private theorem box23817_6_gram12_run : box23817_6_gram11_left.bind (run row23817Orientation.signs 3 0x216060525021) = box23817_6_gram12_run0 :=
  box23817_6_gram12_run0_eq

private def box23817_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_run0 0 0 0 7 (150504318961553) false).map Grid.toRows)
private def box23817_6_gram12_left : Option (Grid 12) := box23817_6_gram12_leftRows.map Grid.ofRows
private theorem box23817_6_gram12_left_eq : splitChild? row23817Orientation.signs box23817_6_gram12_run0 0 0 0 7 (150504318961553) false = box23817_6_gram12_left := by decide +kernel

private def box23817_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_run0 0 0 0 7 (150504318961553) true).map Grid.toRows)
private def box23817_6_gram12_right : Option (Grid 12) := box23817_6_gram12_rightRows.map Grid.ofRows
private theorem box23817_6_gram12_right_eq : splitChild? row23817Orientation.signs box23817_6_gram12_run0 0 0 0 7 (150504318961553) true = box23817_6_gram12_right := by decide +kernel

private theorem box23817_6_gram13_run : box23817_6_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram12_left

private def box23817_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_left 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23817_6_gram13_left : Option (Grid 12) := box23817_6_gram13_leftRows.map Grid.ofRows
private theorem box23817_6_gram13_left_eq : splitChild? row23817Orientation.signs box23817_6_gram12_left 0 0 1 2 (68622284221904) false = box23817_6_gram13_left := by decide +kernel

private def box23817_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_left 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23817_6_gram13_right : Option (Grid 12) := box23817_6_gram13_rightRows.map Grid.ofRows
private theorem box23817_6_gram13_right_eq : splitChild? row23817Orientation.signs box23817_6_gram12_left 0 0 1 2 (68622284221904) true = box23817_6_gram13_right := by decide +kernel

private def box23817_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram13_left.bind (run row23817Orientation.signs 32 0x60a990a797a6a096a076a6939753a3729562a67192319031716076206310a396a296916260527532a671a6419231762150217160216076207320916391536352605232515321502191606120))).map Grid.toRows)
private def box23817_6_gram14_run0 : Option (Grid 12) := box23817_6_gram14_run0Rows.map Grid.ofRows
private theorem box23817_6_gram14_run0_eq : (box23817_6_gram13_left.bind (run row23817Orientation.signs 32 0x60a990a797a6a096a076a6939753a3729562a67192319031716076206310a396a296916260527532a671a6419231762150217160216076207320916391536352605232515321502191606120)) = box23817_6_gram14_run0 := by decide +kernel

private def box23817_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram14_run0.bind (run row23817Orientation.signs 6 0x60a990a797a6a096a076a693))).map Grid.toRows)
private def box23817_6_gram14_run32 : Option (Grid 12) := box23817_6_gram14_run32Rows.map Grid.ofRows
private theorem box23817_6_gram14_run32_eq : (box23817_6_gram14_run0.bind (run row23817Orientation.signs 6 0x60a990a797a6a096a076a693)) = box23817_6_gram14_run32 := by decide +kernel

private theorem box23817_6_gram14_run : box23817_6_gram13_left.bind (run row23817Orientation.signs 38 0x60a990a797a6a096a076a6939753a3729562a67192319031716076206310a396a296916260527532a671a6419231762150217160216076207320916391536352605232515321502191606120) = box23817_6_gram14_run32 :=
  run_from_eq row23817Orientation.signs 32 6 0x60a990a797a6a096a076a6939753a3729562a67192319031716076206310a396a296916260527532a671a6419231762150217160216076207320916391536352605232515321502191606120 box23817_6_gram14_run0_eq (box23817_6_gram14_run32_eq)

def box23817_6_gram14 : Tree 12 := .close 38 0x60a990a797a6a096a076a6939753a3729562a67192319031716076206310a396a296916260527532a671a6419231762150217160216076207320916391536352605232515321502191606120
private theorem box23817_6_gram14_checked : box23817_6_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram14_run (by decide +kernel)

private def box23817_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram13_right.bind (run row23817Orientation.signs 11 0x91629231916091536352615260527132532150213210))).map Grid.toRows)
private def box23817_6_gram15_run0 : Option (Grid 12) := box23817_6_gram15_run0Rows.map Grid.ofRows
private theorem box23817_6_gram15_run0_eq : (box23817_6_gram13_right.bind (run row23817Orientation.signs 11 0x91629231916091536352615260527132532150213210)) = box23817_6_gram15_run0 := by decide +kernel

private theorem box23817_6_gram15_run : box23817_6_gram13_right.bind (run row23817Orientation.signs 11 0x91629231916091536352615260527132532150213210) = box23817_6_gram15_run0 :=
  box23817_6_gram15_run0_eq

private def box23817_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram15_run0 0 0 0 7 (141192716373971) false).map Grid.toRows)
private def box23817_6_gram15_left : Option (Grid 12) := box23817_6_gram15_leftRows.map Grid.ofRows
private theorem box23817_6_gram15_left_eq : splitChild? row23817Orientation.signs box23817_6_gram15_run0 0 0 0 7 (141192716373971) false = box23817_6_gram15_left := by decide +kernel

private def box23817_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram15_run0 0 0 0 7 (141192716373971) true).map Grid.toRows)
private def box23817_6_gram15_right : Option (Grid 12) := box23817_6_gram15_rightRows.map Grid.ofRows
private theorem box23817_6_gram15_right_eq : splitChild? row23817Orientation.signs box23817_6_gram15_run0 0 0 0 7 (141192716373971) true = box23817_6_gram15_right := by decide +kernel

private def box23817_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram15_left.bind (run row23817Orientation.signs 16 0xa096a076a693a372a67176a9a396a29697537532a67192317621732176207120))).map Grid.toRows)
private def box23817_6_gram16_run0 : Option (Grid 12) := box23817_6_gram16_run0Rows.map Grid.ofRows
private theorem box23817_6_gram16_run0_eq : (box23817_6_gram15_left.bind (run row23817Orientation.signs 16 0xa096a076a693a372a67176a9a396a29697537532a67192317621732176207120)) = box23817_6_gram16_run0 := by decide +kernel

private theorem box23817_6_gram16_run : box23817_6_gram15_left.bind (run row23817Orientation.signs 16 0xa096a076a693a372a67176a9a396a29697537532a67192317621732176207120) = box23817_6_gram16_run0 :=
  box23817_6_gram16_run0_eq

def box23817_6_gram16 : Tree 12 := .close 16 0xa096a076a693a372a67176a9a396a29697537532a67192317621732176207120
private theorem box23817_6_gram16_checked : box23817_6_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram16_run (by decide +kernel)

private theorem box23817_6_gram17_run : box23817_6_gram15_right.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram15_right :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram15_right

private def box23817_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram15_right 0 0 1 2 (75396729792456) false).map Grid.toRows)
private def box23817_6_gram17_left : Option (Grid 12) := box23817_6_gram17_leftRows.map Grid.ofRows
private theorem box23817_6_gram17_left_eq : splitChild? row23817Orientation.signs box23817_6_gram15_right 0 0 1 2 (75396729792456) false = box23817_6_gram17_left := by decide +kernel

private def box23817_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram15_right 0 0 1 2 (75396729792456) true).map Grid.toRows)
private def box23817_6_gram17_right : Option (Grid 12) := box23817_6_gram17_rightRows.map Grid.ofRows
private theorem box23817_6_gram17_right_eq : splitChild? row23817Orientation.signs box23817_6_gram15_right 0 0 1 2 (75396729792456) true = box23817_6_gram17_right := by decide +kernel

private def box23817_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram17_left.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a2969753635261527532a67176217321532171203210))).map Grid.toRows)
private def box23817_6_gram18_run0 : Option (Grid 12) := box23817_6_gram18_run0Rows.map Grid.ofRows
private theorem box23817_6_gram18_run0_eq : (box23817_6_gram17_left.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a2969753635261527532a67176217321532171203210)) = box23817_6_gram18_run0 := by decide +kernel

private theorem box23817_6_gram18_run : box23817_6_gram17_left.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a2969753635261527532a67176217321532171203210) = box23817_6_gram18_run0 :=
  box23817_6_gram18_run0_eq

def box23817_6_gram18 : Tree 12 := .close 18 0xa096a076a693a372a67176a9a396a2969753635261527532a67176217321532171203210
private theorem box23817_6_gram18_checked : box23817_6_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram18_run (by decide +kernel)

private def box23817_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram17_right.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a2969753a671923176217321532171203210))).map Grid.toRows)
private def box23817_6_gram19_run0 : Option (Grid 12) := box23817_6_gram19_run0Rows.map Grid.ofRows
private theorem box23817_6_gram19_run0_eq : (box23817_6_gram17_right.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a2969753a671923176217321532171203210)) = box23817_6_gram19_run0 := by decide +kernel

private theorem box23817_6_gram19_run : box23817_6_gram17_right.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a2969753a671923176217321532171203210) = box23817_6_gram19_run0 :=
  box23817_6_gram19_run0_eq

def box23817_6_gram19 : Tree 12 := .close 14 0xa693a672a37276a9a396a2969753a671923176217321532171203210
private theorem box23817_6_gram19_checked : box23817_6_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram19_run (by decide +kernel)

def box23817_6_gram17 : Tree 12 := .split 0 0x0 1 2 (75396729792456) box23817_6_gram18 box23817_6_gram19
private theorem box23817_6_gram17_checked : box23817_6_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram17_run box23817_6_gram17_left_eq box23817_6_gram17_right_eq box23817_6_gram18_checked box23817_6_gram19_checked

def box23817_6_gram15 : Tree 12 := .split 11 0x91629231916091536352615260527132532150213210 0 7 (141192716373971) box23817_6_gram16 box23817_6_gram17
private theorem box23817_6_gram15_checked : box23817_6_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram15_run box23817_6_gram15_left_eq box23817_6_gram15_right_eq box23817_6_gram16_checked box23817_6_gram17_checked

def box23817_6_gram13 : Tree 12 := .split 0 0x0 1 2 (68622284221904) box23817_6_gram14 box23817_6_gram15
private theorem box23817_6_gram13_checked : box23817_6_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram13_run box23817_6_gram13_left_eq box23817_6_gram13_right_eq box23817_6_gram14_checked box23817_6_gram15_checked

private theorem box23817_6_gram20_run : box23817_6_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram12_right

private def box23817_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_right 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23817_6_gram20_left : Option (Grid 12) := box23817_6_gram20_leftRows.map Grid.ofRows
private theorem box23817_6_gram20_left_eq : splitChild? row23817Orientation.signs box23817_6_gram12_right 0 0 1 2 (68622284221904) false = box23817_6_gram20_left := by decide +kernel

private def box23817_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram12_right 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23817_6_gram20_right : Option (Grid 12) := box23817_6_gram20_rightRows.map Grid.ofRows
private theorem box23817_6_gram20_right_eq : splitChild? row23817Orientation.signs box23817_6_gram12_right 0 0 1 2 (68622284221904) true = box23817_6_gram20_right := by decide +kernel

private def box23817_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram20_left.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052b13281328271a641923176215021b1607160a176b382916281328271a64192317621b32171602160762091626052325192317621502191607120612042103210))).map Grid.toRows)
private def box23817_6_gram21_run0 : Option (Grid 12) := box23817_6_gram21_run0Rows.map Grid.ofRows
private theorem box23817_6_gram21_run0_eq : (box23817_6_gram20_left.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052b13281328271a641923176215021b1607160a176b382916281328271a64192317621b32171602160762091626052325192317621502191607120612042103210)) = box23817_6_gram21_run0 := by decide +kernel

private def box23817_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram21_run0.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052))).map Grid.toRows)
private def box23817_6_gram21_run32 : Option (Grid 12) := box23817_6_gram21_run32Rows.map Grid.ofRows
private theorem box23817_6_gram21_run32_eq : (box23817_6_gram21_run0.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052)) = box23817_6_gram21_run32 := by decide +kernel

private def box23817_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram21_run32.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261))).map Grid.toRows)
private def box23817_6_gram21_run64 : Option (Grid 12) := box23817_6_gram21_run64Rows.map Grid.ofRows
private theorem box23817_6_gram21_run64_eq : (box23817_6_gram21_run32.bind (run row23817Orientation.signs 32 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261)) = box23817_6_gram21_run64 := by decide +kernel

private def box23817_6_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram21_run64.bind (run row23817Orientation.signs 7 0xa06464934361a0614061a64164b0))).map Grid.toRows)
private def box23817_6_gram21_run96 : Option (Grid 12) := box23817_6_gram21_run96Rows.map Grid.ofRows
private theorem box23817_6_gram21_run96_eq : (box23817_6_gram21_run64.bind (run row23817Orientation.signs 7 0xa06464934361a0614061a64164b0)) = box23817_6_gram21_run96 := by decide +kernel

private theorem box23817_6_gram21_run : box23817_6_gram20_left.bind (run row23817Orientation.signs 103 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052b13281328271a641923176215021b1607160a176b382916281328271a64192317621b32171602160762091626052325192317621502191607120612042103210) = box23817_6_gram21_run96 :=
  run_from_eq row23817Orientation.signs 32 71 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052b13281328271a641923176215021b1607160a176b382916281328271a64192317621b32171602160762091626052325192317621502191607120612042103210 box23817_6_gram21_run0_eq (run_from_eq row23817Orientation.signs 32 39 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052 box23817_6_gram21_run32_eq (run_from_eq row23817Orientation.signs 32 7 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261 box23817_6_gram21_run64_eq (box23817_6_gram21_run96_eq)))

def box23817_6_gram21 : Tree 12 := .close 103 0xa06464934361a0614061a64164b094a064a0a6909460a176a076b0614061a641903164b0a690a172a0729162b132b261b0614061a2419231903164b0a176a243b382a3729162b1328271b2614261b0614061a641923176217321432164b0b160716021607620a276a176b38291626052813282714261b061a6419231762150217160216076206310a17691626052b13281328271a641923176215021b1607160a176b382916281328271a64192317621b32171602160762091626052325192317621502191607120612042103210
private theorem box23817_6_gram21_checked : box23817_6_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram21_run (by decide +kernel)

private def box23817_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210))).map Grid.toRows)
private def box23817_6_gram22_run0 : Option (Grid 12) := box23817_6_gram22_run0Rows.map Grid.ofRows
private theorem box23817_6_gram22_run0_eq : (box23817_6_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210)) = box23817_6_gram22_run0 := by decide +kernel

private theorem box23817_6_gram22_run : box23817_6_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210) = box23817_6_gram22_run0 :=
  box23817_6_gram22_run0_eq

private def box23817_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram22_run0 0 0 0 7 (159815921549134) false).map Grid.toRows)
private def box23817_6_gram22_left : Option (Grid 12) := box23817_6_gram22_leftRows.map Grid.ofRows
private theorem box23817_6_gram22_left_eq : splitChild? row23817Orientation.signs box23817_6_gram22_run0 0 0 0 7 (159815921549134) false = box23817_6_gram22_left := by decide +kernel

private def box23817_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram22_run0 0 0 0 7 (159815921549134) true).map Grid.toRows)
private def box23817_6_gram22_right : Option (Grid 12) := box23817_6_gram22_rightRows.map Grid.ofRows
private theorem box23817_6_gram22_right_eq : splitChild? row23817Orientation.signs box23817_6_gram22_run0 0 0 0 7 (159815921549134) true = box23817_6_gram22_right := by decide +kernel

private def box23817_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram22_left.bind (run row23817Orientation.signs 8 0x91629231916292319162923191629231))).map Grid.toRows)
private def box23817_6_gram23_run0 : Option (Grid 12) := box23817_6_gram23_run0Rows.map Grid.ofRows
private theorem box23817_6_gram23_run0_eq : (box23817_6_gram22_left.bind (run row23817Orientation.signs 8 0x91629231916292319162923191629231)) = box23817_6_gram23_run0 := by decide +kernel

private theorem box23817_6_gram23_run : box23817_6_gram22_left.bind (run row23817Orientation.signs 8 0x91629231916292319162923191629231) = box23817_6_gram23_run0 :=
  box23817_6_gram23_run0_eq

private def box23817_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram23_run0 0 0 1 2 (75396729792456) false).map Grid.toRows)
private def box23817_6_gram23_left : Option (Grid 12) := box23817_6_gram23_leftRows.map Grid.ofRows
private theorem box23817_6_gram23_left_eq : splitChild? row23817Orientation.signs box23817_6_gram23_run0 0 0 1 2 (75396729792456) false = box23817_6_gram23_left := by decide +kernel

private def box23817_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram23_run0 0 0 1 2 (75396729792456) true).map Grid.toRows)
private def box23817_6_gram23_right : Option (Grid 12) := box23817_6_gram23_rightRows.map Grid.ofRows
private theorem box23817_6_gram23_right_eq : splitChild? row23817Orientation.signs box23817_6_gram23_run0 0 0 1 2 (75396729792456) true = box23817_6_gram23_right := by decide +kernel

private def box23817_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram23_left.bind (run row23817Orientation.signs 32 0xba90b960ba40a096a076b0839043b382b342b042803282714361426194a064a0a690a096a07690314321a690a0729162a6714261a6419231762164216321a296a176a076916261526052a6714251a64192317621502171203210))).map Grid.toRows)
private def box23817_6_gram24_run0 : Option (Grid 12) := box23817_6_gram24_run0Rows.map Grid.ofRows
private theorem box23817_6_gram24_run0_eq : (box23817_6_gram23_left.bind (run row23817Orientation.signs 32 0xba90b960ba40a096a076b0839043b382b342b042803282714361426194a064a0a690a096a07690314321a690a0729162a6714261a6419231762164216321a296a176a076916261526052a6714251a64192317621502171203210)) = box23817_6_gram24_run0 := by decide +kernel

private def box23817_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram24_run0.bind (run row23817Orientation.signs 13 0xba90b960ba40a096a076b0839043b382b342b042803282714361))).map Grid.toRows)
private def box23817_6_gram24_run32 : Option (Grid 12) := box23817_6_gram24_run32Rows.map Grid.ofRows
private theorem box23817_6_gram24_run32_eq : (box23817_6_gram24_run0.bind (run row23817Orientation.signs 13 0xba90b960ba40a096a076b0839043b382b342b042803282714361)) = box23817_6_gram24_run32 := by decide +kernel

private theorem box23817_6_gram24_run : box23817_6_gram23_left.bind (run row23817Orientation.signs 45 0xba90b960ba40a096a076b0839043b382b342b042803282714361426194a064a0a690a096a07690314321a690a0729162a6714261a6419231762164216321a296a176a076916261526052a6714251a64192317621502171203210) = box23817_6_gram24_run32 :=
  run_from_eq row23817Orientation.signs 32 13 0xba90b960ba40a096a076b0839043b382b342b042803282714361426194a064a0a690a096a07690314321a690a0729162a6714261a6419231762164216321a296a176a076916261526052a6714251a64192317621502171203210 box23817_6_gram24_run0_eq (box23817_6_gram24_run32_eq)

def box23817_6_gram24 : Tree 12 := .close 45 0xba90b960ba40a096a076b0839043b382b342b042803282714361426194a064a0a690a096a07690314321a690a0729162a6714261a6419231762164216321a296a176a076916261526052a6714251a64192317621502171203210
private theorem box23817_6_gram24_checked : box23817_6_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram24_run (by decide +kernel)

private def box23817_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram23_right.bind (run row23817Orientation.signs 32 0x60a7a096a6939043a3724361432194a064a0a690a396a296a096a076a693a372a072a671923176216421a2969162635261526052a6714261425140519231762173215321502171203210))).map Grid.toRows)
private def box23817_6_gram25_run0 : Option (Grid 12) := box23817_6_gram25_run0Rows.map Grid.ofRows
private theorem box23817_6_gram25_run0_eq : (box23817_6_gram23_right.bind (run row23817Orientation.signs 32 0x60a7a096a6939043a3724361432194a064a0a690a396a296a096a076a693a372a072a671923176216421a2969162635261526052a6714261425140519231762173215321502171203210)) = box23817_6_gram25_run0 := by decide +kernel

private def box23817_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram25_run0.bind (run row23817Orientation.signs 5 0x60a7a096a6939043a372))).map Grid.toRows)
private def box23817_6_gram25_run32 : Option (Grid 12) := box23817_6_gram25_run32Rows.map Grid.ofRows
private theorem box23817_6_gram25_run32_eq : (box23817_6_gram25_run0.bind (run row23817Orientation.signs 5 0x60a7a096a6939043a372)) = box23817_6_gram25_run32 := by decide +kernel

private theorem box23817_6_gram25_run : box23817_6_gram23_right.bind (run row23817Orientation.signs 37 0x60a7a096a6939043a3724361432194a064a0a690a396a296a096a076a693a372a072a671923176216421a2969162635261526052a6714261425140519231762173215321502171203210) = box23817_6_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 5 0x60a7a096a6939043a3724361432194a064a0a690a396a296a096a076a693a372a072a671923176216421a2969162635261526052a6714261425140519231762173215321502171203210 box23817_6_gram25_run0_eq (box23817_6_gram25_run32_eq)

def box23817_6_gram25 : Tree 12 := .close 37 0x60a7a096a6939043a3724361432194a064a0a690a396a296a096a076a693a372a072a671923176216421a2969162635261526052a6714261425140519231762173215321502171203210
private theorem box23817_6_gram25_checked : box23817_6_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram25_run (by decide +kernel)

def box23817_6_gram23 : Tree 12 := .split 8 0x91629231916292319162923191629231 1 2 (75396729792456) box23817_6_gram24 box23817_6_gram25
private theorem box23817_6_gram23_checked : box23817_6_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram23_run box23817_6_gram23_left_eq box23817_6_gram23_right_eq box23817_6_gram24_checked box23817_6_gram25_checked

private def box23817_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram22_right.bind (run row23817Orientation.signs 9 0xa1769162a64192317621b321916292317120))).map Grid.toRows)
private def box23817_6_gram26_run0 : Option (Grid 12) := box23817_6_gram26_run0Rows.map Grid.ofRows
private theorem box23817_6_gram26_run0_eq : (box23817_6_gram22_right.bind (run row23817Orientation.signs 9 0xa1769162a64192317621b321916292317120)) = box23817_6_gram26_run0 := by decide +kernel

private theorem box23817_6_gram26_run : box23817_6_gram22_right.bind (run row23817Orientation.signs 9 0xa1769162a64192317621b321916292317120) = box23817_6_gram26_run0 :=
  box23817_6_gram26_run0_eq

private def box23817_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram26_run0 0 0 1 2 (75396729792456) false).map Grid.toRows)
private def box23817_6_gram26_left : Option (Grid 12) := box23817_6_gram26_leftRows.map Grid.ofRows
private theorem box23817_6_gram26_left_eq : splitChild? row23817Orientation.signs box23817_6_gram26_run0 0 0 1 2 (75396729792456) false = box23817_6_gram26_left := by decide +kernel

private def box23817_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram26_run0 0 0 1 2 (75396729792456) true).map Grid.toRows)
private def box23817_6_gram26_right : Option (Grid 12) := box23817_6_gram26_rightRows.map Grid.ofRows
private theorem box23817_6_gram26_right_eq : splitChild? row23817Orientation.signs box23817_6_gram26_run0 0 0 1 2 (75396729792456) true = box23817_6_gram26_right := by decide +kernel

private def box23817_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram26_left.bind (run row23817Orientation.signs 32 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b06192319031b32164b0b263b063b3829162b13281328271b261923163219760b382b182b162916263526152605275328132827142519231762173215321502171203210))).map Grid.toRows)
private def box23817_6_gram27_run0 : Option (Grid 12) := box23817_6_gram27_run0Rows.map Grid.ofRows
private theorem box23817_6_gram27_run0_eq : (box23817_6_gram26_left.bind (run row23817Orientation.signs 32 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b06192319031b32164b0b263b063b3829162b13281328271b261923163219760b382b182b162916263526152605275328132827142519231762173215321502171203210)) = box23817_6_gram27_run0 := by decide +kernel

private def box23817_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram27_run0.bind (run row23817Orientation.signs 32 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b0619231))).map Grid.toRows)
private def box23817_6_gram27_run32 : Option (Grid 12) := box23817_6_gram27_run32Rows.map Grid.ofRows
private theorem box23817_6_gram27_run32_eq : (box23817_6_gram27_run0.bind (run row23817Orientation.signs 32 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b0619231)) = box23817_6_gram27_run32 := by decide +kernel

private theorem box23817_6_gram27_run : box23817_6_gram26_left.bind (run row23817Orientation.signs 64 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b06192319031b32164b0b263b063b3829162b13281328271b261923163219760b382b182b162916263526152605275328132827142519231762173215321502171203210) = box23817_6_gram27_run32 :=
  run_from_eq row23817Orientation.signs 32 32 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b06192319031b32164b0b263b063b3829162b13281328271b261923163219760b382b182b162916263526152605275328132827142519231762173215321502171203210 box23817_6_gram27_run0_eq (box23817_6_gram27_run32_eq)

def box23817_6_gram27 : Tree 12 := .close 64 0xb142b132b27142714261b74174a994a7b76597a49753b3829562b532b13282717461923194b064b094a7b9639753b38295629162813282717461b261b06192319031b32164b0b263b063b3829162b13281328271b261923163219760b382b182b162916263526152605275328132827142519231762173215321502171203210
private theorem box23817_6_gram27_checked : box23817_6_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram27_run (by decide +kernel)

private def box23817_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram26_right.bind (run row23817Orientation.signs 32 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031b3214321a176b3829162b132813282714261a641923176216321a176b382b1629162b0626352615260528132827142514051a641923176215321502171203210))).map Grid.toRows)
private def box23817_6_gram28_run0 : Option (Grid 12) := box23817_6_gram28_run0Rows.map Grid.ofRows
private theorem box23817_6_gram28_run0_eq : (box23817_6_gram26_right.bind (run row23817Orientation.signs 32 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031b3214321a176b3829162b132813282714261a641923176216321a176b382b1629162b0626352615260528132827142514051a641923176215321502171203210)) = box23817_6_gram28_run0 := by decide +kernel

private def box23817_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram28_run0.bind (run row23817Orientation.signs 32 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031))).map Grid.toRows)
private def box23817_6_gram28_run32 : Option (Grid 12) := box23817_6_gram28_run32Rows.map Grid.ofRows
private theorem box23817_6_gram28_run32_eq : (box23817_6_gram28_run0.bind (run row23817Orientation.signs 32 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031)) = box23817_6_gram28_run32 := by decide +kernel

private def box23817_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram28_run32.bind (run row23817Orientation.signs 7 0xb1646493b193b963914343b29162))).map Grid.toRows)
private def box23817_6_gram28_run64 : Option (Grid 12) := box23817_6_gram28_run64Rows.map Grid.ofRows
private theorem box23817_6_gram28_run64_eq : (box23817_6_gram28_run32.bind (run row23817Orientation.signs 7 0xb1646493b193b963914343b29162)) = box23817_6_gram28_run64 := by decide +kernel

private theorem box23817_6_gram28_run : box23817_6_gram26_right.bind (run row23817Orientation.signs 71 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031b3214321a176b3829162b132813282714261a641923176216321a176b382b1629162b0626352615260528132827142514051a641923176215321502171203210) = box23817_6_gram28_run64 :=
  run_from_eq row23817Orientation.signs 32 39 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031b3214321a176b3829162b132813282714261a641923176216321a176b382b1629162b0626352615260528132827142514051a641923176215321502171203210 box23817_6_gram28_run0_eq (run_from_eq row23817Orientation.signs 32 7 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031 box23817_6_gram28_run32_eq (box23817_6_gram28_run64_eq))

def box23817_6_gram28 : Tree 12 := .close 71 0xb1646493b193b963914343b29162b34243614261923194b064b0b9a094a064a0a690ba40a076b963b3828271b261b0614061903164b0a690a0729162b13281328271b261b061a641a24192319031b3214321a176b3829162b132813282714261a641923176216321a176b382b1629162b0626352615260528132827142514051a641923176215321502171203210
private theorem box23817_6_gram28_checked : box23817_6_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram28_run (by decide +kernel)

def box23817_6_gram26 : Tree 12 := .split 9 0xa1769162a64192317621b321916292317120 1 2 (75396729792456) box23817_6_gram27 box23817_6_gram28
private theorem box23817_6_gram26_checked : box23817_6_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram26_run box23817_6_gram26_left_eq box23817_6_gram26_right_eq box23817_6_gram27_checked box23817_6_gram28_checked

def box23817_6_gram22 : Tree 12 := .split 4 0x5461916061523210 0 7 (159815921549134) box23817_6_gram23 box23817_6_gram26
private theorem box23817_6_gram22_checked : box23817_6_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram22_run box23817_6_gram22_left_eq box23817_6_gram22_right_eq box23817_6_gram23_checked box23817_6_gram26_checked

def box23817_6_gram20 : Tree 12 := .split 0 0x0 1 2 (68622284221904) box23817_6_gram21 box23817_6_gram22
private theorem box23817_6_gram20_checked : box23817_6_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram20_run box23817_6_gram20_left_eq box23817_6_gram20_right_eq box23817_6_gram21_checked box23817_6_gram22_checked

def box23817_6_gram12 : Tree 12 := .split 3 0x216060525021 0 7 (150504318961553) box23817_6_gram13 box23817_6_gram20
private theorem box23817_6_gram12_checked : box23817_6_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram12_run box23817_6_gram12_left_eq box23817_6_gram12_right_eq box23817_6_gram13_checked box23817_6_gram20_checked

private def box23817_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram11_right.bind (run row23817Orientation.signs 21 0x713242518231213032102130321061522130321021303210546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_6_gram29_run0 : Option (Grid 12) := box23817_6_gram29_run0Rows.map Grid.ofRows
private theorem box23817_6_gram29_run0_eq : (box23817_6_gram11_right.bind (run row23817Orientation.signs 21 0x713242518231213032102130321061522130321021303210546142612130321061522130321021303210)) = box23817_6_gram29_run0 := by decide +kernel

private theorem box23817_6_gram29_run : box23817_6_gram11_right.bind (run row23817Orientation.signs 21 0x713242518231213032102130321061522130321021303210546142612130321061522130321021303210) = box23817_6_gram29_run0 :=
  box23817_6_gram29_run0_eq

private def box23817_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram29_run0 0 0 0 7 (150504318961553) false).map Grid.toRows)
private def box23817_6_gram29_left : Option (Grid 12) := box23817_6_gram29_leftRows.map Grid.ofRows
private theorem box23817_6_gram29_left_eq : splitChild? row23817Orientation.signs box23817_6_gram29_run0 0 0 0 7 (150504318961553) false = box23817_6_gram29_left := by decide +kernel

private def box23817_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram29_run0 0 0 0 7 (150504318961553) true).map Grid.toRows)
private def box23817_6_gram29_right : Option (Grid 12) := box23817_6_gram29_rightRows.map Grid.ofRows
private theorem box23817_6_gram29_right_eq : splitChild? row23817Orientation.signs box23817_6_gram29_run0 0 0 0 7 (150504318961553) true = box23817_6_gram29_right := by decide +kernel

private def box23817_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram29_left.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120))).map Grid.toRows)
private def box23817_6_gram30_run0 : Option (Grid 12) := box23817_6_gram30_run0Rows.map Grid.ofRows
private theorem box23817_6_gram30_run0_eq : (box23817_6_gram29_left.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120)) = box23817_6_gram30_run0 := by decide +kernel

private theorem box23817_6_gram30_run : box23817_6_gram29_left.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120) = box23817_6_gram30_run0 :=
  box23817_6_gram30_run0_eq

private def box23817_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram30_run0 0 0 1 2 (91749213906128) false).map Grid.toRows)
private def box23817_6_gram30_left : Option (Grid 12) := box23817_6_gram30_leftRows.map Grid.ofRows
private theorem box23817_6_gram30_left_eq : splitChild? row23817Orientation.signs box23817_6_gram30_run0 0 0 1 2 (91749213906128) false = box23817_6_gram30_left := by decide +kernel

private def box23817_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram30_run0 0 0 1 2 (91749213906128) true).map Grid.toRows)
private def box23817_6_gram30_right : Option (Grid 12) := box23817_6_gram30_rightRows.map Grid.ofRows
private theorem box23817_6_gram30_right_eq : splitChild? row23817Orientation.signs box23817_6_gram30_run0 0 0 1 2 (91749213906128) true = box23817_6_gram30_right := by decide +kernel

private def box23817_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram30_left.bind (run row23817Orientation.signs 21 0x76326371736176a97385a671762185219753635261527532813271328271853182317321532171203210))).map Grid.toRows)
private def box23817_6_gram31_run0 : Option (Grid 12) := box23817_6_gram31_run0Rows.map Grid.ofRows
private theorem box23817_6_gram31_run0_eq : (box23817_6_gram30_left.bind (run row23817Orientation.signs 21 0x76326371736176a97385a671762185219753635261527532813271328271853182317321532171203210)) = box23817_6_gram31_run0 := by decide +kernel

private theorem box23817_6_gram31_run : box23817_6_gram30_left.bind (run row23817Orientation.signs 21 0x76326371736176a97385a671762185219753635261527532813271328271853182317321532171203210) = box23817_6_gram31_run0 :=
  box23817_6_gram31_run0_eq

def box23817_6_gram31 : Tree 12 := .close 21 0x76326371736176a97385a671762185219753635261527532813271328271853182317321532171203210
private theorem box23817_6_gram31_checked : box23817_6_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram31_run (by decide +kernel)

private def box23817_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram30_right.bind (run row23817Orientation.signs 32 0xb43242714261432164b0437021307120321074a9b09894a773858073b9639863985397539453b382b3626352615260528632753274327132867154715371437182714261745142514051853182317621542173216321532143215021213071203210))).map Grid.toRows)
private def box23817_6_gram32_run0 : Option (Grid 12) := box23817_6_gram32_run0Rows.map Grid.ofRows
private theorem box23817_6_gram32_run0_eq : (box23817_6_gram30_right.bind (run row23817Orientation.signs 32 0xb43242714261432164b0437021307120321074a9b09894a773858073b9639863985397539453b382b3626352615260528632753274327132867154715371437182714261745142514051853182317621542173216321532143215021213071203210)) = box23817_6_gram32_run0 := by decide +kernel

private def box23817_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram32_run0.bind (run row23817Orientation.signs 17 0xb43242714261432164b0437021307120321074a9b09894a773858073b96398639853))).map Grid.toRows)
private def box23817_6_gram32_run32 : Option (Grid 12) := box23817_6_gram32_run32Rows.map Grid.ofRows
private theorem box23817_6_gram32_run32_eq : (box23817_6_gram32_run0.bind (run row23817Orientation.signs 17 0xb43242714261432164b0437021307120321074a9b09894a773858073b96398639853)) = box23817_6_gram32_run32 := by decide +kernel

private theorem box23817_6_gram32_run : box23817_6_gram30_right.bind (run row23817Orientation.signs 49 0xb43242714261432164b0437021307120321074a9b09894a773858073b9639863985397539453b382b3626352615260528632753274327132867154715371437182714261745142514051853182317621542173216321532143215021213071203210) = box23817_6_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 17 0xb43242714261432164b0437021307120321074a9b09894a773858073b9639863985397539453b382b3626352615260528632753274327132867154715371437182714261745142514051853182317621542173216321532143215021213071203210 box23817_6_gram32_run0_eq (box23817_6_gram32_run32_eq)

def box23817_6_gram32 : Tree 12 := .close 49 0xb43242714261432164b0437021307120321074a9b09894a773858073b9639863985397539453b382b3626352615260528632753274327132867154715371437182714261745142514051853182317621542173216321532143215021213071203210
private theorem box23817_6_gram32_checked : box23817_6_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram32_run (by decide +kernel)

def box23817_6_gram30 : Tree 12 := .split 9 0x813282718132827175328132827173217120 1 2 (91749213906128) box23817_6_gram31 box23817_6_gram32
private theorem box23817_6_gram30_checked : box23817_6_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram30_run box23817_6_gram30_left_eq box23817_6_gram30_right_eq box23817_6_gram31_checked box23817_6_gram32_checked

private theorem box23817_6_gram33_run : box23817_6_gram29_right.bind (run row23817Orientation.signs 0 0x0) = box23817_6_gram29_right :=
  run_from_zero row23817Orientation.signs 0 box23817_6_gram29_right

private def box23817_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram29_right 0 0 1 2 (91749213906128) false).map Grid.toRows)
private def box23817_6_gram33_left : Option (Grid 12) := box23817_6_gram33_leftRows.map Grid.ofRows
private theorem box23817_6_gram33_left_eq : splitChild? row23817Orientation.signs box23817_6_gram29_right 0 0 1 2 (91749213906128) false = box23817_6_gram33_left := by decide +kernel

private def box23817_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram29_right 0 0 1 2 (91749213906128) true).map Grid.toRows)
private def box23817_6_gram33_right : Option (Grid 12) := box23817_6_gram33_rightRows.map Grid.ofRows
private theorem box23817_6_gram33_right_eq : splitChild? row23817Orientation.signs box23817_6_gram29_right 0 0 1 2 (91749213906128) true = box23817_6_gram33_right := by decide +kernel

private def box23817_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram33_left.bind (run row23817Orientation.signs 17 0xa641a176a64176216421432164b0b062635261526052425140515321502171203210))).map Grid.toRows)
private def box23817_6_gram34_run0 : Option (Grid 12) := box23817_6_gram34_run0Rows.map Grid.ofRows
private theorem box23817_6_gram34_run0_eq : (box23817_6_gram33_left.bind (run row23817Orientation.signs 17 0xa641a176a64176216421432164b0b062635261526052425140515321502171203210)) = box23817_6_gram34_run0 := by decide +kernel

private theorem box23817_6_gram34_run : box23817_6_gram33_left.bind (run row23817Orientation.signs 17 0xa641a176a64176216421432164b0b062635261526052425140515321502171203210) = box23817_6_gram34_run0 :=
  box23817_6_gram34_run0_eq

private def box23817_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram34_run0 0 0 0 7 (159815921549134) false).map Grid.toRows)
private def box23817_6_gram34_left : Option (Grid 12) := box23817_6_gram34_leftRows.map Grid.ofRows
private theorem box23817_6_gram34_left_eq : splitChild? row23817Orientation.signs box23817_6_gram34_run0 0 0 0 7 (159815921549134) false = box23817_6_gram34_left := by decide +kernel

private def box23817_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram34_run0 0 0 0 7 (159815921549134) true).map Grid.toRows)
private def box23817_6_gram34_right : Option (Grid 12) := box23817_6_gram34_rightRows.map Grid.ofRows
private theorem box23817_6_gram34_right_eq : splitChild? row23817Orientation.signs box23817_6_gram34_run0 0 0 0 7 (159815921549134) true = box23817_6_gram34_right := by decide +kernel

private def box23817_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram34_left.bind (run row23817Orientation.signs 19 0x709697a5975390434361a54194a064a0a690a176a076a061a690a0767532a071762173217120))).map Grid.toRows)
private def box23817_6_gram35_run0 : Option (Grid 12) := box23817_6_gram35_run0Rows.map Grid.ofRows
private theorem box23817_6_gram35_run0_eq : (box23817_6_gram34_left.bind (run row23817Orientation.signs 19 0x709697a5975390434361a54194a064a0a690a176a076a061a690a0767532a071762173217120)) = box23817_6_gram35_run0 := by decide +kernel

private theorem box23817_6_gram35_run : box23817_6_gram34_left.bind (run row23817Orientation.signs 19 0x709697a5975390434361a54194a064a0a690a176a076a061a690a0767532a071762173217120) = box23817_6_gram35_run0 :=
  box23817_6_gram35_run0_eq

def box23817_6_gram35 : Tree 12 := .close 19 0x709697a5975390434361a54194a064a0a690a176a076a061a690a0767532a071762173217120
private theorem box23817_6_gram35_checked : box23817_6_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box23817_6_gram35_run (by decide +kernel)

private def box23817_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram34_right.bind (run row23817Orientation.signs 16 0xa690a640a096a0769043436194a064a0a690a640a076a690a076a07176217120))).map Grid.toRows)
private def box23817_6_gram36_run0 : Option (Grid 12) := box23817_6_gram36_run0Rows.map Grid.ofRows
private theorem box23817_6_gram36_run0_eq : (box23817_6_gram34_right.bind (run row23817Orientation.signs 16 0xa690a640a096a0769043436194a064a0a690a640a076a690a076a07176217120)) = box23817_6_gram36_run0 := by decide +kernel

private theorem box23817_6_gram36_run : box23817_6_gram34_right.bind (run row23817Orientation.signs 16 0xa690a640a096a0769043436194a064a0a690a640a076a690a076a07176217120) = box23817_6_gram36_run0 :=
  box23817_6_gram36_run0_eq

def box23817_6_gram36 : Tree 12 := .close 16 0xa690a640a096a0769043436194a064a0a690a640a076a690a076a07176217120
private theorem box23817_6_gram36_checked : box23817_6_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram36_run (by decide +kernel)

def box23817_6_gram34 : Tree 12 := .split 17 0xa641a176a64176216421432164b0b062635261526052425140515321502171203210 0 7 (159815921549134) box23817_6_gram35 box23817_6_gram36
private theorem box23817_6_gram34_checked : box23817_6_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram34_run box23817_6_gram34_left_eq box23817_6_gram34_right_eq box23817_6_gram35_checked box23817_6_gram36_checked

private def box23817_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram33_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975374617621732194b064b094a7b0838073b9639753b382b362b062635261526052b34275328271745140518231532150212130732071203210))).map Grid.toRows)
private def box23817_6_gram37_run0 : Option (Grid 12) := box23817_6_gram37_run0Rows.map Grid.ofRows
private theorem box23817_6_gram37_run0_eq : (box23817_6_gram33_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975374617621732194b064b094a7b0838073b9639753b382b362b062635261526052b34275328271745140518231532150212130732071203210)) = box23817_6_gram37_run0 := by decide +kernel

private theorem box23817_6_gram37_run : box23817_6_gram33_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975374617621732194b064b094a7b0838073b9639753b382b362b062635261526052b34275328271745140518231532150212130732071203210) = box23817_6_gram37_run0 :=
  box23817_6_gram37_run0_eq

def box23817_6_gram37 : Tree 12 := .close 32 0x74a994a797a4975374617621732194b064b094a7b0838073b9639753b382b362b062635261526052b34275328271745140518231532150212130732071203210
private theorem box23817_6_gram37_checked : box23817_6_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box23817_6_gram37_run (by decide +kernel)

def box23817_6_gram33 : Tree 12 := .split 0 0x0 1 2 (91749213906128) box23817_6_gram34 box23817_6_gram37
private theorem box23817_6_gram33_checked : box23817_6_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram33_run box23817_6_gram33_left_eq box23817_6_gram33_right_eq box23817_6_gram34_checked box23817_6_gram37_checked

def box23817_6_gram29 : Tree 12 := .split 21 0x713242518231213032102130321061522130321021303210546142612130321061522130321021303210 0 7 (150504318961553) box23817_6_gram30 box23817_6_gram33
private theorem box23817_6_gram29_checked : box23817_6_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_6_gram29_run box23817_6_gram29_left_eq box23817_6_gram29_right_eq box23817_6_gram30_checked box23817_6_gram33_checked

def box23817_6_gram11 : Tree 12 := .split 0 0x0 1 2 (82171175363008) box23817_6_gram12 box23817_6_gram29
theorem box23817_6_gram11_checked : box23817_6_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_6_gram11_run box23817_6_gram11_left_eq box23817_6_gram11_right_eq box23817_6_gram12_checked box23817_6_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
