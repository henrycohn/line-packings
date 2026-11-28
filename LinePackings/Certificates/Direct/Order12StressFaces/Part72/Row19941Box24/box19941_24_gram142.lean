module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram142_run : box19941_24_gram12_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram12_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram12_right

private def box19941_24_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram12_right 0 0 3 11 (-140224205541156) false).map Grid.toRows)
private def box19941_24_gram142_left : Option (Grid 12) := box19941_24_gram142_leftRows.map Grid.ofRows
private theorem box19941_24_gram142_left_eq : splitChild? row19941Orientation.signs box19941_24_gram12_right 0 0 3 11 (-140224205541156) false = box19941_24_gram142_left := by decide +kernel

private def box19941_24_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram12_right 0 0 3 11 (-140224205541156) true).map Grid.toRows)
private def box19941_24_gram142_right : Option (Grid 12) := box19941_24_gram142_rightRows.map Grid.ofRows
private theorem box19941_24_gram142_right_eq : splitChild? row19941Orientation.signs box19941_24_gram12_right 0 0 3 11 (-140224205541156) true = box19941_24_gram142_right := by decide +kernel

private def box19941_24_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram142_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471b4b7a4b17474b1b47174ba71b4b17474b1b74174bab74174bab74174bab74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_24_gram143_run0 : Option (Grid 12) := box19941_24_gram143_run0Rows.map Grid.ofRows
private theorem box19941_24_gram143_run0_eq : (box19941_24_gram142_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471b4b7a4b17474b1b47174ba71b4b17474b1b74174bab74174bab74174bab74174bab74174bab74174bab731)) = box19941_24_gram143_run0 := by decide +kernel

private theorem box19941_24_gram143_run : box19941_24_gram142_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471b4b7a4b17474b1b47174ba71b4b17474b1b74174bab74174bab74174bab74174bab74174bab74174bab731) = box19941_24_gram143_run0 :=
  box19941_24_gram143_run0_eq

def box19941_24_gram143 : Tree 12 := .close 24 0xb1a7a1b471b4b7a4b17474b1b47174ba71b4b17474b1b74174bab74174bab74174bab74174bab74174bab74174bab731
private theorem box19941_24_gram143_checked : box19941_24_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram142_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram143_run (by decide +kernel)

private theorem box19941_24_gram144_run : box19941_24_gram142_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram142_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram142_right

private def box19941_24_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram142_right 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram144_left : Option (Grid 12) := box19941_24_gram144_leftRows.map Grid.ofRows
private theorem box19941_24_gram144_left_eq : splitChild? row19941Orientation.signs box19941_24_gram142_right 0 0 4 11 (94769787918475) false = box19941_24_gram144_left := by decide +kernel

private def box19941_24_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram142_right 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram144_right : Option (Grid 12) := box19941_24_gram144_rightRows.map Grid.ofRows
private theorem box19941_24_gram144_right_eq : splitChild? row19941Orientation.signs box19941_24_gram142_right 0 0 4 11 (94769787918475) true = box19941_24_gram144_right := by decide +kernel

private theorem box19941_24_gram145_run : box19941_24_gram144_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram144_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram144_left

private def box19941_24_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram144_left 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram145_left : Option (Grid 12) := box19941_24_gram145_leftRows.map Grid.ofRows
private theorem box19941_24_gram145_left_eq : splitChild? row19941Orientation.signs box19941_24_gram144_left 0 0 1 11 (49315370295797) false = box19941_24_gram145_left := by decide +kernel

private def box19941_24_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram144_left 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram145_right : Option (Grid 12) := box19941_24_gram145_rightRows.map Grid.ofRows
private theorem box19941_24_gram145_right_eq : splitChild? row19941Orientation.signs box19941_24_gram144_left 0 0 1 11 (49315370295797) true = box19941_24_gram145_right := by decide +kernel

private def box19941_24_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram145_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_24_gram146_run0 : Option (Grid 12) := box19941_24_gram146_run0Rows.map Grid.ofRows
private theorem box19941_24_gram146_run0_eq : (box19941_24_gram145_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_24_gram146_run0 := by decide +kernel

private theorem box19941_24_gram146_run : box19941_24_gram145_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_24_gram146_run0 :=
  box19941_24_gram146_run0_eq

private def box19941_24_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram146_run0 0 0 3 11 (-128860601135486) false).map Grid.toRows)
private def box19941_24_gram146_left : Option (Grid 12) := box19941_24_gram146_leftRows.map Grid.ofRows
private theorem box19941_24_gram146_left_eq : splitChild? row19941Orientation.signs box19941_24_gram146_run0 0 0 3 11 (-128860601135486) false = box19941_24_gram146_left := by decide +kernel

private def box19941_24_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram146_run0 0 0 3 11 (-128860601135486) true).map Grid.toRows)
private def box19941_24_gram146_right : Option (Grid 12) := box19941_24_gram146_rightRows.map Grid.ofRows
private theorem box19941_24_gram146_right_eq : splitChild? row19941Orientation.signs box19941_24_gram146_run0 0 0 3 11 (-128860601135486) true = box19941_24_gram146_right := by decide +kernel

private def box19941_24_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram146_left.bind (run row19941Orientation.signs 7 0x71b4b7a1b7a474b174ba71bab731))).map Grid.toRows)
private def box19941_24_gram147_run0 : Option (Grid 12) := box19941_24_gram147_run0Rows.map Grid.ofRows
private theorem box19941_24_gram147_run0_eq : (box19941_24_gram146_left.bind (run row19941Orientation.signs 7 0x71b4b7a1b7a474b174ba71bab731)) = box19941_24_gram147_run0 := by decide +kernel

private theorem box19941_24_gram147_run : box19941_24_gram146_left.bind (run row19941Orientation.signs 7 0x71b4b7a1b7a474b174ba71bab731) = box19941_24_gram147_run0 :=
  box19941_24_gram147_run0_eq

private def box19941_24_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram147_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram147_left : Option (Grid 12) := box19941_24_gram147_leftRows.map Grid.ofRows
private theorem box19941_24_gram147_left_eq : splitChild? row19941Orientation.signs box19941_24_gram147_run0 0 0 1 11 (37951765890127) false = box19941_24_gram147_left := by decide +kernel

private def box19941_24_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram147_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram147_right : Option (Grid 12) := box19941_24_gram147_rightRows.map Grid.ofRows
private theorem box19941_24_gram147_right_eq : splitChild? row19941Orientation.signs box19941_24_gram147_run0 0 0 1 11 (37951765890127) true = box19941_24_gram147_right := by decide +kernel

private def box19941_24_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram147_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174baa1b4b731))).map Grid.toRows)
private def box19941_24_gram148_run0 : Option (Grid 12) := box19941_24_gram148_run0Rows.map Grid.ofRows
private theorem box19941_24_gram148_run0_eq : (box19941_24_gram147_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174baa1b4b731)) = box19941_24_gram148_run0 := by decide +kernel

private theorem box19941_24_gram148_run : box19941_24_gram147_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174baa1b4b731) = box19941_24_gram148_run0 :=
  box19941_24_gram148_run0_eq

def box19941_24_gram148 : Tree 12 := .close 6 0xb17474b1b7a174baa1b4b731
private theorem box19941_24_gram148_checked : box19941_24_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram148_run (by decide +kernel)

private def box19941_24_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram147_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731))).map Grid.toRows)
private def box19941_24_gram149_run0 : Option (Grid 12) := box19941_24_gram149_run0Rows.map Grid.ofRows
private theorem box19941_24_gram149_run0_eq : (box19941_24_gram147_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731)) = box19941_24_gram149_run0 := by decide +kernel

private theorem box19941_24_gram149_run : box19941_24_gram147_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731) = box19941_24_gram149_run0 :=
  box19941_24_gram149_run0_eq

def box19941_24_gram149 : Tree 12 := .close 6 0xb1a7a1b471b3b173b7a1b731
private theorem box19941_24_gram149_checked : box19941_24_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram149_run (by decide +kernel)

def box19941_24_gram147 : Tree 12 := .split 7 0x71b4b7a1b7a474b174ba71bab731 1 11 (37951765890127) box19941_24_gram148 box19941_24_gram149
private theorem box19941_24_gram147_checked : box19941_24_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram147_run box19941_24_gram147_left_eq box19941_24_gram147_right_eq box19941_24_gram148_checked box19941_24_gram149_checked

private def box19941_24_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram146_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031))).map Grid.toRows)
private def box19941_24_gram150_run0 : Option (Grid 12) := box19941_24_gram150_run0Rows.map Grid.ofRows
private theorem box19941_24_gram150_run0_eq : (box19941_24_gram146_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031)) = box19941_24_gram150_run0 := by decide +kernel

private theorem box19941_24_gram150_run : box19941_24_gram146_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031) = box19941_24_gram150_run0 :=
  box19941_24_gram150_run0_eq

private def box19941_24_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram150_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram150_left : Option (Grid 12) := box19941_24_gram150_leftRows.map Grid.ofRows
private theorem box19941_24_gram150_left_eq : splitChild? row19941Orientation.signs box19941_24_gram150_run0 0 0 1 11 (37951765890127) false = box19941_24_gram150_left := by decide +kernel

private def box19941_24_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram150_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram150_right : Option (Grid 12) := box19941_24_gram150_rightRows.map Grid.ofRows
private theorem box19941_24_gram150_right_eq : splitChild? row19941Orientation.signs box19941_24_gram150_run0 0 0 1 11 (37951765890127) true = box19941_24_gram150_right := by decide +kernel

private def box19941_24_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram150_left.bind (run row19941Orientation.signs 17 0xb67161b075bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031))).map Grid.toRows)
private def box19941_24_gram151_run0 : Option (Grid 12) := box19941_24_gram151_run0Rows.map Grid.ofRows
private theorem box19941_24_gram151_run0_eq : (box19941_24_gram150_left.bind (run row19941Orientation.signs 17 0xb67161b075bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031)) = box19941_24_gram151_run0 := by decide +kernel

private theorem box19941_24_gram151_run : box19941_24_gram150_left.bind (run row19941Orientation.signs 17 0xb67161b075bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031) = box19941_24_gram151_run0 :=
  box19941_24_gram151_run0_eq

private def box19941_24_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram151_run0 0 0 4 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram151_left : Option (Grid 12) := box19941_24_gram151_leftRows.map Grid.ofRows
private theorem box19941_24_gram151_left_eq : splitChild? row19941Orientation.signs box19941_24_gram151_run0 0 0 4 11 (83406183512805) false = box19941_24_gram151_left := by decide +kernel

private def box19941_24_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram151_run0 0 0 4 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram151_right : Option (Grid 12) := box19941_24_gram151_rightRows.map Grid.ofRows
private theorem box19941_24_gram151_right_eq : splitChild? row19941Orientation.signs box19941_24_gram151_run0 0 0 4 11 (83406183512805) true = box19941_24_gram151_right := by decide +kernel

private def box19941_24_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram151_left.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3b073653275ba637542536532603263b140b1b7a1b67161b0324075ba617571b3b073425360526032a5b170b1b7a150413240a1b450b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_24_gram152_run0 : Option (Grid 12) := box19941_24_gram152_run0Rows.map Grid.ofRows
private theorem box19941_24_gram152_run0_eq : (box19941_24_gram151_left.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3b073653275ba637542536532603263b140b1b7a1b67161b0324075ba617571b3b073425360526032a5b170b1b7a150413240a1b450b484b3425354b143b140b1)) = box19941_24_gram152_run0 := by decide +kernel

private def box19941_24_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_run0.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3))).map Grid.toRows)
private def box19941_24_gram152_run32 : Option (Grid 12) := box19941_24_gram152_run32Rows.map Grid.ofRows
private theorem box19941_24_gram152_run32_eq : (box19941_24_gram152_run0.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3)) = box19941_24_gram152_run32 := by decide +kernel

private def box19941_24_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_run32.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1))).map Grid.toRows)
private def box19941_24_gram152_run64 : Option (Grid 12) := box19941_24_gram152_run64Rows.map Grid.ofRows
private theorem box19941_24_gram152_run64_eq : (box19941_24_gram152_run32.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1)) = box19941_24_gram152_run64 := by decide +kernel

private def box19941_24_gram152_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_run64.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b210))).map Grid.toRows)
private def box19941_24_gram152_run96 : Option (Grid 12) := box19941_24_gram152_run96Rows.map Grid.ofRows
private theorem box19941_24_gram152_run96_eq : (box19941_24_gram152_run64.bind (run row19941Orientation.signs 32 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b210)) = box19941_24_gram152_run96 := by decide +kernel

private def box19941_24_gram152_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_run96.bind (run row19941Orientation.signs 8 0x64984276867563758694725360435362))).map Grid.toRows)
private def box19941_24_gram152_run128 : Option (Grid 12) := box19941_24_gram152_run128Rows.map Grid.ofRows
private theorem box19941_24_gram152_run128_eq : (box19941_24_gram152_run96.bind (run row19941Orientation.signs 8 0x64984276867563758694725360435362)) = box19941_24_gram152_run128 := by decide +kernel

private theorem box19941_24_gram152_run : box19941_24_gram151_left.bind (run row19941Orientation.signs 136 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3b073653275ba637542536532603263b140b1b7a1b67161b0324075ba617571b3b073425360526032a5b170b1b7a150413240a1b450b484b3425354b143b140b1) = box19941_24_gram152_run128 :=
  run_from_eq row19941Orientation.signs 32 104 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3b073653275ba637542536532603263b140b1b7a1b67161b0324075ba617571b3b073425360526032a5b170b1b7a150413240a1b450b484b3425354b143b140b1 box19941_24_gram152_run0_eq (run_from_eq row19941Orientation.signs 32 72 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3 box19941_24_gram152_run32_eq (run_from_eq row19941Orientation.signs 32 40 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1 box19941_24_gram152_run64_eq (run_from_eq row19941Orientation.signs 32 8 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b210 box19941_24_gram152_run96_eq (box19941_24_gram152_run128_eq))))

private def box19941_24_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram152_run128 0 0 3 11 (-123178798932651) false).map Grid.toRows)
private def box19941_24_gram152_left : Option (Grid 12) := box19941_24_gram152_leftRows.map Grid.ofRows
private theorem box19941_24_gram152_left_eq : splitChild? row19941Orientation.signs box19941_24_gram152_run128 0 0 3 11 (-123178798932651) false = box19941_24_gram152_left := by decide +kernel

private def box19941_24_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram152_run128 0 0 3 11 (-123178798932651) true).map Grid.toRows)
private def box19941_24_gram152_right : Option (Grid 12) := box19941_24_gram152_rightRows.map Grid.ofRows
private theorem box19941_24_gram152_right_eq : splitChild? row19941Orientation.signs box19941_24_gram152_run128 0 0 3 11 (-123178798932651) true = box19941_24_gram152_right := by decide +kernel

private def box19941_24_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b3653243b140b1b7317531b03132406430))).map Grid.toRows)
private def box19941_24_gram153_run0 : Option (Grid 12) := box19941_24_gram153_run0Rows.map Grid.ofRows
private theorem box19941_24_gram153_run0_eq : (box19941_24_gram152_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b3653243b140b1b7317531b03132406430)) = box19941_24_gram153_run0 := by decide +kernel

private theorem box19941_24_gram153_run : box19941_24_gram152_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b3653243b140b1b7317531b03132406430) = box19941_24_gram153_run0 :=
  box19941_24_gram153_run0_eq

def box19941_24_gram153 : Tree 12 := .close 15 0x6340649884968675869487b384b3653243b140b1b7317531b03132406430
private theorem box19941_24_gram153_checked : box19941_24_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram152_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram153_run (by decide +kernel)

private def box19941_24_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram152_right.bind (run row19941Orientation.signs 9 0x84608640649884968675869487b384b343b1))).map Grid.toRows)
private def box19941_24_gram154_run0 : Option (Grid 12) := box19941_24_gram154_run0Rows.map Grid.ofRows
private theorem box19941_24_gram154_run0_eq : (box19941_24_gram152_right.bind (run row19941Orientation.signs 9 0x84608640649884968675869487b384b343b1)) = box19941_24_gram154_run0 := by decide +kernel

private theorem box19941_24_gram154_run : box19941_24_gram152_right.bind (run row19941Orientation.signs 9 0x84608640649884968675869487b384b343b1) = box19941_24_gram154_run0 :=
  box19941_24_gram154_run0_eq

def box19941_24_gram154 : Tree 12 := .close 9 0x84608640649884968675869487b384b343b1
private theorem box19941_24_gram154_checked : box19941_24_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram154_run (by decide +kernel)

def box19941_24_gram152 : Tree 12 := .split 136 0x649842768675637586947253604353626532324064306498427686756375869472536043653232406430649842768675637586946043653264306498867563758694653272b160b1b67164302130b2106498b67586756375617586947253215361526052653260b1b67150413240643075ba6498b675867563756175869487b371b342536152653274b160b140b1b7a1643021306498b675867563756175869487b371b3b0736052653260b1b671504161b03240643075bab67563756052653240b1b7a1b671504161b06375617571b3b073653275ba637542536532603263b140b1b7a1b67161b0324075ba617571b3b073425360526032a5b170b1b7a150413240a1b450b484b3425354b143b140b1 3 11 (-123178798932651) box19941_24_gram153 box19941_24_gram154
private theorem box19941_24_gram152_checked : box19941_24_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram152_run box19941_24_gram152_left_eq box19941_24_gram152_right_eq box19941_24_gram153_checked box19941_24_gram154_checked

private def box19941_24_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram151_right.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b073725342532153653274b163b160b140b1b7a1b671703161b075ba617575b471b3b073605265326032a5b174b170b1b7a15041324074baa1b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_24_gram155_run0 : Option (Grid 12) := box19941_24_gram155_run0Rows.map Grid.ofRows
private theorem box19941_24_gram155_run0_eq : (box19941_24_gram151_right.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b073725342532153653274b163b160b140b1b7a1b671703161b075ba617575b471b3b073605265326032a5b174b170b1b7a15041324074baa1b484b3425354b143b140b1)) = box19941_24_gram155_run0 := by decide +kernel

private def box19941_24_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram155_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b0737253))).map Grid.toRows)
private def box19941_24_gram155_run32 : Option (Grid 12) := box19941_24_gram155_run32Rows.map Grid.ofRows
private theorem box19941_24_gram155_run32_eq : (box19941_24_gram155_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b0737253)) = box19941_24_gram155_run32 := by decide +kernel

private def box19941_24_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram155_run32.bind (run row19941Orientation.signs 12 0x643242b121b043606340b240324064988496427686758694))).map Grid.toRows)
private def box19941_24_gram155_run64 : Option (Grid 12) := box19941_24_gram155_run64Rows.map Grid.ofRows
private theorem box19941_24_gram155_run64_eq : (box19941_24_gram155_run32.bind (run row19941Orientation.signs 12 0x643242b121b043606340b240324064988496427686758694)) = box19941_24_gram155_run64 := by decide +kernel

private theorem box19941_24_gram155_run : box19941_24_gram151_right.bind (run row19941Orientation.signs 76 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b073725342532153653274b163b160b140b1b7a1b671703161b075ba617575b471b3b073605265326032a5b174b170b1b7a15041324074baa1b484b3425354b143b140b1) = box19941_24_gram155_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b073725342532153653274b163b160b140b1b7a1b671703161b075ba617575b471b3b073605265326032a5b174b170b1b7a15041324074baa1b484b3425354b143b140b1 box19941_24_gram155_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b0737253 box19941_24_gram155_run32_eq (box19941_24_gram155_run64_eq))

def box19941_24_gram155 : Tree 12 := .close 76 0x643242b121b043606340b240324064988496427686758694604365326430721075ba649885b784b786756375869487b3b0736052653272b140b1b7a15041703121b032406430b21075ba85b784b7637587b371b3b073725342532153653274b163b160b140b1b7a1b671703161b075ba617575b471b3b073605265326032a5b174b170b1b7a15041324074baa1b484b3425354b143b140b1
private theorem box19941_24_gram155_checked : box19941_24_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram155_run (by decide +kernel)

def box19941_24_gram151 : Tree 12 := .split 17 0xb67161b075bab671657171b3b652a5b185b1b7a18031b21074baa1b481b3b731b031 4 11 (83406183512805) box19941_24_gram152 box19941_24_gram155
private theorem box19941_24_gram151_checked : box19941_24_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram151_run box19941_24_gram151_left_eq box19941_24_gram151_right_eq box19941_24_gram152_checked box19941_24_gram155_checked

private def box19941_24_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram150_right.bind (run row19941Orientation.signs 32 0x6498849686758694653275b184b0643085b7637575b487b371b3b0736052653274b170b1b7a1635161b0b7a4b6526052653274b150b1b67165715341803174ba71baa1b450b481b354b143b140b1b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram156_run0 : Option (Grid 12) := box19941_24_gram156_run0Rows.map Grid.ofRows
private theorem box19941_24_gram156_run0_eq : (box19941_24_gram150_right.bind (run row19941Orientation.signs 32 0x6498849686758694653275b184b0643085b7637575b487b371b3b0736052653274b170b1b7a1635161b0b7a4b6526052653274b150b1b67165715341803174ba71baa1b450b481b354b143b140b1b251b051b731b031)) = box19941_24_gram156_run0 := by decide +kernel

private def box19941_24_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram156_run0.bind (run row19941Orientation.signs 11 0x6498849686758694653275b184b0643085b7637575b4))).map Grid.toRows)
private def box19941_24_gram156_run32 : Option (Grid 12) := box19941_24_gram156_run32Rows.map Grid.ofRows
private theorem box19941_24_gram156_run32_eq : (box19941_24_gram156_run0.bind (run row19941Orientation.signs 11 0x6498849686758694653275b184b0643085b7637575b4)) = box19941_24_gram156_run32 := by decide +kernel

private theorem box19941_24_gram156_run : box19941_24_gram150_right.bind (run row19941Orientation.signs 43 0x6498849686758694653275b184b0643085b7637575b487b371b3b0736052653274b170b1b7a1635161b0b7a4b6526052653274b150b1b67165715341803174ba71baa1b450b481b354b143b140b1b251b051b731b031) = box19941_24_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x6498849686758694653275b184b0643085b7637575b487b371b3b0736052653274b170b1b7a1635161b0b7a4b6526052653274b150b1b67165715341803174ba71baa1b450b481b354b143b140b1b251b051b731b031 box19941_24_gram156_run0_eq (box19941_24_gram156_run32_eq)

def box19941_24_gram156 : Tree 12 := .close 43 0x6498849686758694653275b184b0643085b7637575b487b371b3b0736052653274b170b1b7a1635161b0b7a4b6526052653274b150b1b67165715341803174ba71baa1b450b481b354b143b140b1b251b051b731b031
private theorem box19941_24_gram156_checked : box19941_24_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram156_run (by decide +kernel)

def box19941_24_gram150 : Tree 12 := .split 4 0x43b081b040b1b031 1 11 (37951765890127) box19941_24_gram151 box19941_24_gram156
private theorem box19941_24_gram150_checked : box19941_24_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram150_run box19941_24_gram150_left_eq box19941_24_gram150_right_eq box19941_24_gram151_checked box19941_24_gram156_checked

def box19941_24_gram146 : Tree 12 := .split 2 0xa1b4b051 3 11 (-128860601135486) box19941_24_gram147 box19941_24_gram150
private theorem box19941_24_gram146_checked : box19941_24_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram146_run box19941_24_gram146_left_eq box19941_24_gram146_right_eq box19941_24_gram147_checked box19941_24_gram150_checked

private def box19941_24_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram145_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram157_run0 : Option (Grid 12) := box19941_24_gram157_run0Rows.map Grid.ofRows
private theorem box19941_24_gram157_run0_eq : (box19941_24_gram145_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram157_run0 := by decide +kernel

private theorem box19941_24_gram157_run : box19941_24_gram145_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram157_run0 :=
  box19941_24_gram157_run0_eq

private def box19941_24_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram157_run0 0 0 3 11 (-128860601135486) false).map Grid.toRows)
private def box19941_24_gram157_left : Option (Grid 12) := box19941_24_gram157_leftRows.map Grid.ofRows
private theorem box19941_24_gram157_left_eq : splitChild? row19941Orientation.signs box19941_24_gram157_run0 0 0 3 11 (-128860601135486) false = box19941_24_gram157_left := by decide +kernel

private def box19941_24_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram157_run0 0 0 3 11 (-128860601135486) true).map Grid.toRows)
private def box19941_24_gram157_right : Option (Grid 12) := box19941_24_gram157_rightRows.map Grid.ofRows
private theorem box19941_24_gram157_right_eq : splitChild? row19941Orientation.signs box19941_24_gram157_run0 0 0 3 11 (-128860601135486) true = box19941_24_gram157_right := by decide +kernel

private def box19941_24_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram157_left.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_24_gram158_run0 : Option (Grid 12) := box19941_24_gram158_run0Rows.map Grid.ofRows
private theorem box19941_24_gram158_run0_eq : (box19941_24_gram157_left.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731)) = box19941_24_gram158_run0 := by decide +kernel

private theorem box19941_24_gram158_run : box19941_24_gram157_left.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731) = box19941_24_gram158_run0 :=
  box19941_24_gram158_run0_eq

def box19941_24_gram158 : Tree 12 := .close 8 0xb1a7b7a474b1b7a1b74174ba71bab731
private theorem box19941_24_gram158_checked : box19941_24_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram158_run (by decide +kernel)

private theorem box19941_24_gram159_run : box19941_24_gram157_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram157_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram157_right

private def box19941_24_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram157_right 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram159_left : Option (Grid 12) := box19941_24_gram159_leftRows.map Grid.ofRows
private theorem box19941_24_gram159_left_eq : splitChild? row19941Orientation.signs box19941_24_gram157_right 0 0 1 11 (60678974701466) false = box19941_24_gram159_left := by decide +kernel

private def box19941_24_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram157_right 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram159_right : Option (Grid 12) := box19941_24_gram159_rightRows.map Grid.ofRows
private theorem box19941_24_gram159_right_eq : splitChild? row19941Orientation.signs box19941_24_gram157_right 0 0 1 11 (60678974701466) true = box19941_24_gram159_right := by decide +kernel

private def box19941_24_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram159_left.bind (run row19941Orientation.signs 8 0xa17474b1b7a1b73174ba71baa1b4b731))).map Grid.toRows)
private def box19941_24_gram160_run0 : Option (Grid 12) := box19941_24_gram160_run0Rows.map Grid.ofRows
private theorem box19941_24_gram160_run0_eq : (box19941_24_gram159_left.bind (run row19941Orientation.signs 8 0xa17474b1b7a1b73174ba71baa1b4b731)) = box19941_24_gram160_run0 := by decide +kernel

private theorem box19941_24_gram160_run : box19941_24_gram159_left.bind (run row19941Orientation.signs 8 0xa17474b1b7a1b73174ba71baa1b4b731) = box19941_24_gram160_run0 :=
  box19941_24_gram160_run0_eq

def box19941_24_gram160 : Tree 12 := .close 8 0xa17474b1b7a1b73174ba71baa1b4b731
private theorem box19941_24_gram160_checked : box19941_24_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram160_run (by decide +kernel)

private def box19941_24_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram159_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474ba71baa1b474b1b731))).map Grid.toRows)
private def box19941_24_gram161_run0 : Option (Grid 12) := box19941_24_gram161_run0Rows.map Grid.ofRows
private theorem box19941_24_gram161_run0_eq : (box19941_24_gram159_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474ba71baa1b474b1b731)) = box19941_24_gram161_run0 := by decide +kernel

private theorem box19941_24_gram161_run : box19941_24_gram159_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474ba71baa1b474b1b731) = box19941_24_gram161_run0 :=
  box19941_24_gram161_run0_eq

def box19941_24_gram161 : Tree 12 := .close 7 0xb1a7b7a474ba71baa1b474b1b731
private theorem box19941_24_gram161_checked : box19941_24_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram161_run (by decide +kernel)

def box19941_24_gram159 : Tree 12 := .split 0 0x0 1 11 (60678974701466) box19941_24_gram160 box19941_24_gram161
private theorem box19941_24_gram159_checked : box19941_24_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram159_run box19941_24_gram159_left_eq box19941_24_gram159_right_eq box19941_24_gram160_checked box19941_24_gram161_checked

def box19941_24_gram157 : Tree 12 := .split 1 0xa1b4 3 11 (-128860601135486) box19941_24_gram158 box19941_24_gram159
private theorem box19941_24_gram157_checked : box19941_24_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram157_run box19941_24_gram157_left_eq box19941_24_gram157_right_eq box19941_24_gram158_checked box19941_24_gram159_checked

def box19941_24_gram145 : Tree 12 := .split 0 0x0 1 11 (49315370295797) box19941_24_gram146 box19941_24_gram157
private theorem box19941_24_gram145_checked : box19941_24_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram145_run box19941_24_gram145_left_eq box19941_24_gram145_right_eq box19941_24_gram146_checked box19941_24_gram157_checked

private theorem box19941_24_gram162_run : box19941_24_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram144_right

private def box19941_24_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram144_right 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram162_left : Option (Grid 12) := box19941_24_gram162_leftRows.map Grid.ofRows
private theorem box19941_24_gram162_left_eq : splitChild? row19941Orientation.signs box19941_24_gram144_right 0 0 1 11 (49315370295797) false = box19941_24_gram162_left := by decide +kernel

private def box19941_24_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram144_right 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram162_right : Option (Grid 12) := box19941_24_gram162_rightRows.map Grid.ofRows
private theorem box19941_24_gram162_right_eq : splitChild? row19941Orientation.signs box19941_24_gram144_right 0 0 1 11 (49315370295797) true = box19941_24_gram162_right := by decide +kernel

private def box19941_24_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram162_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731))).map Grid.toRows)
private def box19941_24_gram163_run0 : Option (Grid 12) := box19941_24_gram163_run0Rows.map Grid.ofRows
private theorem box19941_24_gram163_run0_eq : (box19941_24_gram162_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731)) = box19941_24_gram163_run0 := by decide +kernel

private theorem box19941_24_gram163_run : box19941_24_gram162_left.bind (run row19941Orientation.signs 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731) = box19941_24_gram163_run0 :=
  box19941_24_gram163_run0_eq

private def box19941_24_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram163_run0 0 0 3 11 (-128860601135486) false).map Grid.toRows)
private def box19941_24_gram163_left : Option (Grid 12) := box19941_24_gram163_leftRows.map Grid.ofRows
private theorem box19941_24_gram163_left_eq : splitChild? row19941Orientation.signs box19941_24_gram163_run0 0 0 3 11 (-128860601135486) false = box19941_24_gram163_left := by decide +kernel

private def box19941_24_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram163_run0 0 0 3 11 (-128860601135486) true).map Grid.toRows)
private def box19941_24_gram163_right : Option (Grid 12) := box19941_24_gram163_rightRows.map Grid.ofRows
private theorem box19941_24_gram163_right_eq : splitChild? row19941Orientation.signs box19941_24_gram163_run0 0 0 3 11 (-128860601135486) true = box19941_24_gram163_right := by decide +kernel

private def box19941_24_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram163_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_24_gram164_run0 : Option (Grid 12) := box19941_24_gram164_run0Rows.map Grid.ofRows
private theorem box19941_24_gram164_run0_eq : (box19941_24_gram163_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_24_gram164_run0 := by decide +kernel

private theorem box19941_24_gram164_run : box19941_24_gram163_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_24_gram164_run0 :=
  box19941_24_gram164_run0_eq

def box19941_24_gram164 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_24_gram164_checked : box19941_24_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram164_run (by decide +kernel)

private def box19941_24_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram163_right.bind (run row19941Orientation.signs 32 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1b671b73161b06175a1b471b3b17360526532b7a1b6715071b731b03161b06370617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3b7a1))).map Grid.toRows)
private def box19941_24_gram165_run0 : Option (Grid 12) := box19941_24_gram165_run0Rows.map Grid.ofRows
private theorem box19941_24_gram165_run0_eq : (box19941_24_gram163_right.bind (run row19941Orientation.signs 32 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1b671b73161b06175a1b471b3b17360526532b7a1b6715071b731b03161b06370617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3b7a1)) = box19941_24_gram165_run0 := by decide +kernel

private def box19941_24_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram165_run0.bind (run row19941Orientation.signs 18 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1))).map Grid.toRows)
private def box19941_24_gram165_run32 : Option (Grid 12) := box19941_24_gram165_run32Rows.map Grid.ofRows
private theorem box19941_24_gram165_run32_eq : (box19941_24_gram165_run0.bind (run row19941Orientation.signs 18 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1)) = box19941_24_gram165_run32 := by decide +kernel

private theorem box19941_24_gram165_run : box19941_24_gram163_right.bind (run row19941Orientation.signs 50 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1b671b73161b06175a1b471b3b17360526532b7a1b6715071b731b03161b06370617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3b7a1) = box19941_24_gram165_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1b671b73161b06175a1b471b3b17360526532b7a1b6715071b731b03161b06370617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3b7a1 box19941_24_gram165_run0_eq (box19941_24_gram165_run32_eq)

private def box19941_24_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram165_run32 0 0 4 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram165_left : Option (Grid 12) := box19941_24_gram165_leftRows.map Grid.ofRows
private theorem box19941_24_gram165_left_eq : splitChild? row19941Orientation.signs box19941_24_gram165_run32 0 0 4 11 (106133392324145) false = box19941_24_gram165_left := by decide +kernel

private def box19941_24_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram165_run32 0 0 4 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram165_right : Option (Grid 12) := box19941_24_gram165_rightRows.map Grid.ofRows
private theorem box19941_24_gram165_right_eq : splitChild? row19941Orientation.signs box19941_24_gram165_run32 0 0 4 11 (106133392324145) true = box19941_24_gram165_right := by decide +kernel

private def box19941_24_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram165_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a57153715071b731b031703174ba85b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b73174ba54b7637575b4a1b471b3b173653274b154b1b7a1b731))).map Grid.toRows)
private def box19941_24_gram166_run0 : Option (Grid 12) := box19941_24_gram166_run0Rows.map Grid.ofRows
private theorem box19941_24_gram166_run0_eq : (box19941_24_gram165_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a57153715071b731b031703174ba85b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b73174ba54b7637575b4a1b471b3b173653274b154b1b7a1b731)) = box19941_24_gram166_run0 := by decide +kernel

private def box19941_24_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram166_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a571))).map Grid.toRows)
private def box19941_24_gram166_run32 : Option (Grid 12) := box19941_24_gram166_run32Rows.map Grid.ofRows
private theorem box19941_24_gram166_run32_eq : (box19941_24_gram166_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a571)) = box19941_24_gram166_run32 := by decide +kernel

private def box19941_24_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram166_run32.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071))).map Grid.toRows)
private def box19941_24_gram166_run64 : Option (Grid 12) := box19941_24_gram166_run64Rows.map Grid.ofRows
private theorem box19941_24_gram166_run64_eq : (box19941_24_gram166_run32.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071)) = box19941_24_gram166_run64 := by decide +kernel

private def box19941_24_gram166_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram166_run64.bind (run row19941Orientation.signs 1 0x9653))).map Grid.toRows)
private def box19941_24_gram166_run96 : Option (Grid 12) := box19941_24_gram166_run96Rows.map Grid.ofRows
private theorem box19941_24_gram166_run96_eq : (box19941_24_gram166_run64.bind (run row19941Orientation.signs 1 0x9653)) = box19941_24_gram166_run96 := by decide +kernel

private theorem box19941_24_gram166_run : box19941_24_gram165_left.bind (run row19941Orientation.signs 97 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a57153715071b731b031703174ba85b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b73174ba54b7637575b4a1b471b3b173653274b154b1b7a1b731) = box19941_24_gram166_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a57153715071b731b031703174ba85b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b73174ba54b7637575b4a1b471b3b173653274b154b1b7a1b731 box19941_24_gram166_run0_eq (run_from_eq row19941Orientation.signs 32 33 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a571 box19941_24_gram166_run32_eq (run_from_eq row19941Orientation.signs 32 1 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071 box19941_24_gram166_run64_eq (box19941_24_gram166_run96_eq)))

def box19941_24_gram166 : Tree 12 := .close 97 0x965395435362653253716340324075ba93b8649884b754b795864276867575b48694b9749574976487b384b371b360526532a5b174b143b172b142b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b754b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b143b140b1b7a1a57153715071b731b031703174ba85b754b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b73174ba54b7637575b4a1b471b3b173653274b154b1b7a1b731
private theorem box19941_24_gram166_checked : box19941_24_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram166_run (by decide +kernel)

private def box19941_24_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram165_right.bind (run row19941Orientation.signs 11 0x536253717541321054b721b575b471b3b173b74174ba))).map Grid.toRows)
private def box19941_24_gram167_run0 : Option (Grid 12) := box19941_24_gram167_run0Rows.map Grid.ofRows
private theorem box19941_24_gram167_run0_eq : (box19941_24_gram165_right.bind (run row19941Orientation.signs 11 0x536253717541321054b721b575b471b3b173b74174ba)) = box19941_24_gram167_run0 := by decide +kernel

private theorem box19941_24_gram167_run : box19941_24_gram165_right.bind (run row19941Orientation.signs 11 0x536253717541321054b721b575b471b3b173b74174ba) = box19941_24_gram167_run0 :=
  box19941_24_gram167_run0_eq

def box19941_24_gram167 : Tree 12 := .close 11 0x536253717541321054b721b575b471b3b173b74174ba
private theorem box19941_24_gram167_checked : box19941_24_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram167_run (by decide +kernel)

def box19941_24_gram165 : Tree 12 := .split 50 0x637575b4a1b471b3b1736532b7a174ba637575b4a1b471b3b173653274b154b163b1b7a1b671b73161b06175a1b471b3b17360526532b7a1b6715071b731b03161b06370617575b4a1b471b3b173b07374b154b1b7a1b671b031703174ba617571b3b7a1 4 11 (106133392324145) box19941_24_gram166 box19941_24_gram167
private theorem box19941_24_gram165_checked : box19941_24_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram165_run box19941_24_gram165_left_eq box19941_24_gram165_right_eq box19941_24_gram166_checked box19941_24_gram167_checked

def box19941_24_gram163 : Tree 12 := .split 11 0x657143b775b371b370b1b7a1a1b4b652b052b251b731 3 11 (-128860601135486) box19941_24_gram164 box19941_24_gram165
private theorem box19941_24_gram163_checked : box19941_24_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram163_run box19941_24_gram163_left_eq box19941_24_gram163_right_eq box19941_24_gram164_checked box19941_24_gram165_checked

private def box19941_24_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_24_gram168_run0 : Option (Grid 12) := box19941_24_gram168_run0Rows.map Grid.ofRows
private theorem box19941_24_gram168_run0_eq : (box19941_24_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_24_gram168_run0 := by decide +kernel

private theorem box19941_24_gram168_run : box19941_24_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_24_gram168_run0 :=
  box19941_24_gram168_run0_eq

def box19941_24_gram168 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_24_gram168_checked : box19941_24_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram168_run (by decide +kernel)

def box19941_24_gram162 : Tree 12 := .split 0 0x0 1 11 (49315370295797) box19941_24_gram163 box19941_24_gram168
private theorem box19941_24_gram162_checked : box19941_24_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram162_run box19941_24_gram162_left_eq box19941_24_gram162_right_eq box19941_24_gram163_checked box19941_24_gram168_checked

def box19941_24_gram144 : Tree 12 := .split 0 0x0 4 11 (94769787918475) box19941_24_gram145 box19941_24_gram162
private theorem box19941_24_gram144_checked : box19941_24_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram144_run box19941_24_gram144_left_eq box19941_24_gram144_right_eq box19941_24_gram145_checked box19941_24_gram162_checked

def box19941_24_gram142 : Tree 12 := .split 0 0x0 3 11 (-140224205541156) box19941_24_gram143 box19941_24_gram144
theorem box19941_24_gram142_checked : box19941_24_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram142_run box19941_24_gram142_left_eq box19941_24_gram142_right_eq box19941_24_gram143_checked box19941_24_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
