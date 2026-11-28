module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram84_right.bind (run row23072Orientation.signs 6 0x40616490406161b061b5b051))).map Grid.toRows)
private def box23072_13_gram96_run0 : Option (Grid 12) := box23072_13_gram96_run0Rows.map Grid.ofRows
private theorem box23072_13_gram96_run0_eq : (box23072_13_gram84_right.bind (run row23072Orientation.signs 6 0x40616490406161b061b5b051)) = box23072_13_gram96_run0 := by decide +kernel

private theorem box23072_13_gram96_run : box23072_13_gram84_right.bind (run row23072Orientation.signs 6 0x40616490406161b061b5b051) = box23072_13_gram96_run0 :=
  box23072_13_gram96_run0_eq

private def box23072_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram96_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram96_left : Option (Grid 12) := box23072_13_gram96_leftRows.map Grid.ofRows
private theorem box23072_13_gram96_left_eq : splitChild? row23072Orientation.signs box23072_13_gram96_run0 0 0 0 5 (198219201960087) false = box23072_13_gram96_left := by decide +kernel

private def box23072_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram96_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram96_right : Option (Grid 12) := box23072_13_gram96_rightRows.map Grid.ofRows
private theorem box23072_13_gram96_right_eq : splitChild? row23072Orientation.signs box23072_13_gram96_run0 0 0 0 5 (198219201960087) true = box23072_13_gram96_right := by decide +kernel

private def box23072_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram96_left.bind (run row23072Orientation.signs 32 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061762161b0b490649074ba71ba21b5a16465b26052b781b261406161b0b4906490b960b720712021b5b253705365b260527032b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram97_run0 : Option (Grid 12) := box23072_13_gram97_run0Rows.map Grid.ofRows
private theorem box23072_13_gram97_run0_eq : (box23072_13_gram96_left.bind (run row23072Orientation.signs 32 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061762161b0b490649074ba71ba21b5a16465b26052b781b261406161b0b4906490b960b720712021b5b253705365b260527032b261b351b251b051325021505310)) = box23072_13_gram97_run0 := by decide +kernel

private def box23072_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram97_run0.bind (run row23072Orientation.signs 28 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061))).map Grid.toRows)
private def box23072_13_gram97_run32 : Option (Grid 12) := box23072_13_gram97_run32Rows.map Grid.ofRows
private theorem box23072_13_gram97_run32_eq : (box23072_13_gram97_run0.bind (run row23072Orientation.signs 28 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061)) = box23072_13_gram97_run32 := by decide +kernel

private theorem box23072_13_gram97_run : box23072_13_gram96_left.bind (run row23072Orientation.signs 60 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061762161b0b490649074ba71ba21b5a16465b26052b781b261406161b0b4906490b960b720712021b5b253705365b260527032b261b351b251b051325021505310) = box23072_13_gram97_run32 :=
  run_from_eq row23072Orientation.signs 32 28 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061762161b0b490649074ba71ba21b5a16465b26052b781b261406161b0b4906490b960b720712021b5b253705365b260527032b261b351b251b051325021505310 box23072_13_gram97_run0_eq (box23072_13_gram97_run32_eq)

def box23072_13_gram97 : Tree 12 := .close 60 0x764074ba4061b751b4906490712071baa18721b5b7a4a164a8617461b2614061b751762161b0b4906490b460712074ba7164605274614061762161b0b490649074ba71ba21b5a16465b26052b781b261406161b0b4906490b960b720712021b5b253705365b260527032b261b351b251b051325021505310
private theorem box23072_13_gram97_checked : box23072_13_gram97.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram97_run (by decide +kernel)

private def box23072_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram96_right.bind (run row23072Orientation.signs 19 0x60527681b4907120a064215365b27032b96032107385b2532153b261b351b051325021505310))).map Grid.toRows)
private def box23072_13_gram98_run0 : Option (Grid 12) := box23072_13_gram98_run0Rows.map Grid.ofRows
private theorem box23072_13_gram98_run0_eq : (box23072_13_gram96_right.bind (run row23072Orientation.signs 19 0x60527681b4907120a064215365b27032b96032107385b2532153b261b351b051325021505310)) = box23072_13_gram98_run0 := by decide +kernel

private theorem box23072_13_gram98_run : box23072_13_gram96_right.bind (run row23072Orientation.signs 19 0x60527681b4907120a064215365b27032b96032107385b2532153b261b351b051325021505310) = box23072_13_gram98_run0 :=
  box23072_13_gram98_run0_eq

private def box23072_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram98_run0 0 0 1 11 (131621663323915) false).map Grid.toRows)
private def box23072_13_gram98_left : Option (Grid 12) := box23072_13_gram98_leftRows.map Grid.ofRows
private theorem box23072_13_gram98_left_eq : splitChild? row23072Orientation.signs box23072_13_gram98_run0 0 0 1 11 (131621663323915) false = box23072_13_gram98_left := by decide +kernel

private def box23072_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram98_run0 0 0 1 11 (131621663323915) true).map Grid.toRows)
private def box23072_13_gram98_right : Option (Grid 12) := box23072_13_gram98_rightRows.map Grid.ofRows
private theorem box23072_13_gram98_right_eq : splitChild? row23072Orientation.signs box23072_13_gram98_run0 0 0 1 11 (131621663323915) true = box23072_13_gram98_right := by decide +kernel

private def box23072_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram98_left.bind (run row23072Orientation.signs 32 0xa8617164867174614061762161b0b4906490b96074baa16471646052746140617621b490649074ba716465b24061762161b0b490b96074ba61b5b253b7817461b261b351b0517621))).map Grid.toRows)
private def box23072_13_gram99_run0 : Option (Grid 12) := box23072_13_gram99_run0Rows.map Grid.ofRows
private theorem box23072_13_gram99_run0_eq : (box23072_13_gram98_left.bind (run row23072Orientation.signs 32 0xa8617164867174614061762161b0b4906490b96074baa16471646052746140617621b490649074ba716465b24061762161b0b490b96074ba61b5b253b7817461b261b351b0517621)) = box23072_13_gram99_run0 := by decide +kernel

private def box23072_13_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram99_run0.bind (run row23072Orientation.signs 4 0xa861716486717461))).map Grid.toRows)
private def box23072_13_gram99_run32 : Option (Grid 12) := box23072_13_gram99_run32Rows.map Grid.ofRows
private theorem box23072_13_gram99_run32_eq : (box23072_13_gram99_run0.bind (run row23072Orientation.signs 4 0xa861716486717461)) = box23072_13_gram99_run32 := by decide +kernel

private theorem box23072_13_gram99_run : box23072_13_gram98_left.bind (run row23072Orientation.signs 36 0xa8617164867174614061762161b0b4906490b96074baa16471646052746140617621b490649074ba716465b24061762161b0b490b96074ba61b5b253b7817461b261b351b0517621) = box23072_13_gram99_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0xa8617164867174614061762161b0b4906490b96074baa16471646052746140617621b490649074ba716465b24061762161b0b490b96074ba61b5b253b7817461b261b351b0517621 box23072_13_gram99_run0_eq (box23072_13_gram99_run32_eq)

private def box23072_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram99_run32 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23072_13_gram99_left : Option (Grid 12) := box23072_13_gram99_leftRows.map Grid.ofRows
private theorem box23072_13_gram99_left_eq : splitChild? row23072Orientation.signs box23072_13_gram99_run32 0 0 0 5 (203589593897830) false = box23072_13_gram99_left := by decide +kernel

private def box23072_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram99_run32 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23072_13_gram99_right : Option (Grid 12) := box23072_13_gram99_rightRows.map Grid.ofRows
private theorem box23072_13_gram99_right_eq : splitChild? row23072Orientation.signs box23072_13_gram99_run32 0 0 0 5 (203589593897830) true = box23072_13_gram99_right := by decide +kernel

private def box23072_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram99_left.bind (run row23072Orientation.signs 25 0xb1a4a174716474617641b490649074ba4061b72161b0b4906490b9607120a187716490b3b2536052b351b051762121505310))).map Grid.toRows)
private def box23072_13_gram100_run0 : Option (Grid 12) := box23072_13_gram100_run0Rows.map Grid.ofRows
private theorem box23072_13_gram100_run0_eq : (box23072_13_gram99_left.bind (run row23072Orientation.signs 25 0xb1a4a174716474617641b490649074ba4061b72161b0b4906490b9607120a187716490b3b2536052b351b051762121505310)) = box23072_13_gram100_run0 := by decide +kernel

private theorem box23072_13_gram100_run : box23072_13_gram99_left.bind (run row23072Orientation.signs 25 0xb1a4a174716474617641b490649074ba4061b72161b0b4906490b9607120a187716490b3b2536052b351b051762121505310) = box23072_13_gram100_run0 :=
  box23072_13_gram100_run0_eq

def box23072_13_gram100 : Tree 12 := .close 25 0xb1a4a174716474617641b490649074ba4061b72161b0b4906490b9607120a187716490b3b2536052b351b051762121505310
private theorem box23072_13_gram100_checked : box23072_13_gram100.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram100_run (by decide +kernel)

private def box23072_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram99_right.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a1647164706490b3605240b17461b721762161b0b4a0b4906490b960712074ba71baa187a087716490b3b753b2538153805365b26052b761b2617061b351b051762121505310))).map Grid.toRows)
private def box23072_13_gram101_run0 : Option (Grid 12) := box23072_13_gram101_run0Rows.map Grid.ofRows
private theorem box23072_13_gram101_run0_eq : (box23072_13_gram99_right.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a1647164706490b3605240b17461b721762161b0b4a0b4906490b960712074ba71baa187a087716490b3b753b2538153805365b26052b761b2617061b351b051762121505310)) = box23072_13_gram101_run0 := by decide +kernel

private def box23072_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram101_run0.bind (run row23072Orientation.signs 22 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a16471647064))).map Grid.toRows)
private def box23072_13_gram101_run32 : Option (Grid 12) := box23072_13_gram101_run32Rows.map Grid.ofRows
private theorem box23072_13_gram101_run32_eq : (box23072_13_gram101_run0.bind (run row23072Orientation.signs 22 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a16471647064)) = box23072_13_gram101_run32 := by decide +kernel

private theorem box23072_13_gram101_run : box23072_13_gram99_right.bind (run row23072Orientation.signs 54 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a1647164706490b3605240b17461b721762161b0b4a0b4906490b960712074ba71baa187a087716490b3b753b2538153805365b26052b761b2617061b351b051762121505310) = box23072_13_gram101_run32 :=
  run_from_eq row23072Orientation.signs 32 22 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a1647164706490b3605240b17461b721762161b0b4a0b4906490b960712074ba71baa187a087716490b3b753b2538153805365b26052b761b2617061b351b051762121505310 box23072_13_gram101_run0_eq (box23072_13_gram101_run32_eq)

def box23072_13_gram101 : Tree 12 := .close 54 0xb175b7a475a4a5747164a5b154b164717461764164b061b0b4a0b4906490b96074baa187a087a1647164706490b3605240b17461b721762161b0b4a0b4906490b960712074ba71baa187a087716490b3b753b2538153805365b26052b761b2617061b351b051762121505310
private theorem box23072_13_gram101_checked : box23072_13_gram101.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram101_run (by decide +kernel)

def box23072_13_gram99 : Tree 12 := .split 36 0xa8617164867174614061762161b0b4906490b96074baa16471646052746140617621b490649074ba716465b24061762161b0b490b96074ba61b5b253b7817461b261b351b0517621 0 5 (203589593897830) box23072_13_gram100 box23072_13_gram101
private theorem box23072_13_gram99_checked : box23072_13_gram99.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram99_run box23072_13_gram99_left_eq box23072_13_gram99_right_eq box23072_13_gram100_checked box23072_13_gram101_checked

private def box23072_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram98_right.bind (run row23072Orientation.signs 32 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490b9607120321074ba21b5716490b3215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b5b25365b2b781b2614061b351b05161b0))).map Grid.toRows)
private def box23072_13_gram102_run0 : Option (Grid 12) := box23072_13_gram102_run0Rows.map Grid.ofRows
private theorem box23072_13_gram102_run0_eq : (box23072_13_gram98_right.bind (run row23072Orientation.signs 32 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490b9607120321074ba21b5716490b3215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b5b25365b2b781b2614061b351b05161b0)) = box23072_13_gram102_run0 := by decide +kernel

private def box23072_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram102_run0.bind (run row23072Orientation.signs 32 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490))).map Grid.toRows)
private def box23072_13_gram102_run32 : Option (Grid 12) := box23072_13_gram102_run32Rows.map Grid.ofRows
private theorem box23072_13_gram102_run32_eq : (box23072_13_gram102_run0.bind (run row23072Orientation.signs 32 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490)) = box23072_13_gram102_run32 := by decide +kernel

private def box23072_13_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram102_run32.bind (run row23072Orientation.signs 4 0x76417160764074ba))).map Grid.toRows)
private def box23072_13_gram102_run64 : Option (Grid 12) := box23072_13_gram102_run64Rows.map Grid.ofRows
private theorem box23072_13_gram102_run64_eq : (box23072_13_gram102_run32.bind (run row23072Orientation.signs 4 0x76417160764074ba)) = box23072_13_gram102_run64 := by decide +kernel

private theorem box23072_13_gram102_run : box23072_13_gram98_right.bind (run row23072Orientation.signs 68 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490b9607120321074ba21b5716490b3215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b5b25365b2b781b2614061b351b05161b0) = box23072_13_gram102_run64 :=
  run_from_eq row23072Orientation.signs 32 36 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490b9607120321074ba21b5716490b3215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b5b25365b2b781b2614061b351b05161b0 box23072_13_gram102_run0_eq (run_from_eq row23072Orientation.signs 32 4 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490 box23072_13_gram102_run32_eq (box23072_13_gram102_run64_eq))

def box23072_13_gram102 : Tree 12 := .close 68 0x76417160764074ba70614061b75171647621b4906490b96074ba716490b34061b751762161b0b4906490b960712074ba21b5716490b3215360527461b2614061762161b0b4906490b9607120321074ba21b5716490b3215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b5b25365b2b781b2614061b351b05161b0
private theorem box23072_13_gram102_checked : box23072_13_gram102.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram102_run (by decide +kernel)

def box23072_13_gram98 : Tree 12 := .split 19 0x60527681b4907120a064215365b27032b96032107385b2532153b261b351b051325021505310 1 11 (131621663323915) box23072_13_gram99 box23072_13_gram102
private theorem box23072_13_gram98_checked : box23072_13_gram98.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram98_run box23072_13_gram98_left_eq box23072_13_gram98_right_eq box23072_13_gram99_checked box23072_13_gram102_checked

def box23072_13_gram96 : Tree 12 := .split 6 0x40616490406161b061b5b051 0 5 (198219201960087) box23072_13_gram97 box23072_13_gram98
theorem box23072_13_gram96_checked : box23072_13_gram96.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram96_run box23072_13_gram96_left_eq box23072_13_gram96_right_eq box23072_13_gram97_checked box23072_13_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
