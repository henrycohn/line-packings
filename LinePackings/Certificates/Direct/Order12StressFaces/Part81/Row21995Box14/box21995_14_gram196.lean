module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_14_gram196_run : box21995_14_gram195_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram195_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram195_left

private def box21995_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram195_left 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram196_left : Option (Grid 12) := box21995_14_gram196_leftRows.map Grid.ofRows
private theorem box21995_14_gram196_left_eq : splitChild? row21995Orientation.signs box21995_14_gram195_left 0 0 0 5 (182474960625252) false = box21995_14_gram196_left := by decide +kernel

private def box21995_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram195_left 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram196_right : Option (Grid 12) := box21995_14_gram196_rightRows.map Grid.ofRows
private theorem box21995_14_gram196_right_eq : splitChild? row21995Orientation.signs box21995_14_gram195_left 0 0 0 5 (182474960625252) true = box21995_14_gram196_right := by decide +kernel

private def box21995_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram196_left.bind (run row21995Orientation.signs 10 0x7132703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram197_run0 : Option (Grid 12) := box21995_14_gram197_run0Rows.map Grid.ofRows
private theorem box21995_14_gram197_run0_eq : (box21995_14_gram196_left.bind (run row21995Orientation.signs 10 0x7132703271203210738580537032325021505310)) = box21995_14_gram197_run0 := by decide +kernel

private theorem box21995_14_gram197_run : box21995_14_gram196_left.bind (run row21995Orientation.signs 10 0x7132703271203210738580537032325021505310) = box21995_14_gram197_run0 :=
  box21995_14_gram197_run0_eq

private def box21995_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram197_run0 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box21995_14_gram197_left : Option (Grid 12) := box21995_14_gram197_leftRows.map Grid.ofRows
private theorem box21995_14_gram197_left_eq : splitChild? row21995Orientation.signs box21995_14_gram197_run0 0 0 1 11 (96357926399402) false = box21995_14_gram197_left := by decide +kernel

private def box21995_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram197_run0 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box21995_14_gram197_right : Option (Grid 12) := box21995_14_gram197_rightRows.map Grid.ofRows
private theorem box21995_14_gram197_right_eq : splitChild? row21995Orientation.signs box21995_14_gram197_run0 0 0 1 11 (96357926399402) true = box21995_14_gram197_right := by decide +kernel

private def box21995_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram197_left.bind (run row21995Orientation.signs 32 0x7385a1647532a6b07385a0b1a1647532a6b0a0b17385a1647532a6b0a0b17385a164a6b0a0b1a16461b2a6b0a1b0b690a0879083a8b27052753285b18130a187738598b382b380b3a8b27532b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram198_run0 : Option (Grid 12) := box21995_14_gram198_run0Rows.map Grid.ofRows
private theorem box21995_14_gram198_run0_eq : (box21995_14_gram197_left.bind (run row21995Orientation.signs 32 0x7385a1647532a6b07385a0b1a1647532a6b0a0b17385a1647532a6b0a0b17385a164a6b0a0b1a16461b2a6b0a1b0b690a0879083a8b27052753285b18130a187738598b382b380b3a8b27532b310a0b2b251b051)) = box21995_14_gram198_run0 := by decide +kernel

private def box21995_14_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram198_run0.bind (run row21995Orientation.signs 10 0x7385a1647532a6b07385a0b1a1647532a6b0a0b1))).map Grid.toRows)
private def box21995_14_gram198_run32 : Option (Grid 12) := box21995_14_gram198_run32Rows.map Grid.ofRows
private theorem box21995_14_gram198_run32_eq : (box21995_14_gram198_run0.bind (run row21995Orientation.signs 10 0x7385a1647532a6b07385a0b1a1647532a6b0a0b1)) = box21995_14_gram198_run32 := by decide +kernel

private theorem box21995_14_gram198_run : box21995_14_gram197_left.bind (run row21995Orientation.signs 42 0x7385a1647532a6b07385a0b1a1647532a6b0a0b17385a1647532a6b0a0b17385a164a6b0a0b1a16461b2a6b0a1b0b690a0879083a8b27052753285b18130a187738598b382b380b3a8b27532b310a0b2b251b051) = box21995_14_gram198_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x7385a1647532a6b07385a0b1a1647532a6b0a0b17385a1647532a6b0a0b17385a164a6b0a0b1a16461b2a6b0a1b0b690a0879083a8b27052753285b18130a187738598b382b380b3a8b27532b310a0b2b251b051 box21995_14_gram198_run0_eq (box21995_14_gram198_run32_eq)

private def box21995_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram198_run32 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram198_left : Option (Grid 12) := box21995_14_gram198_leftRows.map Grid.ofRows
private theorem box21995_14_gram198_left_eq : splitChild? row21995Orientation.signs box21995_14_gram198_run32 0 0 0 5 (179789514513526) false = box21995_14_gram198_left := by decide +kernel

private def box21995_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram198_run32 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram198_right : Option (Grid 12) := box21995_14_gram198_rightRows.map Grid.ofRows
private theorem box21995_14_gram198_right_eq : splitChild? row21995Orientation.signs box21995_14_gram198_run32 0 0 0 5 (179789514513526) true = box21995_14_gram198_right := by decide +kernel

private def box21995_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram198_left.bind (run row21995Orientation.signs 32 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a2b1a6b0a1b0b6907120b3103210a0877385a16498b385b382b380b390838053a8b261b260b27052753282b1a0b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram199_run0 : Option (Grid 12) := box21995_14_gram199_run0Rows.map Grid.ofRows
private theorem box21995_14_gram199_run0_eq : (box21995_14_gram198_left.bind (run row21995Orientation.signs 32 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a2b1a6b0a1b0b6907120b3103210a0877385a16498b385b382b380b390838053a8b261b260b27052753282b1a0b1b351b251b051325021505310)) = box21995_14_gram199_run0 := by decide +kernel

private def box21995_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram199_run0.bind (run row21995Orientation.signs 20 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram199_run32 : Option (Grid 12) := box21995_14_gram199_run32Rows.map Grid.ofRows
private theorem box21995_14_gram199_run32_eq : (box21995_14_gram199_run0.bind (run row21995Orientation.signs 20 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b2)) = box21995_14_gram199_run32 := by decide +kernel

private theorem box21995_14_gram199_run : box21995_14_gram198_left.bind (run row21995Orientation.signs 52 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a2b1a6b0a1b0b6907120b3103210a0877385a16498b385b382b380b390838053a8b261b260b27052753282b1a0b1b351b251b051325021505310) = box21995_14_gram199_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a2b1a6b0a1b0b6907120b3103210a0877385a16498b385b382b380b390838053a8b261b260b27052753282b1a0b1b351b251b051325021505310 box21995_14_gram199_run0_eq (box21995_14_gram199_run32_eq)

def box21995_14_gram199 : Tree 12 := .close 52 0x219661a49283a172a2b1a2718271a6b0a1b091b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a2b1a6b0a1b0b6907120b3103210a0877385a16498b385b382b380b390838053a8b261b260b27052753282b1a0b1b351b251b051325021505310
private theorem box21995_14_gram199_checked : box21995_14_gram199.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram199_run (by decide +kernel)

private def box21995_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram198_right.bind (run row21995Orientation.signs 32 0x81b585b3b382853281328271813071baa16482b380b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b260b270527532a0b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram200_run0 : Option (Grid 12) := box21995_14_gram200_run0Rows.map Grid.ofRows
private theorem box21995_14_gram200_run0_eq : (box21995_14_gram198_right.bind (run row21995Orientation.signs 32 0x81b585b3b382853281328271813071baa16482b380b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b260b270527532a0b1b351b251b051325021505310)) = box21995_14_gram200_run0 := by decide +kernel

private def box21995_14_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram200_run0.bind (run row21995Orientation.signs 3 0x81b585b3b382))).map Grid.toRows)
private def box21995_14_gram200_run32 : Option (Grid 12) := box21995_14_gram200_run32Rows.map Grid.ofRows
private theorem box21995_14_gram200_run32_eq : (box21995_14_gram200_run0.bind (run row21995Orientation.signs 3 0x81b585b3b382)) = box21995_14_gram200_run32 := by decide +kernel

private theorem box21995_14_gram200_run : box21995_14_gram198_right.bind (run row21995Orientation.signs 35 0x81b585b3b382853281328271813071baa16482b380b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b260b270527532a0b1b351b251b051325021505310) = box21995_14_gram200_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x81b585b3b382853281328271813071baa16482b380b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b260b270527532a0b1b351b251b051325021505310 box21995_14_gram200_run0_eq (box21995_14_gram200_run32_eq)

def box21995_14_gram200 : Tree 12 := .close 35 0x81b585b3b382853281328271813071baa16482b380b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b260b270527532a0b1b351b251b051325021505310
private theorem box21995_14_gram200_checked : box21995_14_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram200_run (by decide +kernel)

def box21995_14_gram198 : Tree 12 := .split 42 0x7385a1647532a6b07385a0b1a1647532a6b0a0b17385a1647532a6b0a0b17385a164a6b0a0b1a16461b2a6b0a1b0b690a0879083a8b27052753285b18130a187738598b382b380b3a8b27532b310a0b2b251b051 0 5 (179789514513526) box21995_14_gram199 box21995_14_gram200
private theorem box21995_14_gram198_checked : box21995_14_gram198.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram197_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram198_run box21995_14_gram198_left_eq box21995_14_gram198_right_eq box21995_14_gram199_checked box21995_14_gram200_checked

private def box21995_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram197_right.bind (run row21995Orientation.signs 32 0x7385753273857532738575327385753273857532a6b0b690738560b27532b690a08773859083a8b27052753285b18130738598b382b380b37532b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram201_run0 : Option (Grid 12) := box21995_14_gram201_run0Rows.map Grid.ofRows
private theorem box21995_14_gram201_run0_eq : (box21995_14_gram197_right.bind (run row21995Orientation.signs 32 0x7385753273857532738575327385753273857532a6b0b690738560b27532b690a08773859083a8b27052753285b18130738598b382b380b37532b310a0b2b251b051)) = box21995_14_gram201_run0 := by decide +kernel

private def box21995_14_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram201_run0.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_14_gram201_run32 : Option (Grid 12) := box21995_14_gram201_run32Rows.map Grid.ofRows
private theorem box21995_14_gram201_run32_eq : (box21995_14_gram201_run0.bind (run row21995Orientation.signs 1 0x7385)) = box21995_14_gram201_run32 := by decide +kernel

private theorem box21995_14_gram201_run : box21995_14_gram197_right.bind (run row21995Orientation.signs 33 0x7385753273857532738575327385753273857532a6b0b690738560b27532b690a08773859083a8b27052753285b18130738598b382b380b37532b310a0b2b251b051) = box21995_14_gram201_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x7385753273857532738575327385753273857532a6b0b690738560b27532b690a08773859083a8b27052753285b18130738598b382b380b37532b310a0b2b251b051 box21995_14_gram201_run0_eq (box21995_14_gram201_run32_eq)

private def box21995_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram201_run32 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram201_left : Option (Grid 12) := box21995_14_gram201_leftRows.map Grid.ofRows
private theorem box21995_14_gram201_left_eq : splitChild? row21995Orientation.signs box21995_14_gram201_run32 0 0 0 5 (179789514513526) false = box21995_14_gram201_left := by decide +kernel

private def box21995_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram201_run32 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram201_right : Option (Grid 12) := box21995_14_gram201_rightRows.map Grid.ofRows
private theorem box21995_14_gram201_right_eq : splitChild? row21995Orientation.signs box21995_14_gram201_run32 0 0 0 5 (179789514513526) true = box21995_14_gram201_right := by decide +kernel

private def box21995_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram201_left.bind (run row21995Orientation.signs 32 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b27052753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram202_run0 : Option (Grid 12) := box21995_14_gram202_run0Rows.map Grid.ofRows
private theorem box21995_14_gram202_run0_eq : (box21995_14_gram201_left.bind (run row21995Orientation.signs 32 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b27052753282b1b351b251b051325021505310)) = box21995_14_gram202_run0 := by decide +kernel

private def box21995_14_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram202_run0.bind (run row21995Orientation.signs 16 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram202_run32 : Option (Grid 12) := box21995_14_gram202_run32Rows.map Grid.ofRows
private theorem box21995_14_gram202_run32_eq : (box21995_14_gram202_run0.bind (run row21995Orientation.signs 16 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2)) = box21995_14_gram202_run32 := by decide +kernel

private theorem box21995_14_gram202_run : box21995_14_gram201_left.bind (run row21995Orientation.signs 48 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b27052753282b1b351b251b051325021505310) = box21995_14_gram202_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b27052753282b1b351b251b051325021505310 box21995_14_gram202_run0_eq (box21995_14_gram202_run32_eq)

def box21995_14_gram202 : Tree 12 := .close 48 0x723171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b27052753282b1b351b251b051325021505310
private theorem box21995_14_gram202_checked : box21995_14_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram201_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram202_run (by decide +kernel)

private def box21995_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram201_right.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram203_run0 : Option (Grid 12) := box21995_14_gram203_run0Rows.map Grid.ofRows
private theorem box21995_14_gram203_run0_eq : (box21995_14_gram201_right.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram203_run0 := by decide +kernel

private def box21995_14_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram203_run0.bind (run row21995Orientation.signs 13 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b2))).map Grid.toRows)
private def box21995_14_gram203_run32 : Option (Grid 12) := box21995_14_gram203_run32Rows.map Grid.ofRows
private theorem box21995_14_gram203_run32_eq : (box21995_14_gram203_run0.bind (run row21995Orientation.signs 13 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b2)) = box21995_14_gram203_run32 := by decide +kernel

private theorem box21995_14_gram203_run : box21995_14_gram201_right.bind (run row21995Orientation.signs 45 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram203_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b051325021505310 box21995_14_gram203_run0_eq (box21995_14_gram203_run32_eq)

def box21995_14_gram203 : Tree 12 := .close 45 0xb1a7a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram203_checked : box21995_14_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram201_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram203_run (by decide +kernel)

def box21995_14_gram201 : Tree 12 := .split 33 0x7385753273857532738575327385753273857532a6b0b690738560b27532b690a08773859083a8b27052753285b18130738598b382b380b37532b310a0b2b251b051 0 5 (179789514513526) box21995_14_gram202 box21995_14_gram203
private theorem box21995_14_gram201_checked : box21995_14_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram197_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram201_run box21995_14_gram201_left_eq box21995_14_gram201_right_eq box21995_14_gram202_checked box21995_14_gram203_checked

def box21995_14_gram197 : Tree 12 := .split 10 0x7132703271203210738580537032325021505310 1 11 (96357926399402) box21995_14_gram198 box21995_14_gram201
private theorem box21995_14_gram197_checked : box21995_14_gram197.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram196_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram197_run box21995_14_gram197_left_eq box21995_14_gram197_right_eq box21995_14_gram198_checked box21995_14_gram201_checked

private def box21995_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram196_right.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram204_run0 : Option (Grid 12) := box21995_14_gram204_run0Rows.map Grid.ofRows
private theorem box21995_14_gram204_run0_eq : (box21995_14_gram196_right.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310)) = box21995_14_gram204_run0 := by decide +kernel

private theorem box21995_14_gram204_run : box21995_14_gram196_right.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310) = box21995_14_gram204_run0 :=
  box21995_14_gram204_run0_eq

private def box21995_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram204_run0 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box21995_14_gram204_left : Option (Grid 12) := box21995_14_gram204_leftRows.map Grid.ofRows
private theorem box21995_14_gram204_left_eq : splitChild? row21995Orientation.signs box21995_14_gram204_run0 0 0 1 11 (96357926399402) false = box21995_14_gram204_left := by decide +kernel

private def box21995_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram204_run0 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box21995_14_gram204_right : Option (Grid 12) := box21995_14_gram204_rightRows.map Grid.ofRows
private theorem box21995_14_gram204_right_eq : splitChild? row21995Orientation.signs box21995_14_gram204_run0 0 0 1 11 (96357926399402) true = box21995_14_gram204_right := by decide +kernel

private def box21995_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram204_left.bind (run row21995Orientation.signs 32 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b298b382b380b3a1b0b310a187a087738580b38253a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram205_run0 : Option (Grid 12) := box21995_14_gram205_run0Rows.map Grid.ofRows
private theorem box21995_14_gram205_run0_eq : (box21995_14_gram204_left.bind (run row21995Orientation.signs 32 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b298b382b380b3a1b0b310a187a087738580b38253a8b2a0b2b351b251b051)) = box21995_14_gram205_run0 := by decide +kernel

private def box21995_14_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram205_run0.bind (run row21995Orientation.signs 27 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087))).map Grid.toRows)
private def box21995_14_gram205_run32 : Option (Grid 12) := box21995_14_gram205_run32Rows.map Grid.ofRows
private theorem box21995_14_gram205_run32_eq : (box21995_14_gram205_run0.bind (run row21995Orientation.signs 27 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087)) = box21995_14_gram205_run32 := by decide +kernel

private theorem box21995_14_gram205_run : box21995_14_gram204_left.bind (run row21995Orientation.signs 59 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b298b382b380b3a1b0b310a187a087738580b38253a8b2a0b2b351b251b051) = box21995_14_gram205_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b298b382b380b3a1b0b310a187a087738580b38253a8b2a0b2b351b251b051 box21995_14_gram205_run0_eq (box21995_14_gram205_run32_eq)

private def box21995_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram205_run32 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram205_left : Option (Grid 12) := box21995_14_gram205_leftRows.map Grid.ofRows
private theorem box21995_14_gram205_left_eq : splitChild? row21995Orientation.signs box21995_14_gram205_run32 0 0 0 5 (185160406736977) false = box21995_14_gram205_left := by decide +kernel

private def box21995_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram205_run32 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram205_right : Option (Grid 12) := box21995_14_gram205_rightRows.map Grid.ofRows
private theorem box21995_14_gram205_right_eq : splitChild? row21995Orientation.signs box21995_14_gram205_run32 0 0 0 5 (185160406736977) true = box21995_14_gram205_right := by decide +kernel

private def box21995_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram205_left.bind (run row21995Orientation.signs 32 0x73a1a371a321732171baa3b8a16461b2b721a6b0b690b7207120b31071baa087a16480b39083805361b260b27052a832b7327532b351b251b0517321a6b0a3b0a1b0325021505310))).map Grid.toRows)
private def box21995_14_gram206_run0 : Option (Grid 12) := box21995_14_gram206_run0Rows.map Grid.ofRows
private theorem box21995_14_gram206_run0_eq : (box21995_14_gram205_left.bind (run row21995Orientation.signs 32 0x73a1a371a321732171baa3b8a16461b2b721a6b0b690b7207120b31071baa087a16480b39083805361b260b27052a832b7327532b351b251b0517321a6b0a3b0a1b0325021505310)) = box21995_14_gram206_run0 := by decide +kernel

private def box21995_14_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram206_run0.bind (run row21995Orientation.signs 4 0x73a1a371a3217321))).map Grid.toRows)
private def box21995_14_gram206_run32 : Option (Grid 12) := box21995_14_gram206_run32Rows.map Grid.ofRows
private theorem box21995_14_gram206_run32_eq : (box21995_14_gram206_run0.bind (run row21995Orientation.signs 4 0x73a1a371a3217321)) = box21995_14_gram206_run32 := by decide +kernel

private theorem box21995_14_gram206_run : box21995_14_gram205_left.bind (run row21995Orientation.signs 36 0x73a1a371a321732171baa3b8a16461b2b721a6b0b690b7207120b31071baa087a16480b39083805361b260b27052a832b7327532b351b251b0517321a6b0a3b0a1b0325021505310) = box21995_14_gram206_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x73a1a371a321732171baa3b8a16461b2b721a6b0b690b7207120b31071baa087a16480b39083805361b260b27052a832b7327532b351b251b0517321a6b0a3b0a1b0325021505310 box21995_14_gram206_run0_eq (box21995_14_gram206_run32_eq)

def box21995_14_gram206 : Tree 12 := .close 36 0x73a1a371a321732171baa3b8a16461b2b721a6b0b690b7207120b31071baa087a16480b39083805361b260b27052a832b7327532b351b251b0517321a6b0a3b0a1b0325021505310
private theorem box21995_14_gram206_checked : box21995_14_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram205_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram206_run (by decide +kernel)

private def box21995_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram205_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b076b0a3b0b6907120b310321071baa3b8a1b8a087a164a2b380b39083805361b260b27052a832b7327532a132a0b1b351b251b0517321a6b0a3b0325021505310))).map Grid.toRows)
private def box21995_14_gram207_run0 : Option (Grid 12) := box21995_14_gram207_run0Rows.map Grid.ofRows
private theorem box21995_14_gram207_run0_eq : (box21995_14_gram205_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b076b0a3b0b6907120b310321071baa3b8a1b8a087a164a2b380b39083805361b260b27052a832b7327532a132a0b1b351b251b0517321a6b0a3b0325021505310)) = box21995_14_gram207_run0 := by decide +kernel

private def box21995_14_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram207_run0.bind (run row21995Orientation.signs 12 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b0))).map Grid.toRows)
private def box21995_14_gram207_run32 : Option (Grid 12) := box21995_14_gram207_run32Rows.map Grid.ofRows
private theorem box21995_14_gram207_run32_eq : (box21995_14_gram207_run0.bind (run row21995Orientation.signs 12 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b0)) = box21995_14_gram207_run32 := by decide +kernel

private theorem box21995_14_gram207_run : box21995_14_gram205_right.bind (run row21995Orientation.signs 44 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b076b0a3b0b6907120b310321071baa3b8a1b8a087a164a2b380b39083805361b260b27052a832b7327532a132a0b1b351b251b0517321a6b0a3b0325021505310) = box21995_14_gram207_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b076b0a3b0b6907120b310321071baa3b8a1b8a087a164a2b380b39083805361b260b27052a832b7327532a132a0b1b351b251b0517321a6b0a3b0325021505310 box21995_14_gram207_run0_eq (box21995_14_gram207_run32_eq)

def box21995_14_gram207 : Tree 12 := .close 44 0xa271a23171baa3b8a16461b2b762a132a2b1a271b721a6b076b0a3b0b6907120b310321071baa3b8a1b8a087a164a2b380b39083805361b260b27052a832b7327532a132a0b1b351b251b0517321a6b0a3b0325021505310
private theorem box21995_14_gram207_checked : box21995_14_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram205_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram207_run (by decide +kernel)

def box21995_14_gram205 : Tree 12 := .split 59 0xa3b8a087a164a832a0b1a6b0a3b0a087a164a2b3a832a0b1a6b0a3b0a3b8a087a164a2b3a832a0b1a6b0a3b0a3b8a164a0b1a6b0a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b2a6b0b690a3b8a0879083a8b298b382b380b3a1b0b310a187a087738580b38253a8b2a0b2b351b251b051 0 5 (185160406736977) box21995_14_gram206 box21995_14_gram207
private theorem box21995_14_gram205_checked : box21995_14_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram205_run box21995_14_gram205_left_eq box21995_14_gram205_right_eq box21995_14_gram206_checked box21995_14_gram207_checked

private def box21995_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram204_right.bind (run row21995Orientation.signs 9 0xb69098b382b39083b31098b3b351b251b051))).map Grid.toRows)
private def box21995_14_gram208_run0 : Option (Grid 12) := box21995_14_gram208_run0Rows.map Grid.ofRows
private theorem box21995_14_gram208_run0_eq : (box21995_14_gram204_right.bind (run row21995Orientation.signs 9 0xb69098b382b39083b31098b3b351b251b051)) = box21995_14_gram208_run0 := by decide +kernel

private theorem box21995_14_gram208_run : box21995_14_gram204_right.bind (run row21995Orientation.signs 9 0xb69098b382b39083b31098b3b351b251b051) = box21995_14_gram208_run0 :=
  box21995_14_gram208_run0_eq

private def box21995_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram208_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram208_left : Option (Grid 12) := box21995_14_gram208_leftRows.map Grid.ofRows
private theorem box21995_14_gram208_left_eq : splitChild? row21995Orientation.signs box21995_14_gram208_run0 0 0 0 5 (185160406736977) false = box21995_14_gram208_left := by decide +kernel

private def box21995_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram208_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram208_right : Option (Grid 12) := box21995_14_gram208_rightRows.map Grid.ofRows
private theorem box21995_14_gram208_right_eq : splitChild? row21995Orientation.signs box21995_14_gram208_run0 0 0 0 5 (185160406736977) true = box21995_14_gram208_right := by decide +kernel

private def box21995_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram208_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a16480b39083a8b261b260b270527532a6b0b690b7207120b3103210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram209_run0 : Option (Grid 12) := box21995_14_gram209_run0Rows.map Grid.ofRows
private theorem box21995_14_gram209_run0_eq : (box21995_14_gram208_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a16480b39083a8b261b260b270527532a6b0b690b7207120b3103210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram209_run0 := by decide +kernel

private def box21995_14_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram209_run0.bind (run row21995Orientation.signs 13 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071ba))).map Grid.toRows)
private def box21995_14_gram209_run32 : Option (Grid 12) := box21995_14_gram209_run32Rows.map Grid.ofRows
private theorem box21995_14_gram209_run32_eq : (box21995_14_gram209_run0.bind (run row21995Orientation.signs 13 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071ba)) = box21995_14_gram209_run32 := by decide +kernel

private theorem box21995_14_gram209_run : box21995_14_gram208_left.bind (run row21995Orientation.signs 45 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a16480b39083a8b261b260b270527532a6b0b690b7207120b3103210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram209_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a16480b39083a8b261b260b270527532a6b0b690b7207120b3103210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram209_run0_eq (box21995_14_gram209_run32_eq)

def box21995_14_gram209 : Tree 12 := .close 45 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a16480b39083a8b261b260b270527532a6b0b690b7207120b3103210a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram209_checked : box21995_14_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram208_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram209_run (by decide +kernel)

private def box21995_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram208_right.bind (run row21995Orientation.signs 32 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071baa3b8a087a164a2b380b39083a8b261b260b2a6b0b690b7207120b310a3b8a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram210_run0 : Option (Grid 12) := box21995_14_gram210_run0Rows.map Grid.ofRows
private theorem box21995_14_gram210_run0_eq : (box21995_14_gram208_right.bind (run row21995Orientation.signs 32 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071baa3b8a087a164a2b380b39083a8b261b260b2a6b0b690b7207120b310a3b8a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram210_run0 := by decide +kernel

private def box21995_14_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram210_run0.bind (run row21995Orientation.signs 11 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071ba))).map Grid.toRows)
private def box21995_14_gram210_run32 : Option (Grid 12) := box21995_14_gram210_run32Rows.map Grid.ofRows
private theorem box21995_14_gram210_run32_eq : (box21995_14_gram210_run0.bind (run row21995Orientation.signs 11 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071ba)) = box21995_14_gram210_run32 := by decide +kernel

private theorem box21995_14_gram210_run : box21995_14_gram208_right.bind (run row21995Orientation.signs 43 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071baa3b8a087a164a2b380b39083a8b261b260b2a6b0b690b7207120b310a3b8a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram210_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071baa3b8a087a164a2b380b39083a8b261b260b2a6b0b690b7207120b310a3b8a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram210_run0_eq (box21995_14_gram210_run32_eq)

def box21995_14_gram210 : Tree 12 := .close 43 0x21a7a16461b2a132a2b1a271a321a6b0a1b0b69071baa3b8a087a164a2b380b39083a8b261b260b2a6b0b690b7207120b310a3b8a08798b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram210_checked : box21995_14_gram210.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram208_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram210_run (by decide +kernel)

def box21995_14_gram208 : Tree 12 := .split 9 0xb69098b382b39083b31098b3b351b251b051 0 5 (185160406736977) box21995_14_gram209 box21995_14_gram210
private theorem box21995_14_gram208_checked : box21995_14_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram208_run box21995_14_gram208_left_eq box21995_14_gram208_right_eq box21995_14_gram209_checked box21995_14_gram210_checked

def box21995_14_gram204 : Tree 12 := .split 14 0x70527532738575327132703271203210738580537032325021505310 1 11 (96357926399402) box21995_14_gram205 box21995_14_gram208
private theorem box21995_14_gram204_checked : box21995_14_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram204_run box21995_14_gram204_left_eq box21995_14_gram204_right_eq box21995_14_gram205_checked box21995_14_gram208_checked

def box21995_14_gram196 : Tree 12 := .split 0 0x0 0 5 (182474960625252) box21995_14_gram197 box21995_14_gram204
theorem box21995_14_gram196_checked : box21995_14_gram196.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram195_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram196_run box21995_14_gram196_left_eq box21995_14_gram196_right_eq box21995_14_gram197_checked box21995_14_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
