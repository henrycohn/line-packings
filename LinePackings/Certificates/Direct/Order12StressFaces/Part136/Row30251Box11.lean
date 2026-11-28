module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30251_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30251_11_start : Option (Grid 12) := box30251_11_startRows.map Grid.ofRows
private theorem box30251_11_start_eq : (some (angleStart row30251Pattern row30251Cuts (207851678114774, 208221114021707))) = box30251_11_start := by decide +kernel

private def box30251_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_start.bind (run row30251Orientation.signs 5 0xa652658276b882656582))).map Grid.toRows)
private def box30251_11_gram0_run0 : Option (Grid 12) := box30251_11_gram0_run0Rows.map Grid.ofRows
private theorem box30251_11_gram0_run0_eq : (box30251_11_start.bind (run row30251Orientation.signs 5 0xa652658276b882656582)) = box30251_11_gram0_run0 := by decide +kernel

private theorem box30251_11_gram0_run : box30251_11_start.bind (run row30251Orientation.signs 5 0xa652658276b882656582) = box30251_11_gram0_run0 :=
  box30251_11_gram0_run0_eq

private def box30251_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram0_run0 0 0 3 5 (-116858542213403) false).map Grid.toRows)
private def box30251_11_gram0_left : Option (Grid 12) := box30251_11_gram0_leftRows.map Grid.ofRows
private theorem box30251_11_gram0_left_eq : splitChild? row30251Orientation.signs box30251_11_gram0_run0 0 0 3 5 (-116858542213403) false = box30251_11_gram0_left := by decide +kernel

private def box30251_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram0_run0 0 0 3 5 (-116858542213403) true).map Grid.toRows)
private def box30251_11_gram0_right : Option (Grid 12) := box30251_11_gram0_rightRows.map Grid.ofRows
private theorem box30251_11_gram0_right_eq : splitChild? row30251Orientation.signs box30251_11_gram0_run0 0 0 3 5 (-116858542213403) true = box30251_11_gram0_right := by decide +kernel

private def box30251_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram0_left.bind (run row30251Orientation.signs 19 0x31655063a852a652536165318265316565316120316560535361653161203185615321536053))).map Grid.toRows)
private def box30251_11_gram1_run0 : Option (Grid 12) := box30251_11_gram1_run0Rows.map Grid.ofRows
private theorem box30251_11_gram1_run0_eq : (box30251_11_gram0_left.bind (run row30251Orientation.signs 19 0x31655063a852a652536165318265316565316120316560535361653161203185615321536053)) = box30251_11_gram1_run0 := by decide +kernel

private theorem box30251_11_gram1_run : box30251_11_gram0_left.bind (run row30251Orientation.signs 19 0x31655063a852a652536165318265316565316120316560535361653161203185615321536053) = box30251_11_gram1_run0 :=
  box30251_11_gram1_run0_eq

private def box30251_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram1_run0 0 0 3 10 (-119260559621721) false).map Grid.toRows)
private def box30251_11_gram1_left : Option (Grid 12) := box30251_11_gram1_leftRows.map Grid.ofRows
private theorem box30251_11_gram1_left_eq : splitChild? row30251Orientation.signs box30251_11_gram1_run0 0 0 3 10 (-119260559621721) false = box30251_11_gram1_left := by decide +kernel

private def box30251_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram1_run0 0 0 3 10 (-119260559621721) true).map Grid.toRows)
private def box30251_11_gram1_right : Option (Grid 12) := box30251_11_gram1_rightRows.map Grid.ofRows
private theorem box30251_11_gram1_right_eq : splitChild? row30251Orientation.signs box30251_11_gram1_run0 0 0 3 10 (-119260559621721) true = box30251_11_gram1_right := by decide +kernel

private theorem box30251_11_gram2_run : box30251_11_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram1_left

private def box30251_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram1_left 0 0 0 5 (77963134230944) false).map Grid.toRows)
private def box30251_11_gram2_left : Option (Grid 12) := box30251_11_gram2_leftRows.map Grid.ofRows
private theorem box30251_11_gram2_left_eq : splitChild? row30251Orientation.signs box30251_11_gram1_left 0 0 0 5 (77963134230944) false = box30251_11_gram2_left := by decide +kernel

private def box30251_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram1_left 0 0 0 5 (77963134230944) true).map Grid.toRows)
private def box30251_11_gram2_right : Option (Grid 12) := box30251_11_gram2_rightRows.map Grid.ofRows
private theorem box30251_11_gram2_right_eq : splitChild? row30251Orientation.signs box30251_11_gram1_left 0 0 0 5 (77963134230944) true = box30251_11_gram2_right := by decide +kernel

private def box30251_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram2_left.bind (run row30251Orientation.signs 32 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a581653165a6737163a85387536053a85253616531502176502150753071306120a18682653165a673a85360535361653150217650215061206053a05250212150))).map Grid.toRows)
private def box30251_11_gram3_run0 : Option (Grid 12) := box30251_11_gram3_run0Rows.map Grid.ofRows
private theorem box30251_11_gram3_run0_eq : (box30251_11_gram2_left.bind (run row30251Orientation.signs 32 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a581653165a6737163a85387536053a85253616531502176502150753071306120a18682653165a673a85360535361653150217650215061206053a05250212150)) = box30251_11_gram3_run0 := by decide +kernel

private def box30251_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram3_run0.bind (run row30251Orientation.signs 32 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a5))).map Grid.toRows)
private def box30251_11_gram3_run32 : Option (Grid 12) := box30251_11_gram3_run32Rows.map Grid.ofRows
private theorem box30251_11_gram3_run32_eq : (box30251_11_gram3_run0.bind (run row30251Orientation.signs 32 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a5)) = box30251_11_gram3_run32 := by decide +kernel

private def box30251_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram3_run32.bind (run row30251Orientation.signs 3 0x50a770a5a065))).map Grid.toRows)
private def box30251_11_gram3_run64 : Option (Grid 12) := box30251_11_gram3_run64Rows.map Grid.ofRows
private theorem box30251_11_gram3_run64_eq : (box30251_11_gram3_run32.bind (run row30251Orientation.signs 3 0x50a770a5a065)) = box30251_11_gram3_run64 := by decide +kernel

private theorem box30251_11_gram3_run : box30251_11_gram2_left.bind (run row30251Orientation.signs 67 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a581653165a6737163a85387536053a85253616531502176502150753071306120a18682653165a673a85360535361653150217650215061206053a05250212150) = box30251_11_gram3_run64 :=
  run_from_eq row30251Orientation.signs 32 35 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a581653165a6737163a85387536053a85253616531502176502150753071306120a18682653165a673a85360535361653150217650215061206053a05250212150 box30251_11_gram3_run0_eq (run_from_eq row30251Orientation.signs 32 3 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a5 box30251_11_gram3_run32_eq (box30251_11_gram3_run64_eq))

def box30251_11_gram3 : Tree 12 := .close 67 0x50a770a5a065a6737681a651a0517531653171a5a165a6737163768187316120a18671a581653165a67371638753605376815361a651873165315021215075306120a18671a581653165a6737163a85387536053a85253616531502176502150753071306120a18682653165a673a85360535361653150217650215061206053a05250212150
private theorem box30251_11_gram3_checked : box30251_11_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram3_run (by decide +kernel)

private def box30251_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_11_gram4_run0 : Option (Grid 12) := box30251_11_gram4_run0Rows.map Grid.ofRows
private theorem box30251_11_gram4_run0_eq : (box30251_11_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_11_gram4_run0 := by decide +kernel

private theorem box30251_11_gram4_run : box30251_11_gram2_right.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_11_gram4_run0 :=
  box30251_11_gram4_run0_eq

def box30251_11_gram4 : Tree 12 := .close 2 0x53a77530
private theorem box30251_11_gram4_checked : box30251_11_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram4_run (by decide +kernel)

def box30251_11_gram2 : Tree 12 := .split 0 0x0 0 5 (77963134230944) box30251_11_gram3 box30251_11_gram4
private theorem box30251_11_gram2_checked : box30251_11_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram2_run box30251_11_gram2_left_eq box30251_11_gram2_right_eq box30251_11_gram3_checked box30251_11_gram4_checked

private def box30251_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram1_right.bind (run row30251Orientation.signs 17 0xa67376a8a865a365a8538753a653a3525361a65165316120a186603232a5a853a653))).map Grid.toRows)
private def box30251_11_gram5_run0 : Option (Grid 12) := box30251_11_gram5_run0Rows.map Grid.ofRows
private theorem box30251_11_gram5_run0_eq : (box30251_11_gram1_right.bind (run row30251Orientation.signs 17 0xa67376a8a865a365a8538753a653a3525361a65165316120a186603232a5a853a653)) = box30251_11_gram5_run0 := by decide +kernel

private theorem box30251_11_gram5_run : box30251_11_gram1_right.bind (run row30251Orientation.signs 17 0xa67376a8a865a365a8538753a653a3525361a65165316120a186603232a5a853a653) = box30251_11_gram5_run0 :=
  box30251_11_gram5_run0_eq

def box30251_11_gram5 : Tree 12 := .close 17 0xa67376a8a865a365a8538753a653a3525361a65165316120a186603232a5a853a653
private theorem box30251_11_gram5_checked : box30251_11_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram5_run (by decide +kernel)

def box30251_11_gram1 : Tree 12 := .split 19 0x31655063a852a652536165318265316565316120316560535361653161203185615321536053 3 10 (-119260559621721) box30251_11_gram2 box30251_11_gram5
private theorem box30251_11_gram1_checked : box30251_11_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram1_run box30251_11_gram1_left_eq box30251_11_gram1_right_eq box30251_11_gram2_checked box30251_11_gram5_checked

private theorem box30251_11_gram6_run : box30251_11_gram0_right.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram0_right :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram0_right

private def box30251_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram0_right 0 0 3 10 (-116858542213403) false).map Grid.toRows)
private def box30251_11_gram6_left : Option (Grid 12) := box30251_11_gram6_leftRows.map Grid.ofRows
private theorem box30251_11_gram6_left_eq : splitChild? row30251Orientation.signs box30251_11_gram0_right 0 0 3 10 (-116858542213403) false = box30251_11_gram6_left := by decide +kernel

private def box30251_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram0_right 0 0 3 10 (-116858542213403) true).map Grid.toRows)
private def box30251_11_gram6_right : Option (Grid 12) := box30251_11_gram6_rightRows.map Grid.ofRows
private theorem box30251_11_gram6_right_eq : splitChild? row30251Orientation.signs box30251_11_gram0_right 0 0 3 10 (-116858542213403) true = box30251_11_gram6_right := by decide +kernel

private theorem box30251_11_gram7_run : box30251_11_gram6_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram6_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram6_left

private def box30251_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram6_left 0 0 0 5 (113624103092562) false).map Grid.toRows)
private def box30251_11_gram7_left : Option (Grid 12) := box30251_11_gram7_leftRows.map Grid.ofRows
private theorem box30251_11_gram7_left_eq : splitChild? row30251Orientation.signs box30251_11_gram6_left 0 0 0 5 (113624103092562) false = box30251_11_gram7_left := by decide +kernel

private def box30251_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram6_left 0 0 0 5 (113624103092562) true).map Grid.toRows)
private def box30251_11_gram7_right : Option (Grid 12) := box30251_11_gram7_rightRows.map Grid.ofRows
private theorem box30251_11_gram7_right_eq : splitChild? row30251Orientation.signs box30251_11_gram6_left 0 0 0 5 (113624103092562) true = box30251_11_gram7_right := by decide +kernel

private theorem box30251_11_gram8_run : box30251_11_gram7_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram7_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram7_left

private def box30251_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram7_left 0 0 3 5 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram8_left : Option (Grid 12) := box30251_11_gram8_leftRows.map Grid.ofRows
private theorem box30251_11_gram8_left_eq : splitChild? row30251Orientation.signs box30251_11_gram7_left 0 0 3 5 (-71177256309251) false = box30251_11_gram8_left := by decide +kernel

private def box30251_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram7_left 0 0 3 5 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram8_right : Option (Grid 12) := box30251_11_gram8_rightRows.map Grid.ofRows
private theorem box30251_11_gram8_right_eq : splitChild? row30251Orientation.signs box30251_11_gram7_left 0 0 3 5 (-71177256309251) true = box30251_11_gram8_right := by decide +kernel

private theorem box30251_11_gram9_run : box30251_11_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram8_left

private def box30251_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram8_left 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box30251_11_gram9_left : Option (Grid 12) := box30251_11_gram9_leftRows.map Grid.ofRows
private theorem box30251_11_gram9_left_eq : splitChild? row30251Orientation.signs box30251_11_gram8_left 0 0 3 10 (-162539828117555) false = box30251_11_gram9_left := by decide +kernel

private def box30251_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram8_left 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box30251_11_gram9_right : Option (Grid 12) := box30251_11_gram9_rightRows.map Grid.ofRows
private theorem box30251_11_gram9_right_eq : splitChild? row30251Orientation.signs box30251_11_gram8_left 0 0 3 10 (-162539828117555) true = box30251_11_gram9_right := by decide +kernel

private def box30251_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram9_left.bind (run row30251Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box30251_11_gram10_run0 : Option (Grid 12) := box30251_11_gram10_run0Rows.map Grid.ofRows
private theorem box30251_11_gram10_run0_eq : (box30251_11_gram9_left.bind (run row30251Orientation.signs 1 0x75a3)) = box30251_11_gram10_run0 := by decide +kernel

private theorem box30251_11_gram10_run : box30251_11_gram9_left.bind (run row30251Orientation.signs 1 0x75a3) = box30251_11_gram10_run0 :=
  box30251_11_gram10_run0_eq

private def box30251_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram10_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram10_left : Option (Grid 12) := box30251_11_gram10_leftRows.map Grid.ofRows
private theorem box30251_11_gram10_left_eq : splitChild? row30251Orientation.signs box30251_11_gram10_run0 0 0 0 5 (69560036748830) false = box30251_11_gram10_left := by decide +kernel

private def box30251_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram10_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram10_right : Option (Grid 12) := box30251_11_gram10_rightRows.map Grid.ofRows
private theorem box30251_11_gram10_right_eq : splitChild? row30251Orientation.signs box30251_11_gram10_run0 0 0 0 5 (69560036748830) true = box30251_11_gram10_right := by decide +kernel

private def box30251_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram10_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram11_run0 : Option (Grid 12) := box30251_11_gram11_run0Rows.map Grid.ofRows
private theorem box30251_11_gram11_run0_eq : (box30251_11_gram10_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram11_run0 := by decide +kernel

private theorem box30251_11_gram11_run : box30251_11_gram10_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram11_run0 :=
  box30251_11_gram11_run0_eq

def box30251_11_gram11 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram11_checked : box30251_11_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram11_run (by decide +kernel)

private def box30251_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram10_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_11_gram12_run0 : Option (Grid 12) := box30251_11_gram12_run0Rows.map Grid.ofRows
private theorem box30251_11_gram12_run0_eq : (box30251_11_gram10_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_11_gram12_run0 := by decide +kernel

private theorem box30251_11_gram12_run : box30251_11_gram10_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_11_gram12_run0 :=
  box30251_11_gram12_run0_eq

private def box30251_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram12_run0 0 0 3 5 (-94017899261327) false).map Grid.toRows)
private def box30251_11_gram12_left : Option (Grid 12) := box30251_11_gram12_leftRows.map Grid.ofRows
private theorem box30251_11_gram12_left_eq : splitChild? row30251Orientation.signs box30251_11_gram12_run0 0 0 3 5 (-94017899261327) false = box30251_11_gram12_left := by decide +kernel

private def box30251_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram12_run0 0 0 3 5 (-94017899261327) true).map Grid.toRows)
private def box30251_11_gram12_right : Option (Grid 12) := box30251_11_gram12_rightRows.map Grid.ofRows
private theorem box30251_11_gram12_right_eq : splitChild? row30251Orientation.signs box30251_11_gram12_run0 0 0 3 5 (-94017899261327) true = box30251_11_gram12_right := by decide +kernel

private def box30251_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530))).map Grid.toRows)
private def box30251_11_gram13_run0 : Option (Grid 12) := box30251_11_gram13_run0Rows.map Grid.ofRows
private theorem box30251_11_gram13_run0_eq : (box30251_11_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530)) = box30251_11_gram13_run0 := by decide +kernel

private theorem box30251_11_gram13_run : box30251_11_gram12_left.bind (run row30251Orientation.signs 2 0x53a77530) = box30251_11_gram13_run0 :=
  box30251_11_gram13_run0_eq

def box30251_11_gram13 : Tree 12 := .close 2 0x53a77530
private theorem box30251_11_gram13_checked : box30251_11_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram13_run (by decide +kernel)

private def box30251_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram12_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053))).map Grid.toRows)
private def box30251_11_gram14_run0 : Option (Grid 12) := box30251_11_gram14_run0Rows.map Grid.ofRows
private theorem box30251_11_gram14_run0_eq : (box30251_11_gram12_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053)) = box30251_11_gram14_run0 := by decide +kernel

private theorem box30251_11_gram14_run : box30251_11_gram12_right.bind (run row30251Orientation.signs 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053) = box30251_11_gram14_run0 :=
  box30251_11_gram14_run0_eq

def box30251_11_gram14 : Tree 12 := .close 19 0x53a7753070637681612060536052657376817130718387533180612075a38073875380536053
private theorem box30251_11_gram14_checked : box30251_11_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram14_run (by decide +kernel)

def box30251_11_gram12 : Tree 12 := .split 1 0x2150 3 5 (-94017899261327) box30251_11_gram13 box30251_11_gram14
private theorem box30251_11_gram12_checked : box30251_11_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram12_run box30251_11_gram12_left_eq box30251_11_gram12_right_eq box30251_11_gram13_checked box30251_11_gram14_checked

def box30251_11_gram10 : Tree 12 := .split 1 0x75a3 0 5 (69560036748830) box30251_11_gram11 box30251_11_gram12
private theorem box30251_11_gram10_checked : box30251_11_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram10_run box30251_11_gram10_left_eq box30251_11_gram10_right_eq box30251_11_gram11_checked box30251_11_gram12_checked

private def box30251_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram9_right.bind (run row30251Orientation.signs 3 0x8073875375a3))).map Grid.toRows)
private def box30251_11_gram15_run0 : Option (Grid 12) := box30251_11_gram15_run0Rows.map Grid.ofRows
private theorem box30251_11_gram15_run0_eq : (box30251_11_gram9_right.bind (run row30251Orientation.signs 3 0x8073875375a3)) = box30251_11_gram15_run0 := by decide +kernel

private theorem box30251_11_gram15_run : box30251_11_gram9_right.bind (run row30251Orientation.signs 3 0x8073875375a3) = box30251_11_gram15_run0 :=
  box30251_11_gram15_run0_eq

private def box30251_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram15_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram15_left : Option (Grid 12) := box30251_11_gram15_leftRows.map Grid.ofRows
private theorem box30251_11_gram15_left_eq : splitChild? row30251Orientation.signs box30251_11_gram15_run0 0 0 0 5 (69560036748830) false = box30251_11_gram15_left := by decide +kernel

private def box30251_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram15_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram15_right : Option (Grid 12) := box30251_11_gram15_rightRows.map Grid.ofRows
private theorem box30251_11_gram15_right_eq : splitChild? row30251Orientation.signs box30251_11_gram15_run0 0 0 0 5 (69560036748830) true = box30251_11_gram15_right := by decide +kernel

private def box30251_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram15_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram16_run0 : Option (Grid 12) := box30251_11_gram16_run0Rows.map Grid.ofRows
private theorem box30251_11_gram16_run0_eq : (box30251_11_gram15_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram16_run0 := by decide +kernel

private theorem box30251_11_gram16_run : box30251_11_gram15_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram16_run0 :=
  box30251_11_gram16_run0_eq

def box30251_11_gram16 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram16_checked : box30251_11_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram16_run (by decide +kernel)

private def box30251_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram15_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150))).map Grid.toRows)
private def box30251_11_gram17_run0 : Option (Grid 12) := box30251_11_gram17_run0Rows.map Grid.ofRows
private theorem box30251_11_gram17_run0_eq : (box30251_11_gram15_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150)) = box30251_11_gram17_run0 := by decide +kernel

private theorem box30251_11_gram17_run : box30251_11_gram15_right.bind (run row30251Orientation.signs 6 0x7130a05131808053a1822150) = box30251_11_gram17_run0 :=
  box30251_11_gram17_run0_eq

private def box30251_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram17_run0 0 0 3 5 (-94017899261327) false).map Grid.toRows)
private def box30251_11_gram17_left : Option (Grid 12) := box30251_11_gram17_leftRows.map Grid.ofRows
private theorem box30251_11_gram17_left_eq : splitChild? row30251Orientation.signs box30251_11_gram17_run0 0 0 3 5 (-94017899261327) false = box30251_11_gram17_left := by decide +kernel

private def box30251_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram17_run0 0 0 3 5 (-94017899261327) true).map Grid.toRows)
private def box30251_11_gram17_right : Option (Grid 12) := box30251_11_gram17_rightRows.map Grid.ofRows
private theorem box30251_11_gram17_right_eq : splitChild? row30251Orientation.signs box30251_11_gram17_run0 0 0 3 5 (-94017899261327) true = box30251_11_gram17_right := by decide +kernel

private def box30251_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram17_left.bind (run row30251Orientation.signs 30 0x86718761873176207120721072a861a871a57285a673875376817230a1206120a08782a571a5a18575a3a0837083a853875361538053605332507530))).map Grid.toRows)
private def box30251_11_gram18_run0 : Option (Grid 12) := box30251_11_gram18_run0Rows.map Grid.ofRows
private theorem box30251_11_gram18_run0_eq : (box30251_11_gram17_left.bind (run row30251Orientation.signs 30 0x86718761873176207120721072a861a871a57285a673875376817230a1206120a08782a571a5a18575a3a0837083a853875361538053605332507530)) = box30251_11_gram18_run0 := by decide +kernel

private theorem box30251_11_gram18_run : box30251_11_gram17_left.bind (run row30251Orientation.signs 30 0x86718761873176207120721072a861a871a57285a673875376817230a1206120a08782a571a5a18575a3a0837083a853875361538053605332507530) = box30251_11_gram18_run0 :=
  box30251_11_gram18_run0_eq

def box30251_11_gram18 : Tree 12 := .close 30 0x86718761873176207120721072a861a871a57285a673875376817230a1206120a08782a571a5a18575a3a0837083a853875361538053605332507530
private theorem box30251_11_gram18_checked : box30251_11_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram18_run (by decide +kernel)

private def box30251_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram17_right.bind (run row30251Orientation.signs 17 0x807387a080a3a062a051a186a67387537681612075a37183a083a853875380536053))).map Grid.toRows)
private def box30251_11_gram19_run0 : Option (Grid 12) := box30251_11_gram19_run0Rows.map Grid.ofRows
private theorem box30251_11_gram19_run0_eq : (box30251_11_gram17_right.bind (run row30251Orientation.signs 17 0x807387a080a3a062a051a186a67387537681612075a37183a083a853875380536053)) = box30251_11_gram19_run0 := by decide +kernel

private theorem box30251_11_gram19_run : box30251_11_gram17_right.bind (run row30251Orientation.signs 17 0x807387a080a3a062a051a186a67387537681612075a37183a083a853875380536053) = box30251_11_gram19_run0 :=
  box30251_11_gram19_run0_eq

def box30251_11_gram19 : Tree 12 := .close 17 0x807387a080a3a062a051a186a67387537681612075a37183a083a853875380536053
private theorem box30251_11_gram19_checked : box30251_11_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram19_run (by decide +kernel)

def box30251_11_gram17 : Tree 12 := .split 6 0x7130a05131808053a1822150 3 5 (-94017899261327) box30251_11_gram18 box30251_11_gram19
private theorem box30251_11_gram17_checked : box30251_11_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram17_run box30251_11_gram17_left_eq box30251_11_gram17_right_eq box30251_11_gram18_checked box30251_11_gram19_checked

def box30251_11_gram15 : Tree 12 := .split 3 0x8073875375a3 0 5 (69560036748830) box30251_11_gram16 box30251_11_gram17
private theorem box30251_11_gram15_checked : box30251_11_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram15_run box30251_11_gram15_left_eq box30251_11_gram15_right_eq box30251_11_gram16_checked box30251_11_gram17_checked

def box30251_11_gram9 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box30251_11_gram10 box30251_11_gram15
private theorem box30251_11_gram9_checked : box30251_11_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram9_run box30251_11_gram9_left_eq box30251_11_gram9_right_eq box30251_11_gram10_checked box30251_11_gram15_checked

private def box30251_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram8_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_11_gram20_run0 : Option (Grid 12) := box30251_11_gram20_run0Rows.map Grid.ofRows
private theorem box30251_11_gram20_run0_eq : (box30251_11_gram8_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_11_gram20_run0 := by decide +kernel

private theorem box30251_11_gram20_run : box30251_11_gram8_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_11_gram20_run0 :=
  box30251_11_gram20_run0_eq

private def box30251_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram20_run0 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box30251_11_gram20_left : Option (Grid 12) := box30251_11_gram20_leftRows.map Grid.ofRows
private theorem box30251_11_gram20_left_eq : splitChild? row30251Orientation.signs box30251_11_gram20_run0 0 0 3 10 (-162539828117555) false = box30251_11_gram20_left := by decide +kernel

private def box30251_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram20_run0 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box30251_11_gram20_right : Option (Grid 12) := box30251_11_gram20_rightRows.map Grid.ofRows
private theorem box30251_11_gram20_right_eq : splitChild? row30251Orientation.signs box30251_11_gram20_run0 0 0 3 10 (-162539828117555) true = box30251_11_gram20_right := by decide +kernel

private def box30251_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram20_left.bind (run row30251Orientation.signs 5 0xa184807384a587a3a853))).map Grid.toRows)
private def box30251_11_gram21_run0 : Option (Grid 12) := box30251_11_gram21_run0Rows.map Grid.ofRows
private theorem box30251_11_gram21_run0_eq : (box30251_11_gram20_left.bind (run row30251Orientation.signs 5 0xa184807384a587a3a853)) = box30251_11_gram21_run0 := by decide +kernel

private theorem box30251_11_gram21_run : box30251_11_gram20_left.bind (run row30251Orientation.signs 5 0xa184807384a587a3a853) = box30251_11_gram21_run0 :=
  box30251_11_gram21_run0_eq

private def box30251_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram21_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram21_left : Option (Grid 12) := box30251_11_gram21_leftRows.map Grid.ofRows
private theorem box30251_11_gram21_left_eq : splitChild? row30251Orientation.signs box30251_11_gram21_run0 0 0 0 5 (69560036748830) false = box30251_11_gram21_left := by decide +kernel

private def box30251_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram21_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram21_right : Option (Grid 12) := box30251_11_gram21_rightRows.map Grid.ofRows
private theorem box30251_11_gram21_right_eq : splitChild? row30251Orientation.signs box30251_11_gram21_run0 0 0 0 5 (69560036748830) true = box30251_11_gram21_right := by decide +kernel

private def box30251_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram21_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram22_run0 : Option (Grid 12) := box30251_11_gram22_run0Rows.map Grid.ofRows
private theorem box30251_11_gram22_run0_eq : (box30251_11_gram21_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram22_run0 := by decide +kernel

private theorem box30251_11_gram22_run : box30251_11_gram21_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram22_run0 :=
  box30251_11_gram22_run0_eq

def box30251_11_gram22 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram22_checked : box30251_11_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram22_run (by decide +kernel)

private def box30251_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30251_11_gram23_run0 : Option (Grid 12) := box30251_11_gram23_run0Rows.map Grid.ofRows
private theorem box30251_11_gram23_run0_eq : (box30251_11_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150)) = box30251_11_gram23_run0 := by decide +kernel

private theorem box30251_11_gram23_run : box30251_11_gram21_right.bind (run row30251Orientation.signs 2 0xa0512150) = box30251_11_gram23_run0 :=
  box30251_11_gram23_run0_eq

private def box30251_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram23_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram23_left : Option (Grid 12) := box30251_11_gram23_leftRows.map Grid.ofRows
private theorem box30251_11_gram23_left_eq : splitChild? row30251Orientation.signs box30251_11_gram23_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram23_left := by decide +kernel

private def box30251_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram23_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram23_right : Option (Grid 12) := box30251_11_gram23_rightRows.map Grid.ofRows
private theorem box30251_11_gram23_right_eq : splitChild? row30251Orientation.signs box30251_11_gram23_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram23_right := by decide +kernel

private def box30251_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram23_left.bind (run row30251Orientation.signs 2 0x87538053))).map Grid.toRows)
private def box30251_11_gram24_run0 : Option (Grid 12) := box30251_11_gram24_run0Rows.map Grid.ofRows
private theorem box30251_11_gram24_run0_eq : (box30251_11_gram23_left.bind (run row30251Orientation.signs 2 0x87538053)) = box30251_11_gram24_run0 := by decide +kernel

private theorem box30251_11_gram24_run : box30251_11_gram23_left.bind (run row30251Orientation.signs 2 0x87538053) = box30251_11_gram24_run0 :=
  box30251_11_gram24_run0_eq

private def box30251_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram24_run0 0 0 3 10 (-185380471069631) false).map Grid.toRows)
private def box30251_11_gram24_left : Option (Grid 12) := box30251_11_gram24_leftRows.map Grid.ofRows
private theorem box30251_11_gram24_left_eq : splitChild? row30251Orientation.signs box30251_11_gram24_run0 0 0 3 10 (-185380471069631) false = box30251_11_gram24_left := by decide +kernel

private def box30251_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram24_run0 0 0 3 10 (-185380471069631) true).map Grid.toRows)
private def box30251_11_gram24_right : Option (Grid 12) := box30251_11_gram24_rightRows.map Grid.ofRows
private theorem box30251_11_gram24_right_eq : splitChild? row30251Orientation.signs box30251_11_gram24_run0 0 0 3 10 (-185380471069631) true = box30251_11_gram24_right := by decide +kernel

private def box30251_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_11_gram25_run0 : Option (Grid 12) := box30251_11_gram25_run0Rows.map Grid.ofRows
private theorem box30251_11_gram25_run0_eq : (box30251_11_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_11_gram25_run0 := by decide +kernel

private theorem box30251_11_gram25_run : box30251_11_gram24_left.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_11_gram25_run0 :=
  box30251_11_gram25_run0_eq

def box30251_11_gram25 : Tree 12 := .close 2 0xa084a853
private theorem box30251_11_gram25_checked : box30251_11_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram25_run (by decide +kernel)

private def box30251_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853))).map Grid.toRows)
private def box30251_11_gram26_run0 : Option (Grid 12) := box30251_11_gram26_run0Rows.map Grid.ofRows
private theorem box30251_11_gram26_run0_eq : (box30251_11_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853)) = box30251_11_gram26_run0 := by decide +kernel

private theorem box30251_11_gram26_run : box30251_11_gram24_right.bind (run row30251Orientation.signs 13 0x605360526573768171a06120608771a5a18487a375a3a083a853) = box30251_11_gram26_run0 :=
  box30251_11_gram26_run0_eq

def box30251_11_gram26 : Tree 12 := .close 13 0x605360526573768171a06120608771a5a18487a375a3a083a853
private theorem box30251_11_gram26_checked : box30251_11_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram26_run (by decide +kernel)

def box30251_11_gram24 : Tree 12 := .split 2 0x87538053 3 10 (-185380471069631) box30251_11_gram25 box30251_11_gram26
private theorem box30251_11_gram24_checked : box30251_11_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram24_run box30251_11_gram24_left_eq box30251_11_gram24_right_eq box30251_11_gram25_checked box30251_11_gram26_checked

private def box30251_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_11_gram27_run0 : Option (Grid 12) := box30251_11_gram27_run0Rows.map Grid.ofRows
private theorem box30251_11_gram27_run0_eq : (box30251_11_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_11_gram27_run0 := by decide +kernel

private theorem box30251_11_gram27_run : box30251_11_gram23_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_11_gram27_run0 :=
  box30251_11_gram27_run0_eq

def box30251_11_gram27 : Tree 12 := .close 2 0xa084a853
private theorem box30251_11_gram27_checked : box30251_11_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram27_run (by decide +kernel)

def box30251_11_gram23 : Tree 12 := .split 2 0xa0512150 3 5 (-48336613357175) box30251_11_gram24 box30251_11_gram27
private theorem box30251_11_gram23_checked : box30251_11_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram23_run box30251_11_gram23_left_eq box30251_11_gram23_right_eq box30251_11_gram24_checked box30251_11_gram27_checked

def box30251_11_gram21 : Tree 12 := .split 5 0xa184807384a587a3a853 0 5 (69560036748830) box30251_11_gram22 box30251_11_gram23
private theorem box30251_11_gram21_checked : box30251_11_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram21_run box30251_11_gram21_left_eq box30251_11_gram21_right_eq box30251_11_gram22_checked box30251_11_gram23_checked

private theorem box30251_11_gram28_run : box30251_11_gram20_right.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram20_right :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram20_right

private def box30251_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram20_right 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram28_left : Option (Grid 12) := box30251_11_gram28_leftRows.map Grid.ofRows
private theorem box30251_11_gram28_left_eq : splitChild? row30251Orientation.signs box30251_11_gram20_right 0 0 0 5 (69560036748830) false = box30251_11_gram28_left := by decide +kernel

private def box30251_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram20_right 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram28_right : Option (Grid 12) := box30251_11_gram28_rightRows.map Grid.ofRows
private theorem box30251_11_gram28_right_eq : splitChild? row30251Orientation.signs box30251_11_gram20_right 0 0 0 5 (69560036748830) true = box30251_11_gram28_right := by decide +kernel

private def box30251_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram28_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram29_run0 : Option (Grid 12) := box30251_11_gram29_run0Rows.map Grid.ofRows
private theorem box30251_11_gram29_run0_eq : (box30251_11_gram28_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram29_run0 := by decide +kernel

private theorem box30251_11_gram29_run : box30251_11_gram28_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram29_run0 :=
  box30251_11_gram29_run0_eq

def box30251_11_gram29 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram29_checked : box30251_11_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram29_run (by decide +kernel)

private def box30251_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram28_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_11_gram30_run0 : Option (Grid 12) := box30251_11_gram30_run0Rows.map Grid.ofRows
private theorem box30251_11_gram30_run0_eq : (box30251_11_gram28_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_11_gram30_run0 := by decide +kernel

private theorem box30251_11_gram30_run : box30251_11_gram28_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_11_gram30_run0 :=
  box30251_11_gram30_run0_eq

private def box30251_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram30_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram30_left : Option (Grid 12) := box30251_11_gram30_leftRows.map Grid.ofRows
private theorem box30251_11_gram30_left_eq : splitChild? row30251Orientation.signs box30251_11_gram30_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram30_left := by decide +kernel

private def box30251_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram30_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram30_right : Option (Grid 12) := box30251_11_gram30_rightRows.map Grid.ofRows
private theorem box30251_11_gram30_right_eq : splitChild? row30251Orientation.signs box30251_11_gram30_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram30_right := by decide +kernel

private def box30251_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram30_left.bind (run row30251Orientation.signs 8 0x7130807387533180612075a380536053))).map Grid.toRows)
private def box30251_11_gram31_run0 : Option (Grid 12) := box30251_11_gram31_run0Rows.map Grid.ofRows
private theorem box30251_11_gram31_run0_eq : (box30251_11_gram30_left.bind (run row30251Orientation.signs 8 0x7130807387533180612075a380536053)) = box30251_11_gram31_run0 := by decide +kernel

private theorem box30251_11_gram31_run : box30251_11_gram30_left.bind (run row30251Orientation.signs 8 0x7130807387533180612075a380536053) = box30251_11_gram31_run0 :=
  box30251_11_gram31_run0_eq

private def box30251_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram31_run0 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box30251_11_gram31_left : Option (Grid 12) := box30251_11_gram31_leftRows.map Grid.ofRows
private theorem box30251_11_gram31_left_eq : splitChild? row30251Orientation.signs box30251_11_gram31_run0 0 0 3 10 (-139699185165479) false = box30251_11_gram31_left := by decide +kernel

private def box30251_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram31_run0 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box30251_11_gram31_right : Option (Grid 12) := box30251_11_gram31_rightRows.map Grid.ofRows
private theorem box30251_11_gram31_right_eq : splitChild? row30251Orientation.signs box30251_11_gram31_run0 0 0 3 10 (-139699185165479) true = box30251_11_gram31_right := by decide +kernel

private def box30251_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram31_left.bind (run row30251Orientation.signs 28 0xa6506530a083a6738063506360a2a06260527681a0517120a184a083a673657380737263875332707650725084a571a5728587a375a3a853))).map Grid.toRows)
private def box30251_11_gram32_run0 : Option (Grid 12) := box30251_11_gram32_run0Rows.map Grid.ofRows
private theorem box30251_11_gram32_run0_eq : (box30251_11_gram31_left.bind (run row30251Orientation.signs 28 0xa6506530a083a6738063506360a2a06260527681a0517120a184a083a673657380737263875332707650725084a571a5728587a375a3a853)) = box30251_11_gram32_run0 := by decide +kernel

private theorem box30251_11_gram32_run : box30251_11_gram31_left.bind (run row30251Orientation.signs 28 0xa6506530a083a6738063506360a2a06260527681a0517120a184a083a673657380737263875332707650725084a571a5728587a375a3a853) = box30251_11_gram32_run0 :=
  box30251_11_gram32_run0_eq

def box30251_11_gram32 : Tree 12 := .close 28 0xa6506530a083a6738063506360a2a06260527681a0517120a184a083a673657380737263875332707650725084a571a5728587a375a3a853
private theorem box30251_11_gram32_checked : box30251_11_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram32_run (by decide +kernel)

private def box30251_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram31_right.bind (run row30251Orientation.signs 15 0xa0626032321031a5a083a67380738753a0517650a12075a3a083a853a051))).map Grid.toRows)
private def box30251_11_gram33_run0 : Option (Grid 12) := box30251_11_gram33_run0Rows.map Grid.ofRows
private theorem box30251_11_gram33_run0_eq : (box30251_11_gram31_right.bind (run row30251Orientation.signs 15 0xa0626032321031a5a083a67380738753a0517650a12075a3a083a853a051)) = box30251_11_gram33_run0 := by decide +kernel

private theorem box30251_11_gram33_run : box30251_11_gram31_right.bind (run row30251Orientation.signs 15 0xa0626032321031a5a083a67380738753a0517650a12075a3a083a853a051) = box30251_11_gram33_run0 :=
  box30251_11_gram33_run0_eq

def box30251_11_gram33 : Tree 12 := .close 15 0xa0626032321031a5a083a67380738753a0517650a12075a3a083a853a051
private theorem box30251_11_gram33_checked : box30251_11_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram33_run (by decide +kernel)

def box30251_11_gram31 : Tree 12 := .split 8 0x7130807387533180612075a380536053 3 10 (-139699185165479) box30251_11_gram32 box30251_11_gram33
private theorem box30251_11_gram31_checked : box30251_11_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram31_run box30251_11_gram31_left_eq box30251_11_gram31_right_eq box30251_11_gram32_checked box30251_11_gram33_checked

private def box30251_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram30_right.bind (run row30251Orientation.signs 32 0x653165a061303120a086a6735063605360a2a06232607650a620a083a6736573806360a27650a08380636053658260528265a6736573a05176b8a698a18475a3a85387538053))).map Grid.toRows)
private def box30251_11_gram34_run0 : Option (Grid 12) := box30251_11_gram34_run0Rows.map Grid.ofRows
private theorem box30251_11_gram34_run0_eq : (box30251_11_gram30_right.bind (run row30251Orientation.signs 32 0x653165a061303120a086a6735063605360a2a06232607650a620a083a6736573806360a27650a08380636053658260528265a6736573a05176b8a698a18475a3a85387538053)) = box30251_11_gram34_run0 := by decide +kernel

private def box30251_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram34_run0.bind (run row30251Orientation.signs 3 0x653165a06130))).map Grid.toRows)
private def box30251_11_gram34_run32 : Option (Grid 12) := box30251_11_gram34_run32Rows.map Grid.ofRows
private theorem box30251_11_gram34_run32_eq : (box30251_11_gram34_run0.bind (run row30251Orientation.signs 3 0x653165a06130)) = box30251_11_gram34_run32 := by decide +kernel

private theorem box30251_11_gram34_run : box30251_11_gram30_right.bind (run row30251Orientation.signs 35 0x653165a061303120a086a6735063605360a2a06232607650a620a083a6736573806360a27650a08380636053658260528265a6736573a05176b8a698a18475a3a85387538053) = box30251_11_gram34_run32 :=
  run_from_eq row30251Orientation.signs 32 3 0x653165a061303120a086a6735063605360a2a06232607650a620a083a6736573806360a27650a08380636053658260528265a6736573a05176b8a698a18475a3a85387538053 box30251_11_gram34_run0_eq (box30251_11_gram34_run32_eq)

def box30251_11_gram34 : Tree 12 := .close 35 0x653165a061303120a086a6735063605360a2a06232607650a620a083a6736573806360a27650a08380636053658260528265a6736573a05176b8a698a18475a3a85387538053
private theorem box30251_11_gram34_checked : box30251_11_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram34_run (by decide +kernel)

def box30251_11_gram30 : Tree 12 := .split 2 0x32102150 3 5 (-48336613357175) box30251_11_gram31 box30251_11_gram34
private theorem box30251_11_gram30_checked : box30251_11_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram30_run box30251_11_gram30_left_eq box30251_11_gram30_right_eq box30251_11_gram31_checked box30251_11_gram34_checked

def box30251_11_gram28 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box30251_11_gram29 box30251_11_gram30
private theorem box30251_11_gram28_checked : box30251_11_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram28_run box30251_11_gram28_left_eq box30251_11_gram28_right_eq box30251_11_gram29_checked box30251_11_gram30_checked

def box30251_11_gram20 : Tree 12 := .split 1 0x3180 3 10 (-162539828117555) box30251_11_gram21 box30251_11_gram28
private theorem box30251_11_gram20_checked : box30251_11_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram20_run box30251_11_gram20_left_eq box30251_11_gram20_right_eq box30251_11_gram21_checked box30251_11_gram28_checked

def box30251_11_gram8 : Tree 12 := .split 0 0x0 3 5 (-71177256309251) box30251_11_gram9 box30251_11_gram20
private theorem box30251_11_gram8_checked : box30251_11_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram8_run box30251_11_gram8_left_eq box30251_11_gram8_right_eq box30251_11_gram9_checked box30251_11_gram20_checked

private def box30251_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram7_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_11_gram35_run0 : Option (Grid 12) := box30251_11_gram35_run0Rows.map Grid.ofRows
private theorem box30251_11_gram35_run0_eq : (box30251_11_gram7_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_11_gram35_run0 := by decide +kernel

private theorem box30251_11_gram35_run : box30251_11_gram7_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_11_gram35_run0 :=
  box30251_11_gram35_run0_eq

private def box30251_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram35_run0 0 0 3 5 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram35_left : Option (Grid 12) := box30251_11_gram35_leftRows.map Grid.ofRows
private theorem box30251_11_gram35_left_eq : splitChild? row30251Orientation.signs box30251_11_gram35_run0 0 0 3 5 (-71177256309251) false = box30251_11_gram35_left := by decide +kernel

private def box30251_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram35_run0 0 0 3 5 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram35_right : Option (Grid 12) := box30251_11_gram35_rightRows.map Grid.ofRows
private theorem box30251_11_gram35_right_eq : splitChild? row30251Orientation.signs box30251_11_gram35_run0 0 0 3 5 (-71177256309251) true = box30251_11_gram35_right := by decide +kernel

private def box30251_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530))).map Grid.toRows)
private def box30251_11_gram36_run0 : Option (Grid 12) := box30251_11_gram36_run0Rows.map Grid.ofRows
private theorem box30251_11_gram36_run0_eq : (box30251_11_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530)) = box30251_11_gram36_run0 := by decide +kernel

private theorem box30251_11_gram36_run : box30251_11_gram35_left.bind (run row30251Orientation.signs 3 0x513053a77530) = box30251_11_gram36_run0 :=
  box30251_11_gram36_run0_eq

def box30251_11_gram36 : Tree 12 := .close 3 0x513053a77530
private theorem box30251_11_gram36_checked : box30251_11_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram36_run (by decide +kernel)

private def box30251_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram35_right.bind (run row30251Orientation.signs 4 0x8753615380536053))).map Grid.toRows)
private def box30251_11_gram37_run0 : Option (Grid 12) := box30251_11_gram37_run0Rows.map Grid.ofRows
private theorem box30251_11_gram37_run0_eq : (box30251_11_gram35_right.bind (run row30251Orientation.signs 4 0x8753615380536053)) = box30251_11_gram37_run0 := by decide +kernel

private theorem box30251_11_gram37_run : box30251_11_gram35_right.bind (run row30251Orientation.signs 4 0x8753615380536053) = box30251_11_gram37_run0 :=
  box30251_11_gram37_run0_eq

private def box30251_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram37_run0 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box30251_11_gram37_left : Option (Grid 12) := box30251_11_gram37_leftRows.map Grid.ofRows
private theorem box30251_11_gram37_left_eq : splitChild? row30251Orientation.signs box30251_11_gram37_run0 0 0 3 10 (-162539828117555) false = box30251_11_gram37_left := by decide +kernel

private def box30251_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram37_run0 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box30251_11_gram37_right : Option (Grid 12) := box30251_11_gram37_rightRows.map Grid.ofRows
private theorem box30251_11_gram37_right_eq : splitChild? row30251Orientation.signs box30251_11_gram37_run0 0 0 3 10 (-162539828117555) true = box30251_11_gram37_right := by decide +kernel

private def box30251_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram37_left.bind (run row30251Orientation.signs 7 0x7130318075837183807387a3a853))).map Grid.toRows)
private def box30251_11_gram38_run0 : Option (Grid 12) := box30251_11_gram38_run0Rows.map Grid.ofRows
private theorem box30251_11_gram38_run0_eq : (box30251_11_gram37_left.bind (run row30251Orientation.signs 7 0x7130318075837183807387a3a853)) = box30251_11_gram38_run0 := by decide +kernel

private theorem box30251_11_gram38_run : box30251_11_gram37_left.bind (run row30251Orientation.signs 7 0x7130318075837183807387a3a853) = box30251_11_gram38_run0 :=
  box30251_11_gram38_run0_eq

private def box30251_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram38_run0 0 0 0 5 (148124485764585) false).map Grid.toRows)
private def box30251_11_gram38_left : Option (Grid 12) := box30251_11_gram38_leftRows.map Grid.ofRows
private theorem box30251_11_gram38_left_eq : splitChild? row30251Orientation.signs box30251_11_gram38_run0 0 0 0 5 (148124485764585) false = box30251_11_gram38_left := by decide +kernel

private def box30251_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram38_run0 0 0 0 5 (148124485764585) true).map Grid.toRows)
private def box30251_11_gram38_right : Option (Grid 12) := box30251_11_gram38_rightRows.map Grid.ofRows
private theorem box30251_11_gram38_right_eq : splitChild? row30251Orientation.signs box30251_11_gram38_run0 0 0 0 5 (148124485764585) true = box30251_11_gram38_right := by decide +kernel

private def box30251_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150))).map Grid.toRows)
private def box30251_11_gram39_run0 : Option (Grid 12) := box30251_11_gram39_run0Rows.map Grid.ofRows
private theorem box30251_11_gram39_run0_eq : (box30251_11_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150)) = box30251_11_gram39_run0 := by decide +kernel

private theorem box30251_11_gram39_run : box30251_11_gram38_left.bind (run row30251Orientation.signs 3 0x768161202150) = box30251_11_gram39_run0 :=
  box30251_11_gram39_run0_eq

private def box30251_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram39_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram39_left : Option (Grid 12) := box30251_11_gram39_leftRows.map Grid.ofRows
private theorem box30251_11_gram39_left_eq : splitChild? row30251Orientation.signs box30251_11_gram39_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram39_left := by decide +kernel

private def box30251_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram39_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram39_right : Option (Grid 12) := box30251_11_gram39_rightRows.map Grid.ofRows
private theorem box30251_11_gram39_right_eq : splitChild? row30251Orientation.signs box30251_11_gram39_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram39_right := by decide +kernel

private def box30251_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram39_left.bind (run row30251Orientation.signs 5 0x6053605253a765737530))).map Grid.toRows)
private def box30251_11_gram40_run0 : Option (Grid 12) := box30251_11_gram40_run0Rows.map Grid.ofRows
private theorem box30251_11_gram40_run0_eq : (box30251_11_gram39_left.bind (run row30251Orientation.signs 5 0x6053605253a765737530)) = box30251_11_gram40_run0 := by decide +kernel

private theorem box30251_11_gram40_run : box30251_11_gram39_left.bind (run row30251Orientation.signs 5 0x6053605253a765737530) = box30251_11_gram40_run0 :=
  box30251_11_gram40_run0_eq

def box30251_11_gram40 : Tree 12 := .close 5 0x6053605253a765737530
private theorem box30251_11_gram40_checked : box30251_11_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram40_run (by decide +kernel)

private def box30251_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853))).map Grid.toRows)
private def box30251_11_gram41_run0 : Option (Grid 12) := box30251_11_gram41_run0Rows.map Grid.ofRows
private theorem box30251_11_gram41_run0_eq : (box30251_11_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853)) = box30251_11_gram41_run0 := by decide +kernel

private theorem box30251_11_gram41_run : box30251_11_gram39_right.bind (run row30251Orientation.signs 2 0xa084a853) = box30251_11_gram41_run0 :=
  box30251_11_gram41_run0_eq

def box30251_11_gram41 : Tree 12 := .close 2 0xa084a853
private theorem box30251_11_gram41_checked : box30251_11_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram41_run (by decide +kernel)

def box30251_11_gram39 : Tree 12 := .split 3 0x768161202150 3 5 (-48336613357175) box30251_11_gram40 box30251_11_gram41
private theorem box30251_11_gram39_checked : box30251_11_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram39_run box30251_11_gram39_left_eq box30251_11_gram39_right_eq box30251_11_gram40_checked box30251_11_gram41_checked

private def box30251_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram38_right.bind (run row30251Orientation.signs 1 0x8150))).map Grid.toRows)
private def box30251_11_gram42_run0 : Option (Grid 12) := box30251_11_gram42_run0Rows.map Grid.ofRows
private theorem box30251_11_gram42_run0_eq : (box30251_11_gram38_right.bind (run row30251Orientation.signs 1 0x8150)) = box30251_11_gram42_run0 := by decide +kernel

private theorem box30251_11_gram42_run : box30251_11_gram38_right.bind (run row30251Orientation.signs 1 0x8150) = box30251_11_gram42_run0 :=
  box30251_11_gram42_run0_eq

def box30251_11_gram42 : Tree 12 := .close 1 0x8150
private theorem box30251_11_gram42_checked : box30251_11_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram42_run (by decide +kernel)

def box30251_11_gram38 : Tree 12 := .split 7 0x7130318075837183807387a3a853 0 5 (148124485764585) box30251_11_gram39 box30251_11_gram42
private theorem box30251_11_gram38_checked : box30251_11_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram38_run box30251_11_gram38_left_eq box30251_11_gram38_right_eq box30251_11_gram39_checked box30251_11_gram42_checked

private def box30251_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3))).map Grid.toRows)
private def box30251_11_gram43_run0 : Option (Grid 12) := box30251_11_gram43_run0Rows.map Grid.ofRows
private theorem box30251_11_gram43_run0_eq : (box30251_11_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3)) = box30251_11_gram43_run0 := by decide +kernel

private theorem box30251_11_gram43_run : box30251_11_gram37_right.bind (run row30251Orientation.signs 4 0xa673768087a375a3) = box30251_11_gram43_run0 :=
  box30251_11_gram43_run0_eq

private def box30251_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram43_run0 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box30251_11_gram43_left : Option (Grid 12) := box30251_11_gram43_leftRows.map Grid.ofRows
private theorem box30251_11_gram43_left_eq : splitChild? row30251Orientation.signs box30251_11_gram43_run0 0 0 0 5 (157688169436294) false = box30251_11_gram43_left := by decide +kernel

private def box30251_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram43_run0 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box30251_11_gram43_right : Option (Grid 12) := box30251_11_gram43_rightRows.map Grid.ofRows
private theorem box30251_11_gram43_right_eq : splitChild? row30251Orientation.signs box30251_11_gram43_run0 0 0 0 5 (157688169436294) true = box30251_11_gram43_right := by decide +kernel

private def box30251_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150))).map Grid.toRows)
private def box30251_11_gram44_run0 : Option (Grid 12) := box30251_11_gram44_run0Rows.map Grid.ofRows
private theorem box30251_11_gram44_run0_eq : (box30251_11_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150)) = box30251_11_gram44_run0 := by decide +kernel

private theorem box30251_11_gram44_run : box30251_11_gram43_left.bind (run row30251Orientation.signs 3 0xa051a1822150) = box30251_11_gram44_run0 :=
  box30251_11_gram44_run0_eq

private def box30251_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram44_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram44_left : Option (Grid 12) := box30251_11_gram44_leftRows.map Grid.ofRows
private theorem box30251_11_gram44_left_eq : splitChild? row30251Orientation.signs box30251_11_gram44_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram44_left := by decide +kernel

private def box30251_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram44_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram44_right : Option (Grid 12) := box30251_11_gram44_rightRows.map Grid.ofRows
private theorem box30251_11_gram44_right_eq : splitChild? row30251Orientation.signs box30251_11_gram44_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram44_right := by decide +kernel

private def box30251_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram44_left.bind (run row30251Orientation.signs 19 0xa620a086a685a083a6738073706387536053a06260527680652075a36573a853875380536053))).map Grid.toRows)
private def box30251_11_gram45_run0 : Option (Grid 12) := box30251_11_gram45_run0Rows.map Grid.ofRows
private theorem box30251_11_gram45_run0_eq : (box30251_11_gram44_left.bind (run row30251Orientation.signs 19 0xa620a086a685a083a6738073706387536053a06260527680652075a36573a853875380536053)) = box30251_11_gram45_run0 := by decide +kernel

private theorem box30251_11_gram45_run : box30251_11_gram44_left.bind (run row30251Orientation.signs 19 0xa620a086a685a083a6738073706387536053a06260527680652075a36573a853875380536053) = box30251_11_gram45_run0 :=
  box30251_11_gram45_run0_eq

def box30251_11_gram45 : Tree 12 := .close 19 0xa620a086a685a083a6738073706387536053a06260527680652075a36573a853875380536053
private theorem box30251_11_gram45_checked : box30251_11_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram45_run (by decide +kernel)

private def box30251_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram44_right.bind (run row30251Orientation.signs 12 0xa680a620a083a6738063a06260527680a6986573a8538053))).map Grid.toRows)
private def box30251_11_gram46_run0 : Option (Grid 12) := box30251_11_gram46_run0Rows.map Grid.ofRows
private theorem box30251_11_gram46_run0_eq : (box30251_11_gram44_right.bind (run row30251Orientation.signs 12 0xa680a620a083a6738063a06260527680a6986573a8538053)) = box30251_11_gram46_run0 := by decide +kernel

private theorem box30251_11_gram46_run : box30251_11_gram44_right.bind (run row30251Orientation.signs 12 0xa680a620a083a6738063a06260527680a6986573a8538053) = box30251_11_gram46_run0 :=
  box30251_11_gram46_run0_eq

def box30251_11_gram46 : Tree 12 := .close 12 0xa680a620a083a6738063a06260527680a6986573a8538053
private theorem box30251_11_gram46_checked : box30251_11_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram46_run (by decide +kernel)

def box30251_11_gram44 : Tree 12 := .split 3 0xa051a1822150 3 5 (-48336613357175) box30251_11_gram45 box30251_11_gram46
private theorem box30251_11_gram44_checked : box30251_11_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram44_run box30251_11_gram44_left_eq box30251_11_gram44_right_eq box30251_11_gram45_checked box30251_11_gram46_checked

private def box30251_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_11_gram47_run0 : Option (Grid 12) := box30251_11_gram47_run0Rows.map Grid.ofRows
private theorem box30251_11_gram47_run0_eq : (box30251_11_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_11_gram47_run0 := by decide +kernel

private theorem box30251_11_gram47_run : box30251_11_gram43_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_11_gram47_run0 :=
  box30251_11_gram47_run0_eq

def box30251_11_gram47 : Tree 12 := .close 3 0x108580636052
private theorem box30251_11_gram47_checked : box30251_11_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram47_run (by decide +kernel)

def box30251_11_gram43 : Tree 12 := .split 4 0xa673768087a375a3 0 5 (157688169436294) box30251_11_gram44 box30251_11_gram47
private theorem box30251_11_gram43_checked : box30251_11_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram43_run box30251_11_gram43_left_eq box30251_11_gram43_right_eq box30251_11_gram44_checked box30251_11_gram47_checked

def box30251_11_gram37 : Tree 12 := .split 4 0x8753615380536053 3 10 (-162539828117555) box30251_11_gram38 box30251_11_gram43
private theorem box30251_11_gram37_checked : box30251_11_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram37_run box30251_11_gram37_left_eq box30251_11_gram37_right_eq box30251_11_gram38_checked box30251_11_gram43_checked

def box30251_11_gram35 : Tree 12 := .split 1 0x6052 3 5 (-71177256309251) box30251_11_gram36 box30251_11_gram37
private theorem box30251_11_gram35_checked : box30251_11_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram35_run box30251_11_gram35_left_eq box30251_11_gram35_right_eq box30251_11_gram36_checked box30251_11_gram37_checked

def box30251_11_gram7 : Tree 12 := .split 0 0x0 0 5 (113624103092562) box30251_11_gram8 box30251_11_gram35
private theorem box30251_11_gram7_checked : box30251_11_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram7_run box30251_11_gram7_left_eq box30251_11_gram7_right_eq box30251_11_gram8_checked box30251_11_gram35_checked

private def box30251_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram6_right.bind (run row30251Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30251_11_gram48_run0 : Option (Grid 12) := box30251_11_gram48_run0Rows.map Grid.ofRows
private theorem box30251_11_gram48_run0_eq : (box30251_11_gram6_right.bind (run row30251Orientation.signs 1 0xa073)) = box30251_11_gram48_run0 := by decide +kernel

private theorem box30251_11_gram48_run : box30251_11_gram6_right.bind (run row30251Orientation.signs 1 0xa073) = box30251_11_gram48_run0 :=
  box30251_11_gram48_run0_eq

private def box30251_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram48_run0 0 0 0 5 (113624103092562) false).map Grid.toRows)
private def box30251_11_gram48_left : Option (Grid 12) := box30251_11_gram48_leftRows.map Grid.ofRows
private theorem box30251_11_gram48_left_eq : splitChild? row30251Orientation.signs box30251_11_gram48_run0 0 0 0 5 (113624103092562) false = box30251_11_gram48_left := by decide +kernel

private def box30251_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram48_run0 0 0 0 5 (113624103092562) true).map Grid.toRows)
private def box30251_11_gram48_right : Option (Grid 12) := box30251_11_gram48_rightRows.map Grid.ofRows
private theorem box30251_11_gram48_right_eq : splitChild? row30251Orientation.signs box30251_11_gram48_run0 0 0 0 5 (113624103092562) true = box30251_11_gram48_right := by decide +kernel

private def box30251_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_11_gram49_run0 : Option (Grid 12) := box30251_11_gram49_run0Rows.map Grid.ofRows
private theorem box30251_11_gram49_run0_eq : (box30251_11_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_11_gram49_run0 := by decide +kernel

private theorem box30251_11_gram49_run : box30251_11_gram48_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_11_gram49_run0 :=
  box30251_11_gram49_run0_eq

private def box30251_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram49_run0 0 0 3 5 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram49_left : Option (Grid 12) := box30251_11_gram49_leftRows.map Grid.ofRows
private theorem box30251_11_gram49_left_eq : splitChild? row30251Orientation.signs box30251_11_gram49_run0 0 0 3 5 (-71177256309251) false = box30251_11_gram49_left := by decide +kernel

private def box30251_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram49_run0 0 0 3 5 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram49_right : Option (Grid 12) := box30251_11_gram49_rightRows.map Grid.ofRows
private theorem box30251_11_gram49_right_eq : splitChild? row30251Orientation.signs box30251_11_gram49_run0 0 0 3 5 (-71177256309251) true = box30251_11_gram49_right := by decide +kernel

private theorem box30251_11_gram50_run : box30251_11_gram49_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram49_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram49_left

private def box30251_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram49_left 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram50_left : Option (Grid 12) := box30251_11_gram50_leftRows.map Grid.ofRows
private theorem box30251_11_gram50_left_eq : splitChild? row30251Orientation.signs box30251_11_gram49_left 0 0 3 10 (-71177256309251) false = box30251_11_gram50_left := by decide +kernel

private def box30251_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram49_left 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram50_right : Option (Grid 12) := box30251_11_gram50_rightRows.map Grid.ofRows
private theorem box30251_11_gram50_right_eq : splitChild? row30251Orientation.signs box30251_11_gram49_left 0 0 3 10 (-71177256309251) true = box30251_11_gram50_right := by decide +kernel

private def box30251_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram50_left.bind (run row30251Orientation.signs 8 0xa182a6528265658282a575a3a673a853))).map Grid.toRows)
private def box30251_11_gram51_run0 : Option (Grid 12) := box30251_11_gram51_run0Rows.map Grid.ofRows
private theorem box30251_11_gram51_run0_eq : (box30251_11_gram50_left.bind (run row30251Orientation.signs 8 0xa182a6528265658282a575a3a673a853)) = box30251_11_gram51_run0 := by decide +kernel

private theorem box30251_11_gram51_run : box30251_11_gram50_left.bind (run row30251Orientation.signs 8 0xa182a6528265658282a575a3a673a853) = box30251_11_gram51_run0 :=
  box30251_11_gram51_run0_eq

private def box30251_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram51_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram51_left : Option (Grid 12) := box30251_11_gram51_leftRows.map Grid.ofRows
private theorem box30251_11_gram51_left_eq : splitChild? row30251Orientation.signs box30251_11_gram51_run0 0 0 0 5 (69560036748830) false = box30251_11_gram51_left := by decide +kernel

private def box30251_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram51_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram51_right : Option (Grid 12) := box30251_11_gram51_rightRows.map Grid.ofRows
private theorem box30251_11_gram51_right_eq : splitChild? row30251Orientation.signs box30251_11_gram51_run0 0 0 0 5 (69560036748830) true = box30251_11_gram51_right := by decide +kernel

private def box30251_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram51_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram52_run0 : Option (Grid 12) := box30251_11_gram52_run0Rows.map Grid.ofRows
private theorem box30251_11_gram52_run0_eq : (box30251_11_gram51_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram52_run0 := by decide +kernel

private theorem box30251_11_gram52_run : box30251_11_gram51_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram52_run0 :=
  box30251_11_gram52_run0_eq

def box30251_11_gram52 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram52_checked : box30251_11_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram52_run (by decide +kernel)

private def box30251_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram51_right.bind (run row30251Orientation.signs 6 0xa051a186612080a56053a051))).map Grid.toRows)
private def box30251_11_gram53_run0 : Option (Grid 12) := box30251_11_gram53_run0Rows.map Grid.ofRows
private theorem box30251_11_gram53_run0_eq : (box30251_11_gram51_right.bind (run row30251Orientation.signs 6 0xa051a186612080a56053a051)) = box30251_11_gram53_run0 := by decide +kernel

private theorem box30251_11_gram53_run : box30251_11_gram51_right.bind (run row30251Orientation.signs 6 0xa051a186612080a56053a051) = box30251_11_gram53_run0 :=
  box30251_11_gram53_run0_eq

private def box30251_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram53_run0 0 0 3 5 (-94017899261327) false).map Grid.toRows)
private def box30251_11_gram53_left : Option (Grid 12) := box30251_11_gram53_leftRows.map Grid.ofRows
private theorem box30251_11_gram53_left_eq : splitChild? row30251Orientation.signs box30251_11_gram53_run0 0 0 3 5 (-94017899261327) false = box30251_11_gram53_left := by decide +kernel

private def box30251_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram53_run0 0 0 3 5 (-94017899261327) true).map Grid.toRows)
private def box30251_11_gram53_right : Option (Grid 12) := box30251_11_gram53_rightRows.map Grid.ofRows
private theorem box30251_11_gram53_right_eq : splitChild? row30251Orientation.signs box30251_11_gram53_run0 0 0 3 5 (-94017899261327) true = box30251_11_gram53_right := by decide +kernel

private def box30251_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram53_left.bind (run row30251Orientation.signs 9 0x807387a0a870873080a3a0838073a8538753))).map Grid.toRows)
private def box30251_11_gram54_run0 : Option (Grid 12) := box30251_11_gram54_run0Rows.map Grid.ofRows
private theorem box30251_11_gram54_run0_eq : (box30251_11_gram53_left.bind (run row30251Orientation.signs 9 0x807387a0a870873080a3a0838073a8538753)) = box30251_11_gram54_run0 := by decide +kernel

private theorem box30251_11_gram54_run : box30251_11_gram53_left.bind (run row30251Orientation.signs 9 0x807387a0a870873080a3a0838073a8538753) = box30251_11_gram54_run0 :=
  box30251_11_gram54_run0_eq

def box30251_11_gram54 : Tree 12 := .close 9 0x807387a0a870873080a3a0838073a8538753
private theorem box30251_11_gram54_checked : box30251_11_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram54_run (by decide +kernel)

private def box30251_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram53_right.bind (run row30251Orientation.signs 29 0x86a1a681a86186a081306130a620a08731a5a28580a3a083a6738073875361536032a0517680318087303210a18631a587a375a380a3a083a853))).map Grid.toRows)
private def box30251_11_gram55_run0 : Option (Grid 12) := box30251_11_gram55_run0Rows.map Grid.ofRows
private theorem box30251_11_gram55_run0_eq : (box30251_11_gram53_right.bind (run row30251Orientation.signs 29 0x86a1a681a86186a081306130a620a08731a5a28580a3a083a6738073875361536032a0517680318087303210a18631a587a375a380a3a083a853)) = box30251_11_gram55_run0 := by decide +kernel

private theorem box30251_11_gram55_run : box30251_11_gram53_right.bind (run row30251Orientation.signs 29 0x86a1a681a86186a081306130a620a08731a5a28580a3a083a6738073875361536032a0517680318087303210a18631a587a375a380a3a083a853) = box30251_11_gram55_run0 :=
  box30251_11_gram55_run0_eq

def box30251_11_gram55 : Tree 12 := .close 29 0x86a1a681a86186a081306130a620a08731a5a28580a3a083a6738073875361536032a0517680318087303210a18631a587a375a380a3a083a853
private theorem box30251_11_gram55_checked : box30251_11_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram55_run (by decide +kernel)

def box30251_11_gram53 : Tree 12 := .split 6 0xa051a186612080a56053a051 3 5 (-94017899261327) box30251_11_gram54 box30251_11_gram55
private theorem box30251_11_gram53_checked : box30251_11_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram53_run box30251_11_gram53_left_eq box30251_11_gram53_right_eq box30251_11_gram54_checked box30251_11_gram55_checked

def box30251_11_gram51 : Tree 12 := .split 8 0xa182a6528265658282a575a3a673a853 0 5 (69560036748830) box30251_11_gram52 box30251_11_gram53
private theorem box30251_11_gram51_checked : box30251_11_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram51_run box30251_11_gram51_left_eq box30251_11_gram51_right_eq box30251_11_gram52_checked box30251_11_gram53_checked

private def box30251_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram50_right.bind (run row30251Orientation.signs 13 0xa1866120a6526032a2858265658282a532a575a3a073a853a653))).map Grid.toRows)
private def box30251_11_gram56_run0 : Option (Grid 12) := box30251_11_gram56_run0Rows.map Grid.ofRows
private theorem box30251_11_gram56_run0_eq : (box30251_11_gram50_right.bind (run row30251Orientation.signs 13 0xa1866120a6526032a2858265658282a532a575a3a073a853a653)) = box30251_11_gram56_run0 := by decide +kernel

private theorem box30251_11_gram56_run : box30251_11_gram50_right.bind (run row30251Orientation.signs 13 0xa1866120a6526032a2858265658282a532a575a3a073a853a653) = box30251_11_gram56_run0 :=
  box30251_11_gram56_run0_eq

private def box30251_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram56_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram56_left : Option (Grid 12) := box30251_11_gram56_leftRows.map Grid.ofRows
private theorem box30251_11_gram56_left_eq : splitChild? row30251Orientation.signs box30251_11_gram56_run0 0 0 0 5 (69560036748830) false = box30251_11_gram56_left := by decide +kernel

private def box30251_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram56_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram56_right : Option (Grid 12) := box30251_11_gram56_rightRows.map Grid.ofRows
private theorem box30251_11_gram56_right_eq : splitChild? row30251Orientation.signs box30251_11_gram56_run0 0 0 0 5 (69560036748830) true = box30251_11_gram56_right := by decide +kernel

private def box30251_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150))).map Grid.toRows)
private def box30251_11_gram57_run0 : Option (Grid 12) := box30251_11_gram57_run0Rows.map Grid.ofRows
private theorem box30251_11_gram57_run0_eq : (box30251_11_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150)) = box30251_11_gram57_run0 := by decide +kernel

private theorem box30251_11_gram57_run : box30251_11_gram56_left.bind (run row30251Orientation.signs 4 0x70a5a05250212150) = box30251_11_gram57_run0 :=
  box30251_11_gram57_run0_eq

def box30251_11_gram57 : Tree 12 := .close 4 0x70a5a05250212150
private theorem box30251_11_gram57_checked : box30251_11_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram57_run (by decide +kernel)

private def box30251_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram56_right.bind (run row30251Orientation.signs 8 0x30a6a365a063603232a0a630a620a051))).map Grid.toRows)
private def box30251_11_gram58_run0 : Option (Grid 12) := box30251_11_gram58_run0Rows.map Grid.ofRows
private theorem box30251_11_gram58_run0_eq : (box30251_11_gram56_right.bind (run row30251Orientation.signs 8 0x30a6a365a063603232a0a630a620a051)) = box30251_11_gram58_run0 := by decide +kernel

private theorem box30251_11_gram58_run : box30251_11_gram56_right.bind (run row30251Orientation.signs 8 0x30a6a365a063603232a0a630a620a051) = box30251_11_gram58_run0 :=
  box30251_11_gram58_run0_eq

def box30251_11_gram58 : Tree 12 := .close 8 0x30a6a365a063603232a0a630a620a051
private theorem box30251_11_gram58_checked : box30251_11_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram58_run (by decide +kernel)

def box30251_11_gram56 : Tree 12 := .split 13 0xa1866120a6526032a2858265658282a532a575a3a073a853a653 0 5 (69560036748830) box30251_11_gram57 box30251_11_gram58
private theorem box30251_11_gram56_checked : box30251_11_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram56_run box30251_11_gram56_left_eq box30251_11_gram56_right_eq box30251_11_gram57_checked box30251_11_gram58_checked

def box30251_11_gram50 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box30251_11_gram51 box30251_11_gram56
private theorem box30251_11_gram50_checked : box30251_11_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram50_run box30251_11_gram50_left_eq box30251_11_gram50_right_eq box30251_11_gram51_checked box30251_11_gram56_checked

private def box30251_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram49_right.bind (run row30251Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30251_11_gram59_run0 : Option (Grid 12) := box30251_11_gram59_run0Rows.map Grid.ofRows
private theorem box30251_11_gram59_run0_eq : (box30251_11_gram49_right.bind (run row30251Orientation.signs 1 0x3180)) = box30251_11_gram59_run0 := by decide +kernel

private theorem box30251_11_gram59_run : box30251_11_gram49_right.bind (run row30251Orientation.signs 1 0x3180) = box30251_11_gram59_run0 :=
  box30251_11_gram59_run0_eq

private def box30251_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram59_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram59_left : Option (Grid 12) := box30251_11_gram59_leftRows.map Grid.ofRows
private theorem box30251_11_gram59_left_eq : splitChild? row30251Orientation.signs box30251_11_gram59_run0 0 0 3 10 (-71177256309251) false = box30251_11_gram59_left := by decide +kernel

private def box30251_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram59_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram59_right : Option (Grid 12) := box30251_11_gram59_rightRows.map Grid.ofRows
private theorem box30251_11_gram59_right_eq : splitChild? row30251Orientation.signs box30251_11_gram59_run0 0 0 3 10 (-71177256309251) true = box30251_11_gram59_right := by decide +kernel

private theorem box30251_11_gram60_run : box30251_11_gram59_left.bind (run row30251Orientation.signs 0 0x0) = box30251_11_gram59_left :=
  run_from_zero row30251Orientation.signs 0 box30251_11_gram59_left

private def box30251_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram59_left 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box30251_11_gram60_left : Option (Grid 12) := box30251_11_gram60_leftRows.map Grid.ofRows
private theorem box30251_11_gram60_left_eq : splitChild? row30251Orientation.signs box30251_11_gram59_left 0 0 0 5 (69560036748830) false = box30251_11_gram60_left := by decide +kernel

private def box30251_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram59_left 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box30251_11_gram60_right : Option (Grid 12) := box30251_11_gram60_rightRows.map Grid.ofRows
private theorem box30251_11_gram60_right_eq : splitChild? row30251Orientation.signs box30251_11_gram59_left 0 0 0 5 (69560036748830) true = box30251_11_gram60_right := by decide +kernel

private def box30251_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram60_left.bind (run row30251Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box30251_11_gram61_run0 : Option (Grid 12) := box30251_11_gram61_run0Rows.map Grid.ofRows
private theorem box30251_11_gram61_run0_eq : (box30251_11_gram60_left.bind (run row30251Orientation.signs 4 0x5021215050212150)) = box30251_11_gram61_run0 := by decide +kernel

private theorem box30251_11_gram61_run : box30251_11_gram60_left.bind (run row30251Orientation.signs 4 0x5021215050212150) = box30251_11_gram61_run0 :=
  box30251_11_gram61_run0_eq

def box30251_11_gram61 : Tree 12 := .close 4 0x5021215050212150
private theorem box30251_11_gram61_checked : box30251_11_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram61_run (by decide +kernel)

private def box30251_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram60_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_11_gram62_run0 : Option (Grid 12) := box30251_11_gram62_run0Rows.map Grid.ofRows
private theorem box30251_11_gram62_run0_eq : (box30251_11_gram60_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_11_gram62_run0 := by decide +kernel

private theorem box30251_11_gram62_run : box30251_11_gram60_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_11_gram62_run0 :=
  box30251_11_gram62_run0_eq

private def box30251_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram62_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram62_left : Option (Grid 12) := box30251_11_gram62_leftRows.map Grid.ofRows
private theorem box30251_11_gram62_left_eq : splitChild? row30251Orientation.signs box30251_11_gram62_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram62_left := by decide +kernel

private def box30251_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram62_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram62_right : Option (Grid 12) := box30251_11_gram62_rightRows.map Grid.ofRows
private theorem box30251_11_gram62_right_eq : splitChild? row30251Orientation.signs box30251_11_gram62_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram62_right := by decide +kernel

private def box30251_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram62_left.bind (run row30251Orientation.signs 12 0x6032321031a5a051a120a051a12076b8a083a85387538053))).map Grid.toRows)
private def box30251_11_gram63_run0 : Option (Grid 12) := box30251_11_gram63_run0Rows.map Grid.ofRows
private theorem box30251_11_gram63_run0_eq : (box30251_11_gram62_left.bind (run row30251Orientation.signs 12 0x6032321031a5a051a120a051a12076b8a083a85387538053)) = box30251_11_gram63_run0 := by decide +kernel

private theorem box30251_11_gram63_run : box30251_11_gram62_left.bind (run row30251Orientation.signs 12 0x6032321031a5a051a120a051a12076b8a083a85387538053) = box30251_11_gram63_run0 :=
  box30251_11_gram63_run0_eq

private def box30251_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram63_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box30251_11_gram63_left : Option (Grid 12) := box30251_11_gram63_leftRows.map Grid.ofRows
private theorem box30251_11_gram63_left_eq : splitChild? row30251Orientation.signs box30251_11_gram63_run0 0 0 3 10 (-94017899261327) false = box30251_11_gram63_left := by decide +kernel

private def box30251_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram63_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box30251_11_gram63_right : Option (Grid 12) := box30251_11_gram63_rightRows.map Grid.ofRows
private theorem box30251_11_gram63_right_eq : splitChild? row30251Orientation.signs box30251_11_gram63_run0 0 0 3 10 (-94017899261327) true = box30251_11_gram63_right := by decide +kernel

private def box30251_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram63_left.bind (run row30251Orientation.signs 5 0xa0838073a06287a3a673))).map Grid.toRows)
private def box30251_11_gram64_run0 : Option (Grid 12) := box30251_11_gram64_run0Rows.map Grid.ofRows
private theorem box30251_11_gram64_run0_eq : (box30251_11_gram63_left.bind (run row30251Orientation.signs 5 0xa0838073a06287a3a673)) = box30251_11_gram64_run0 := by decide +kernel

private theorem box30251_11_gram64_run : box30251_11_gram63_left.bind (run row30251Orientation.signs 5 0xa0838073a06287a3a673) = box30251_11_gram64_run0 :=
  box30251_11_gram64_run0_eq

def box30251_11_gram64 : Tree 12 := .close 5 0xa0838073a06287a3a673
private theorem box30251_11_gram64_checked : box30251_11_gram64.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram64_run (by decide +kernel)

private def box30251_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram63_right.bind (run row30251Orientation.signs 7 0xa630a620a08787a380a3a673a853))).map Grid.toRows)
private def box30251_11_gram65_run0 : Option (Grid 12) := box30251_11_gram65_run0Rows.map Grid.ofRows
private theorem box30251_11_gram65_run0_eq : (box30251_11_gram63_right.bind (run row30251Orientation.signs 7 0xa630a620a08787a380a3a673a853)) = box30251_11_gram65_run0 := by decide +kernel

private theorem box30251_11_gram65_run : box30251_11_gram63_right.bind (run row30251Orientation.signs 7 0xa630a620a08787a380a3a673a853) = box30251_11_gram65_run0 :=
  box30251_11_gram65_run0_eq

def box30251_11_gram65 : Tree 12 := .close 7 0xa630a620a08787a380a3a673a853
private theorem box30251_11_gram65_checked : box30251_11_gram65.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram65_run (by decide +kernel)

def box30251_11_gram63 : Tree 12 := .split 12 0x6032321031a5a051a120a051a12076b8a083a85387538053 3 10 (-94017899261327) box30251_11_gram64 box30251_11_gram65
private theorem box30251_11_gram63_checked : box30251_11_gram63.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram63_run box30251_11_gram63_left_eq box30251_11_gram63_right_eq box30251_11_gram64_checked box30251_11_gram65_checked

private def box30251_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram62_right.bind (run row30251Orientation.signs 18 0x603232a0a0626032321031a56052a120a6736573a051a12076b875a3a083a85387538053))).map Grid.toRows)
private def box30251_11_gram66_run0 : Option (Grid 12) := box30251_11_gram66_run0Rows.map Grid.ofRows
private theorem box30251_11_gram66_run0_eq : (box30251_11_gram62_right.bind (run row30251Orientation.signs 18 0x603232a0a0626032321031a56052a120a6736573a051a12076b875a3a083a85387538053)) = box30251_11_gram66_run0 := by decide +kernel

private theorem box30251_11_gram66_run : box30251_11_gram62_right.bind (run row30251Orientation.signs 18 0x603232a0a0626032321031a56052a120a6736573a051a12076b875a3a083a85387538053) = box30251_11_gram66_run0 :=
  box30251_11_gram66_run0_eq

def box30251_11_gram66 : Tree 12 := .close 18 0x603232a0a0626032321031a56052a120a6736573a051a12076b875a3a083a85387538053
private theorem box30251_11_gram66_checked : box30251_11_gram66.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram66_run (by decide +kernel)

def box30251_11_gram62 : Tree 12 := .split 1 0x2150 3 5 (-48336613357175) box30251_11_gram63 box30251_11_gram66
private theorem box30251_11_gram62_checked : box30251_11_gram62.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram62_run box30251_11_gram62_left_eq box30251_11_gram62_right_eq box30251_11_gram63_checked box30251_11_gram66_checked

def box30251_11_gram60 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box30251_11_gram61 box30251_11_gram62
private theorem box30251_11_gram60_checked : box30251_11_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram60_run box30251_11_gram60_left_eq box30251_11_gram60_right_eq box30251_11_gram61_checked box30251_11_gram62_checked

private def box30251_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram59_right.bind (run row30251Orientation.signs 11 0x6053503250616531326061306032321031a5a120a073))).map Grid.toRows)
private def box30251_11_gram67_run0 : Option (Grid 12) := box30251_11_gram67_run0Rows.map Grid.ofRows
private theorem box30251_11_gram67_run0_eq : (box30251_11_gram59_right.bind (run row30251Orientation.signs 11 0x6053503250616531326061306032321031a5a120a073)) = box30251_11_gram67_run0 := by decide +kernel

private theorem box30251_11_gram67_run : box30251_11_gram59_right.bind (run row30251Orientation.signs 11 0x6053503250616531326061306032321031a5a120a073) = box30251_11_gram67_run0 :=
  box30251_11_gram67_run0_eq

def box30251_11_gram67 : Tree 12 := .close 11 0x6053503250616531326061306032321031a5a120a073
private theorem box30251_11_gram67_checked : box30251_11_gram67.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram67_run (by decide +kernel)

def box30251_11_gram59 : Tree 12 := .split 1 0x3180 3 10 (-71177256309251) box30251_11_gram60 box30251_11_gram67
private theorem box30251_11_gram59_checked : box30251_11_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram59_run box30251_11_gram59_left_eq box30251_11_gram59_right_eq box30251_11_gram60_checked box30251_11_gram67_checked

def box30251_11_gram49 : Tree 12 := .split 2 0xa0522150 3 5 (-71177256309251) box30251_11_gram50 box30251_11_gram59
private theorem box30251_11_gram49_checked : box30251_11_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram49_run box30251_11_gram49_left_eq box30251_11_gram49_right_eq box30251_11_gram50_checked box30251_11_gram59_checked

private def box30251_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram48_right.bind (run row30251Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30251_11_gram68_run0 : Option (Grid 12) := box30251_11_gram68_run0Rows.map Grid.ofRows
private theorem box30251_11_gram68_run0_eq : (box30251_11_gram48_right.bind (run row30251Orientation.signs 1 0x6052)) = box30251_11_gram68_run0 := by decide +kernel

private theorem box30251_11_gram68_run : box30251_11_gram48_right.bind (run row30251Orientation.signs 1 0x6052) = box30251_11_gram68_run0 :=
  box30251_11_gram68_run0_eq

private def box30251_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram68_run0 0 0 3 5 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram68_left : Option (Grid 12) := box30251_11_gram68_leftRows.map Grid.ofRows
private theorem box30251_11_gram68_left_eq : splitChild? row30251Orientation.signs box30251_11_gram68_run0 0 0 3 5 (-71177256309251) false = box30251_11_gram68_left := by decide +kernel

private def box30251_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram68_run0 0 0 3 5 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram68_right : Option (Grid 12) := box30251_11_gram68_rightRows.map Grid.ofRows
private theorem box30251_11_gram68_right_eq : splitChild? row30251Orientation.signs box30251_11_gram68_run0 0 0 3 5 (-71177256309251) true = box30251_11_gram68_right := by decide +kernel

private def box30251_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram68_left.bind (run row30251Orientation.signs 32 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186a063a051a850a630a620a063a182a852a051a620612080a58265a182a852a652a0513250215065208265a1825062652082a55063a853a65361532153a0536053))).map Grid.toRows)
private def box30251_11_gram69_run0 : Option (Grid 12) := box30251_11_gram69_run0Rows.map Grid.ofRows
private theorem box30251_11_gram69_run0_eq : (box30251_11_gram68_left.bind (run row30251Orientation.signs 32 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186a063a051a850a630a620a063a182a852a051a620612080a58265a182a852a652a0513250215065208265a1825062652082a55063a853a65361532153a0536053)) = box30251_11_gram69_run0 := by decide +kernel

private def box30251_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram69_run0.bind (run row30251Orientation.signs 32 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186))).map Grid.toRows)
private def box30251_11_gram69_run32 : Option (Grid 12) := box30251_11_gram69_run32Rows.map Grid.ofRows
private theorem box30251_11_gram69_run32_eq : (box30251_11_gram69_run0.bind (run row30251Orientation.signs 32 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186)) = box30251_11_gram69_run32 := by decide +kernel

private def box30251_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram69_run32.bind (run row30251Orientation.signs 6 0xa6737680a3608730a630a320))).map Grid.toRows)
private def box30251_11_gram69_run64 : Option (Grid 12) := box30251_11_gram69_run64Rows.map Grid.ofRows
private theorem box30251_11_gram69_run64_eq : (box30251_11_gram69_run32.bind (run row30251Orientation.signs 6 0xa6737680a3608730a630a320)) = box30251_11_gram69_run64 := by decide +kernel

private theorem box30251_11_gram69_run : box30251_11_gram68_left.bind (run row30251Orientation.signs 70 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186a063a051a850a630a620a063a182a852a051a620612080a58265a182a852a652a0513250215065208265a1825062652082a55063a853a65361532153a0536053) = box30251_11_gram69_run64 :=
  run_from_eq row30251Orientation.signs 32 38 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186a063a051a850a630a620a063a182a852a051a620612080a58265a182a852a652a0513250215065208265a1825062652082a55063a853a65361532153a0536053 box30251_11_gram69_run0_eq (run_from_eq row30251Orientation.signs 32 6 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186 box30251_11_gram69_run32_eq (box30251_11_gram69_run64_eq))

def box30251_11_gram69 : Tree 12 := .close 70 0xa6737680a3608730a630a320a673a0636032a05132a076803260a350a18680a5a673a0637063a85350626032a05132a076803260a3506520a18680a550626032a05132a0a8508730a630a186a063a051a850a630a620a063a182a852a051a620612080a58265a182a852a652a0513250215065208265a1825062652082a55063a853a65361532153a0536053
private theorem box30251_11_gram69_checked : box30251_11_gram69.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram69_run (by decide +kernel)

private def box30251_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram68_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053))).map Grid.toRows)
private def box30251_11_gram70_run0 : Option (Grid 12) := box30251_11_gram70_run0Rows.map Grid.ofRows
private theorem box30251_11_gram70_run0_eq : (box30251_11_gram68_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053)) = box30251_11_gram70_run0 := by decide +kernel

private theorem box30251_11_gram70_run : box30251_11_gram68_right.bind (run row30251Orientation.signs 5 0x318076b8875380536053) = box30251_11_gram70_run0 :=
  box30251_11_gram70_run0_eq

private def box30251_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram70_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box30251_11_gram70_left : Option (Grid 12) := box30251_11_gram70_leftRows.map Grid.ofRows
private theorem box30251_11_gram70_left_eq : splitChild? row30251Orientation.signs box30251_11_gram70_run0 0 0 3 10 (-71177256309251) false = box30251_11_gram70_left := by decide +kernel

private def box30251_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram70_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box30251_11_gram70_right : Option (Grid 12) := box30251_11_gram70_rightRows.map Grid.ofRows
private theorem box30251_11_gram70_right_eq : splitChild? row30251Orientation.signs box30251_11_gram70_run0 0 0 3 10 (-71177256309251) true = box30251_11_gram70_right := by decide +kernel

private def box30251_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram70_left.bind (run row30251Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box30251_11_gram71_run0 : Option (Grid 12) := box30251_11_gram71_run0Rows.map Grid.ofRows
private theorem box30251_11_gram71_run0_eq : (box30251_11_gram70_left.bind (run row30251Orientation.signs 2 0x75a3a673)) = box30251_11_gram71_run0 := by decide +kernel

private theorem box30251_11_gram71_run : box30251_11_gram70_left.bind (run row30251Orientation.signs 2 0x75a3a673) = box30251_11_gram71_run0 :=
  box30251_11_gram71_run0_eq

private def box30251_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram71_run0 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box30251_11_gram71_left : Option (Grid 12) := box30251_11_gram71_leftRows.map Grid.ofRows
private theorem box30251_11_gram71_left_eq : splitChild? row30251Orientation.signs box30251_11_gram71_run0 0 0 0 5 (157688169436294) false = box30251_11_gram71_left := by decide +kernel

private def box30251_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram71_run0 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box30251_11_gram71_right : Option (Grid 12) := box30251_11_gram71_rightRows.map Grid.ofRows
private theorem box30251_11_gram71_right_eq : splitChild? row30251Orientation.signs box30251_11_gram71_run0 0 0 0 5 (157688169436294) true = box30251_11_gram71_right := by decide +kernel

private def box30251_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram71_left.bind (run row30251Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30251_11_gram72_run0 : Option (Grid 12) := box30251_11_gram72_run0Rows.map Grid.ofRows
private theorem box30251_11_gram72_run0_eq : (box30251_11_gram71_left.bind (run row30251Orientation.signs 2 0x61202150)) = box30251_11_gram72_run0 := by decide +kernel

private theorem box30251_11_gram72_run : box30251_11_gram71_left.bind (run row30251Orientation.signs 2 0x61202150) = box30251_11_gram72_run0 :=
  box30251_11_gram72_run0_eq

private def box30251_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram72_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30251_11_gram72_left : Option (Grid 12) := box30251_11_gram72_leftRows.map Grid.ofRows
private theorem box30251_11_gram72_left_eq : splitChild? row30251Orientation.signs box30251_11_gram72_run0 0 0 3 5 (-48336613357175) false = box30251_11_gram72_left := by decide +kernel

private def box30251_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram72_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30251_11_gram72_right : Option (Grid 12) := box30251_11_gram72_rightRows.map Grid.ofRows
private theorem box30251_11_gram72_right_eq : splitChild? row30251Orientation.signs box30251_11_gram72_run0 0 0 3 5 (-48336613357175) true = box30251_11_gram72_right := by decide +kernel

private def box30251_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram72_left.bind (run row30251Orientation.signs 18 0x813080a731a570638753a182a062a0517680a18682a575a3a083a8538753615380536053))).map Grid.toRows)
private def box30251_11_gram73_run0 : Option (Grid 12) := box30251_11_gram73_run0Rows.map Grid.ofRows
private theorem box30251_11_gram73_run0_eq : (box30251_11_gram72_left.bind (run row30251Orientation.signs 18 0x813080a731a570638753a182a062a0517680a18682a575a3a083a8538753615380536053)) = box30251_11_gram73_run0 := by decide +kernel

private theorem box30251_11_gram73_run : box30251_11_gram72_left.bind (run row30251Orientation.signs 18 0x813080a731a570638753a182a062a0517680a18682a575a3a083a8538753615380536053) = box30251_11_gram73_run0 :=
  box30251_11_gram73_run0_eq

def box30251_11_gram73 : Tree 12 := .close 18 0x813080a731a570638753a182a062a0517680a18682a575a3a083a8538753615380536053
private theorem box30251_11_gram73_checked : box30251_11_gram73.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram73_run (by decide +kernel)

private def box30251_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram72_right.bind (run row30251Orientation.signs 18 0xa083806360a2a062a051a0838063506360536052a184a6736573768084a575a3a8538053))).map Grid.toRows)
private def box30251_11_gram74_run0 : Option (Grid 12) := box30251_11_gram74_run0Rows.map Grid.ofRows
private theorem box30251_11_gram74_run0_eq : (box30251_11_gram72_right.bind (run row30251Orientation.signs 18 0xa083806360a2a062a051a0838063506360536052a184a6736573768084a575a3a8538053)) = box30251_11_gram74_run0 := by decide +kernel

private theorem box30251_11_gram74_run : box30251_11_gram72_right.bind (run row30251Orientation.signs 18 0xa083806360a2a062a051a0838063506360536052a184a6736573768084a575a3a8538053) = box30251_11_gram74_run0 :=
  box30251_11_gram74_run0_eq

def box30251_11_gram74 : Tree 12 := .close 18 0xa083806360a2a062a051a0838063506360536052a184a6736573768084a575a3a8538053
private theorem box30251_11_gram74_checked : box30251_11_gram74.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram74_run (by decide +kernel)

def box30251_11_gram72 : Tree 12 := .split 2 0x61202150 3 5 (-48336613357175) box30251_11_gram73 box30251_11_gram74
private theorem box30251_11_gram72_checked : box30251_11_gram72.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram72_run box30251_11_gram72_left_eq box30251_11_gram72_right_eq box30251_11_gram73_checked box30251_11_gram74_checked

private def box30251_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_11_gram75_run0 : Option (Grid 12) := box30251_11_gram75_run0Rows.map Grid.ofRows
private theorem box30251_11_gram75_run0_eq : (box30251_11_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_11_gram75_run0 := by decide +kernel

private theorem box30251_11_gram75_run : box30251_11_gram71_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_11_gram75_run0 :=
  box30251_11_gram75_run0_eq

def box30251_11_gram75 : Tree 12 := .close 3 0x108580636052
private theorem box30251_11_gram75_checked : box30251_11_gram75.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram75_run (by decide +kernel)

def box30251_11_gram71 : Tree 12 := .split 2 0x75a3a673 0 5 (157688169436294) box30251_11_gram72 box30251_11_gram75
private theorem box30251_11_gram71_checked : box30251_11_gram71.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box30251_11_gram71_run box30251_11_gram71_left_eq box30251_11_gram71_right_eq box30251_11_gram72_checked box30251_11_gram75_checked

private def box30251_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853))).map Grid.toRows)
private def box30251_11_gram76_run0 : Option (Grid 12) := box30251_11_gram76_run0Rows.map Grid.ofRows
private theorem box30251_11_gram76_run0_eq : (box30251_11_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853)) = box30251_11_gram76_run0 := by decide +kernel

private theorem box30251_11_gram76_run : box30251_11_gram70_right.bind (run row30251Orientation.signs 3 0xa673a073a853) = box30251_11_gram76_run0 :=
  box30251_11_gram76_run0_eq

private def box30251_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram76_run0 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box30251_11_gram76_left : Option (Grid 12) := box30251_11_gram76_leftRows.map Grid.ofRows
private theorem box30251_11_gram76_left_eq : splitChild? row30251Orientation.signs box30251_11_gram76_run0 0 0 0 5 (157688169436294) false = box30251_11_gram76_left := by decide +kernel

private def box30251_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_11_gram76_run0 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box30251_11_gram76_right : Option (Grid 12) := box30251_11_gram76_rightRows.map Grid.ofRows
private theorem box30251_11_gram76_right_eq : splitChild? row30251Orientation.signs box30251_11_gram76_run0 0 0 0 5 (157688169436294) true = box30251_11_gram76_right := by decide +kernel

private def box30251_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram76_left.bind (run row30251Orientation.signs 15 0xa360a63060a3a063a652a0516520a132603232a0a051321031a5a1822150))).map Grid.toRows)
private def box30251_11_gram77_run0 : Option (Grid 12) := box30251_11_gram77_run0Rows.map Grid.ofRows
private theorem box30251_11_gram77_run0_eq : (box30251_11_gram76_left.bind (run row30251Orientation.signs 15 0xa360a63060a3a063a652a0516520a132603232a0a051321031a5a1822150)) = box30251_11_gram77_run0 := by decide +kernel

private theorem box30251_11_gram77_run : box30251_11_gram76_left.bind (run row30251Orientation.signs 15 0xa360a63060a3a063a652a0516520a132603232a0a051321031a5a1822150) = box30251_11_gram77_run0 :=
  box30251_11_gram77_run0_eq

def box30251_11_gram77 : Tree 12 := .close 15 0xa360a63060a3a063a652a0516520a132603232a0a051321031a5a1822150
private theorem box30251_11_gram77_checked : box30251_11_gram77.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box30251_11_gram77_run (by decide +kernel)

private def box30251_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_11_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052))).map Grid.toRows)
private def box30251_11_gram78_run0 : Option (Grid 12) := box30251_11_gram78_run0Rows.map Grid.ofRows
private theorem box30251_11_gram78_run0_eq : (box30251_11_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052)) = box30251_11_gram78_run0 := by decide +kernel

private theorem box30251_11_gram78_run : box30251_11_gram76_right.bind (run row30251Orientation.signs 3 0x108580636052) = box30251_11_gram78_run0 :=
  box30251_11_gram78_run0_eq

def box30251_11_gram78 : Tree 12 := .close 3 0x108580636052
private theorem box30251_11_gram78_checked : box30251_11_gram78.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box30251_11_gram78_run (by decide +kernel)

def box30251_11_gram76 : Tree 12 := .split 3 0xa673a073a853 0 5 (157688169436294) box30251_11_gram77 box30251_11_gram78
private theorem box30251_11_gram76_checked : box30251_11_gram76.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram76_run box30251_11_gram76_left_eq box30251_11_gram76_right_eq box30251_11_gram77_checked box30251_11_gram78_checked

def box30251_11_gram70 : Tree 12 := .split 5 0x318076b8875380536053 3 10 (-71177256309251) box30251_11_gram71 box30251_11_gram76
private theorem box30251_11_gram70_checked : box30251_11_gram70.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram70_run box30251_11_gram70_left_eq box30251_11_gram70_right_eq box30251_11_gram71_checked box30251_11_gram76_checked

def box30251_11_gram68 : Tree 12 := .split 1 0x6052 3 5 (-71177256309251) box30251_11_gram69 box30251_11_gram70
private theorem box30251_11_gram68_checked : box30251_11_gram68.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram68_run box30251_11_gram68_left_eq box30251_11_gram68_right_eq box30251_11_gram69_checked box30251_11_gram70_checked

def box30251_11_gram48 : Tree 12 := .split 1 0xa073 0 5 (113624103092562) box30251_11_gram49 box30251_11_gram68
private theorem box30251_11_gram48_checked : box30251_11_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram48_run box30251_11_gram48_left_eq box30251_11_gram48_right_eq box30251_11_gram49_checked box30251_11_gram68_checked

def box30251_11_gram6 : Tree 12 := .split 0 0x0 3 10 (-116858542213403) box30251_11_gram7 box30251_11_gram48
private theorem box30251_11_gram6_checked : box30251_11_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30251_11_gram6_run box30251_11_gram6_left_eq box30251_11_gram6_right_eq box30251_11_gram7_checked box30251_11_gram48_checked

def box30251_11_gram0 : Tree 12 := .split 5 0xa652658276b882656582 3 5 (-116858542213403) box30251_11_gram1 box30251_11_gram6
private theorem box30251_11_gram0_checked : box30251_11_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_11_start = true :=
  Tree.checkToFrom_split_eq box30251_11_gram0_run box30251_11_gram0_left_eq box30251_11_gram0_right_eq box30251_11_gram1_checked box30251_11_gram6_checked

def box30251_11 : CoherenceTree 12 := .box box30251_11_gram0

theorem box30251_11_checked : box30251_11.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30251_11_gram0)
    box30251_11_start_eq box30251_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
