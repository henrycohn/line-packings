module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram0_right.bind (run row30493Orientation.signs 2 0x98322130))).map Grid.toRows)
private def box30493_2_gram104_run0 : Option (Grid 12) := box30493_2_gram104_run0Rows.map Grid.ofRows
private theorem box30493_2_gram104_run0_eq : (box30493_2_gram0_right.bind (run row30493Orientation.signs 2 0x98322130)) = box30493_2_gram104_run0 := by decide +kernel

private theorem box30493_2_gram104_run : box30493_2_gram0_right.bind (run row30493Orientation.signs 2 0x98322130) = box30493_2_gram104_run0 :=
  box30493_2_gram104_run0_eq

private def box30493_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram104_run0 0 0 3 5 (-82005977891478) false).map Grid.toRows)
private def box30493_2_gram104_left : Option (Grid 12) := box30493_2_gram104_leftRows.map Grid.ofRows
private theorem box30493_2_gram104_left_eq : splitChild? row30493Orientation.signs box30493_2_gram104_run0 0 0 3 5 (-82005977891478) false = box30493_2_gram104_left := by decide +kernel

private def box30493_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram104_run0 0 0 3 5 (-82005977891478) true).map Grid.toRows)
private def box30493_2_gram104_right : Option (Grid 12) := box30493_2_gram104_rightRows.map Grid.ofRows
private theorem box30493_2_gram104_right_eq : splitChild? row30493Orientation.signs box30493_2_gram104_run0 0 0 3 5 (-82005977891478) true = box30493_2_gram104_right := by decide +kernel

private def box30493_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram104_left.bind (run row30493Orientation.signs 15 0x5496b36031206410b075b072703232515031403181203120326521539532))).map Grid.toRows)
private def box30493_2_gram105_run0 : Option (Grid 12) := box30493_2_gram105_run0Rows.map Grid.ofRows
private theorem box30493_2_gram105_run0_eq : (box30493_2_gram104_left.bind (run row30493Orientation.signs 15 0x5496b36031206410b075b072703232515031403181203120326521539532)) = box30493_2_gram105_run0 := by decide +kernel

private theorem box30493_2_gram105_run : box30493_2_gram104_left.bind (run row30493Orientation.signs 15 0x5496b36031206410b075b072703232515031403181203120326521539532) = box30493_2_gram105_run0 :=
  box30493_2_gram105_run0_eq

private def box30493_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram105_run0 0 0 3 5 (-109100290299584) false).map Grid.toRows)
private def box30493_2_gram105_left : Option (Grid 12) := box30493_2_gram105_leftRows.map Grid.ofRows
private theorem box30493_2_gram105_left_eq : splitChild? row30493Orientation.signs box30493_2_gram105_run0 0 0 3 5 (-109100290299584) false = box30493_2_gram105_left := by decide +kernel

private def box30493_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram105_run0 0 0 3 5 (-109100290299584) true).map Grid.toRows)
private def box30493_2_gram105_right : Option (Grid 12) := box30493_2_gram105_rightRows.map Grid.ofRows
private theorem box30493_2_gram105_right_eq : splitChild? row30493Orientation.signs box30493_2_gram105_run0 0 0 3 5 (-109100290299584) true = box30493_2_gram105_right := by decide +kernel

private def box30493_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram105_left.bind (run row30493Orientation.signs 1 0x3251))).map Grid.toRows)
private def box30493_2_gram106_run0 : Option (Grid 12) := box30493_2_gram106_run0Rows.map Grid.ofRows
private theorem box30493_2_gram106_run0_eq : (box30493_2_gram105_left.bind (run row30493Orientation.signs 1 0x3251)) = box30493_2_gram106_run0 := by decide +kernel

private theorem box30493_2_gram106_run : box30493_2_gram105_left.bind (run row30493Orientation.signs 1 0x3251) = box30493_2_gram106_run0 :=
  box30493_2_gram106_run0_eq

def box30493_2_gram106 : Tree 12 := .close 1 0x3251
private theorem box30493_2_gram106_checked : box30493_2_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram106_run (by decide +kernel)

private def box30493_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram105_right.bind (run row30493Orientation.signs 32 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431423184bab475b853749243927450b375b17575627631543142314031742171204310421081534392876263527032503276314231713031203265865371536352))).map Grid.toRows)
private def box30493_2_gram107_run0 : Option (Grid 12) := box30493_2_gram107_run0Rows.map Grid.ofRows
private theorem box30493_2_gram107_run0_eq : (box30493_2_gram105_right.bind (run row30493Orientation.signs 32 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431423184bab475b853749243927450b375b17575627631543142314031742171204310421081534392876263527032503276314231713031203265865371536352)) = box30493_2_gram107_run0 := by decide +kernel

private def box30493_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram107_run0.bind (run row30493Orientation.signs 32 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431))).map Grid.toRows)
private def box30493_2_gram107_run32 : Option (Grid 12) := box30493_2_gram107_run32Rows.map Grid.ofRows
private theorem box30493_2_gram107_run32_eq : (box30493_2_gram107_run0.bind (run row30493Orientation.signs 32 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431)) = box30493_2_gram107_run32 := by decide +kernel

private def box30493_2_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram107_run32.bind (run row30493Orientation.signs 23 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b431))).map Grid.toRows)
private def box30493_2_gram107_run64 : Option (Grid 12) := box30493_2_gram107_run64Rows.map Grid.ofRows
private theorem box30493_2_gram107_run64_eq : (box30493_2_gram107_run32.bind (run row30493Orientation.signs 23 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b431)) = box30493_2_gram107_run64 := by decide +kernel

private theorem box30493_2_gram107_run : box30493_2_gram105_right.bind (run row30493Orientation.signs 87 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431423184bab475b853749243927450b375b17575627631543142314031742171204310421081534392876263527032503276314231713031203265865371536352) = box30493_2_gram107_run64 :=
  run_from_eq row30493Orientation.signs 32 55 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431423184bab475b853749243927450b375b17575627631543142314031742171204310421081534392876263527032503276314231713031203265865371536352 box30493_2_gram107_run0_eq (run_from_eq row30493Orientation.signs 32 23 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431 box30493_2_gram107_run32_eq (box30493_2_gram107_run64_eq))

def box30493_2_gram107 : Tree 12 := .close 87 0x653263b1b371716071b5b1a4b1636072756276b1b3717631b431a1b771b5b1a4a184a783b163a3b1b371b361b43184ba71b5b1a4a184b163b8538753b371b36184ba71b5b1a4a184b853b37184bab475b1a4a184b163b8537492b3715431423184bab475b1a4a184749243925431423184bab475b853749243927450b375b17575627631543142314031742171204310421081534392876263527032503276314231713031203265865371536352
private theorem box30493_2_gram107_checked : box30493_2_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram107_run (by decide +kernel)

def box30493_2_gram105 : Tree 12 := .split 15 0x5496b36031206410b075b072703232515031403181203120326521539532 3 5 (-109100290299584) box30493_2_gram106 box30493_2_gram107
private theorem box30493_2_gram105_checked : box30493_2_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram105_run box30493_2_gram105_left_eq box30493_2_gram105_right_eq box30493_2_gram106_checked box30493_2_gram107_checked

private def box30493_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
private def box30493_2_gram108_run0 : Option (Grid 12) := box30493_2_gram108_run0Rows.map Grid.ofRows
private theorem box30493_2_gram108_run0_eq : (box30493_2_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_2_gram108_run0 := by decide +kernel

private theorem box30493_2_gram108_run : box30493_2_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_2_gram108_run0 :=
  box30493_2_gram108_run0_eq

private def box30493_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram108_run0 0 0 2 3 (146895374838898) false).map Grid.toRows)
private def box30493_2_gram108_left : Option (Grid 12) := box30493_2_gram108_leftRows.map Grid.ofRows
private theorem box30493_2_gram108_left_eq : splitChild? row30493Orientation.signs box30493_2_gram108_run0 0 0 2 3 (146895374838898) false = box30493_2_gram108_left := by decide +kernel

private def box30493_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram108_run0 0 0 2 3 (146895374838898) true).map Grid.toRows)
private def box30493_2_gram108_right : Option (Grid 12) := box30493_2_gram108_rightRows.map Grid.ofRows
private theorem box30493_2_gram108_right_eq : splitChild? row30493Orientation.signs box30493_2_gram108_run0 0 0 2 3 (146895374838898) true = box30493_2_gram108_right := by decide +kernel

private def box30493_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram108_left.bind (run row30493Orientation.signs 2 0xb0727032))).map Grid.toRows)
private def box30493_2_gram109_run0 : Option (Grid 12) := box30493_2_gram109_run0Rows.map Grid.ofRows
private theorem box30493_2_gram109_run0_eq : (box30493_2_gram108_left.bind (run row30493Orientation.signs 2 0xb0727032)) = box30493_2_gram109_run0 := by decide +kernel

private theorem box30493_2_gram109_run : box30493_2_gram108_left.bind (run row30493Orientation.signs 2 0xb0727032) = box30493_2_gram109_run0 :=
  box30493_2_gram109_run0_eq

private def box30493_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram109_run0 0 0 3 5 (-48879753907682) false).map Grid.toRows)
private def box30493_2_gram109_left : Option (Grid 12) := box30493_2_gram109_leftRows.map Grid.ofRows
private theorem box30493_2_gram109_left_eq : splitChild? row30493Orientation.signs box30493_2_gram109_run0 0 0 3 5 (-48879753907682) false = box30493_2_gram109_left := by decide +kernel

private def box30493_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram109_run0 0 0 3 5 (-48879753907682) true).map Grid.toRows)
private def box30493_2_gram109_right : Option (Grid 12) := box30493_2_gram109_rightRows.map Grid.ofRows
private theorem box30493_2_gram109_right_eq : splitChild? row30493Orientation.signs box30493_2_gram109_run0 0 0 3 5 (-48879753907682) true = box30493_2_gram109_right := by decide +kernel

private def box30493_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram109_left.bind (run row30493Orientation.signs 4 0x4031312071532153))).map Grid.toRows)
private def box30493_2_gram110_run0 : Option (Grid 12) := box30493_2_gram110_run0Rows.map Grid.ofRows
private theorem box30493_2_gram110_run0_eq : (box30493_2_gram109_left.bind (run row30493Orientation.signs 4 0x4031312071532153)) = box30493_2_gram110_run0 := by decide +kernel

private theorem box30493_2_gram110_run : box30493_2_gram109_left.bind (run row30493Orientation.signs 4 0x4031312071532153) = box30493_2_gram110_run0 :=
  box30493_2_gram110_run0_eq

private def box30493_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram110_run0 0 0 2 3 (128610117615248) false).map Grid.toRows)
private def box30493_2_gram110_left : Option (Grid 12) := box30493_2_gram110_leftRows.map Grid.ofRows
private theorem box30493_2_gram110_left_eq : splitChild? row30493Orientation.signs box30493_2_gram110_run0 0 0 2 3 (128610117615248) false = box30493_2_gram110_left := by decide +kernel

private def box30493_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram110_run0 0 0 2 3 (128610117615248) true).map Grid.toRows)
private def box30493_2_gram110_right : Option (Grid 12) := box30493_2_gram110_rightRows.map Grid.ofRows
private theorem box30493_2_gram110_right_eq : splitChild? row30493Orientation.signs box30493_2_gram110_run0 0 0 2 3 (128610117615248) true = box30493_2_gram110_right := by decide +kernel

private def box30493_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram110_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_2_gram111_run0 : Option (Grid 12) := box30493_2_gram111_run0Rows.map Grid.ofRows
private theorem box30493_2_gram111_run0_eq : (box30493_2_gram110_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram111_run0 := by decide +kernel

private theorem box30493_2_gram111_run : box30493_2_gram110_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram111_run0 :=
  box30493_2_gram111_run0_eq

private def box30493_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram111_run0 0 0 3 5 (-65442865899580) false).map Grid.toRows)
private def box30493_2_gram111_left : Option (Grid 12) := box30493_2_gram111_leftRows.map Grid.ofRows
private theorem box30493_2_gram111_left_eq : splitChild? row30493Orientation.signs box30493_2_gram111_run0 0 0 3 5 (-65442865899580) false = box30493_2_gram111_left := by decide +kernel

private def box30493_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram111_run0 0 0 3 5 (-65442865899580) true).map Grid.toRows)
private def box30493_2_gram111_right : Option (Grid 12) := box30493_2_gram111_rightRows.map Grid.ofRows
private theorem box30493_2_gram111_right_eq : splitChild? row30493Orientation.signs box30493_2_gram111_run0 0 0 3 5 (-65442865899580) true = box30493_2_gram111_right := by decide +kernel

private def box30493_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram111_left.bind (run row30493Orientation.signs 12 0x6410431081536153403181603120b8538653215363529532))).map Grid.toRows)
private def box30493_2_gram112_run0 : Option (Grid 12) := box30493_2_gram112_run0Rows.map Grid.ofRows
private theorem box30493_2_gram112_run0_eq : (box30493_2_gram111_left.bind (run row30493Orientation.signs 12 0x6410431081536153403181603120b8538653215363529532)) = box30493_2_gram112_run0 := by decide +kernel

private theorem box30493_2_gram112_run : box30493_2_gram111_left.bind (run row30493Orientation.signs 12 0x6410431081536153403181603120b8538653215363529532) = box30493_2_gram112_run0 :=
  box30493_2_gram112_run0_eq

private def box30493_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram112_run0 0 0 2 3 (119467489003423) false).map Grid.toRows)
private def box30493_2_gram112_left : Option (Grid 12) := box30493_2_gram112_leftRows.map Grid.ofRows
private theorem box30493_2_gram112_left_eq : splitChild? row30493Orientation.signs box30493_2_gram112_run0 0 0 2 3 (119467489003423) false = box30493_2_gram112_left := by decide +kernel

private def box30493_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram112_run0 0 0 2 3 (119467489003423) true).map Grid.toRows)
private def box30493_2_gram112_right : Option (Grid 12) := box30493_2_gram112_rightRows.map Grid.ofRows
private theorem box30493_2_gram112_right_eq : splitChild? row30493Orientation.signs box30493_2_gram112_run0 0 0 2 3 (119467489003423) true = box30493_2_gram112_right := by decide +kernel

private def box30493_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram112_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a1b3a783b8538753a3b1b5318720b410b1a4a1b3b431b1a4b496a185a5b36410a3b8b953b853b1536052503295717120b375b075507375327032))).map Grid.toRows)
private def box30493_2_gram113_run0 : Option (Grid 12) := box30493_2_gram113_run0Rows.map Grid.ofRows
private theorem box30493_2_gram113_run0_eq : (box30493_2_gram112_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a1b3a783b8538753a3b1b5318720b410b1a4a1b3b431b1a4b496a185a5b36410a3b8b953b853b1536052503295717120b375b075507375327032)) = box30493_2_gram113_run0 := by decide +kernel

private def box30493_2_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram113_run0.bind (run row30493Orientation.signs 2 0x821081ba))).map Grid.toRows)
private def box30493_2_gram113_run32 : Option (Grid 12) := box30493_2_gram113_run32Rows.map Grid.ofRows
private theorem box30493_2_gram113_run32_eq : (box30493_2_gram113_run0.bind (run row30493Orientation.signs 2 0x821081ba)) = box30493_2_gram113_run32 := by decide +kernel

private theorem box30493_2_gram113_run : box30493_2_gram112_left.bind (run row30493Orientation.signs 34 0x821081baa1b771b5b1a4a1b3a783b8538753a3b1b5318720b410b1a4a1b3b431b1a4b496a185a5b36410a3b8b953b853b1536052503295717120b375b075507375327032) = box30493_2_gram113_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x821081baa1b771b5b1a4a1b3a783b8538753a3b1b5318720b410b1a4a1b3b431b1a4b496a185a5b36410a3b8b953b853b1536052503295717120b375b075507375327032 box30493_2_gram113_run0_eq (box30493_2_gram113_run32_eq)

def box30493_2_gram113 : Tree 12 := .close 34 0x821081baa1b771b5b1a4a1b3a783b8538753a3b1b5318720b410b1a4a1b3b431b1a4b496a185a5b36410a3b8b953b853b1536052503295717120b375b075507375327032
private theorem box30493_2_gram113_checked : box30493_2_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram112_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram113_run (by decide +kernel)

private def box30493_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram112_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b41040b5b375b075b1a4a154a5b3b163756250617631b4315431b4504310a3b843b5b375b075b163b1536153756276315431712031204310549661532153635295327032503221303120))).map Grid.toRows)
private def box30493_2_gram114_run0 : Option (Grid 12) := box30493_2_gram114_run0Rows.map Grid.ofRows
private theorem box30493_2_gram114_run0_eq : (box30493_2_gram112_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b41040b5b375b075b1a4a154a5b3b163756250617631b4315431b4504310a3b843b5b375b075b163b1536153756276315431712031204310549661532153635295327032503221303120)) = box30493_2_gram114_run0 := by decide +kernel

private def box30493_2_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram114_run0.bind (run row30493Orientation.signs 8 0xb1a4a1b3b163b41040b5b375b075b1a4))).map Grid.toRows)
private def box30493_2_gram114_run32 : Option (Grid 12) := box30493_2_gram114_run32Rows.map Grid.ofRows
private theorem box30493_2_gram114_run32_eq : (box30493_2_gram114_run0.bind (run row30493Orientation.signs 8 0xb1a4a1b3b163b41040b5b375b075b1a4)) = box30493_2_gram114_run32 := by decide +kernel

private theorem box30493_2_gram114_run : box30493_2_gram112_right.bind (run row30493Orientation.signs 40 0xb1a4a1b3b163b41040b5b375b075b1a4a154a5b3b163756250617631b4315431b4504310a3b843b5b375b075b163b1536153756276315431712031204310549661532153635295327032503221303120) = box30493_2_gram114_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xb1a4a1b3b163b41040b5b375b075b1a4a154a5b3b163756250617631b4315431b4504310a3b843b5b375b075b163b1536153756276315431712031204310549661532153635295327032503221303120 box30493_2_gram114_run0_eq (box30493_2_gram114_run32_eq)

def box30493_2_gram114 : Tree 12 := .close 40 0xb1a4a1b3b163b41040b5b375b075b1a4a154a5b3b163756250617631b4315431b4504310a3b843b5b375b075b163b1536153756276315431712031204310549661532153635295327032503221303120
private theorem box30493_2_gram114_checked : box30493_2_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram112_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram114_run (by decide +kernel)

def box30493_2_gram112 : Tree 12 := .split 12 0x6410431081536153403181603120b8538653215363529532 2 3 (119467489003423) box30493_2_gram113 box30493_2_gram114
private theorem box30493_2_gram112_checked : box30493_2_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram111_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram112_run box30493_2_gram112_left_eq box30493_2_gram112_right_eq box30493_2_gram113_checked box30493_2_gram114_checked

private def box30493_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram111_right.bind (run row30493Orientation.signs 15 0xa185a5b3815381606410a3b887b3b85360525032b3755073865363527532))).map Grid.toRows)
private def box30493_2_gram115_run0 : Option (Grid 12) := box30493_2_gram115_run0Rows.map Grid.ofRows
private theorem box30493_2_gram115_run0_eq : (box30493_2_gram111_right.bind (run row30493Orientation.signs 15 0xa185a5b3815381606410a3b887b3b85360525032b3755073865363527532)) = box30493_2_gram115_run0 := by decide +kernel

private theorem box30493_2_gram115_run : box30493_2_gram111_right.bind (run row30493Orientation.signs 15 0xa185a5b3815381606410a3b887b3b85360525032b3755073865363527532) = box30493_2_gram115_run0 :=
  box30493_2_gram115_run0_eq

private def box30493_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram115_run0 0 0 2 3 (119467489003423) false).map Grid.toRows)
private def box30493_2_gram115_left : Option (Grid 12) := box30493_2_gram115_leftRows.map Grid.ofRows
private theorem box30493_2_gram115_left_eq : splitChild? row30493Orientation.signs box30493_2_gram115_run0 0 0 2 3 (119467489003423) false = box30493_2_gram115_left := by decide +kernel

private def box30493_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram115_run0 0 0 2 3 (119467489003423) true).map Grid.toRows)
private def box30493_2_gram115_right : Option (Grid 12) := box30493_2_gram115_rightRows.map Grid.ofRows
private theorem box30493_2_gram115_right_eq : splitChild? row30493Orientation.signs box30493_2_gram115_run0 0 0 2 3 (119467489003423) true = box30493_2_gram115_right := by decide +kernel

private def box30493_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram115_left.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a783a3b1b480b1a4a1b38073b853b1538492405171204210b496b975b375b075978350739863956387538653825321536352753270325032))).map Grid.toRows)
private def box30493_2_gram116_run0 : Option (Grid 12) := box30493_2_gram116_run0Rows.map Grid.ofRows
private theorem box30493_2_gram116_run0_eq : (box30493_2_gram115_left.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a783a3b1b480b1a4a1b38073b853b1538492405171204210b496b975b375b075978350739863956387538653825321536352753270325032)) = box30493_2_gram116_run0 := by decide +kernel

private theorem box30493_2_gram116_run : box30493_2_gram115_left.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a783a3b1b480b1a4a1b38073b853b1538492405171204210b496b975b375b075978350739863956387538653825321536352753270325032) = box30493_2_gram116_run0 :=
  box30493_2_gram116_run0_eq

def box30493_2_gram116 : Tree 12 := .close 32 0x41baa1b771b5b1a4a783a3b1b480b1a4a1b38073b853b1538492405171204210b496b975b375b075978350739863956387538653825321536352753270325032
private theorem box30493_2_gram116_checked : box30493_2_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram116_run (by decide +kernel)

private def box30493_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram115_right.bind (run row30493Orientation.signs 25 0x731071b531b5b1a4a1b3b43171204310b496b953b1534051953131206410b375615321536352953275327032503240313120))).map Grid.toRows)
private def box30493_2_gram117_run0 : Option (Grid 12) := box30493_2_gram117_run0Rows.map Grid.ofRows
private theorem box30493_2_gram117_run0_eq : (box30493_2_gram115_right.bind (run row30493Orientation.signs 25 0x731071b531b5b1a4a1b3b43171204310b496b953b1534051953131206410b375615321536352953275327032503240313120)) = box30493_2_gram117_run0 := by decide +kernel

private theorem box30493_2_gram117_run : box30493_2_gram115_right.bind (run row30493Orientation.signs 25 0x731071b531b5b1a4a1b3b43171204310b496b953b1534051953131206410b375615321536352953275327032503240313120) = box30493_2_gram117_run0 :=
  box30493_2_gram117_run0_eq

def box30493_2_gram117 : Tree 12 := .close 25 0x731071b531b5b1a4a1b3b43171204310b496b953b1534051953131206410b375615321536352953275327032503240313120
private theorem box30493_2_gram117_checked : box30493_2_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram117_run (by decide +kernel)

def box30493_2_gram115 : Tree 12 := .split 15 0xa185a5b3815381606410a3b887b3b85360525032b3755073865363527532 2 3 (119467489003423) box30493_2_gram116 box30493_2_gram117
private theorem box30493_2_gram115_checked : box30493_2_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram111_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram115_run box30493_2_gram115_left_eq box30493_2_gram115_right_eq box30493_2_gram116_checked box30493_2_gram117_checked

def box30493_2_gram111 : Tree 12 := .split 1 0x7032 3 5 (-65442865899580) box30493_2_gram112 box30493_2_gram115
private theorem box30493_2_gram111_checked : box30493_2_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram110_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram111_run box30493_2_gram111_left_eq box30493_2_gram111_right_eq box30493_2_gram112_checked box30493_2_gram115_checked

private def box30493_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram110_right.bind (run row30493Orientation.signs 32 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b43154314231403143b5b375b075b1a4a184b453849275627631543143104210b15381536153549240317120312042108163b0638653215350726352983286329532703250322130))).map Grid.toRows)
private def box30493_2_gram118_run0 : Option (Grid 12) := box30493_2_gram118_run0Rows.map Grid.ofRows
private theorem box30493_2_gram118_run0_eq : (box30493_2_gram110_right.bind (run row30493Orientation.signs 32 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b43154314231403143b5b375b075b1a4a184b453849275627631543143104210b15381536153549240317120312042108163b0638653215350726352983286329532703250322130)) = box30493_2_gram118_run0 := by decide +kernel

private def box30493_2_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram118_run0.bind (run row30493Orientation.signs 17 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b431543142314031))).map Grid.toRows)
private def box30493_2_gram118_run32 : Option (Grid 12) := box30493_2_gram118_run32Rows.map Grid.ofRows
private theorem box30493_2_gram118_run32_eq : (box30493_2_gram118_run0.bind (run row30493Orientation.signs 17 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b431543142314031)) = box30493_2_gram118_run32 := by decide +kernel

private theorem box30493_2_gram118_run : box30493_2_gram110_right.bind (run row30493Orientation.signs 49 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b43154314231403143b5b375b075b1a4a184b453849275627631543143104210b15381536153549240317120312042108163b0638653215350726352983286329532703250322130) = box30493_2_gram118_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b43154314231403143b5b375b075b1a4a184b453849275627631543143104210b15381536153549240317120312042108163b0638653215350726352983286329532703250322130 box30493_2_gram118_run0_eq (box30493_2_gram118_run32_eq)

def box30493_2_gram118 : Tree 12 := .close 49 0x76b1761071b5b1a4a1b3a3b1a341b41043b5b1a4a184b1538492b43154314231403143b5b375b075b1a4a184b453849275627631543143104210b15381536153549240317120312042108163b0638653215350726352983286329532703250322130
private theorem box30493_2_gram118_checked : box30493_2_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram110_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram118_run (by decide +kernel)

def box30493_2_gram110 : Tree 12 := .split 4 0x4031312071532153 2 3 (128610117615248) box30493_2_gram111 box30493_2_gram118
private theorem box30493_2_gram110_checked : box30493_2_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram109_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram110_run box30493_2_gram110_left_eq box30493_2_gram110_right_eq box30493_2_gram111_checked box30493_2_gram118_checked

private def box30493_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram109_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
private def box30493_2_gram119_run0 : Option (Grid 12) := box30493_2_gram119_run0Rows.map Grid.ofRows
private theorem box30493_2_gram119_run0_eq : (box30493_2_gram109_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_2_gram119_run0 := by decide +kernel

private theorem box30493_2_gram119_run : box30493_2_gram109_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_2_gram119_run0 :=
  box30493_2_gram119_run0_eq

private def box30493_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram119_run0 0 0 2 3 (128610117615248) false).map Grid.toRows)
private def box30493_2_gram119_left : Option (Grid 12) := box30493_2_gram119_leftRows.map Grid.ofRows
private theorem box30493_2_gram119_left_eq : splitChild? row30493Orientation.signs box30493_2_gram119_run0 0 0 2 3 (128610117615248) false = box30493_2_gram119_left := by decide +kernel

private def box30493_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram119_run0 0 0 2 3 (128610117615248) true).map Grid.toRows)
private def box30493_2_gram119_right : Option (Grid 12) := box30493_2_gram119_rightRows.map Grid.ofRows
private theorem box30493_2_gram119_right_eq : splitChild? row30493Orientation.signs box30493_2_gram119_run0 0 0 2 3 (128610117615248) true = box30493_2_gram119_right := by decide +kernel

private def box30493_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram119_left.bind (run row30493Orientation.signs 10 0x71203120a7b34051b37550732153753270325032))).map Grid.toRows)
private def box30493_2_gram120_run0 : Option (Grid 12) := box30493_2_gram120_run0Rows.map Grid.ofRows
private theorem box30493_2_gram120_run0_eq : (box30493_2_gram119_left.bind (run row30493Orientation.signs 10 0x71203120a7b34051b37550732153753270325032)) = box30493_2_gram120_run0 := by decide +kernel

private theorem box30493_2_gram120_run : box30493_2_gram119_left.bind (run row30493Orientation.signs 10 0x71203120a7b34051b37550732153753270325032) = box30493_2_gram120_run0 :=
  box30493_2_gram120_run0_eq

private def box30493_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram120_run0 0 0 3 5 (-32316641915784) false).map Grid.toRows)
private def box30493_2_gram120_left : Option (Grid 12) := box30493_2_gram120_leftRows.map Grid.ofRows
private theorem box30493_2_gram120_left_eq : splitChild? row30493Orientation.signs box30493_2_gram120_run0 0 0 3 5 (-32316641915784) false = box30493_2_gram120_left := by decide +kernel

private def box30493_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram120_run0 0 0 3 5 (-32316641915784) true).map Grid.toRows)
private def box30493_2_gram120_right : Option (Grid 12) := box30493_2_gram120_rightRows.map Grid.ofRows
private theorem box30493_2_gram120_right_eq : splitChild? row30493Orientation.signs box30493_2_gram120_run0 0 0 3 5 (-32316641915784) true = box30493_2_gram120_right := by decide +kernel

private def box30493_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram120_left.bind (run row30493Orientation.signs 24 0x2153849281604210807387538732216087b3a5b3b853605240313120a3b8b37582655073b85386534253215363527532))).map Grid.toRows)
private def box30493_2_gram121_run0 : Option (Grid 12) := box30493_2_gram121_run0Rows.map Grid.ofRows
private theorem box30493_2_gram121_run0_eq : (box30493_2_gram120_left.bind (run row30493Orientation.signs 24 0x2153849281604210807387538732216087b3a5b3b853605240313120a3b8b37582655073b85386534253215363527532)) = box30493_2_gram121_run0 := by decide +kernel

private theorem box30493_2_gram121_run : box30493_2_gram120_left.bind (run row30493Orientation.signs 24 0x2153849281604210807387538732216087b3a5b3b853605240313120a3b8b37582655073b85386534253215363527532) = box30493_2_gram121_run0 :=
  box30493_2_gram121_run0_eq

private def box30493_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram121_run0 0 0 2 3 (119467489003423) false).map Grid.toRows)
private def box30493_2_gram121_left : Option (Grid 12) := box30493_2_gram121_leftRows.map Grid.ofRows
private theorem box30493_2_gram121_left_eq : splitChild? row30493Orientation.signs box30493_2_gram121_run0 0 0 2 3 (119467489003423) false = box30493_2_gram121_left := by decide +kernel

private def box30493_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram121_run0 0 0 2 3 (119467489003423) true).map Grid.toRows)
private def box30493_2_gram121_right : Option (Grid 12) := box30493_2_gram121_rightRows.map Grid.ofRows
private theorem box30493_2_gram121_right_eq : splitChild? row30493Orientation.signs box30493_2_gram121_run0 0 0 2 3 (119467489003423) true = box30493_2_gram121_right := by decide +kernel

private def box30493_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram121_left.bind (run row30493Orientation.signs 21 0x41baa1b771b5b1a4a7b3a1b3b153b48071203120a3b8a185b375b0758073507381532153753270323120))).map Grid.toRows)
private def box30493_2_gram122_run0 : Option (Grid 12) := box30493_2_gram122_run0Rows.map Grid.ofRows
private theorem box30493_2_gram122_run0_eq : (box30493_2_gram121_left.bind (run row30493Orientation.signs 21 0x41baa1b771b5b1a4a7b3a1b3b153b48071203120a3b8a185b375b0758073507381532153753270323120)) = box30493_2_gram122_run0 := by decide +kernel

private theorem box30493_2_gram122_run : box30493_2_gram121_left.bind (run row30493Orientation.signs 21 0x41baa1b771b5b1a4a7b3a1b3b153b48071203120a3b8a185b375b0758073507381532153753270323120) = box30493_2_gram122_run0 :=
  box30493_2_gram122_run0_eq

def box30493_2_gram122 : Tree 12 := .close 21 0x41baa1b771b5b1a4a7b3a1b3b153b48071203120a3b8a185b375b0758073507381532153753270323120
private theorem box30493_2_gram122_checked : box30493_2_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram121_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram122_run (by decide +kernel)

private def box30493_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram121_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b153543154104310a3b8a185b37581537532503240313120))).map Grid.toRows)
private def box30493_2_gram123_run0 : Option (Grid 12) := box30493_2_gram123_run0Rows.map Grid.ofRows
private theorem box30493_2_gram123_run0_eq : (box30493_2_gram121_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b153543154104310a3b8a185b37581537532503240313120)) = box30493_2_gram123_run0 := by decide +kernel

private theorem box30493_2_gram123_run : box30493_2_gram121_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b153543154104310a3b8a185b37581537532503240313120) = box30493_2_gram123_run0 :=
  box30493_2_gram123_run0_eq

def box30493_2_gram123 : Tree 12 := .close 15 0xb1a4a1b3b453b153543154104310a3b8a185b37581537532503240313120
private theorem box30493_2_gram123_checked : box30493_2_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram121_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram123_run (by decide +kernel)

def box30493_2_gram121 : Tree 12 := .split 24 0x2153849281604210807387538732216087b3a5b3b853605240313120a3b8b37582655073b85386534253215363527532 2 3 (119467489003423) box30493_2_gram122 box30493_2_gram123
private theorem box30493_2_gram121_checked : box30493_2_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram121_run box30493_2_gram121_left_eq box30493_2_gram121_right_eq box30493_2_gram122_checked box30493_2_gram123_checked

private def box30493_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram120_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210a3b840b880b3b273b073a073b953b8538492b0726052405121604210a3b8b3759175549350739563b853985386537653b2534253715321536352605275325032))).map Grid.toRows)
private def box30493_2_gram124_run0 : Option (Grid 12) := box30493_2_gram124_run0Rows.map Grid.ofRows
private theorem box30493_2_gram124_run0_eq : (box30493_2_gram120_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210a3b840b880b3b273b073a073b953b8538492b0726052405121604210a3b8b3759175549350739563b853985386537653b2534253715321536352605275325032)) = box30493_2_gram124_run0 := by decide +kernel

private def box30493_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram124_run0.bind (run row30493Orientation.signs 20 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210))).map Grid.toRows)
private def box30493_2_gram124_run32 : Option (Grid 12) := box30493_2_gram124_run32Rows.map Grid.ofRows
private theorem box30493_2_gram124_run32_eq : (box30493_2_gram124_run0.bind (run row30493Orientation.signs 20 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210)) = box30493_2_gram124_run32 := by decide +kernel

private theorem box30493_2_gram124_run : box30493_2_gram120_right.bind (run row30493Orientation.signs 52 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210a3b840b880b3b273b073a073b953b8538492b0726052405121604210a3b8b3759175549350739563b853985386537653b2534253715321536352605275325032) = box30493_2_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210a3b840b880b3b273b073a073b953b8538492b0726052405121604210a3b8b3759175549350739563b853985386537653b2534253715321536352605275325032 box30493_2_gram124_run0_eq (box30493_2_gram124_run32_eq)

def box30493_2_gram124 : Tree 12 := .close 52 0xb1a4a1b3b4803120a176b194a7b380b3b15391537153615321538492b072a680b480216031204210a3b840b880b3b273b073a073b953b8538492b0726052405121604210a3b8b3759175549350739563b853985386537653b2534253715321536352605275325032
private theorem box30493_2_gram124_checked : box30493_2_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram124_run (by decide +kernel)

def box30493_2_gram120 : Tree 12 := .split 10 0x71203120a7b34051b37550732153753270325032 3 5 (-32316641915784) box30493_2_gram121 box30493_2_gram124
private theorem box30493_2_gram120_checked : box30493_2_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram120_run box30493_2_gram120_left_eq box30493_2_gram120_right_eq box30493_2_gram121_checked box30493_2_gram124_checked

private def box30493_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram119_right.bind (run row30493Orientation.signs 7 0x4031712031205073215398327032))).map Grid.toRows)
private def box30493_2_gram125_run0 : Option (Grid 12) := box30493_2_gram125_run0Rows.map Grid.ofRows
private theorem box30493_2_gram125_run0_eq : (box30493_2_gram119_right.bind (run row30493Orientation.signs 7 0x4031712031205073215398327032)) = box30493_2_gram125_run0 := by decide +kernel

private theorem box30493_2_gram125_run : box30493_2_gram119_right.bind (run row30493Orientation.signs 7 0x4031712031205073215398327032) = box30493_2_gram125_run0 :=
  box30493_2_gram125_run0_eq

private def box30493_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram125_run0 0 0 3 5 (-32316641915784) false).map Grid.toRows)
private def box30493_2_gram125_left : Option (Grid 12) := box30493_2_gram125_leftRows.map Grid.ofRows
private theorem box30493_2_gram125_left_eq : splitChild? row30493Orientation.signs box30493_2_gram125_run0 0 0 3 5 (-32316641915784) false = box30493_2_gram125_left := by decide +kernel

private def box30493_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram125_run0 0 0 3 5 (-32316641915784) true).map Grid.toRows)
private def box30493_2_gram125_right : Option (Grid 12) := box30493_2_gram125_rightRows.map Grid.ofRows
private theorem box30493_2_gram125_right_eq : splitChild? row30493Orientation.signs box30493_2_gram125_run0 0 0 3 5 (-32316641915784) true = box30493_2_gram125_right := by decide +kernel

private def box30493_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram125_left.bind (run row30493Orientation.signs 29 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b3758265865321536352))).map Grid.toRows)
private def box30493_2_gram126_run0 : Option (Grid 12) := box30493_2_gram126_run0Rows.map Grid.ofRows
private theorem box30493_2_gram126_run0_eq : (box30493_2_gram125_left.bind (run row30493Orientation.signs 29 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b3758265865321536352)) = box30493_2_gram126_run0 := by decide +kernel

private theorem box30493_2_gram126_run : box30493_2_gram125_left.bind (run row30493Orientation.signs 29 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b3758265865321536352) = box30493_2_gram126_run0 :=
  box30493_2_gram126_run0_eq

def box30493_2_gram126 : Tree 12 := .close 29 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b3758265865321536352
private theorem box30493_2_gram126_checked : box30493_2_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram125_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram126_run (by decide +kernel)

private def box30493_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram125_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a154a7b3a5b3b453b15371534382a3b154313120541043104210a3b840b8b073b853b1538492b072405121604210b375b25342532153605275325032))).map Grid.toRows)
private def box30493_2_gram127_run0 : Option (Grid 12) := box30493_2_gram127_run0Rows.map Grid.ofRows
private theorem box30493_2_gram127_run0_eq : (box30493_2_gram125_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a154a7b3a5b3b453b15371534382a3b154313120541043104210a3b840b8b073b853b1538492b072405121604210b375b25342532153605275325032)) = box30493_2_gram127_run0 := by decide +kernel

private def box30493_2_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram127_run0.bind (run row30493Orientation.signs 2 0x41baa1b7))).map Grid.toRows)
private def box30493_2_gram127_run32 : Option (Grid 12) := box30493_2_gram127_run32Rows.map Grid.ofRows
private theorem box30493_2_gram127_run32_eq : (box30493_2_gram127_run0.bind (run row30493Orientation.signs 2 0x41baa1b7)) = box30493_2_gram127_run32 := by decide +kernel

private theorem box30493_2_gram127_run : box30493_2_gram125_right.bind (run row30493Orientation.signs 34 0x41baa1b771b5b1a4a154a7b3a5b3b453b15371534382a3b154313120541043104210a3b840b8b073b853b1538492b072405121604210b375b25342532153605275325032) = box30493_2_gram127_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x41baa1b771b5b1a4a154a7b3a5b3b453b15371534382a3b154313120541043104210a3b840b8b073b853b1538492b072405121604210b375b25342532153605275325032 box30493_2_gram127_run0_eq (box30493_2_gram127_run32_eq)

def box30493_2_gram127 : Tree 12 := .close 34 0x41baa1b771b5b1a4a154a7b3a5b3b453b15371534382a3b154313120541043104210a3b840b8b073b853b1538492b072405121604210b375b25342532153605275325032
private theorem box30493_2_gram127_checked : box30493_2_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram125_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram127_run (by decide +kernel)

def box30493_2_gram125 : Tree 12 := .split 7 0x4031712031205073215398327032 3 5 (-32316641915784) box30493_2_gram126 box30493_2_gram127
private theorem box30493_2_gram125_checked : box30493_2_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram119_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram125_run box30493_2_gram125_left_eq box30493_2_gram125_right_eq box30493_2_gram126_checked box30493_2_gram127_checked

def box30493_2_gram119 : Tree 12 := .split 1 0x5073 2 3 (128610117615248) box30493_2_gram120 box30493_2_gram125
private theorem box30493_2_gram119_checked : box30493_2_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram109_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram119_run box30493_2_gram119_left_eq box30493_2_gram119_right_eq box30493_2_gram120_checked box30493_2_gram125_checked

def box30493_2_gram109 : Tree 12 := .split 2 0xb0727032 3 5 (-48879753907682) box30493_2_gram110 box30493_2_gram119
private theorem box30493_2_gram109_checked : box30493_2_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram108_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram109_run box30493_2_gram109_left_eq box30493_2_gram109_right_eq box30493_2_gram110_checked box30493_2_gram119_checked

private def box30493_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram108_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4a18481b34253b431403143b5b1a4b4535431b860a18481938492549243824210b075b1539132403150213120b073507342532153983286329532703221303120))).map Grid.toRows)
private def box30493_2_gram128_run0 : Option (Grid 12) := box30493_2_gram128_run0Rows.map Grid.ofRows
private theorem box30493_2_gram128_run0_eq : (box30493_2_gram108_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4a18481b34253b431403143b5b1a4b4535431b860a18481938492549243824210b075b1539132403150213120b073507342532153983286329532703221303120)) = box30493_2_gram128_run0 := by decide +kernel

private def box30493_2_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram128_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4))).map Grid.toRows)
private def box30493_2_gram128_run32 : Option (Grid 12) := box30493_2_gram128_run32Rows.map Grid.ofRows
private theorem box30493_2_gram128_run32_eq : (box30493_2_gram128_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4)) = box30493_2_gram128_run32 := by decide +kernel

private def box30493_2_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram128_run32.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_2_gram128_run64 : Option (Grid 12) := box30493_2_gram128_run64Rows.map Grid.ofRows
private theorem box30493_2_gram128_run64_eq : (box30493_2_gram128_run32.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_2_gram128_run64 := by decide +kernel

private theorem box30493_2_gram128_run : box30493_2_gram108_right.bind (run row30493Orientation.signs 65 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4a18481b34253b431403143b5b1a4b4535431b860a18481938492549243824210b075b1539132403150213120b073507342532153983286329532703221303120) = box30493_2_gram128_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4a18481b34253b431403143b5b1a4b4535431b860a18481938492549243824210b075b1539132403150213120b073507342532153983286329532703221303120 box30493_2_gram128_run0_eq (run_from_eq row30493Orientation.signs 32 1 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4 box30493_2_gram128_run32_eq (box30493_2_gram128_run64_eq))

def box30493_2_gram128 : Tree 12 := .close 65 0xb1a4a1b3b163b453615343825362635263b153b1b361a341543131204210b3753265b1a4a18481b361532153635253b1b531b431b1a4a18481b38492b4314210b1a4a18481b34253b431403143b5b1a4b4535431b860a18481938492549243824210b075b1539132403150213120b073507342532153983286329532703221303120
private theorem box30493_2_gram128_checked : box30493_2_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram128_run (by decide +kernel)

def box30493_2_gram108 : Tree 12 := .split 2 0xb3753265 2 3 (146895374838898) box30493_2_gram109 box30493_2_gram128
private theorem box30493_2_gram108_checked : box30493_2_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram108_run box30493_2_gram108_left_eq box30493_2_gram108_right_eq box30493_2_gram109_checked box30493_2_gram128_checked

def box30493_2_gram104 : Tree 12 := .split 2 0x98322130 3 5 (-82005977891478) box30493_2_gram105 box30493_2_gram108
theorem box30493_2_gram104_checked : box30493_2_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram104_run box30493_2_gram104_left_eq box30493_2_gram104_right_eq box30493_2_gram105_checked box30493_2_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
