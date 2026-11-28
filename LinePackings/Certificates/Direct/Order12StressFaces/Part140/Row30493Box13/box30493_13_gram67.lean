module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_13_gram67_run : box30493_13_gram59_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram59_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram59_right

private def box30493_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram59_right 0 0 2 3 (92871411799793) false).map Grid.toRows)
private def box30493_13_gram67_left : Option (Grid 12) := box30493_13_gram67_leftRows.map Grid.ofRows
private theorem box30493_13_gram67_left_eq : splitChild? row30493Orientation.signs box30493_13_gram59_right 0 0 2 3 (92871411799793) false = box30493_13_gram67_left := by decide +kernel

private def box30493_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram59_right 0 0 2 3 (92871411799793) true).map Grid.toRows)
private def box30493_13_gram67_right : Option (Grid 12) := box30493_13_gram67_rightRows.map Grid.ofRows
private theorem box30493_13_gram67_right_eq : splitChild? row30493Orientation.signs box30493_13_gram59_right 0 0 2 3 (92871411799793) true = box30493_13_gram67_right := by decide +kernel

private def box30493_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032))).map Grid.toRows)
private def box30493_13_gram68_run0 : Option (Grid 12) := box30493_13_gram68_run0Rows.map Grid.ofRows
private theorem box30493_13_gram68_run0_eq : (box30493_13_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032)) = box30493_13_gram68_run0 := by decide +kernel

private theorem box30493_13_gram68_run : box30493_13_gram67_left.bind (run row30493Orientation.signs 3 0x872071207032) = box30493_13_gram68_run0 :=
  box30493_13_gram68_run0_eq

private def box30493_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram68_run0 0 0 3 5 (-101326355181460) false).map Grid.toRows)
private def box30493_13_gram68_left : Option (Grid 12) := box30493_13_gram68_leftRows.map Grid.ofRows
private theorem box30493_13_gram68_left_eq : splitChild? row30493Orientation.signs box30493_13_gram68_run0 0 0 3 5 (-101326355181460) false = box30493_13_gram68_left := by decide +kernel

private def box30493_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram68_run0 0 0 3 5 (-101326355181460) true).map Grid.toRows)
private def box30493_13_gram68_right : Option (Grid 12) := box30493_13_gram68_rightRows.map Grid.ofRows
private theorem box30493_13_gram68_right_eq : splitChild? row30493Orientation.signs box30493_13_gram68_run0 0 0 3 5 (-101326355181460) true = box30493_13_gram68_right := by decide +kernel

private def box30493_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram68_left.bind (run row30493Orientation.signs 21 0x745054717430745343927532423140314310549343927562763242317650312071532153635295325032))).map Grid.toRows)
private def box30493_13_gram69_run0 : Option (Grid 12) := box30493_13_gram69_run0Rows.map Grid.ofRows
private theorem box30493_13_gram69_run0_eq : (box30493_13_gram68_left.bind (run row30493Orientation.signs 21 0x745054717430745343927532423140314310549343927562763242317650312071532153635295325032)) = box30493_13_gram69_run0 := by decide +kernel

private theorem box30493_13_gram69_run : box30493_13_gram68_left.bind (run row30493Orientation.signs 21 0x745054717430745343927532423140314310549343927562763242317650312071532153635295325032) = box30493_13_gram69_run0 :=
  box30493_13_gram69_run0_eq

private def box30493_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram69_run0 0 0 2 3 (88215046107117) false).map Grid.toRows)
private def box30493_13_gram69_left : Option (Grid 12) := box30493_13_gram69_leftRows.map Grid.ofRows
private theorem box30493_13_gram69_left_eq : splitChild? row30493Orientation.signs box30493_13_gram69_run0 0 0 2 3 (88215046107117) false = box30493_13_gram69_left := by decide +kernel

private def box30493_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram69_run0 0 0 2 3 (88215046107117) true).map Grid.toRows)
private def box30493_13_gram69_right : Option (Grid 12) := box30493_13_gram69_rightRows.map Grid.ofRows
private theorem box30493_13_gram69_right_eq : splitChild? row30493Orientation.signs box30493_13_gram69_run0 0 0 2 3 (88215046107117) true = box30493_13_gram69_right := by decide +kernel

private def box30493_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram69_left.bind (run row30493Orientation.signs 32 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0a0b8a061a6b0b8a0a0b8b075a041b860b560b075a1b3a083b560b160a3b8b375b075b860b5608650b175b0758073875386536153635260527532703250323120))).map Grid.toRows)
private def box30493_13_gram70_run0 : Option (Grid 12) := box30493_13_gram70_run0Rows.map Grid.ofRows
private theorem box30493_13_gram70_run0_eq : (box30493_13_gram69_left.bind (run row30493Orientation.signs 32 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0a0b8a061a6b0b8a0a0b8b075a041b860b560b075a1b3a083b560b160a3b8b375b075b860b5608650b175b0758073875386536153635260527532703250323120)) = box30493_13_gram70_run0 := by decide +kernel

private def box30493_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram70_run0.bind (run row30493Orientation.signs 26 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0))).map Grid.toRows)
private def box30493_13_gram70_run32 : Option (Grid 12) := box30493_13_gram70_run32Rows.map Grid.ofRows
private theorem box30493_13_gram70_run32_eq : (box30493_13_gram70_run0.bind (run row30493Orientation.signs 26 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0)) = box30493_13_gram70_run32 := by decide +kernel

private theorem box30493_13_gram70_run : box30493_13_gram69_left.bind (run row30493Orientation.signs 58 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0a0b8a061a6b0b8a0a0b8b075a041b860b560b075a1b3a083b560b160a3b8b375b075b860b5608650b175b0758073875386536153635260527532703250323120) = box30493_13_gram70_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0a0b8a061a6b0b8a0a0b8b075a041b860b560b075a1b3a083b560b160a3b8b375b075b860b5608650b175b0758073875386536153635260527532703250323120 box30493_13_gram70_run0_eq (box30493_13_gram70_run32_eq)

def box30493_13_gram70 : Tree 12 := .close 58 0x821081ba80bab0758265a061a6b086b0b8a0b860b560b160a1608160a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086a061a6b0a0b8a061a6b0b8a0a0b8b075a041b860b560b075a1b3a083b560b160a3b8b375b075b860b5608650b175b0758073875386536153635260527532703250323120
private theorem box30493_13_gram70_checked : box30493_13_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram70_run (by decide +kernel)

private def box30493_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram69_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085b075a184b560865084bab475b07560727632b860b5608160865074505497b0759783807387537453615343926352605298329532753270325032423140313120))).map Grid.toRows)
private def box30493_13_gram71_run0 : Option (Grid 12) := box30493_13_gram71_run0Rows.map Grid.ofRows
private theorem box30493_13_gram71_run0_eq : (box30493_13_gram69_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085b075a184b560865084bab475b07560727632b860b5608160865074505497b0759783807387537453615343926352605298329532753270325032423140313120)) = box30493_13_gram71_run0 := by decide +kernel

private def box30493_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram71_run0.bind (run row30493Orientation.signs 18 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085))).map Grid.toRows)
private def box30493_13_gram71_run32 : Option (Grid 12) := box30493_13_gram71_run32Rows.map Grid.ofRows
private theorem box30493_13_gram71_run32_eq : (box30493_13_gram71_run0.bind (run row30493Orientation.signs 18 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085)) = box30493_13_gram71_run32 := by decide +kernel

private theorem box30493_13_gram71_run : box30493_13_gram69_right.bind (run row30493Orientation.signs 50 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085b075a184b560865084bab475b07560727632b860b5608160865074505497b0759783807387537453615343926352605298329532753270325032423140313120) = box30493_13_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085b075a184b560865084bab475b07560727632b860b5608160865074505497b0759783807387537453615343926352605298329532753270325032423140313120 box30493_13_gram71_run0_eq (box30493_13_gram71_run32_eq)

def box30493_13_gram71 : Tree 12 := .close 50 0xb0a880a6b075a061a6b0a680b860b560b0a8a086a061a6b0a0b8b075a041b860b5604085b075a184b560865084bab475b07560727632b860b5608160865074505497b0759783807387537453615343926352605298329532753270325032423140313120
private theorem box30493_13_gram71_checked : box30493_13_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram71_run (by decide +kernel)

def box30493_13_gram69 : Tree 12 := .split 21 0x745054717430745343927532423140314310549343927562763242317650312071532153635295325032 2 3 (88215046107117) box30493_13_gram70 box30493_13_gram71
private theorem box30493_13_gram69_checked : box30493_13_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram69_run box30493_13_gram69_left_eq box30493_13_gram69_right_eq box30493_13_gram70_checked box30493_13_gram71_checked

private theorem box30493_13_gram72_run : box30493_13_gram68_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram68_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram68_right

private def box30493_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram68_right 0 0 2 3 (88215046107117) false).map Grid.toRows)
private def box30493_13_gram72_left : Option (Grid 12) := box30493_13_gram72_leftRows.map Grid.ofRows
private theorem box30493_13_gram72_left_eq : splitChild? row30493Orientation.signs box30493_13_gram68_right 0 0 2 3 (88215046107117) false = box30493_13_gram72_left := by decide +kernel

private def box30493_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram68_right 0 0 2 3 (88215046107117) true).map Grid.toRows)
private def box30493_13_gram72_right : Option (Grid 12) := box30493_13_gram72_rightRows.map Grid.ofRows
private theorem box30493_13_gram72_right_eq : splitChild? row30493Orientation.signs box30493_13_gram68_right 0 0 2 3 (88215046107117) true = box30493_13_gram72_right := by decide +kernel

private def box30493_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram72_left.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a0414031b860b560b075a1b3a083b560b16071203120a3b8b375b175b075b860b560615021507120b075807387538653439263526052983275327032503242313120))).map Grid.toRows)
private def box30493_13_gram73_run0 : Option (Grid 12) := box30493_13_gram73_run0Rows.map Grid.ofRows
private theorem box30493_13_gram73_run0_eq : (box30493_13_gram72_left.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a0414031b860b560b075a1b3a083b560b16071203120a3b8b375b175b075b860b560615021507120b075807387538653439263526052983275327032503242313120)) = box30493_13_gram73_run0 := by decide +kernel

private def box30493_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram73_run0.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a041))).map Grid.toRows)
private def box30493_13_gram73_run32 : Option (Grid 12) := box30493_13_gram73_run32Rows.map Grid.ofRows
private theorem box30493_13_gram73_run32_eq : (box30493_13_gram73_run0.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a041)) = box30493_13_gram73_run32 := by decide +kernel

private def box30493_13_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram73_run32.bind (run row30493Orientation.signs 6 0xa0b8a061a6b0b8a0b860b560))).map Grid.toRows)
private def box30493_13_gram73_run64 : Option (Grid 12) := box30493_13_gram73_run64Rows.map Grid.ofRows
private theorem box30493_13_gram73_run64_eq : (box30493_13_gram73_run32.bind (run row30493Orientation.signs 6 0xa0b8a061a6b0b8a0b860b560)) = box30493_13_gram73_run64 := by decide +kernel

private theorem box30493_13_gram73_run : box30493_13_gram72_left.bind (run row30493Orientation.signs 70 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a0414031b860b560b075a1b3a083b560b16071203120a3b8b375b175b075b860b560615021507120b075807387538653439263526052983275327032503242313120) = box30493_13_gram73_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a0414031b860b560b075a1b3a083b560b16071203120a3b8b375b175b075b860b560615021507120b075807387538653439263526052983275327032503242313120 box30493_13_gram73_run0_eq (run_from_eq row30493Orientation.signs 32 6 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a041 box30493_13_gram73_run32_eq (box30493_13_gram73_run64_eq))

private def box30493_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram73_run64 0 0 3 5 (-98493891216878) false).map Grid.toRows)
private def box30493_13_gram73_left : Option (Grid 12) := box30493_13_gram73_leftRows.map Grid.ofRows
private theorem box30493_13_gram73_left_eq : splitChild? row30493Orientation.signs box30493_13_gram73_run64 0 0 3 5 (-98493891216878) false = box30493_13_gram73_left := by decide +kernel

private def box30493_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram73_run64 0 0 3 5 (-98493891216878) true).map Grid.toRows)
private def box30493_13_gram73_right : Option (Grid 12) := box30493_13_gram73_rightRows.map Grid.ofRows
private theorem box30493_13_gram73_right_eq : splitChild? row30493Orientation.signs box30493_13_gram73_run64 0 0 3 5 (-98493891216878) true = box30493_13_gram73_right := by decide +kernel

private def box30493_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram73_left.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180b560312081baa0b8b0a8a286b375b075a061a6b0b8a0a280b860b560b160a160816061502150a086b075807387538653825321536352605275325032a061a6b0))).map Grid.toRows)
private def box30493_13_gram74_run0 : Option (Grid 12) := box30493_13_gram74_run0Rows.map Grid.ofRows
private theorem box30493_13_gram74_run0_eq : (box30493_13_gram73_left.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180b560312081baa0b8b0a8a286b375b075a061a6b0b8a0a280b860b560b160a160816061502150a086b075807387538653825321536352605275325032a061a6b0)) = box30493_13_gram74_run0 := by decide +kernel

private def box30493_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram74_run0.bind (run row30493Orientation.signs 12 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180))).map Grid.toRows)
private def box30493_13_gram74_run32 : Option (Grid 12) := box30493_13_gram74_run32Rows.map Grid.ofRows
private theorem box30493_13_gram74_run32_eq : (box30493_13_gram74_run0.bind (run row30493Orientation.signs 12 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180)) = box30493_13_gram74_run32 := by decide +kernel

private theorem box30493_13_gram74_run : box30493_13_gram73_left.bind (run row30493Orientation.signs 44 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180b560312081baa0b8b0a8a286b375b075a061a6b0b8a0a280b860b560b160a160816061502150a086b075807387538653825321536352605275325032a061a6b0) = box30493_13_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180b560312081baa0b8b0a8a286b375b075a061a6b0b8a0a280b860b560b160a160816061502150a086b075807387538653825321536352605275325032a061a6b0 box30493_13_gram74_run0_eq (box30493_13_gram74_run32_eq)

def box30493_13_gram74 : Tree 12 := .close 44 0xb0a5b075a5b3b5a3a583a3825081a361a061a6b0a2806180b560312081baa0b8b0a8a286b375b075a061a6b0b8a0a280b860b560b160a160816061502150a086b075807387538653825321536352605275325032a061a6b0
private theorem box30493_13_gram74_checked : box30493_13_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram74_run (by decide +kernel)

private def box30493_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram73_right.bind (run row30493Orientation.signs 28 0x81baa194a9829832a280b860b160a16081606150a28692869175b07597838073986395638753865382536352605275325032a061a6b0a280))).map Grid.toRows)
private def box30493_13_gram75_run0 : Option (Grid 12) := box30493_13_gram75_run0Rows.map Grid.ofRows
private theorem box30493_13_gram75_run0_eq : (box30493_13_gram73_right.bind (run row30493Orientation.signs 28 0x81baa194a9829832a280b860b160a16081606150a28692869175b07597838073986395638753865382536352605275325032a061a6b0a280)) = box30493_13_gram75_run0 := by decide +kernel

private theorem box30493_13_gram75_run : box30493_13_gram73_right.bind (run row30493Orientation.signs 28 0x81baa194a9829832a280b860b160a16081606150a28692869175b07597838073986395638753865382536352605275325032a061a6b0a280) = box30493_13_gram75_run0 :=
  box30493_13_gram75_run0_eq

def box30493_13_gram75 : Tree 12 := .close 28 0x81baa194a9829832a280b860b160a16081606150a28692869175b07597838073986395638753865382536352605275325032a061a6b0a280
private theorem box30493_13_gram75_checked : box30493_13_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram75_run (by decide +kernel)

def box30493_13_gram73 : Tree 12 := .split 70 0xa0b8a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0a061a6b0b8a0b560a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0a061a6b0a061a6b0b860b560a0b8b075a0414031b860b560b075a1b3a083b560b16071203120a3b8b375b175b075b860b560615021507120b075807387538653439263526052983275327032503242313120 3 5 (-98493891216878) box30493_13_gram74 box30493_13_gram75
private theorem box30493_13_gram73_checked : box30493_13_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram73_run box30493_13_gram73_left_eq box30493_13_gram73_right_eq box30493_13_gram74_checked box30493_13_gram75_checked

private def box30493_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram72_right.bind (run row30493Orientation.signs 32 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a041a1b3a083b1534031b860b560b160a3b8b375b075615343924231b860b56086503120b07581738073875386532153635260527532703250323120))).map Grid.toRows)
private def box30493_13_gram76_run0 : Option (Grid 12) := box30493_13_gram76_run0Rows.map Grid.ofRows
private theorem box30493_13_gram76_run0_eq : (box30493_13_gram72_right.bind (run row30493Orientation.signs 32 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a041a1b3a083b1534031b860b560b160a3b8b375b075615343924231b860b56086503120b07581738073875386532153635260527532703250323120)) = box30493_13_gram76_run0 := by decide +kernel

private def box30493_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram76_run0.bind (run row30493Orientation.signs 16 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560))).map Grid.toRows)
private def box30493_13_gram76_run32 : Option (Grid 12) := box30493_13_gram76_run32Rows.map Grid.ofRows
private theorem box30493_13_gram76_run32_eq : (box30493_13_gram76_run0.bind (run row30493Orientation.signs 16 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560)) = box30493_13_gram76_run32 := by decide +kernel

private theorem box30493_13_gram76_run : box30493_13_gram72_right.bind (run row30493Orientation.signs 48 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a041a1b3a083b1534031b860b560b160a3b8b375b075615343924231b860b56086503120b07581738073875386532153635260527532703250323120) = box30493_13_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a041a1b3a083b1534031b860b560b160a3b8b375b075615343924231b860b56086503120b07581738073875386532153635260527532703250323120 box30493_13_gram76_run0_eq (box30493_13_gram76_run32_eq)

def box30493_13_gram76 : Tree 12 := .close 48 0x205350818160861081bab860b160a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a041a1b3a083b1534031b860b560b160a3b8b375b075615343924231b860b56086503120b07581738073875386532153635260527532703250323120
private theorem box30493_13_gram76_checked : box30493_13_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram76_run (by decide +kernel)

def box30493_13_gram72 : Tree 12 := .split 0 0x0 2 3 (88215046107117) box30493_13_gram73 box30493_13_gram76
private theorem box30493_13_gram72_checked : box30493_13_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram72_run box30493_13_gram72_left_eq box30493_13_gram72_right_eq box30493_13_gram73_checked box30493_13_gram76_checked

def box30493_13_gram68 : Tree 12 := .split 3 0x872071207032 3 5 (-101326355181460) box30493_13_gram69 box30493_13_gram72
private theorem box30493_13_gram68_checked : box30493_13_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram68_run box30493_13_gram68_left_eq box30493_13_gram68_right_eq box30493_13_gram69_checked box30493_13_gram72_checked

private def box30493_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram67_right.bind (run row30493Orientation.signs 32 0x549774505497b86074507430b0755493978381738073985387534392607287627562763250614231403176507120312043108653615321534392635295327032503242313120))).map Grid.toRows)
private def box30493_13_gram77_run0 : Option (Grid 12) := box30493_13_gram77_run0Rows.map Grid.ofRows
private theorem box30493_13_gram77_run0_eq : (box30493_13_gram67_right.bind (run row30493Orientation.signs 32 0x549774505497b86074507430b0755493978381738073985387534392607287627562763250614231403176507120312043108653615321534392635295327032503242313120)) = box30493_13_gram77_run0 := by decide +kernel

private def box30493_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram77_run0.bind (run row30493Orientation.signs 3 0x549774505497))).map Grid.toRows)
private def box30493_13_gram77_run32 : Option (Grid 12) := box30493_13_gram77_run32Rows.map Grid.ofRows
private theorem box30493_13_gram77_run32_eq : (box30493_13_gram77_run0.bind (run row30493Orientation.signs 3 0x549774505497)) = box30493_13_gram77_run32 := by decide +kernel

private theorem box30493_13_gram77_run : box30493_13_gram67_right.bind (run row30493Orientation.signs 35 0x549774505497b86074507430b0755493978381738073985387534392607287627562763250614231403176507120312043108653615321534392635295327032503242313120) = box30493_13_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x549774505497b86074507430b0755493978381738073985387534392607287627562763250614231403176507120312043108653615321534392635295327032503242313120 box30493_13_gram77_run0_eq (box30493_13_gram77_run32_eq)

private def box30493_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram77_run32 0 0 3 5 (-101326355181460) false).map Grid.toRows)
private def box30493_13_gram77_left : Option (Grid 12) := box30493_13_gram77_leftRows.map Grid.ofRows
private theorem box30493_13_gram77_left_eq : splitChild? row30493Orientation.signs box30493_13_gram77_run32 0 0 3 5 (-101326355181460) false = box30493_13_gram77_left := by decide +kernel

private def box30493_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram77_run32 0 0 3 5 (-101326355181460) true).map Grid.toRows)
private def box30493_13_gram77_right : Option (Grid 12) := box30493_13_gram77_rightRows.map Grid.ofRows
private theorem box30493_13_gram77_right_eq : splitChild? row30493Orientation.signs box30493_13_gram77_run32 0 0 3 5 (-101326355181460) true = box30493_13_gram77_right := by decide +kernel

private def box30493_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram77_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a05480738753745381534392a982607275626152763250614231b860b5607450312084ba5497b475b07597838073a263985387538653745361532153635295325032))).map Grid.toRows)
private def box30493_13_gram78_run0 : Option (Grid 12) := box30493_13_gram78_run0Rows.map Grid.ofRows
private theorem box30493_13_gram78_run0_eq : (box30493_13_gram77_left.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a05480738753745381534392a982607275626152763250614231b860b5607450312084ba5497b475b07597838073a263985387538653745361532153635295325032)) = box30493_13_gram78_run0 := by decide +kernel

private def box30493_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram78_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a054))).map Grid.toRows)
private def box30493_13_gram78_run32 : Option (Grid 12) := box30493_13_gram78_run32Rows.map Grid.ofRows
private theorem box30493_13_gram78_run32_eq : (box30493_13_gram78_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a054)) = box30493_13_gram78_run32 := by decide +kernel

private theorem box30493_13_gram78_run : box30493_13_gram77_left.bind (run row30493Orientation.signs 64 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a05480738753745381534392a982607275626152763250614231b860b5607450312084ba5497b475b07597838073a263985387538653745361532153635295325032) = box30493_13_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a05480738753745381534392a982607275626152763250614231b860b5607450312084ba5497b475b07597838073a263985387538653745361532153635295325032 box30493_13_gram78_run0_eq (box30493_13_gram78_run32_eq)

def box30493_13_gram78 : Tree 12 := .close 64 0x80bab075a061a6b0b860b560b0a8a086b075a041a6b0b860b560a085b075a584a184a0845061a0414031a680b560845084ba5497a596b475b075a1849574a05480738753745381534392a982607275626152763250614231b860b5607450312084ba5497b475b07597838073a263985387538653745361532153635295325032
private theorem box30493_13_gram78_checked : box30493_13_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram78_run (by decide +kernel)

private def box30493_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram77_right.bind (run row30493Orientation.signs 31 0x84bab475a184a680b860b560745084ba5497b475b075b860b56074505497b07597838073985387536072756276325061745086537453815361536352a041))).map Grid.toRows)
private def box30493_13_gram79_run0 : Option (Grid 12) := box30493_13_gram79_run0Rows.map Grid.ofRows
private theorem box30493_13_gram79_run0_eq : (box30493_13_gram77_right.bind (run row30493Orientation.signs 31 0x84bab475a184a680b860b560745084ba5497b475b075b860b56074505497b07597838073985387536072756276325061745086537453815361536352a041)) = box30493_13_gram79_run0 := by decide +kernel

private theorem box30493_13_gram79_run : box30493_13_gram77_right.bind (run row30493Orientation.signs 31 0x84bab475a184a680b860b560745084ba5497b475b075b860b56074505497b07597838073985387536072756276325061745086537453815361536352a041) = box30493_13_gram79_run0 :=
  box30493_13_gram79_run0_eq

private def box30493_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram79_run0 0 0 2 3 (97527777492469) false).map Grid.toRows)
private def box30493_13_gram79_left : Option (Grid 12) := box30493_13_gram79_leftRows.map Grid.ofRows
private theorem box30493_13_gram79_left_eq : splitChild? row30493Orientation.signs box30493_13_gram79_run0 0 0 2 3 (97527777492469) false = box30493_13_gram79_left := by decide +kernel

private def box30493_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram79_run0 0 0 2 3 (97527777492469) true).map Grid.toRows)
private def box30493_13_gram79_right : Option (Grid 12) := box30493_13_gram79_rightRows.map Grid.ofRows
private theorem box30493_13_gram79_right_eq : splitChild? row30493Orientation.signs box30493_13_gram79_run0 0 0 2 3 (97527777492469) true = box30493_13_gram79_right := by decide +kernel

private def box30493_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram79_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086b075a061a6b0b8a0b860b5608650b075a06360727632a341a041a6b0b560b075a18480738753815361534392607263527632753270325032a041423140313120))).map Grid.toRows)
private def box30493_13_gram80_run0 : Option (Grid 12) := box30493_13_gram80_run0Rows.map Grid.ofRows
private theorem box30493_13_gram80_run0_eq : (box30493_13_gram79_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086b075a061a6b0b8a0b860b5608650b075a06360727632a341a041a6b0b560b075a18480738753815361534392607263527632753270325032a041423140313120)) = box30493_13_gram80_run0 := by decide +kernel

private def box30493_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram80_run0.bind (run row30493Orientation.signs 11 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086))).map Grid.toRows)
private def box30493_13_gram80_run32 : Option (Grid 12) := box30493_13_gram80_run32Rows.map Grid.ofRows
private theorem box30493_13_gram80_run32_eq : (box30493_13_gram80_run0.bind (run row30493Orientation.signs 11 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086)) = box30493_13_gram80_run32 := by decide +kernel

private theorem box30493_13_gram80_run : box30493_13_gram79_left.bind (run row30493Orientation.signs 43 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086b075a061a6b0b8a0b860b5608650b075a06360727632a341a041a6b0b560b075a18480738753815361534392607263527632753270325032a041423140313120) = box30493_13_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086b075a061a6b0b8a0b860b5608650b075a06360727632a341a041a6b0b560b075a18480738753815361534392607263527632753270325032a041423140313120 box30493_13_gram80_run0_eq (box30493_13_gram80_run32_eq)

def box30493_13_gram80 : Tree 12 := .close 43 0x638586b0b8a0b0a8b075a061a6b0b860b560a0b8a086b075a061a6b0b8a0b860b5608650b075a06360727632a341a041a6b0b560b075a18480738753815361534392607263527632753270325032a041423140313120
private theorem box30493_13_gram80_checked : box30493_13_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram80_run (by decide +kernel)

private def box30493_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram79_right.bind (run row30493Orientation.signs 32 0xb0a8b075a0615061a6b0b860b5608650a0b8a086b075807387536153607275627632a041a6b0b8a0b860b5608650b075a18480736352753270325032a04140313120))).map Grid.toRows)
private def box30493_13_gram81_run0 : Option (Grid 12) := box30493_13_gram81_run0Rows.map Grid.ofRows
private theorem box30493_13_gram81_run0_eq : (box30493_13_gram79_right.bind (run row30493Orientation.signs 32 0xb0a8b075a0615061a6b0b860b5608650a0b8a086b075807387536153607275627632a041a6b0b8a0b860b5608650b075a18480736352753270325032a04140313120)) = box30493_13_gram81_run0 := by decide +kernel

private def box30493_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram81_run0.bind (run row30493Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box30493_13_gram81_run32 : Option (Grid 12) := box30493_13_gram81_run32Rows.map Grid.ofRows
private theorem box30493_13_gram81_run32_eq : (box30493_13_gram81_run0.bind (run row30493Orientation.signs 1 0xb0a8)) = box30493_13_gram81_run32 := by decide +kernel

private theorem box30493_13_gram81_run : box30493_13_gram79_right.bind (run row30493Orientation.signs 33 0xb0a8b075a0615061a6b0b860b5608650a0b8a086b075807387536153607275627632a041a6b0b8a0b860b5608650b075a18480736352753270325032a04140313120) = box30493_13_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb0a8b075a0615061a6b0b860b5608650a0b8a086b075807387536153607275627632a041a6b0b8a0b860b5608650b075a18480736352753270325032a04140313120 box30493_13_gram81_run0_eq (box30493_13_gram81_run32_eq)

def box30493_13_gram81 : Tree 12 := .close 33 0xb0a8b075a0615061a6b0b860b5608650a0b8a086b075807387536153607275627632a041a6b0b8a0b860b5608650b075a18480736352753270325032a04140313120
private theorem box30493_13_gram81_checked : box30493_13_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram81_run (by decide +kernel)

def box30493_13_gram79 : Tree 12 := .split 31 0x84bab475a184a680b860b560745084ba5497b475b075b860b56074505497b07597838073985387536072756276325061745086537453815361536352a041 2 3 (97527777492469) box30493_13_gram80 box30493_13_gram81
private theorem box30493_13_gram79_checked : box30493_13_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram79_run box30493_13_gram79_left_eq box30493_13_gram79_right_eq box30493_13_gram80_checked box30493_13_gram81_checked

def box30493_13_gram77 : Tree 12 := .split 35 0x549774505497b86074507430b0755493978381738073985387534392607287627562763250614231403176507120312043108653615321534392635295327032503242313120 3 5 (-101326355181460) box30493_13_gram78 box30493_13_gram79
private theorem box30493_13_gram77_checked : box30493_13_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram77_run box30493_13_gram77_left_eq box30493_13_gram77_right_eq box30493_13_gram78_checked box30493_13_gram79_checked

def box30493_13_gram67 : Tree 12 := .split 0 0x0 2 3 (92871411799793) box30493_13_gram68 box30493_13_gram77
theorem box30493_13_gram67_checked : box30493_13_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram67_run box30493_13_gram67_left_eq box30493_13_gram67_right_eq box30493_13_gram68_checked box30493_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
