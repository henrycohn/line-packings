module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram924_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram925_run0 : Option (Grid 12) := box12112_26_gram925_run0Rows.map Grid.ofRows
private theorem box12112_26_gram925_run0_eq : (box12112_26_gram924_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram925_run0 := by decide +kernel

private theorem box12112_26_gram925_run : box12112_26_gram924_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram925_run0 :=
  box12112_26_gram925_run0_eq

private def box12112_26_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram925_run0 0 0 3 6 (43690605535665) false).map Grid.toRows)
private def box12112_26_gram925_left : Option (Grid 12) := box12112_26_gram925_leftRows.map Grid.ofRows
private theorem box12112_26_gram925_left_eq : splitChild? row12112Orientation.signs box12112_26_gram925_run0 0 0 3 6 (43690605535665) false = box12112_26_gram925_left := by decide +kernel

private def box12112_26_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram925_run0 0 0 3 6 (43690605535665) true).map Grid.toRows)
private def box12112_26_gram925_right : Option (Grid 12) := box12112_26_gram925_rightRows.map Grid.ofRows
private theorem box12112_26_gram925_right_eq : splitChild? row12112Orientation.signs box12112_26_gram925_run0 0 0 3 6 (43690605535665) true = box12112_26_gram925_right := by decide +kernel

private def box12112_26_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram925_left.bind (run row12112Orientation.signs 6 0x726376835162865265326132))).map Grid.toRows)
private def box12112_26_gram926_run0 : Option (Grid 12) := box12112_26_gram926_run0Rows.map Grid.ofRows
private theorem box12112_26_gram926_run0_eq : (box12112_26_gram925_left.bind (run row12112Orientation.signs 6 0x726376835162865265326132)) = box12112_26_gram926_run0 := by decide +kernel

private theorem box12112_26_gram926_run : box12112_26_gram925_left.bind (run row12112Orientation.signs 6 0x726376835162865265326132) = box12112_26_gram926_run0 :=
  box12112_26_gram926_run0_eq

private def box12112_26_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram926_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram926_left : Option (Grid 12) := box12112_26_gram926_leftRows.map Grid.ofRows
private theorem box12112_26_gram926_left_eq : splitChild? row12112Orientation.signs box12112_26_gram926_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram926_left := by decide +kernel

private def box12112_26_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram926_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram926_right : Option (Grid 12) := box12112_26_gram926_rightRows.map Grid.ofRows
private theorem box12112_26_gram926_right_eq : splitChild? row12112Orientation.signs box12112_26_gram926_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram926_right := by decide +kernel

private def box12112_26_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram926_left.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873b563b263b8326532813251322130b38753863286a8b5b873b863b563b263b372b1657283b563b2637263b37286326532538632865186b2767683728381638632))).map Grid.toRows)
private def box12112_26_gram927_run0 : Option (Grid 12) := box12112_26_gram927_run0Rows.map Grid.ofRows
private theorem box12112_26_gram927_run0_eq : (box12112_26_gram926_left.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873b563b263b8326532813251322130b38753863286a8b5b873b863b563b263b372b1657283b563b2637263b37286326532538632865186b2767683728381638632)) = box12112_26_gram927_run0 := by decide +kernel

private def box12112_26_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram927_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873))).map Grid.toRows)
private def box12112_26_gram927_run32 : Option (Grid 12) := box12112_26_gram927_run32Rows.map Grid.ofRows
private theorem box12112_26_gram927_run32_eq : (box12112_26_gram927_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873)) = box12112_26_gram927_run32 := by decide +kernel

private def box12112_26_gram927_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram927_run32.bind (run row12112Orientation.signs 12 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132))).map Grid.toRows)
private def box12112_26_gram927_run64 : Option (Grid 12) := box12112_26_gram927_run64Rows.map Grid.ofRows
private theorem box12112_26_gram927_run64_eq : (box12112_26_gram927_run32.bind (run row12112Orientation.signs 12 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132)) = box12112_26_gram927_run64 := by decide +kernel

private theorem box12112_26_gram927_run : box12112_26_gram926_left.bind (run row12112Orientation.signs 76 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873b563b263b8326532813251322130b38753863286a8b5b873b863b563b263b372b1657283b563b2637263b37286326532538632865186b2767683728381638632) = box12112_26_gram927_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873b563b263b8326532813251322130b38753863286a8b5b873b863b563b263b372b1657283b563b2637263b37286326532538632865186b2767683728381638632 box12112_26_gram927_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873 box12112_26_gram927_run32_eq (box12112_26_gram927_run64_eq))

def box12112_26_gram927 : Tree 12 := .close 76 0x543154ba51baa1b8a8b5b1a4b873b56343b2b832b432b132a132a3414310a2b8b38742a5a265b873b26343b2b8324031a2b8b387a186a8b5a3b5b873b563b2638163a65343b2b83261324251b38754969586a3b5a385b873b563b263b8326532813251322130b38753863286a8b5b873b863b563b263b372b1657283b563b2637263b37286326532538632865186b2767683728381638632
private theorem box12112_26_gram927_checked : box12112_26_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram927_run (by decide +kernel)

private def box12112_26_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram926_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_26_gram928_run0 : Option (Grid 12) := box12112_26_gram928_run0Rows.map Grid.ofRows
private theorem box12112_26_gram928_run0_eq : (box12112_26_gram926_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_26_gram928_run0 := by decide +kernel

private theorem box12112_26_gram928_run : box12112_26_gram926_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_26_gram928_run0 :=
  box12112_26_gram928_run0_eq

def box12112_26_gram928 : Tree 12 := .close 1 0x8632
private theorem box12112_26_gram928_checked : box12112_26_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram928_run (by decide +kernel)

def box12112_26_gram926 : Tree 12 := .split 6 0x726376835162865265326132 2 8 (-95592158019745) box12112_26_gram927 box12112_26_gram928
private theorem box12112_26_gram926_checked : box12112_26_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram925_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram926_run box12112_26_gram926_left_eq box12112_26_gram926_right_eq box12112_26_gram927_checked box12112_26_gram928_checked

private def box12112_26_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram925_right.bind (run row12112Orientation.signs 32 0x917474b3b49391837183b9639163816343b293626132213042b97496b986978692863286b3767683b8636382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532))).map Grid.toRows)
private def box12112_26_gram929_run0 : Option (Grid 12) := box12112_26_gram929_run0Rows.map Grid.ofRows
private theorem box12112_26_gram929_run0_eq : (box12112_26_gram925_right.bind (run row12112Orientation.signs 32 0x917474b3b49391837183b9639163816343b293626132213042b97496b986978692863286b3767683b8636382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532)) = box12112_26_gram929_run0 := by decide +kernel

private def box12112_26_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram929_run0.bind (run row12112Orientation.signs 6 0x917474b3b49391837183b963))).map Grid.toRows)
private def box12112_26_gram929_run32 : Option (Grid 12) := box12112_26_gram929_run32Rows.map Grid.ofRows
private theorem box12112_26_gram929_run32_eq : (box12112_26_gram929_run0.bind (run row12112Orientation.signs 6 0x917474b3b49391837183b963)) = box12112_26_gram929_run32 := by decide +kernel

private theorem box12112_26_gram929_run : box12112_26_gram925_right.bind (run row12112Orientation.signs 38 0x917474b3b49391837183b9639163816343b293626132213042b97496b986978692863286b3767683b8636382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532) = box12112_26_gram929_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x917474b3b49391837183b9639163816343b293626132213042b97496b986978692863286b3767683b8636382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532 box12112_26_gram929_run0_eq (box12112_26_gram929_run32_eq)

def box12112_26_gram929 : Tree 12 := .close 38 0x917474b3b49391837183b9639163816343b293626132213042b97496b986978692863286b3767683b8636382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532
private theorem box12112_26_gram929_checked : box12112_26_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram925_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram929_run (by decide +kernel)

def box12112_26_gram925 : Tree 12 := .split 1 0x2130 3 6 (43690605535665) box12112_26_gram926 box12112_26_gram929
theorem box12112_26_gram925_checked : box12112_26_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram924_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram925_run box12112_26_gram925_left_eq box12112_26_gram925_right_eq box12112_26_gram926_checked box12112_26_gram929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
