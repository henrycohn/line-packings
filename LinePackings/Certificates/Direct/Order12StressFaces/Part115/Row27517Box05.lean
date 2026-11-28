module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27517_5_start : Option (Grid 12) := box27517_5_startRows.map Grid.ofRows
private theorem box27517_5_start_eq : (some (angleStart row27517Pattern row27517Cuts (206373934487043, 206743370393976))) = box27517_5_start := by decide +kernel

private def box27517_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_start.bind (run row27517Orientation.signs 9 0x96b1b397a1b580959185b16598535481b261))).map Grid.toRows)
private def box27517_5_gram0_run0 : Option (Grid 12) := box27517_5_gram0_run0Rows.map Grid.ofRows
private theorem box27517_5_gram0_run0_eq : (box27517_5_start.bind (run row27517Orientation.signs 9 0x96b1b397a1b580959185b16598535481b261)) = box27517_5_gram0_run0 := by decide +kernel

private theorem box27517_5_gram0_run : box27517_5_start.bind (run row27517Orientation.signs 9 0x96b1b397a1b580959185b16598535481b261) = box27517_5_gram0_run0 :=
  box27517_5_gram0_run0_eq

private def box27517_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram0_run0 0 0 4 10 (115383091528045) false).map Grid.toRows)
private def box27517_5_gram0_left : Option (Grid 12) := box27517_5_gram0_leftRows.map Grid.ofRows
private theorem box27517_5_gram0_left_eq : splitChild? row27517Orientation.signs box27517_5_gram0_run0 0 0 4 10 (115383091528045) false = box27517_5_gram0_left := by decide +kernel

private def box27517_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram0_run0 0 0 4 10 (115383091528045) true).map Grid.toRows)
private def box27517_5_gram0_right : Option (Grid 12) := box27517_5_gram0_rightRows.map Grid.ofRows
private theorem box27517_5_gram0_right_eq : splitChild? row27517Orientation.signs box27517_5_gram0_run0 0 0 4 10 (115383091528045) true = box27517_5_gram0_right := by decide +kernel

private def box27517_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram0_left.bind (run row27517Orientation.signs 8 0x508380515083805150838051508342a7))).map Grid.toRows)
private def box27517_5_gram1_run0 : Option (Grid 12) := box27517_5_gram1_run0Rows.map Grid.ofRows
private theorem box27517_5_gram1_run0_eq : (box27517_5_gram0_left.bind (run row27517Orientation.signs 8 0x508380515083805150838051508342a7)) = box27517_5_gram1_run0 := by decide +kernel

private theorem box27517_5_gram1_run : box27517_5_gram0_left.bind (run row27517Orientation.signs 8 0x508380515083805150838051508342a7) = box27517_5_gram1_run0 :=
  box27517_5_gram1_run0_eq

private def box27517_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram1_run0 0 0 4 11 (-99509965515345) false).map Grid.toRows)
private def box27517_5_gram1_left : Option (Grid 12) := box27517_5_gram1_leftRows.map Grid.ofRows
private theorem box27517_5_gram1_left_eq : splitChild? row27517Orientation.signs box27517_5_gram1_run0 0 0 4 11 (-99509965515345) false = box27517_5_gram1_left := by decide +kernel

private def box27517_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram1_run0 0 0 4 11 (-99509965515345) true).map Grid.toRows)
private def box27517_5_gram1_right : Option (Grid 12) := box27517_5_gram1_rightRows.map Grid.ofRows
private theorem box27517_5_gram1_right_eq : splitChild? row27517Orientation.signs box27517_5_gram1_run0 0 0 4 11 (-99509965515345) true = box27517_5_gram1_right := by decide +kernel

private def box27517_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram1_left.bind (run row27517Orientation.signs 13 0x2160b0944031b48543859264543143b942b6a1b5b184b841b041))).map Grid.toRows)
private def box27517_5_gram2_run0 : Option (Grid 12) := box27517_5_gram2_run0Rows.map Grid.ofRows
private theorem box27517_5_gram2_run0_eq : (box27517_5_gram1_left.bind (run row27517Orientation.signs 13 0x2160b0944031b48543859264543143b942b6a1b5b184b841b041)) = box27517_5_gram2_run0 := by decide +kernel

private theorem box27517_5_gram2_run : box27517_5_gram1_left.bind (run row27517Orientation.signs 13 0x2160b0944031b48543859264543143b942b6a1b5b184b841b041) = box27517_5_gram2_run0 :=
  box27517_5_gram2_run0_eq

private def box27517_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram2_run0 0 0 4 10 (70459653446028) false).map Grid.toRows)
private def box27517_5_gram2_left : Option (Grid 12) := box27517_5_gram2_leftRows.map Grid.ofRows
private theorem box27517_5_gram2_left_eq : splitChild? row27517Orientation.signs box27517_5_gram2_run0 0 0 4 10 (70459653446028) false = box27517_5_gram2_left := by decide +kernel

private def box27517_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram2_run0 0 0 4 10 (70459653446028) true).map Grid.toRows)
private def box27517_5_gram2_right : Option (Grid 12) := box27517_5_gram2_rightRows.map Grid.ofRows
private theorem box27517_5_gram2_right_eq : splitChild? row27517Orientation.signs box27517_5_gram2_run0 0 0 4 10 (70459653446028) true = box27517_5_gram2_right := by decide +kernel

private def box27517_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram2_left.bind (run row27517Orientation.signs 11 0x42b9928782a49764b264a26496727642924042a742a6))).map Grid.toRows)
private def box27517_5_gram3_run0 : Option (Grid 12) := box27517_5_gram3_run0Rows.map Grid.ofRows
private theorem box27517_5_gram3_run0_eq : (box27517_5_gram2_left.bind (run row27517Orientation.signs 11 0x42b9928782a49764b264a26496727642924042a742a6)) = box27517_5_gram3_run0 := by decide +kernel

private theorem box27517_5_gram3_run : box27517_5_gram2_left.bind (run row27517Orientation.signs 11 0x42b9928782a49764b264a26496727642924042a742a6) = box27517_5_gram3_run0 :=
  box27517_5_gram3_run0_eq

def box27517_5_gram3 : Tree 12 := .close 11 0x42b9928782a49764b264a26496727642924042a742a6
private theorem box27517_5_gram3_checked : box27517_5_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_5_gram3_run (by decide +kernel)

private def box27517_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram2_right.bind (run row27517Orientation.signs 32 0x604242a16031403121a06310431063b943b942b640b6a1b5b1a5b385438596b4a0b4b8a485a4b0a4b394b094609460a2a6b1a4b1b8a1b4a15481a051b21084a7a1b5b1a5a1b4a0b496a4))).map Grid.toRows)
private def box27517_5_gram4_run0 : Option (Grid 12) := box27517_5_gram4_run0Rows.map Grid.ofRows
private theorem box27517_5_gram4_run0_eq : (box27517_5_gram2_right.bind (run row27517Orientation.signs 32 0x604242a16031403121a06310431063b943b942b640b6a1b5b1a5b385438596b4a0b4b8a485a4b0a4b394b094609460a2a6b1a4b1b8a1b4a15481a051b21084a7a1b5b1a5a1b4a0b496a4)) = box27517_5_gram4_run0 := by decide +kernel

private def box27517_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram4_run0.bind (run row27517Orientation.signs 5 0x604242a16031403121a0))).map Grid.toRows)
private def box27517_5_gram4_run32 : Option (Grid 12) := box27517_5_gram4_run32Rows.map Grid.ofRows
private theorem box27517_5_gram4_run32_eq : (box27517_5_gram4_run0.bind (run row27517Orientation.signs 5 0x604242a16031403121a0)) = box27517_5_gram4_run32 := by decide +kernel

private theorem box27517_5_gram4_run : box27517_5_gram2_right.bind (run row27517Orientation.signs 37 0x604242a16031403121a06310431063b943b942b640b6a1b5b1a5b385438596b4a0b4b8a485a4b0a4b394b094609460a2a6b1a4b1b8a1b4a15481a051b21084a7a1b5b1a5a1b4a0b496a4) = box27517_5_gram4_run32 :=
  run_from_eq row27517Orientation.signs 32 5 0x604242a16031403121a06310431063b943b942b640b6a1b5b1a5b385438596b4a0b4b8a485a4b0a4b394b094609460a2a6b1a4b1b8a1b4a15481a051b21084a7a1b5b1a5a1b4a0b496a4 box27517_5_gram4_run0_eq (box27517_5_gram4_run32_eq)

def box27517_5_gram4 : Tree 12 := .close 37 0x604242a16031403121a06310431063b943b942b640b6a1b5b1a5b385438596b4a0b4b8a485a4b0a4b394b094609460a2a6b1a4b1b8a1b4a15481a051b21084a7a1b5b1a5a1b4a0b496a4
private theorem box27517_5_gram4_checked : box27517_5_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_5_gram4_run (by decide +kernel)

def box27517_5_gram2 : Tree 12 := .split 13 0x2160b0944031b48543859264543143b942b6a1b5b184b841b041 4 10 (70459653446028) box27517_5_gram3 box27517_5_gram4
private theorem box27517_5_gram2_checked : box27517_5_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_5_gram2_run box27517_5_gram2_left_eq box27517_5_gram2_right_eq box27517_5_gram3_checked box27517_5_gram4_checked

private def box27517_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4))).map Grid.toRows)
private def box27517_5_gram5_run0 : Option (Grid 12) := box27517_5_gram5_run0Rows.map Grid.ofRows
private theorem box27517_5_gram5_run0_eq : (box27517_5_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4)) = box27517_5_gram5_run0 := by decide +kernel

private theorem box27517_5_gram5_run : box27517_5_gram1_right.bind (run row27517Orientation.signs 5 0xa07270627640609496b4) = box27517_5_gram5_run0 :=
  box27517_5_gram5_run0_eq

private def box27517_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram5_run0 0 0 4 10 (70459653446028) false).map Grid.toRows)
private def box27517_5_gram5_left : Option (Grid 12) := box27517_5_gram5_leftRows.map Grid.ofRows
private theorem box27517_5_gram5_left_eq : splitChild? row27517Orientation.signs box27517_5_gram5_run0 0 0 4 10 (70459653446028) false = box27517_5_gram5_left := by decide +kernel

private def box27517_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_5_gram5_run0 0 0 4 10 (70459653446028) true).map Grid.toRows)
private def box27517_5_gram5_right : Option (Grid 12) := box27517_5_gram5_rightRows.map Grid.ofRows
private theorem box27517_5_gram5_right_eq : splitChild? row27517Orientation.signs box27517_5_gram5_run0 0 0 4 10 (70459653446028) true = box27517_5_gram5_right := by decide +kernel

private def box27517_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6))).map Grid.toRows)
private def box27517_5_gram6_run0 : Option (Grid 12) := box27517_5_gram6_run0Rows.map Grid.ofRows
private theorem box27517_5_gram6_run0_eq : (box27517_5_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6)) = box27517_5_gram6_run0 := by decide +kernel

private theorem box27517_5_gram6_run : box27517_5_gram5_left.bind (run row27517Orientation.signs 7 0x928782a497649264764242a742a6) = box27517_5_gram6_run0 :=
  box27517_5_gram6_run0_eq

def box27517_5_gram6 : Tree 12 := .close 7 0x928782a497649264764242a742a6
private theorem box27517_5_gram6_checked : box27517_5_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_5_gram6_run (by decide +kernel)

private def box27517_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram5_right.bind (run row27517Orientation.signs 27 0xa160612021a6a1b5b1a56194a18460a2a062a6b1a481a05191b7a1b5b1a571a471946194a1849184a0845084548184a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_5_gram7_run0 : Option (Grid 12) := box27517_5_gram7_run0Rows.map Grid.ofRows
private theorem box27517_5_gram7_run0_eq : (box27517_5_gram5_right.bind (run row27517Orientation.signs 27 0xa160612021a6a1b5b1a56194a18460a2a062a6b1a481a05191b7a1b5b1a571a471946194a1849184a0845084548184a7a1b5b1a5a184)) = box27517_5_gram7_run0 := by decide +kernel

private theorem box27517_5_gram7_run : box27517_5_gram5_right.bind (run row27517Orientation.signs 27 0xa160612021a6a1b5b1a56194a18460a2a062a6b1a481a05191b7a1b5b1a571a471946194a1849184a0845084548184a7a1b5b1a5a184) = box27517_5_gram7_run0 :=
  box27517_5_gram7_run0_eq

def box27517_5_gram7 : Tree 12 := .close 27 0xa160612021a6a1b5b1a56194a18460a2a062a6b1a481a05191b7a1b5b1a571a471946194a1849184a0845084548184a7a1b5b1a5a184
private theorem box27517_5_gram7_checked : box27517_5_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_5_gram7_run (by decide +kernel)

def box27517_5_gram5 : Tree 12 := .split 5 0xa07270627640609496b4 4 10 (70459653446028) box27517_5_gram6 box27517_5_gram7
private theorem box27517_5_gram5_checked : box27517_5_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_5_gram5_run box27517_5_gram5_left_eq box27517_5_gram5_right_eq box27517_5_gram6_checked box27517_5_gram7_checked

def box27517_5_gram1 : Tree 12 := .split 8 0x508380515083805150838051508342a7 4 11 (-99509965515345) box27517_5_gram2 box27517_5_gram5
private theorem box27517_5_gram1_checked : box27517_5_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_5_gram1_run box27517_5_gram1_left_eq box27517_5_gram1_right_eq box27517_5_gram2_checked box27517_5_gram5_checked

private def box27517_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram0_right.bind (run row27517Orientation.signs 32 0xa481a47171a884a781a7a1b5b1a571a4a17471a8a1b5b1a5a17471a8a1b5b1a5a17471a8a1b5b1a5a174a45171a8a1b5b1a5548184a7a1b5b1a5a461a1b5b1a5a164))).map Grid.toRows)
private def box27517_5_gram8_run0 : Option (Grid 12) := box27517_5_gram8_run0Rows.map Grid.ofRows
private theorem box27517_5_gram8_run0_eq : (box27517_5_gram0_right.bind (run row27517Orientation.signs 32 0xa481a47171a884a781a7a1b5b1a571a4a17471a8a1b5b1a5a17471a8a1b5b1a5a17471a8a1b5b1a5a174a45171a8a1b5b1a5548184a7a1b5b1a5a461a1b5b1a5a164)) = box27517_5_gram8_run0 := by decide +kernel

private def box27517_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_5_gram8_run0.bind (run row27517Orientation.signs 1 0xa481))).map Grid.toRows)
private def box27517_5_gram8_run32 : Option (Grid 12) := box27517_5_gram8_run32Rows.map Grid.ofRows
private theorem box27517_5_gram8_run32_eq : (box27517_5_gram8_run0.bind (run row27517Orientation.signs 1 0xa481)) = box27517_5_gram8_run32 := by decide +kernel

private theorem box27517_5_gram8_run : box27517_5_gram0_right.bind (run row27517Orientation.signs 33 0xa481a47171a884a781a7a1b5b1a571a4a17471a8a1b5b1a5a17471a8a1b5b1a5a17471a8a1b5b1a5a174a45171a8a1b5b1a5548184a7a1b5b1a5a461a1b5b1a5a164) = box27517_5_gram8_run32 :=
  run_from_eq row27517Orientation.signs 32 1 0xa481a47171a884a781a7a1b5b1a571a4a17471a8a1b5b1a5a17471a8a1b5b1a5a17471a8a1b5b1a5a174a45171a8a1b5b1a5548184a7a1b5b1a5a461a1b5b1a5a164 box27517_5_gram8_run0_eq (box27517_5_gram8_run32_eq)

def box27517_5_gram8 : Tree 12 := .close 33 0xa481a47171a884a781a7a1b5b1a571a4a17471a8a1b5b1a5a17471a8a1b5b1a5a17471a8a1b5b1a5a174a45171a8a1b5b1a5548184a7a1b5b1a5a461a1b5b1a5a164
private theorem box27517_5_gram8_checked : box27517_5_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box27517_5_gram8_run (by decide +kernel)

def box27517_5_gram0 : Tree 12 := .split 9 0x96b1b397a1b580959185b16598535481b261 4 10 (115383091528045) box27517_5_gram1 box27517_5_gram8
private theorem box27517_5_gram0_checked : box27517_5_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_5_start = true :=
  Tree.checkToFrom_split_eq box27517_5_gram0_run box27517_5_gram0_left_eq box27517_5_gram0_right_eq box27517_5_gram1_checked box27517_5_gram8_checked

def box27517_5 : CoherenceTree 12 := .box box27517_5_gram0

theorem box27517_5_checked : box27517_5.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27517_5_gram0)
    box27517_5_start_eq box27517_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
