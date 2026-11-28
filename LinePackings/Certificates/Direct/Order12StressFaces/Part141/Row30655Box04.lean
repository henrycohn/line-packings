module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30655 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30655_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30655Pattern row30655Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30655_4_start : Option (Grid 12) := box30655_4_startRows.map Grid.ofRows
private theorem box30655_4_start_eq : (some (angleStart row30655Pattern row30655Cuts (208221114021707, 208590549928640))) = box30655_4_start := by decide +kernel

private def box30655_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_start.bind (run row30655Orientation.signs 30 0xb3a9b45253b892b653964396b2965296b895a3956395b295926454a2649263a953b8529698b5a39595ba63b964a942a795b692a6b1a592a471a421a4))).map Grid.toRows)
private def box30655_4_gram0_run0 : Option (Grid 12) := box30655_4_gram0_run0Rows.map Grid.ofRows
private theorem box30655_4_gram0_run0_eq : (box30655_4_start.bind (run row30655Orientation.signs 30 0xb3a9b45253b892b653964396b2965296b895a3956395b295926454a2649263a953b8529698b5a39595ba63b964a942a795b692a6b1a592a471a421a4)) = box30655_4_gram0_run0 := by decide +kernel

private theorem box30655_4_gram0_run : box30655_4_start.bind (run row30655Orientation.signs 30 0xb3a9b45253b892b653964396b2965296b895a3956395b295926454a2649263a953b8529698b5a39595ba63b964a942a795b692a6b1a592a471a421a4) = box30655_4_gram0_run0 :=
  box30655_4_gram0_run0_eq

private def box30655_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_4_gram0_run0 0 0 4 11 (-141833812872967) false).map Grid.toRows)
private def box30655_4_gram0_left : Option (Grid 12) := box30655_4_gram0_leftRows.map Grid.ofRows
private theorem box30655_4_gram0_left_eq : splitChild? row30655Orientation.signs box30655_4_gram0_run0 0 0 4 11 (-141833812872967) false = box30655_4_gram0_left := by decide +kernel

private def box30655_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_4_gram0_run0 0 0 4 11 (-141833812872967) true).map Grid.toRows)
private def box30655_4_gram0_right : Option (Grid 12) := box30655_4_gram0_rightRows.map Grid.ofRows
private theorem box30655_4_gram0_right_eq : splitChild? row30655Orientation.signs box30655_4_gram0_run0 0 0 4 11 (-141833812872967) true = box30655_4_gram0_right := by decide +kernel

private def box30655_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram0_left.bind (run row30655Orientation.signs 32 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895a395b1949863b3a953b8b8958695a3956395916598636143312053b8439663953295b3a953b85296b8958695a39521a492649863a4b964b9b3a953b88695a395))).map Grid.toRows)
private def box30655_4_gram1_run0 : Option (Grid 12) := box30655_4_gram1_run0Rows.map Grid.ofRows
private theorem box30655_4_gram1_run0_eq : (box30655_4_gram0_left.bind (run row30655Orientation.signs 32 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895a395b1949863b3a953b8b8958695a3956395916598636143312053b8439663953295b3a953b85296b8958695a39521a492649863a4b964b9b3a953b88695a395)) = box30655_4_gram1_run0 := by decide +kernel

private def box30655_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram1_run0.bind (run row30655Orientation.signs 17 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895))).map Grid.toRows)
private def box30655_4_gram1_run32 : Option (Grid 12) := box30655_4_gram1_run32Rows.map Grid.ofRows
private theorem box30655_4_gram1_run32_eq : (box30655_4_gram1_run0.bind (run row30655Orientation.signs 17 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895)) = box30655_4_gram1_run32 := by decide +kernel

private theorem box30655_4_gram1_run : box30655_4_gram0_left.bind (run row30655Orientation.signs 49 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895a395b1949863b3a953b8b8958695a3956395916598636143312053b8439663953295b3a953b85296b8958695a39521a492649863a4b964b9b3a953b88695a395) = box30655_4_gram1_run32 :=
  run_from_eq row30655Orientation.signs 32 17 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895a395b1949863b3a953b8b8958695a3956395916598636143312053b8439663953295b3a953b85296b8958695a39521a492649863a4b964b9b3a953b88695a395 box30655_4_gram1_run0_eq (box30655_4_gram1_run32_eq)

private def box30655_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_4_gram1_run32 0 0 4 11 (-175212181400804) false).map Grid.toRows)
private def box30655_4_gram1_left : Option (Grid 12) := box30655_4_gram1_leftRows.map Grid.ofRows
private theorem box30655_4_gram1_left_eq : splitChild? row30655Orientation.signs box30655_4_gram1_run32 0 0 4 11 (-175212181400804) false = box30655_4_gram1_left := by decide +kernel

private def box30655_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_4_gram1_run32 0 0 4 11 (-175212181400804) true).map Grid.toRows)
private def box30655_4_gram1_right : Option (Grid 12) := box30655_4_gram1_rightRows.map Grid.ofRows
private theorem box30655_4_gram1_right_eq : splitChild? row30655Orientation.signs box30655_4_gram1_run32 0 0 4 11 (-175212181400804) true = box30655_4_gram1_right := by decide +kernel

private def box30655_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram1_left.bind (run row30655Orientation.signs 32 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165916521a4b19492644052534150414031312042a7a2b6b296529661b5916521a4b1949264326442a7a2b64396b29661b59165b194619492649154a4b964b954b9))).map Grid.toRows)
private def box30655_4_gram2_run0 : Option (Grid 12) := box30655_4_gram2_run0Rows.map Grid.ofRows
private theorem box30655_4_gram2_run0_eq : (box30655_4_gram1_left.bind (run row30655Orientation.signs 32 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165916521a4b19492644052534150414031312042a7a2b6b296529661b5916521a4b1949264326442a7a2b64396b29661b59165b194619492649154a4b964b954b9)) = box30655_4_gram2_run0 := by decide +kernel

private def box30655_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram2_run0.bind (run row30655Orientation.signs 32 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165))).map Grid.toRows)
private def box30655_4_gram2_run32 : Option (Grid 12) := box30655_4_gram2_run32Rows.map Grid.ofRows
private theorem box30655_4_gram2_run32_eq : (box30655_4_gram2_run0.bind (run row30655Orientation.signs 32 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165)) = box30655_4_gram2_run32 := by decide +kernel

private def box30655_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram2_run32.bind (run row30655Orientation.signs 3 0xb287b296b895))).map Grid.toRows)
private def box30655_4_gram2_run64 : Option (Grid 12) := box30655_4_gram2_run64Rows.map Grid.ofRows
private theorem box30655_4_gram2_run64_eq : (box30655_4_gram2_run32.bind (run row30655Orientation.signs 3 0xb287b296b895)) = box30655_4_gram2_run64 := by decide +kernel

private theorem box30655_4_gram2_run : box30655_4_gram1_left.bind (run row30655Orientation.signs 67 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165916521a4b19492644052534150414031312042a7a2b6b296529661b5916521a4b1949264326442a7a2b64396b29661b59165b194619492649154a4b964b954b9) = box30655_4_gram2_run64 :=
  run_from_eq row30655Orientation.signs 32 35 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165916521a4b19492644052534150414031312042a7a2b6b296529661b5916521a4b1949264326442a7a2b64396b29661b59165b194619492649154a4b964b954b9 box30655_4_gram2_run0_eq (run_from_eq row30655Orientation.signs 32 3 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165 box30655_4_gram2_run32_eq (box30655_4_gram2_run64_eq))

def box30655_4_gram2 : Tree 12 := .close 67 0xb287b296b895829592649853534192303120321064b9b487439631b5b895b395639521a4b1943264986384639052534150413120321042a7a2b64396b29631b5b3956395a165916521a4b19492644052534150414031312042a7a2b6b296529661b5916521a4b1949264326442a7a2b64396b29661b59165b194619492649154a4b964b954b9
private theorem box30655_4_gram2_checked : box30655_4_gram2.checkToFrom row30655Orientation.signs (fun _ => false) box30655_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30655_4_gram2_run (by decide +kernel)

private def box30655_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram1_right.bind (run row30655Orientation.signs 28 0xb487b4968496b89586959863634243a164513120321042a7329661b531b521a4b194a26492649154645161baa4b964b954b942b79165b194))).map Grid.toRows)
private def box30655_4_gram3_run0 : Option (Grid 12) := box30655_4_gram3_run0Rows.map Grid.ofRows
private theorem box30655_4_gram3_run0_eq : (box30655_4_gram1_right.bind (run row30655Orientation.signs 28 0xb487b4968496b89586959863634243a164513120321042a7329661b531b521a4b194a26492649154645161baa4b964b954b942b79165b194)) = box30655_4_gram3_run0 := by decide +kernel

private theorem box30655_4_gram3_run : box30655_4_gram1_right.bind (run row30655Orientation.signs 28 0xb487b4968496b89586959863634243a164513120321042a7329661b531b521a4b194a26492649154645161baa4b964b954b942b79165b194) = box30655_4_gram3_run0 :=
  box30655_4_gram3_run0_eq

def box30655_4_gram3 : Tree 12 := .close 28 0xb487b4968496b89586959863634243a164513120321042a7329661b531b521a4b194a26492649154645161baa4b964b954b942b79165b194
private theorem box30655_4_gram3_checked : box30655_4_gram3.checkToFrom row30655Orientation.signs (fun _ => false) box30655_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30655_4_gram3_run (by decide +kernel)

def box30655_4_gram1 : Tree 12 := .split 49 0x618581b5b1949165618581b5b19463959165b3a953b8a3956185b3a953b881b5b895a395b1949863b3a953b8b8958695a3956395916598636143312053b8439663953295b3a953b85296b8958695a39521a492649863a4b964b9b3a953b88695a395 4 11 (-175212181400804) box30655_4_gram2 box30655_4_gram3
private theorem box30655_4_gram1_checked : box30655_4_gram1.checkToFrom row30655Orientation.signs (fun _ => false) box30655_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30655_4_gram1_run box30655_4_gram1_left_eq box30655_4_gram1_right_eq box30655_4_gram2_checked box30655_4_gram3_checked

private def box30655_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_4_gram0_right.bind (run row30655Orientation.signs 32 0x6341312064b932a92187b4964396829681b561b531b5b89586958295b1a471a492649863b14361436492b4513120a4b964b954b943b963953295b174926464b3))).map Grid.toRows)
private def box30655_4_gram4_run0 : Option (Grid 12) := box30655_4_gram4_run0Rows.map Grid.ofRows
private theorem box30655_4_gram4_run0_eq : (box30655_4_gram0_right.bind (run row30655Orientation.signs 32 0x6341312064b932a92187b4964396829681b561b531b5b89586958295b1a471a492649863b14361436492b4513120a4b964b954b943b963953295b174926464b3)) = box30655_4_gram4_run0 := by decide +kernel

private theorem box30655_4_gram4_run : box30655_4_gram0_right.bind (run row30655Orientation.signs 32 0x6341312064b932a92187b4964396829681b561b531b5b89586958295b1a471a492649863b14361436492b4513120a4b964b954b943b963953295b174926464b3) = box30655_4_gram4_run0 :=
  box30655_4_gram4_run0_eq

def box30655_4_gram4 : Tree 12 := .close 32 0x6341312064b932a92187b4964396829681b561b531b5b89586958295b1a471a492649863b14361436492b4513120a4b964b954b943b963953295b174926464b3
private theorem box30655_4_gram4_checked : box30655_4_gram4.checkToFrom row30655Orientation.signs (fun _ => false) box30655_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30655_4_gram4_run (by decide +kernel)

def box30655_4_gram0 : Tree 12 := .split 30 0xb3a9b45253b892b653964396b2965296b895a3956395b295926454a2649263a953b8529698b5a39595ba63b964a942a795b692a6b1a592a471a421a4 4 11 (-141833812872967) box30655_4_gram1 box30655_4_gram4
private theorem box30655_4_gram0_checked : box30655_4_gram0.checkToFrom row30655Orientation.signs (fun _ => false) box30655_4_start = true :=
  Tree.checkToFrom_split_eq box30655_4_gram0_run box30655_4_gram0_left_eq box30655_4_gram0_right_eq box30655_4_gram1_checked box30655_4_gram4_checked

def box30655_4 : CoherenceTree 12 := .box box30655_4_gram0

theorem box30655_4_checked : box30655_4.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30655Pattern) (s := row30655Orientation.signs) (cuts := row30655Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30655_4_gram0)
    box30655_4_start_eq box30655_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
