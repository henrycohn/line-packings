module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram61_right.bind (run row30300Orientation.signs 17 0x53613140b0859042804240515320b59821a48564a654a2548254b063605250425041))).map Grid.toRows)
private def box30300_0_gram87_run0 : Option (Grid 12) := box30300_0_gram87_run0Rows.map Grid.ofRows
private theorem box30300_0_gram87_run0_eq : (box30300_0_gram61_right.bind (run row30300Orientation.signs 17 0x53613140b0859042804240515320b59821a48564a654a2548254b063605250425041)) = box30300_0_gram87_run0 := by decide +kernel

private theorem box30300_0_gram87_run : box30300_0_gram61_right.bind (run row30300Orientation.signs 17 0x53613140b0859042804240515320b59821a48564a654a2548254b063605250425041) = box30300_0_gram87_run0 :=
  box30300_0_gram87_run0_eq

private def box30300_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram87_run0 0 0 5 6 (45595132707607) false).map Grid.toRows)
private def box30300_0_gram87_left : Option (Grid 12) := box30300_0_gram87_leftRows.map Grid.ofRows
private theorem box30300_0_gram87_left_eq : splitChild? row30300Orientation.signs box30300_0_gram87_run0 0 0 5 6 (45595132707607) false = box30300_0_gram87_left := by decide +kernel

private def box30300_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram87_run0 0 0 5 6 (45595132707607) true).map Grid.toRows)
private def box30300_0_gram87_right : Option (Grid 12) := box30300_0_gram87_rightRows.map Grid.ofRows
private theorem box30300_0_gram87_right_eq : splitChild? row30300Orientation.signs box30300_0_gram87_run0 0 0 5 6 (45595132707607) true = box30300_0_gram87_right := by decide +kernel

private def box30300_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram87_left.bind (run row30300Orientation.signs 32 0xb5989685b8659864b5989685b86598645361b598968561849864964085408140806460323210314093b881959685b365219485649654915490548054405154865362))).map Grid.toRows)
private def box30300_0_gram88_run0 : Option (Grid 12) := box30300_0_gram88_run0Rows.map Grid.ofRows
private theorem box30300_0_gram88_run0_eq : (box30300_0_gram87_left.bind (run row30300Orientation.signs 32 0xb5989685b8659864b5989685b86598645361b598968561849864964085408140806460323210314093b881959685b365219485649654915490548054405154865362)) = box30300_0_gram88_run0 := by decide +kernel

private def box30300_0_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram88_run0.bind (run row30300Orientation.signs 1 0xb598))).map Grid.toRows)
private def box30300_0_gram88_run32 : Option (Grid 12) := box30300_0_gram88_run32Rows.map Grid.ofRows
private theorem box30300_0_gram88_run32_eq : (box30300_0_gram88_run0.bind (run row30300Orientation.signs 1 0xb598)) = box30300_0_gram88_run32 := by decide +kernel

private theorem box30300_0_gram88_run : box30300_0_gram87_left.bind (run row30300Orientation.signs 33 0xb5989685b8659864b5989685b86598645361b598968561849864964085408140806460323210314093b881959685b365219485649654915490548054405154865362) = box30300_0_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0xb5989685b8659864b5989685b86598645361b598968561849864964085408140806460323210314093b881959685b365219485649654915490548054405154865362 box30300_0_gram88_run0_eq (box30300_0_gram88_run32_eq)

private def box30300_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram88_run32 0 0 5 6 (29602505390758) false).map Grid.toRows)
private def box30300_0_gram88_left : Option (Grid 12) := box30300_0_gram88_leftRows.map Grid.ofRows
private theorem box30300_0_gram88_left_eq : splitChild? row30300Orientation.signs box30300_0_gram88_run32 0 0 5 6 (29602505390758) false = box30300_0_gram88_left := by decide +kernel

private def box30300_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram88_run32 0 0 5 6 (29602505390758) true).map Grid.toRows)
private def box30300_0_gram88_right : Option (Grid 12) := box30300_0_gram88_rightRows.map Grid.ofRows
private theorem box30300_0_gram88_right_eq : splitChild? row30300Orientation.signs box30300_0_gram88_run32 0 0 5 6 (29602505390758) true = box30300_0_gram88_right := by decide +kernel

private def box30300_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram88_left.bind (run row30300Orientation.signs 32 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b36561849864856480648054506260329361536140519640321075ba90b8b59863b754869685b385ba65b86581653165b06580659864856453625062605253615061))).map Grid.toRows)
private def box30300_0_gram89_run0 : Option (Grid 12) := box30300_0_gram89_run0Rows.map Grid.ofRows
private theorem box30300_0_gram89_run0_eq : (box30300_0_gram88_left.bind (run row30300Orientation.signs 32 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b36561849864856480648054506260329361536140519640321075ba90b8b59863b754869685b385ba65b86581653165b06580659864856453625062605253615061)) = box30300_0_gram89_run0 := by decide +kernel

private def box30300_0_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram89_run0.bind (run row30300Orientation.signs 26 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b365))).map Grid.toRows)
private def box30300_0_gram89_run32 : Option (Grid 12) := box30300_0_gram89_run32Rows.map Grid.ofRows
private theorem box30300_0_gram89_run32_eq : (box30300_0_gram89_run0.bind (run row30300Orientation.signs 26 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b365)) = box30300_0_gram89_run32 := by decide +kernel

private theorem box30300_0_gram89_run : box30300_0_gram88_left.bind (run row30300Orientation.signs 58 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b36561849864856480648054506260329361536140519640321075ba90b8b59863b754869685b385ba65b86581653165b06580659864856453625062605253615061) = box30300_0_gram89_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b36561849864856480648054506260329361536140519640321075ba90b8b59863b754869685b385ba65b86581653165b06580659864856453625062605253615061 box30300_0_gram89_run0_eq (box30300_0_gram89_run32_eq)

def box30300_0_gram89 : Tree 12 := .close 58 0x937676b576a597859865936585949864758387637653536131609640854075ba87b990b8b59893b763b797b59685ba65b865b36561849864856480648054506260329361536140519640321075ba90b8b59863b754869685b385ba65b86581653165b06580659864856453625062605253615061
private theorem box30300_0_gram89_checked : box30300_0_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram88_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram89_run (by decide +kernel)

private def box30300_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram88_right.bind (run row30300Orientation.signs 32 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b38593859285b8654365b2658265816575a421a498648564965491549361536175bab59863b7548642869685b385b285ba65b865b4657465826598648564a6549654))).map Grid.toRows)
private def box30300_0_gram90_run0 : Option (Grid 12) := box30300_0_gram90_run0Rows.map Grid.ofRows
private theorem box30300_0_gram90_run0_eq : (box30300_0_gram88_right.bind (run row30300Orientation.signs 32 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b38593859285b8654365b2658265816575a421a498648564965491549361536175bab59863b7548642869685b385b285ba65b865b4657465826598648564a6549654)) = box30300_0_gram90_run0 := by decide +kernel

private def box30300_0_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram90_run0.bind (run row30300Orientation.signs 18 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b385))).map Grid.toRows)
private def box30300_0_gram90_run32 : Option (Grid 12) := box30300_0_gram90_run32Rows.map Grid.ofRows
private theorem box30300_0_gram90_run32_eq : (box30300_0_gram90_run0.bind (run row30300Orientation.signs 18 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b385)) = box30300_0_gram90_run32 := by decide +kernel

private theorem box30300_0_gram90_run : box30300_0_gram88_right.bind (run row30300Orientation.signs 50 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b38593859285b8654365b2658265816575a421a498648564965491549361536175bab59863b7548642869685b385b285ba65b865b4657465826598648564a6549654) = box30300_0_gram90_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b38593859285b8654365b2658265816575a421a498648564965491549361536175bab59863b7548642869685b385b285ba65b865b4657465826598648564a6549654 box30300_0_gram90_run0_eq (box30300_0_gram90_run32_eq)

def box30300_0_gram90 : Tree 12 := .close 50 0x4321213043203120321043b93298319893b742b6b486b37697b576b576a5b2a58195b38593859285b8654365b2658265816575a421a498648564965491549361536175bab59863b7548642869685b385b285ba65b865b4657465826598648564a6549654
private theorem box30300_0_gram90_checked : box30300_0_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram90_run (by decide +kernel)

def box30300_0_gram88 : Tree 12 := .split 33 0xb5989685b8659864b5989685b86598645361b598968561849864964085408140806460323210314093b881959685b365219485649654915490548054405154865362 5 6 (29602505390758) box30300_0_gram89 box30300_0_gram90
private theorem box30300_0_gram88_checked : box30300_0_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram87_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram88_run box30300_0_gram88_left_eq box30300_0_gram88_right_eq box30300_0_gram89_checked box30300_0_gram90_checked

private def box30300_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram87_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5b3859285b86582658165216575a4219465848564915481549842534275bab59854864286928574658265ba648564a654))).map Grid.toRows)
private def box30300_0_gram91_run0 : Option (Grid 12) := box30300_0_gram91_run0Rows.map Grid.ofRows
private theorem box30300_0_gram91_run0_eq : (box30300_0_gram87_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5b3859285b86582658165216575a4219465848564915481549842534275bab59854864286928574658265ba648564a654)) = box30300_0_gram91_run0 := by decide +kernel

private theorem box30300_0_gram91_run : box30300_0_gram87_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5b3859285b86582658165216575a4219465848564915481549842534275bab59854864286928574658265ba648564a654) = box30300_0_gram91_run0 :=
  box30300_0_gram91_run0_eq

def box30300_0_gram91 : Tree 12 := .close 32 0x32103298319893b7b37697b576b576a5b3859285b86582658165216575a4219465848564915481549842534275bab59854864286928574658265ba648564a654
private theorem box30300_0_gram91_checked : box30300_0_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram91_run (by decide +kernel)

def box30300_0_gram87 : Tree 12 := .split 17 0x53613140b0859042804240515320b59821a48564a654a2548254b063605250425041 5 6 (45595132707607) box30300_0_gram88 box30300_0_gram91
theorem box30300_0_gram87_checked : box30300_0_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram87_run box30300_0_gram87_left_eq box30300_0_gram87_right_eq box30300_0_gram88_checked box30300_0_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
